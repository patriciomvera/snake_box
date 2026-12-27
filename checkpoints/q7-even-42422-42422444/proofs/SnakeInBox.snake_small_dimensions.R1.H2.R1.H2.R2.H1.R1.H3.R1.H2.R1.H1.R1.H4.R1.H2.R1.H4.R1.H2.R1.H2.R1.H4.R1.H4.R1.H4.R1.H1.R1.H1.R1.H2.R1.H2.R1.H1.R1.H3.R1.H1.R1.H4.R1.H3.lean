import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s26703 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1053944576715079738) (lf 286725) (lf 286725)) (node (lf 8633913991695816810634) (lf 8855355984270085161004) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62128917192781) (lf 6051162634893771505672) (lf 62128917192781) (lf 62128917192781)) (node (lf 811091) (lf 828759099868315690) (lf 811091) (lf 811091))) (node (node (lf 774698310208405636) (lf 1053968765970890854) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080969475564863632) (lf 9150593966940080570422) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 120410684874907) (lf 1044943974328483848) (lf 120410684874907) (lf 120410684874907)) (lf 3457321)) (node (node (lf 84023517546408279781031942) (lf 1008918473160097816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 9150548936441364922432) (lf 1581121) (lf 1581121)) (node (lf 13134604257418382426180) (lf 7305703368091958116372) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3359083)) (node (node (lf 1008911880453079184) (lf 1035933474257109032) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127557309087880) (lf 9150639020528540401750) (lf 127557309087880) (lf 127557309087880)) (node (lf 7315742765) (lf 936849887898239002) (lf 7315742765) (lf 7315742765)) (lf 136348770959384))) (node (node (node (lf 1597603) (lf 1116998269764829248) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 8855464070661142249516) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 828744803935240200) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161204) (lf 936859785516154954) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695879) (lf 119852807553048) (lf 1695879) (lf 1695879)) (node (lf 12013838485) (lf 8486367067296275890234) (lf 12013838485) (lf 12013838485)) (node (lf 1843421) (lf 6051225687487578062860) (lf 1843421) (lf 1843421)) (lf 3440955)) (node (node (lf 2214797321) (lf 1026943867054456856) (lf 2214797321) (lf 2214797321)) (node (lf 14161584323) (lf 8855473088855513284672) (lf 14161584323) (lf 14161584323)) (node (lf 56631493189671) (lf 8781370837496880168982) (lf 56631493189671) (lf 56631493189671)) (lf 3424627)) (node (node (lf 8338730055520019054755) (lf 1117010363385823272) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 8486529217773582450784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906480301) (lf 828759099197227040) (lf 15906480301) (lf 15906480301)) (lf 128651921014824))) (node (node (node (lf 13221666949) (lf 1026938371845161046) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 9150422830154240180278) (lf 7449468967) (lf 7449468967)) (node (lf 14832672917) (lf 7674566185375712411656) (lf 14832672917) (lf 14832672917)) (lf 3227907)) (node (node (lf 11879456909) (lf 1116987273641295896) (lf 11879456909) (lf 11879456909)) (node (lf 12282388631) (lf 8412697184591615311930) (lf 12282388631) (lf 12282388631)) (node (lf 14967038159) (lf 1044926382410612748) (lf 14967038159) (lf 14967038159)) (lf 3227975)) (node (node (lf 4093861909) (lf 864785690750451752) (lf 4093861909) (lf 4093861909)) (node (lf 1679557) (lf 8412724216084984234060) (lf 1679557) (lf 1679557)) (node (lf 1044962122311188646) (lf 828759098526138390) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3506557)) (node (node (lf 56628003282983) (lf 1080990361923141672) (lf 56628003282983) (lf 56628003282983)) (node (lf 100344827939107644646129676) (lf 9150666050922397696102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943791) (lf 1044949473497317408) (lf 16040943791) (lf 16040943791)) (lf 1026915282369413164))) (node (node (node (lf 79174032212100) (lf 1117012563684425818) (lf 79174032212100) (lf 79174032212100)) (node (lf 62126769446957) (lf 8043744286519220420662) (lf 62126769446957) (lf 62126769446957)) (node (lf 122060220711062) (lf 6494019600652427411464) (lf 122060220711062) (lf 122060220711062)) (lf 3227927)) (node (node (lf 14161191059) (lf 1008908577555300376) (lf 14161191059) (lf 14161191059)) (node (lf 4362575931) (lf 8855491099955487916090) (lf 4362575931) (lf 4362575931)) (node (lf 1859683) (lf 6493929535256949604372) (lf 1859683) (lf 1859683)) (lf 3342687)) (node (node (lf 14966595743) (lf 1080963973643681832) (lf 14966595743) (lf 14966595743)) (node (lf 15503909063) (lf 8412697199984778100822) (lf 15503909063) (lf 15503909063)) (node (lf 109412288167125515646877738) (lf 6272613645666841002010) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 105562444922904)) (node (node (lf 1333091880732491784) (lf 8412553061706957799468) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436465227) (lf 792721503199559712) (lf 5436465227) (lf 5436465227)) (node (lf 132507057856721) (lf 6494019617145101828134) (lf 132507057856721) (lf 132507057856721)) (lf 1035927979182309430)))) (node (node (node (node (lf 1106053) (lf 918839886160166976) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 8412679162496524402732) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948559) (lf 7453115184498247565320) (lf 16174948559) (lf 16174948559)) (node (lf 1859763) (lf 1044946175633473578) (lf 1859763) (lf 1859763))) (node (node (lf 918828891447050372) (lf 1117019160754192486) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691405331) (lf 9150611981338590085174) (lf 3691405331) (lf 3691405331)) (node (lf 990912328639266970) (lf 6124985642184786214924) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260715)) (node (node (lf 963857191810515078) (lf 1080976068271767576) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 175926222913568) (lf 8634058116775067467840) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108474425541) (lf 6051225692985136201750) (lf 128108474425541) (lf 128108474425541)) (lf 3506539)) (node (node (lf 2885984291) (lf 963882476215304232) (lf 2885984291) (lf 2885984291)) (node (lf 58829174317131) (lf 8634085152666482901082) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315693645) (lf 6125057710773940551712) (lf 7315693645) (lf 7315693645)) (lf 102263909990440))) (node (node (node (lf 4630585349) (lf 1008918475777507404) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 8855491092258906521644) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761491) (lf 1044917586049024008) (lf 1761491) (lf 1761491)) (node (lf 1007707) (lf 1044957172628963398) (lf 1007707) (lf 1007707))) (node (node (lf 7600842271574581133446) (lf 128649974317080) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11946721428) (lf 8043699252721969889338) (lf 11946721428) (lf 11946721428)) (node (lf 53332690034775) (lf 828747003226963980) (lf 53332690034775) (lf 53332690034775)) (lf 3350935)) (node (node (lf 6107127827) (lf 1117015860944044056) (lf 6107127827) (lf 6107127827)) (node (lf 15235342531) (lf 9150666030031676768320) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219110) (lf 828752501456273430) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408249)) (node (node (lf 55528088969221) (lf 1080983764853276712) (lf 55528088969221) (lf 55528088969221)) (node (lf 8634058124478159274122) (lf 8634112177562782056544) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856897103) (lf 8781442900588476366880) (lf 62129856897103) (lf 62129856897103)) (lf 136348502523944))) (node (node (node (lf 188423) (lf 1053959969877868630) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 8412580088802280210486) (lf 16040468655) (lf 16040468655)) (node (lf 120960373522580) (lf 6493992579054663139336) (lf 120960373522580) (lf 120960373522580)) (lf 3547567)) (node (node (lf 14026940553) (lf 963870381587218456) (lf 14026940553) (lf 14026940553)) (node (lf 12953526455) (lf 9150566947541339553850) (lf 12953526455) (lf 12953526455)) (node (lf 6510338081) (lf 828759097855049740) (lf 6510338081) (lf 6510338081)) (lf 3490125)) (node (node (lf 10478164998020239933460) (lf 1008900880973791272) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 15369543813) (lf 9150593979034708475980) (lf 15369543813) (lf 15369543813)) (node (lf 15638257893) (lf 891813891356016662) (lf 15638257893) (lf 15638257893)) (lf 123154362793995)) (node (node (lf 127005875298467) (lf 1117024657037197352) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323595) (lf 936823497538797576) (lf 130306155323595) (lf 130306155323595)) (node (lf 1974385) (lf 7305658340891777351716) (lf 1974385) (lf 1974385)) (lf 1080958477897957420))) (node (node (node (lf 352267) (lf 1053965467167572064) (lf 352267) (lf 352267)) (node (lf 106114751783085) (lf 8634040096878999814198) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120885273) (lf 7305703361494888349704) (lf 8120885273) (lf 8120885273)) (lf 3277083)) (node (node (lf 12013756563) (lf 1080966172666970136) (lf 12013756563) (lf 12013756563)) (node (lf 532541) (lf 8043699256020504772672) (lf 532541) (lf 532541)) (node (lf 7181492323) (lf 8781325800401094754324) (lf 7181492323) (lf 7181492323)) (lf 3514795)) (node (node (lf 1302679) (lf 963872580610506792) (lf 1302679) (lf 1302679)) (node (lf 15637995717) (lf 9150566962934502342742) (lf 15637995717) (lf 15637995717)) (node (lf 131407411962059) (lf 6272631660065350516762) (lf 131407411962059) (lf 131407411962059)) (lf 119855827861528)) (node (node (lf 90068884478223274941366282) (lf 9150422824656682041388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 792723702625468452) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367919587504) (lf 828759099599880230) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1080963975456096310)))) (node (node (node (node (lf 1597573) (lf 981890281211904064) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 9150566939844758159404) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353741) (lf 5903624711100845686792) (lf 132506252353741) (lf 132506252353741)) (node (lf 958565) (lf 1071957878195994672) (lf 958565) (lf 958565))) (node (node (lf 1302673) (lf 1117021359777448042) (lf 1302673) (lf 1302673)) (node (lf 1466515) (lf 8855491097756464660534) (lf 1466515) (lf 1466515)) (node (lf 6241869901) (lf 6051207673089068548108) (lf 6241869901) (lf 6241869901)) (lf 3522861)) (node (node (lf 13745439023113) (lf 1026938369496236056) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953460897) (lf 8634085138372831739968) (lf 12953460897) (lf 12953460897)) (node (lf 130307766132901) (lf 6051252714582900473878) (lf 130307766132901) (lf 130307766132901)) (lf 3408241)) (node (node (lf 11476967587) (lf 1035940071326973992) (lf 11476967587) (lf 11476967587)) (node (lf 113813212455107) (lf 8855464095949909688410) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906726117) (lf 6494001599448057430048) (lf 15906726117) (lf 15906726117)) (lf 117656804573224))) (node (node (node (lf 9463472261) (lf 1053954472319729740) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693907596) (lf 7527109351664846848054) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698602707) (lf 828747002958528520) (lf 14698602707) (lf 14698602707)) (lf 14020074998952721350716)) (node (node (lf 2214731785) (lf 864785690750451736) (lf 2214731785) (lf 2214731785)) (node (lf 1396146124410372118) (lf 9150503897146556252218) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 123710025195727) (lf 828750301761896460) (lf 123710025195727) (lf 123710025195727)) (lf 3473729)) (node (node (lf 837756402512576650) (lf 1117018059967332376) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1613893) (lf 8486466156383682871372) (lf 1613893) (lf 1613893)) (node (lf 128108608643271) (lf 7453232285785140805654) (lf 128108608643271) (lf 128108608643271)) (lf 3539321)) (node (node (lf 15369281699) (lf 1053965465221333032) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921869) (lf 9150666047623862812768) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194347) (lf 936849888300892192) (lf 16175194347) (lf 16175194347)) (lf 864785695515344940))) (node (node (node (lf 1237127) (lf 1117010364392734806) (lf 1237127) (lf 1237127)) (node (lf 1433767) (lf 9150449851752004452406) (lf 1433767) (lf 1433767)) (node (lf 6376054807) (lf 1044925282630533128) (lf 6376054807) (lf 6376054807)) (lf 3227913)) (node (node (lf 7674638256168252833928) (lf 1035927976698888216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 136352328261814) (lf 8855446063959214129210) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025212065) (lf 936849886958714892) (lf 123710025212065) (lf 123710025212065)) (lf 3178841)) (node (node (lf 2214846491) (lf 837769590141796392) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 9150611993433217990732) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 7453367393773962166294) (lf 16175145189) (lf 16175145189)) (lf 9328459800)) (node (node (lf 1035927981531652230) (lf 8412535047308448284716) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724033677) (lf 101165137092630) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792662171696) (lf 1044928583044513828) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 864791193073483830))) (node (node (node (lf 1400971) (lf 1117015862219309152) (lf 1400971) (lf 1400971)) (node (lf 132504104607917) (lf 8412697182392592056374) (lf 132504104607917) (lf 132504104607917)) (node (lf 104576584825608357357961290) (lf 1044931879700398088) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3522845)) (node (node (lf 1220755) (lf 981890277923356696) (lf 1220755) (lf 1220755)) (node (lf 1581231) (lf 8633995066380284166208) (lf 1581231) (lf 1581231)) (node (lf 15369789603) (lf 828747003763834900) (lf 15369789603) (lf 15369789603)) (lf 3457381)) (node (node (lf 4362346521) (lf 1035930175722176552) (lf 4362346521) (lf 4362346521)) (node (lf 15638077637) (lf 8855446079352376918102) (lf 15638077637) (lf 15638077637)) (node (lf 1071986469458690218) (lf 7453232287984164061210) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 125353386082328)) (node (node (lf 129204361732267) (lf 8412580083304722071596) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966989007) (lf 127554489901094) (lf 14966989007) (lf 14966989007)) (node (lf 958563) (lf 8781442903887011250214) (lf 958563) (lf 958563)) (lf 864793392365174842)))) (node (node (node (node (lf 1335435) (lf 1035933476472012864) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 8855446056262632734764) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 5903633718300100444168) (lf 15101206673) (lf 15101206673)) (node (lf 7986798679) (lf 1071984266475061296) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433739) (lf 102258474024984) (lf 1433739) (lf 1433739)) (node (lf 12550824099) (lf 7896071256936496496698) (lf 12550824099) (lf 12550824099)) (node (lf 761933) (lf 7231799293808627335180) (lf 761933) (lf 761933)) (lf 3473719)) (node (node (lf 1677910025) (lf 1117010363385823256) (lf 1677910025) (lf 1677910025)) (node (lf 5570601027) (lf 8634103152771341254720) (lf 5570601027) (lf 5570601027)) (node (lf 1044961022799544484) (lf 7305631311597431685142) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3506545)) (node (node (lf 12013854883) (lf 1008923970718318632) (lf 12013854883) (lf 12013854883)) (node (lf 129206375243971) (lf 9150621008329054142554) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177933) (lf 7674593220167616217120) (lf 16175177933) (lf 16175177933)) (lf 125353386082344))) (node (node (node (lf 10000375941) (lf 1117004867103031372) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 8412553067204515938358) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 6493974564656153624584) (lf 14698569875) (lf 14698569875)) (lf 1949918)) (node (node (lf 5436088337) (lf 1008900880973791256) (lf 5436088337) (lf 5436088337)) (node (lf 1396180759362191382) (lf 8634040099078023069754) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 15101321375) (lf 828752500785184780) (lf 15101321375) (lf 15101321375)) (lf 3178821)) (node (node (lf 8043618172539877081226) (lf 1117021358502264856) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1614019) (lf 8412697194487219961932) (lf 1614019) (lf 1614019)) (node (lf 131407143526567) (lf 8781397859094644441110) (lf 131407143526567) (lf 131407143526567)) (lf 3391869)) (node (node (lf 1026915284114751620) (lf 1053967664244621352) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551710733) (lf 9150639028225121796196) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194319) (lf 7674737335355692335136) (lf 16175194319) (lf 16175194319)) (lf 963864887586111532))) (node (node (node (lf 22541666230281) (lf 1053962168901124186) (lf 22541666230281) (lf 22541666230281)) (node (lf 35737416622121) (lf 8412634131997808754742) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976533143) (lf 7305658325498614562824) (lf 122609976533143) (lf 122609976533143)) (lf 3211535)) (node (node (lf 5570256915) (lf 864793387331960856) (lf 5570256915) (lf 5570256915)) (node (lf 11585104750433446281242) (lf 8855464078357723643962) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123709958095008) (lf 1044949472155140108) (lf 123709958095008) (lf 123709958095008)) (lf 3473755)) (node (node (lf 6375596055) (lf 1008906378532012072) (lf 6375596055) (lf 6375596055)) (node (lf 14430036163) (lf 8855491109851092566092) (lf 14430036163) (lf 14430036163)) (node (lf 1925227) (lf 8191291199919214952470) (lf 1925227) (lf 1925227)) (lf 100064886702104)) (node (node (lf 26940786647049) (lf 7084387488397454164012) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707800064226900869260) (lf 101165405528090) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192107217) (lf 1044931881579446308) (lf 132507192107217) (lf 132507192107217)) (lf 981884783653765174))) (node (node (node (lf 81000834017446539126980612) (lf 1080989263955099748) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080969475564880044) (lf 8412724203990356328502) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122610379350219) (lf 1071957875511640072) (lf 122610379350219) (lf 122610379350219)) (lf 3211559)) (node (node (lf 30238650343447) (lf 1053947873035026456) (lf 30238650343447) (lf 30238650343447)) (node (lf 1532063) (lf 8412679173491640680512) (lf 1532063) (lf 1532063)) (node (lf 15772442819) (lf 828750302298767380) (lf 15772442819) (lf 15772442819)) (lf 3408231)) (node (node (lf 123708011454609) (lf 963875879145439272) (lf 123708011454609) (lf 123708011454609)) (node (lf 127557309087940) (lf 9150611998930776129622) (lf 127557309087940) (lf 127557309087940)) (node (lf 1941613) (lf 7453250302382673575962) (lf 1941613) (lf 1941613)) (lf 128652189450264)) (node (node (lf 129204361715875) (lf 8265060173910305767468) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040714443) (lf 15570763893) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 127555698212902) (lf 974931) (lf 974931)) (lf 1008908580172857402))))) (node (node (node (node (node (lf 548869) (lf 1080966174479351866) (lf 548869) (lf 548869)) (node (lf 8633913990596238000266) (lf 9150503889449974857772) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12396644407632502292496) (lf 6272523563778688778248) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 811059) (lf 1044931881982099498) (lf 811059) (lf 811059))) (node (node (lf 918813498284261508) (lf 1080990363466727526) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 8486529194683838267446) (lf 1466419) (lf 1466419)) (node (lf 999920078253867210) (lf 7674755336560062316552) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522857)) (node (node (lf 118208171532435) (lf 1026932871938015256) (lf 118208171532435) (lf 118208171532435)) (node (lf 175926223011888) (lf 8265123235300205346880) (lf 175926223011888) (lf 175926223011888)) (node (lf 13134604257418382426148) (lf 7674638249566820237332) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391851)) (node (node (lf 1008911880453079184) (lf 1053947873035026472) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127557309071496) (lf 9150666042126304673878) (lf 127557309071496) (lf 127557309071496)) (node (lf 7584194661) (lf 127555698114586) (lf 7584194661) (lf 7584194661)) (lf 94567060045864))) (node (node (node (lf 7158066364012550996100) (lf 1116998270033264704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 9150611975841031946284) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 7305586267904576503816) (lf 5839151123) (lf 5839151123)) (node (lf 2040040) (lf 127556906319946) (lf 2040040) (lf 2040040))) (node (node (lf 1433759) (lf 123151745089560) (lf 1433759) (lf 1433759)) (node (lf 12416491669) (lf 8633941019886220738618) (lf 12416491669) (lf 12416491669)) (node (lf 15101305037) (lf 6125012663782550487052) (lf 15101305037) (lf 15101305037)) (lf 3473723)) (node (node (lf 1269787) (lf 1035951066443415576) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 9150620994035402981440) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780423) (lf 6125057705276382412822) (lf 65428391780423) (lf 65428391780423)) (lf 3539315)) (node (node (lf 1351717) (lf 1008926169741606952) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 8634103170363527299168) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855504637150434525356) (lf 7453277327278972731424) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 128652189450280))) (node (node (node (lf 13221798021) (lf 1026938372113596502) (lf 13221798021) (lf 13221798021)) (node (lf 11879702699) (lf 7527136373262611120182) (lf 11879702699) (lf 11879702699)) (node (lf 14765670596) (lf 1044923083607244808) (lf 14765670596) (lf 14765670596)) (lf 3318163)) (node (node (lf 14026940557) (lf 837769590141796376) (lf 14026940557) (lf 14026940557)) (node (lf 100617327796375) (lf 8486484160886587736122) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967038111) (lf 828755799320117260) (lf 14967038111) (lf 14967038111)) (lf 3293511)) (node (node (lf 2214764557) (lf 918828887084204072) (lf 2214764557) (lf 2214764557)) (node (lf 15369609413) (lf 8486511192379956658252) (lf 15369609413) (lf 15369609413)) (node (lf 1071984270166769830) (lf 7674638250666331865110) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3539325)) (node (node (lf 56628540153895) (lf 1117019159478976552) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939109294114897932) (lf 9150666053121420951658) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911055) (lf 1071984265401319456) (lf 16040911055) (lf 16040911055)) (lf 1035922481624170540))) (node (node (node (lf 1138699) (lf 1026943869403299936) (lf 1138699) (lf 1138699)) (node (lf 35737416572945) (lf 8265105215404137693238) (lf 35737416572945) (lf 35737416572945)) (node (lf 999917328870719638) (lf 828755799051681800) (lf 999917328870719638) (lf 999917328870719638)) (lf 3277079)) (node (node (lf 10403111059) (lf 1026922976333217816) (lf 10403111059) (lf 10403111059)) (node (lf 4094124077) (lf 9150639005135377612858) (lf 4094124077) (lf 4094124077)) (node (lf 6913040483) (lf 828744804740546580) (lf 6913040483) (lf 6913040483)) (lf 3408225)) (node (node (lf 10671579287) (lf 1116992771199516712) (lf 10671579287) (lf 10671579287)) (node (lf 127008023044291) (lf 8486484176279750525014) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407546245347) (lf 6493974574551758274586) (lf 131407546245347) (lf 131407546245347)) (lf 112159246352408)) (node (node (lf 1400875) (lf 8486340038001930223660) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 792721503602212896) (lf 5436465223) (lf 5436465223)) (node (lf 132507057856689) (lf 828755801064947750) (lf 132507057856689) (lf 132507057856689)) (lf 1053942377423388726)))) (node (node (node (node (lf 1138821) (lf 918839886428602432) (lf 1138821) (lf 1138821)) (node (lf 33538393350187) (lf 8855401020266358947884) (lf 33538393350187) (lf 33538393350187)) (node (lf 15101206733) (lf 7674476113383164837896) (lf 15101206733) (lf 15101206733)) (node (lf 1728691) (lf 891813893100847152) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 1080992562489983082) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499315) (lf 8634112154473037873206) (lf 1499315) (lf 1499315)) (node (lf 999919527894007962) (lf 6272559594774731063308) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309867)) (node (node (lf 963870385950048390) (lf 1117004865827602456) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441187618913386528) (lf 9150566950839874437184) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 128108474425509) (lf 6125012669280108625942) (lf 128108474425509) (lf 128108474425509)) (lf 3162479)) (node (node (lf 3422855203) (lf 981896874993221672) (lf 3422855203) (lf 3422855203)) (node (lf 50032947060803) (lf 8855446081551400173658) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315693613) (lf 6272631663363885400096) (lf 7315693613) (lf 7315693613)) (lf 105562176487464))) (node (node (node (lf 2483134469) (lf 1008918476045942860) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 9150638997438796218412) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794259) (lf 5903651732698609958920) (lf 1794259) (lf 1794259)) (lf 1007675)) (node (node (lf 1187857) (lf 131948911853592) (lf 1187857) (lf 1187857)) (node (lf 12349374612) (lf 8265060181606887161914) (lf 12349374612) (lf 12349374612)) (node (lf 12913153249393488019486) (lf 6125039685380314759180) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3375425)) (node (node (lf 6107389979) (lf 1035953265466703896) (lf 6107389979) (lf 6107389979)) (node (lf 14161633475) (lf 8043744298613848326220) (lf 14161633475) (lf 14161633475)) (node (lf 13208400238163494748198) (lf 1044925283570057238) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424633)) (node (node (lf 10773096719422698307588) (lf 1117012562409111592) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1679437) (lf 8855473106447699329120) (lf 1679437) (lf 1679437)) (node (lf 62129856897071) (lf 882806692772347936) (lf 62129856897071) (lf 62129856897071)) (lf 136348770959400))) (node (node (node (lf 319495) (lf 1080981567373705302) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 8486367065097252634678) (lf 11745452199) (lf 11745452199)) (node (lf 14765555860) (lf 828752500516749320) (lf 14765555860) (lf 14765555860)) (lf 3383707)) (node (node (lf 11879587985) (lf 981884780365135896) (lf 11879587985) (lf 11879587985)) (node (lf 16711622839) (lf 8412724206189379584058) (lf 16711622839) (lf 16711622839)) (node (lf 6510321697) (lf 1044931879968833548) (lf 6510321697) (lf 6510321697)) (lf 3211601)) (node (node (lf 10478164998020239933452) (lf 1026915279751708712) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 15369609413) (lf 8486529206778466173004) (lf 15369609413) (lf 15369609413)) (node (lf 136905372803303) (lf 909828289865531414) (lf 136905372803303) (lf 136905372803303)) (lf 2684551175)) (node (node (lf 819750800901554310) (lf 7084369473998944649260) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849541) (lf 720652914045222924) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856946225) (lf 7453232293481722200100) (lf 62129856946225) (lf 62129856946225)) (lf 1116987274648551468))) (node (node (node (lf 614411) (lf 1053965467436007520) (lf 614411) (lf 614411)) (node (lf 132503030849709) (lf 8855401025763917086774) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120967193) (lf 7453277314084833198088) (lf 8120967193) (lf 8120967193)) (lf 3375389)) (node (node (lf 14161240211) (lf 1116994970222805016) (lf 14161240211) (lf 14161240211)) (node (lf 499757) (lf 8265060184905422045248) (lf 499757) (lf 499757)) (node (lf 15504023779) (lf 5903651739295679725588) (lf 15504023779) (lf 15504023779)) (lf 3375461)) (node (node (lf 14966579351) (lf 981886979388424232) (lf 14966579351) (lf 14966579351)) (node (lf 13356277897) (lf 8412724221582542372950) (lf 13356277897) (lf 13356277897)) (node (lf 131407411765419) (lf 6493992588950267789338) (lf 131407411765419) (lf 131407411765419)) (lf 119856096296984)) (node (node (lf 90068884532267569981440010) (lf 7527136367765052981292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 101166076616740) (lf 7449731143) (lf 7449731143)) (node (lf 1085498367919390896) (lf 7305703377987562766374) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1116992772206690358)))) (node (node (node (node (lf 1335431) (lf 1008911878707740736) (lf 1335431) (lf 1335431)) (node (lf 33538124898317) (lf 8412724198492798189612) (lf 33538124898317) (lf 33538124898317)) (node (lf 123709085556881) (lf 6124985639985762959368) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147495) (lf 1044943977012838448) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433745) (lf 1117024658043895920) (lf 1433745) (lf 1433745)) (node (lf 12550856883) (lf 9150639002936354357302) (lf 12550856883) (lf 12550856883)) (node (lf 761947) (lf 6272568601973985820684) (lf 761947) (lf 761947)) (lf 3359031)) (node (node (lf 1677910037) (lf 1035945568885194776) (lf 1677910037) (lf 1677910037)) (node (lf 106115288670369) (lf 8855446067257749012544) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108474179749) (lf 6125039690877872898070) (lf 128108474179749) (lf 128108474179749)) (lf 3441009)) (node (node (lf 12013838499) (lf 1080976068271767592) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 9150612001129799385178) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726093) (lf 828753601639006240) (lf 15906726093) (lf 15906726093)) (lf 119856096297000))) (node (node (node (lf 10000343173) (lf 1080976069815566412) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 7896044233139708969014) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134467) (lf 1044919785072312328) (lf 14430134467) (lf 14430134467)) (lf 1941725)) (node (node (lf 3288473609) (lf 918828887084204056) (lf 3288473609) (lf 3288473609)) (node (lf 1396180759362289702) (lf 8043744288718243676218) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15101321435) (lf 1044923083875680268) (lf 15101321435) (lf 15101321435)) (lf 3506497)) (node (node (lf 981871590588432522) (lf 1080990361923141656) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55530505150531) (lf 8855401037858544992332) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608643239) (lf 7674593214670058078230) (lf 128108608643239) (lf 128108608643239)) (lf 3187075)) (node (node (lf 11611185285) (lf 1080987063388209192) (lf 11611185285) (lf 11611185285)) (node (lf 51132458688581) (lf 8855473108646722584676) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507192090831) (lf 999900283084193824) (lf 132507192090831) (lf 132507192090831)) (lf 864785695783780396))) (node (node (node (lf 1368199) (lf 1117010364661170262) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 7896125297933001785398) (lf 16040452263) (lf 16040452263)) (node (lf 5839052823) (lf 6272640657369000624136) (lf 5839052823) (lf 5839052823)) (lf 3195149)) (node (node (lf 1204243) (lf 1053942375476805656) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 9150593969139103825978) (lf 1531963) (lf 1531963)) (node (lf 123710025113761) (lf 127555697999884) (lf 123710025113761) (lf 123710025113761)) (lf 3359067)) (node (node (lf 2214846487) (lf 864791188308672552) (lf 2214846487) (lf 2214846487)) (node (lf 12027664488512300269574) (lf 8634112166567665778764) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016101) (lf 7674728322658879438870) (lf 16712016101) (lf 16712016101)) (lf 94567060045848)) (node (node (lf 26940786663461) (lf 8486322023603420708908) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301325) (lf 936831194120192022) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657386792661942320) (lf 828759099465662500) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 918834388870463542))) (node (node (node (lf 1663115) (lf 1035953267949748324) (lf 1663115) (lf 1663115)) (node (lf 132503030833297) (lf 8634058111277509328950) (lf 132503030833297) (lf 132503030833297)) (node (lf 104576584825608357357961242) (lf 8781442887394336833544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195173)) (node (node (lf 1220741) (lf 1008911876090232856) (lf 1220741) (lf 1220741)) (node (lf 1581215) (lf 9150503900445091135552) (lf 1581215) (lf 1581215)) (node (lf 15772475619) (lf 6125039689778361270292) (lf 15772475619) (lf 15772475619)) (lf 3506533)) (node (node (lf 6509830169) (lf 1080966172666970152) (lf 6509830169) (lf 6509830169)) (node (lf 14027366537) (lf 9150593984532266614870) (lf 14027366537) (lf 14027366537)) (node (lf 1071986469458493610) (lf 1044926383350136858) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 125353654517784)) (node (node (lf 102815948431523) (lf 8486367059599694495788) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 101166479269930) (lf 16040730831) (lf 16040730831)) (node (lf 958547) (lf 882806693175001126) (lf 958547) (lf 958547)) (lf 918836587893719098)))) (node (node (node (node (lf 1597579) (lf 1053947874981527616) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 9150593961442522431532) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16174948497) (lf 6051207670890045292552) (lf 16174948497) (lf 16174948497)) (node (lf 7986798647) (lf 909834889216999492) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695883) (lf 105557411561496) (lf 1695883) (lf 1695883)) (node (lf 12550824083) (lf 8043645209526441345082) (lf 12550824083) (lf 12550824083)) (node (lf 15101305051) (lf 7453160222693544607756) (lf 15101305051) (lf 15101305051)) (lf 3522871)) (node (node (lf 18143619751945) (lf 1008926169741606936) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033746499) (lf 8855464081656258527296) (lf 5033746499) (lf 5033746499)) (node (lf 1062975421309026468) (lf 7674566193072293806102) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3539313)) (node (node (lf 15235080355) (lf 1026938369496236072) (lf 15235080355) (lf 15235080355)) (node (lf 129207314784459) (lf 8855491117547673960538) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177901) (lf 1044926383752790048) (lf 16175177901) (lf 16175177901)) (lf 125353654517800))) (node (node (node (lf 11074117765) (lf 981902375571374166) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 8486340043499488362550) (lf 7449485359) (lf 7449485359)) (node (lf 14832787653) (lf 828750301493461000) (lf 14832787653) (lf 14832787653)) (lf 3162371)) (node (node (lf 5436219409) (lf 1026915279751708696) (lf 5436219409) (lf 5436219409)) (node (lf 12416639143) (lf 8855401027962940342330) (lf 12416639143) (lf 12416639143)) (node (lf 14967070935) (lf 1044925282898968588) (lf 14967070935) (lf 14967070935)) (lf 3195205)) (node (node (lf 2214813717) (lf 1117024657037197336) (lf 2214813717) (lf 2214813717)) (node (lf 15369543875) (lf 8486484170782192386124) (lf 15369543875) (lf 15369543875)) (node (lf 127008828350631) (lf 6494019608349008805910) (lf 127008828350631) (lf 127008828350631)) (lf 3416479)) (node (node (lf 1368103) (lf 1080989262411497512) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 9150666049822886068324) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 1044943975939096608) (lf 16175194287) (lf 16175194287)) (lf 981879286095626284))) (node (node (node (lf 79790579942186610048679940) (lf 1080983766396960858) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 62125695688745) (lf 8633995060882726027318) (lf 62125695688745) (lf 62125695688745)) (node (lf 122060220809414) (lf 7453232278088559411208) (lf 122060220809414) (lf 122060220809414)) (lf 3244303)) (node (node (lf 10134659219) (lf 918836583665713176) (lf 10134659219) (lf 10134659219)) (node (lf 94905178115550791936065562) (lf 9150611983537613340730) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1013431976714698912) (lf 5903633724897170210836) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490139)) (node (node (lf 10805829787) (lf 1026920777309929512) (lf 10805829787) (lf 10805829787)) (node (lf 15503777987) (lf 9150639015030982262860) (lf 15503777987) (lf 15503777987)) (node (lf 61030076604459) (lf 1044957169407737878) (lf 61030076604459) (lf 61030076604459)) (lf 102263641554968)) (node (node (lf 1333091880732508196) (lf 7527109346167288709164) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8707854109071898132620) (lf 909811794976522266) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192074449) (lf 909828290805055524) (lf 132507192074449) (lf 132507192074449)) (lf 1008906381149601846))) (node (node (node (lf 95117487743109) (lf 1080989264223535204) (lf 95117487743109) (lf 95117487743109)) (node (lf 1080961229026328720) (lf 8486511180285328752694) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610379350171) (lf 7453367386077380771848) (lf 122610379350171) (lf 122610379350171)) (lf 3309863)) (node (node (lf 47832447000599) (lf 1080969471201902616) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499311) (lf 8486466149786613104704) (lf 1499311) (lf 1499311)) (node (lf 15772442787) (lf 1044923084412551188) (lf 15772442787) (lf 15772442787)) (lf 3424615)) (node (node (lf 105563922088080) (lf 981890277923356712) (lf 105563922088080) (lf 105563922088080)) (node (lf 114362498449544) (lf 8855473100950141190230) (lf 114362498449544) (lf 114362498449544)) (node (lf 7584194667) (lf 1044928582373425178) (lf 7584194667) (lf 7584194667)) (lf 131950455947288)) (node (node (lf 129205167022243) (lf 8412634126500250615852) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972615) (lf 15570763899) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 1071957877524906022) (lf 974899) (lf 974899)) (lf 1008908580441292858))))) (node (node (node (node (node (lf 548899) (lf 1116994970222804999) (lf 548899) (lf 548899)) (node (lf 8633913991695749628042) (lf 8043744281021662281772) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448525) (lf 6493884492663606050824) (lf 14027448525) (lf 14027448525)) (node (lf 111830139851395718072385586) (lf 909828291207708714) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7527046280383705464964) (lf 1080990363735162982) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 8634103147273783115830) (lf 3959873587) (lf 3959873587)) (node (lf 999920078253867162) (lf 8191291192222633558024) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195179)) (node (node (lf 118209782145171) (lf 1035940071326973976) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926223011872) (lf 8412697187890150195264) (lf 175926223011872) (lf 175926223011872)) (node (lf 13134604253569890156580) (lf 1044931880505704468) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3441003)) (node (node (lf 123158188531856) (lf 1080969471201902632) (lf 123158188531856) (lf 123158188531856)) (node (lf 1663051) (lf 8412724223781565628506) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 1044943975536443418) (lf 7584194637) (lf 7584194637)) (lf 94567328481320))) (node (node (node (lf 872488965) (lf 963882479503720524) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 8855473077860397006892) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107586579) (lf 7674521149379438624776) (lf 6107586579) (lf 6107586579)) (node (lf 2039992) (lf 130857454469230) (lf 2039992) (lf 2039992))) (node (node (lf 1695903) (lf 125351036780568) (lf 1695903) (lf 1695903)) (node (lf 12349489316) (lf 8855301948771138011194) (lf 12349489316) (lf 12349489316)) (node (lf 1810637) (lf 6272586616372495335436) (lf 1810637) (lf 1810637)) (lf 3506491)) (node (node (lf 3959676955) (lf 1053965465221333016) (lf 3959676955) (lf 3959676955)) (node (lf 13624729795) (lf 8855491103254022799424) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 6272631657866327261206) (lf 61029808136231) (lf 61029808136231)) (lf 3252619)) (node (node (lf 55528088969251) (lf 1026940568519524392) (lf 55528088969251) (lf 55528088969251)) (node (lf 8634058124478226456714) (lf 8855464099248444571744) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1957999) (lf 7674638256163890004000) (lf 1957999) (lf 1957999)) (lf 131950455947304))) (node (node (node (lf 1105927) (lf 1035945571099918422) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 7896071254737473241142) (lf 11879702695) (lf 11879702695)) (node (lf 14765670548) (lf 8781370829800298774536) (lf 14765670548) (lf 14765670548)) (lf 3449251)) (node (node (lf 10805715081) (lf 864791188308672536) (lf 10805715081) (lf 10805715081)) (node (lf 12282290327) (lf 8634058113476532584506) (lf 12282290327) (lf 12282290327)) (node (lf 8265145767599913156766) (lf 7453250294686092181516) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3342663)) (node (node (lf 6241394701) (lf 963864884028997672) (lf 6241394701) (lf 6241394701)) (node (lf 1876165) (lf 8634085144969901506636) (lf 1876165) (lf 1876165)) (node (lf 1071983720075411622) (lf 8191147084731138834454) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3383707)) (node (node (lf 88858040197222780681601030) (lf 1080992560946429992) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082885) (lf 675614719150833672) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911023) (lf 6272640672762163413028) (lf 16040911023) (lf 16040911023)) (lf 1053936880133685292))) (node (node (node (lf 106507) (lf 1026943869671735392) (lf 106507) (lf 106507)) (node (lf 62126769446953) (lf 8412679167994082541622) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967255) (lf 1044928581165465608) (lf 8120967255) (lf 8120967255)) (lf 3293463)) (node (node (lf 12013723795) (lf 1035930175722176536) (lf 12013723795) (lf 12013723795)) (node (lf 499771) (lf 9150666026733141884986) (lf 499771) (lf 499771)) (node (lf 7181475939) (lf 7453160227091591118868) (lf 7181475939) (lf 7181475939)) (lf 3473761)) (node (node (lf 1302683) (lf 864793387331960872) (lf 1302683) (lf 1302683)) (node (lf 8486466157489704943750) (lf 8634058128869695373398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407546245323) (lf 828750302701420570) (lf 131407546245323) (lf 131407546245323)) (lf 112159514787864)) (node (node (lf 58827831877675) (lf 8633913990591875072044) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 101165808132128) (lf 7449747535) (lf 7449747535)) (node (lf 132506789224625) (lf 7453250308979743342630) (lf 132506789224625) (lf 132506789224625)) (lf 1053942377691824182)))) (node (node (node (node (lf 1204357) (lf 963875882433953856) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 9150548925446248644652) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948557) (lf 1044912088490803208) (lf 16174948557) (lf 16174948557)) (node (lf 15168323762) (lf 909828291610361904) (lf 15168323762) (lf 15168323762))) (node (node (lf 1187979) (lf 1080992562758418538) (lf 1187979) (lf 1187979)) (node (lf 1532083) (lf 8855473083357955145782) (lf 1532083) (lf 1532083)) (node (lf 1810525) (lf 828743704692031500) (lf 1810525) (lf 1810525)) (lf 3391789)) (node (node (lf 963870386419851398) (lf 981902372551442456) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953526449) (lf 8412724209487914467392) (lf 12953526449) (lf 12953526449)) (node (lf 125909316706469) (lf 828747003898052630) (lf 125909316706469) (lf 125909316706469)) (lf 3285391)) (node (node (lf 2886000675) (lf 1008918473160097832) (lf 2886000675) (lf 2886000675)) (node (lf 58829040083011) (lf 9150593986731289870426) (lf 58829040083011) (lf 58829040083011)) (node (lf 7315497005) (lf 6493992592248802672672) (lf 7315497005) (lf 7315497005)) (lf 112159246352424))) (node (node (node (lf 4630618117) (lf 1026932874555457612) (lf 4630618117) (lf 4630618117)) (node (lf 792728653582860428) (lf 9150666019036560490540) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728707) (lf 6051225685288554807304) (lf 1728707) (lf 1728707)) (lf 893021)) (node (node (lf 1140957193) (lf 136347495235608) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 8412634134196832010298) (lf 1499191) (lf 1499191)) (node (lf 12913148743045081579550) (lf 6272613637970259607564) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3408193)) (node (node (lf 85232590957989897410068490) (lf 1053967664244621336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 8265105227498765598796) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012120989734) (lf 6494001593950499291158) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3449251)) (node (node (lf 11611185315) (lf 1026943867054456872) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921925) (lf 9150621011627589025888) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503516619794991923246) (lf 891813892027105312) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 819749699509993516))) (node (node (node (lf 581639) (lf 1080981567642140758) (lf 581639) (lf 581639)) (node (lf 1433771) (lf 8633941017687197483062) (lf 1433771) (lf 1433771)) (node (lf 1761367) (lf 7305649318299359805448) (lf 1761367) (lf 1761367)) (lf 3178761)) (node (node (lf 14027071633) (lf 1008906378532012056) (lf 14027071633) (lf 14027071633)) (node (lf 136902151184567) (lf 8486511182484352008250) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510223393) (lf 882806691430170636) (lf 6510223393) (lf 6510223393)) (lf 3244369)) (node (node (lf 10478164998019837231116) (lf 1035922479140667432) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 13758931077) (lf 8634103159368411021388) (lf 13758931077) (lf 13758931077)) (node (lf 16175145191) (lf 999900282413105174) (lf 16175145191) (lf 16175145191)) (lf 9060024344)) (node (node (lf 1035923583015338118) (lf 7527091331768779194412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871749) (lf 720652914447876108) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856716849) (lf 1044926384021225508) (lf 62129856716849) (lf 62129856716849)) (lf 1116987274916986924))) (node (node (node (lf 1155211) (lf 1080987064931844192) (lf 1155211) (lf 1155211)) (node (lf 132504104607919) (lf 9150548930943806783542) (lf 132504104607919) (lf 132504104607919)) (node (lf 189124053827670) (lf 7674638242969750470664) (lf 189124053827670) (lf 189124053827670)) (lf 3391773)) (node (node (lf 7748434236364146507923) (lf 918839882200645656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581243) (lf 8412634137495366893632) (lf 1581243) (lf 1581243)) (node (lf 15772459235) (lf 6125012668180596998164) (lf 15772459235) (lf 15772459235)) (lf 3391845)) (node (node (lf 1826975) (lf 1008908577555300392) (lf 1826975) (lf 1826975)) (node (lf 15638077639) (lf 8486511197877514797142) (lf 15638077639) (lf 15638077639)) (node (lf 129207851638955) (lf 1044925283838492698) (lf 129207851638955) (lf 129207851638955)) (lf 123154362794008)) (node (node (lf 96218878664867) (lf 7896071249239915102252) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027448523) (lf 936838890701586468) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367650955440) (lf 7453277330577507614758) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 1116992772475125814)))) (node (node (node (node (lf 1597575) (lf 1026926277217255488) (lf 1597575) (lf 1597575)) (node (lf 59926403964941) (lf 8486511174787770613804) (lf 59926403964941) (lf 59926403964941)) (node (lf 132505178579089) (lf 828743704423596040) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147479) (lf 1044946176036126768) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695889) (lf 1117024658312331376) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 9150666024534118629430) (lf 12282388643) (lf 12282388643)) (node (lf 6510321741) (lf 6493929530858903093260) (lf 6510321741) (lf 6510321741)) (lf 3408183)) (node (node (lf 18143619768329) (lf 1053959967663112216) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115221553312) (lf 9150593972437638709312) (lf 106115221553312) (lf 106115221553312)) (node (lf 1062977070778040516) (lf 6493974572352735019030) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3457393)) (node (node (lf 15235063971) (lf 1117004865827602472) (lf 15235063971) (lf 15235063971)) (node (lf 129206509478091) (lf 8634112174264247173210) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726061) (lf 7231871362397781671968) (lf 15906726061) (lf 15906726061)) (lf 123154362794024))) (node (node (node (lf 11074084997) (lf 1080976070084001868) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693858444) (lf 8043618185729653817398) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 6051252706886319079432) (lf 14430134419) (lf 14430134419)) (lf 1933532)) (node (node (lf 5435957257) (lf 963864884028997656) (lf 5435957257) (lf 5435957257)) (node (lf 1396180759362289686) (lf 8265105217603160948794) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 15101321431) (lf 6272631652368769122316) (lf 15101321431) (lf 15101321431)) (lf 3522881)) (node (node (lf 981886983952621706) (lf 1117019159478976536) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 55530505150469) (lf 9150548943038434689100) (lf 55530505150469) (lf 55530505150469)) (node (lf 131407277777063) (lf 8191102048734865047574) (lf 131407277777063) (lf 131407277777063)) (lf 3219847)) (node (node (lf 15369347237) (lf 1117015860944044072) (lf 15369347237) (lf 15369347237)) (node (lf 42336231399437) (lf 9150621013826612281444) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 127555698163744) (lf 16175194343) (lf 16175194343)) (lf 918828891312324652))) (node (node (node (lf 1630343) (lf 1008926172627337306) (lf 1630343) (lf 1630343)) (node (lf 1958063) (lf 8043699250522946633782) (lf 1958063) (lf 1958063)) (node (lf 52232641372183) (lf 6494001586253917896712) (lf 52232641372183) (lf 52232641372183)) (lf 3293453)) (node (node (lf 1812127763) (lf 1080963973643681816) (lf 1812127763) (lf 1812127763)) (node (lf 33539064422427) (lf 8486529196882861523002) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709890896033) (lf 1044943974596919308) (lf 123709890896033) (lf 123709890896033)) (lf 3391835)) (node (node (lf 6375612447) (lf 918834384642424872) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106338197510) (lf 8855473095452583051340) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712081641) (lf 7453376400973216923670) (lf 16712081641) (lf 16712081641)) (lf 94567328481304)) (node (node (lf 22542605918217) (lf 8855256905078282829868) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132676) (lf 747682208390889498) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792527724592) (lf 7305703376888051138596) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 963870384875814966))) (node (node (node (lf 1155085) (lf 1053967666190827620) (lf 1155085) (lf 1155085)) (node (lf 132504104607889) (lf 8855419040162426601526) (lf 132504104607889) (lf 132504104607889)) (node (lf 104576584825608357357895706) (lf 909828288926007304) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3309861)) (node (node (lf 1237015) (lf 1026926274868150296) (lf 1237015) (lf 1237015)) (node (lf 1532087) (lf 8043744292016778559552) (lf 1532087) (lf 1532087)) (node (lf 15504007363) (lf 6272613642368306118676) (lf 15504007363) (lf 15504007363)) (lf 3539301)) (node (node (lf 6510092321) (lf 1116994970222805032) (lf 6510092321) (lf 6510092321)) (node (lf 15637979273) (lf 8486529212276024311894) (lf 15637979273) (lf 15637979273)) (node (lf 1062978719843958954) (lf 6494019610548032061466) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 126452897726488)) (node (node (lf 129204227498147) (lf 9150449846254446313516) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 101166881873968) (lf 13893198023) (lf 13893198023)) (node (lf 1007735) (lf 909828290939273254) (lf 1007735) (lf 1007735)) (lf 963872583899070522)))) (node (node (node (node (lf 1335443) (lf 1053947875249963072) (lf 1335443) (lf 1335443)) (node (lf 90673421238057828838834188) (lf 8486529189186280128556) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8855446076609906966672) (lf 6124994647185017716744) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7986667575) (lf 936856486981271620) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302663) (lf 112155286634520) (lf 1302663) (lf 1302663)) (node (lf 12416606373) (lf 8265006138411358617658) (lf 12416606373) (lf 12416606373)) (node (lf 1810651) (lf 7674521151578461880332) (lf 1810651) (lf 1810651)) (lf 3359035)) (node (node (lf 2214797333) (lf 1053962166686400536) (lf 2214797333) (lf 2214797333)) (node (lf 13356277955) (lf 9150611986836148224064) (lf 13356277955) (lf 13356277955)) (node (lf 1062977070777794724) (lf 8191075027137100775446) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3359091)) (node (node (lf 12013887651) (lf 1035945568885194792) (lf 12013887651) (lf 12013887651)) (node (lf 120410416439491) (lf 9150639022727563657306) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906676941) (lf 6494019613846566944800) (lf 15906676941) (lf 15906676941)) (lf 126452897726504))) (node (node (node (lf 13221601413) (lf 981902375839809622) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 8633913996089433210934) (lf 3154468903) (lf 3154468903)) (node (lf 14832787605) (lf 7231844327605877866504) (lf 14832787605) (lf 14832787605)) (lf 3187075)) (node (node (lf 9731940489) (lf 1035922479140667416) (lf 9731940489) (lf 9731940489)) (node (lf 12416639127) (lf 9150548933142830039098) (lf 12416639127) (lf 12416639127)) (node (lf 14967070927) (lf 828753600296828940) (lf 14967070927) (lf 14967070927)) (lf 3162439)) (node (node (lf 2214813709) (lf 819749693805658152) (lf 2214813709) (lf 2214813709)) (node (lf 13758931139) (lf 8855419052257054507084) (lf 13758931139) (lf 13758931139)) (node (lf 1071984270166999238) (lf 828755799991205910) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3441021)) (node (node (lf 30239321546787) (lf 1117018059967332392) (lf 30239321546787) (lf 30239321546787)) (node (lf 100344827939109294114947140) (lf 8855491124144743727206) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943847) (lf 7674755349754201849888) (lf 16040943847) (lf 16040943847)) (lf 1008900883591462956))) (node (node (node (lf 9739988966106397196292) (lf 1080983766665396314) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35737416605737) (lf 8855355989767643299894) (lf 35737416605737) (lf 35737416605737)) (node (lf 122060220809366) (lf 8191102041038283653128) (lf 122060220809366) (lf 122060220809366)) (lf 3260687)) (node (node (lf 10403094675) (lf 963872580610506776) (lf 10403094675) (lf 10403094675)) (node (lf 12550824107) (lf 8855473085556978401338) (lf 12550824107) (lf 12550824107)) (node (lf 123709957996704) (lf 6124994653782087483412) (lf 123709957996704) (lf 123709957996704)) (lf 3211615)) (node (node (lf 10805829783) (lf 1035927976698888232) (lf 10805829783) (lf 10805829783)) (node (lf 14430101703) (lf 9150666036628746534988) (lf 14430101703) (lf 14430101703)) (node (lf 109412288176133265261609034) (lf 6051252716781923729434) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 102263909990424)) (node (node (lf 1333088032240467976) (lf 8043618180232095678508) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8707854107422429315212) (lf 747685506925772832) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192074417) (lf 127555698196516) (lf 132507192074417) (lf 132507192074417)) (lf 1008906381418037302))) (node (node (node (lf 112711552868493) (lf 1117018060974129252) (lf 112711552868493) (lf 112711552868493)) (node (lf 8855301943827497320592) (lf 8634085132875273601078) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245066955) (lf 7674728314962298044424) (lf 122610245066955) (lf 122610245066955)) (lf 3408169)) (node (node (lf 84022336846697872777953286) (lf 1116998268757737496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499295) (lf 8634040102376557953088) (lf 1499295) (lf 1499295)) (node (lf 8634112179769926238370) (lf 6494001592850987663380) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457383)) (node (node (lf 123156108132496) (lf 1008911876090232872) (lf 123156108132496) (lf 123156108132496)) (node (lf 1044949476048404616) (lf 9150621006130030886998) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7315742821) (lf 1044931880908357658) (lf 7315742821) (lf 7315742821)) (lf 131950724382744)) (node (node (lf 6862972516324592599178) (lf 8486421102795223040044) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714439) (lf 5534653800828964536328) (lf 16040714439) (lf 16040714439)) (node (lf 1007715) (lf 1044946175365038118) (lf 1007715) (lf 1007715)) (lf 1026922978950807610))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1116994971498381370) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 8265105209906579554348) (lf 1417261) (lf 1417261)) (node (lf 15101206735) (lf 7231754255613330292744) (lf 15101206735) (lf 15101206735)) (node (lf 1859795) (lf 127555698245674) (lf 1859795) (lf 1859795))) (node (node (lf 918828891648401546) (lf 1117019160485757030) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3691405347) (lf 8855464076158700388406) (lf 3691405347) (lf 3691405347)) (node (lf 999920078253801626) (lf 1044957168468213768) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244331)) (node (node (lf 819742003734659206) (lf 1053954470104891416) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187618913386528) (lf 8486484164185122619456) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 13134604257418382180388) (lf 5903651740395191353366) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3457387)) (node (node (lf 2617548835) (lf 1116998268757737512) (lf 2617548835) (lf 2617548835)) (node (lf 50033081294923) (lf 8486511200076538052698) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584194605) (lf 1044949473094664218) (lf 7584194605) (lf 7584194605)) (lf 100064886702120))) (node (node (node (lf 2483101701) (lf 981896878281670732) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 9150620983040286703660) (lf 97318390243469) (lf 97318390243469)) (node (lf 12470404365078690807826) (lf 8191029983444245594120) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1007723) (lf 8191291226307494019142) (lf 1007723) (lf 1007723))) (node (node (lf 1695919) (lf 126450682626072) (lf 1695919) (lf 1695919)) (node (lf 12349489300) (lf 9150449853951027707962) (lf 12349489300) (lf 12349489300)) (node (lf 1826911) (lf 6493947545257412608012) (lf 1826911) (lf 1826911)) (lf 3522875)) (node (node (lf 3959644179) (lf 1080987063388209176) (lf 3959644179) (lf 3959644179)) (node (lf 14161600707) (lf 9150639008433912496192) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219142) (lf 6493992586751244533782) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375481)) (node (node (lf 55528357437477) (lf 1053962166686400552) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058123378647646346) (lf 9150612004428334268512) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856929895) (lf 1044931881311010848) (lf 62129856929895) (lf 62129856929895)) (lf 131950724382760))) (node (node (node (lf 73735) (lf 1053959969609433174) (lf 73735) (lf 73735)) (node (lf 1450159) (lf 8265006136212335362102) (lf 1450159) (lf 1450159)) (node (lf 14094467220) (lf 6272631650169745866760) (lf 14094467220) (lf 14094467220)) (lf 3482023)) (node (node (lf 11879456905) (lf 918834384642424856) (lf 11879456905) (lf 11879456905)) (node (lf 828762948696850582) (lf 8855419042361449857082) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1843297) (lf 1044928581433901068) (lf 1843297) (lf 1843297)) (lf 3457357)) (node (node (lf 4093812749) (lf 981879282806915112) (lf 4093812749) (lf 4093812749)) (node (lf 1613957) (lf 8855446073854818779212) (lf 1613957) (lf 1613957)) (node (lf 132506789404901) (lf 1044931880639922198) (lf 132506789404901) (lf 132506789404901)) (lf 102263909990407)) (node (node (lf 88859811084653856798556166) (lf 1117021358502264872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301387) (lf 792708309060026376) (lf 121510062301387) (lf 121510062301387)) (node (lf 8855513644349823500462) (lf 828753601907441700) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1080958477629521964))) (node (node (node (lf 221195) (lf 1035951068658057312) (lf 221195) (lf 221195)) (node (lf 62125695639569) (lf 8486466144289054965814) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510272537) (lf 828759097586614280) (lf 6510272537) (lf 6510272537)) (lf 3326231)) (node (node (lf 14161207443) (lf 1053944574500093976) (lf 14161207443) (lf 14161207443)) (node (lf 4362575917) (lf 7896125303430559924288) (lf 4362575917) (lf 4362575917)) (node (lf 6778806339) (lf 1044917586854330388) (lf 6778806339) (lf 6778806339)) (lf 3490145)) (node (node (lf 14966579355) (lf 918836583665713192) (lf 14966579355) (lf 14966579355)) (node (lf 14027382981) (lf 8855419057754612645974) (lf 14027382981) (lf 14027382981)) (node (lf 130307900137643) (lf 1044923084815204378) (lf 130307900137643) (lf 130307900137643)) (lf 117656804573208)) (node (node (lf 90067113590792198824411146) (lf 8855274919476792344620) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 127554087198752) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367919587536) (lf 1044928583178731558) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 1080963975187660854)))) (node (node (node (node (lf 1335429) (lf 981890280943468608) (lf 1335429) (lf 1335429)) (node (lf 33538124898341) (lf 8265123224305089069100) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027432081) (lf 5534689829625983565832) (lf 14027432081) (lf 14027432081)) (node (lf 991349) (lf 127555698294832) (lf 991349) (lf 991349))) (node (node (lf 1187975) (lf 1117021359509012586) (lf 1187975) (lf 1187975)) (node (lf 1466531) (lf 9150620988537844842550) (lf 1466531) (lf 1466531)) (node (lf 6510321755) (lf 5903633720499123699724) (lf 6510321755) (lf 6510321755)) (lf 3457325)) (node (node (lf 18143619768341) (lf 1008923970718318616) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526433) (lf 8486511185782886891584) (lf 12953526433) (lf 12953526433)) (node (lf 130307766132933) (lf 1044919786011836438) (lf 130307766132933) (lf 130307766132933)) (lf 3375473)) (node (node (lf 11208532131) (lf 1026932871938015272) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 8486529214475047567450) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177963) (lf 1044925284241145888) (lf 16175177963) (lf 16175177963)) (lf 112159514787880))) (node (node (node (lf 4630814725) (lf 1035940073810214988) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907620) (lf 7084387493895012302902) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728659) (lf 6272586614173472079880) (lf 1728659) (lf 1728659)) (lf 892989)) (node (node (lf 5435957261) (lf 837764092583575576) (lf 5435957261) (lf 5435957261)) (node (lf 65424633159703) (lf 8855355991966666555450) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025195735) (lf 6493974566855176880140) (lf 123710025195735) (lf 123710025195735)) (lf 3440961)) (node (node (lf 120409073868947) (lf 1080989262411497496) (lf 120409073868947) (lf 120409073868947)) (node (lf 8338874188302428700867) (lf 8412679180088710447180) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777123) (lf 828753600967917590) (lf 131407277777123) (lf 131407277777123)) (lf 3473785)) (node (node (lf 125905692565667) (lf 1035951066443415592) (lf 125905692565667) (lf 125905692565667)) (node (lf 51132727140427) (lf 9150639026026098540640) (lf 51132727140427) (lf 51132727140427)) (node (lf 132507192090855) (lf 909828290536620064) (lf 132507192090855) (lf 132507192090855)) (lf 837764098019508268))) (node (node (node (lf 1122439) (lf 1117010363385823239) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 8855301946572114755638) (lf 16040452267) (lf 16040452267)) (node (lf 6376054855) (lf 7453223270889304653832) (lf 6376054855) (lf 6376054855)) (lf 3211529)) (node (node (lf 14027202705) (lf 1026920777309929496) (lf 14027202705) (lf 14027202705)) (node (lf 16711688377) (lf 8634085135074296856634) (lf 16711688377) (lf 16711688377)) (node (lf 12986944728738600452128) (lf 909828289194442764) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3195219)) (node (node (lf 10478164998020239884300) (lf 1116987273641295912) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 15369543813) (lf 8855464088253328293964) (lf 15369543813) (lf 15369543813)) (node (lf 16712016103) (lf 127555698081814) (lf 16712016103) (lf 16712016103)) (lf 2684551179)) (node (node (lf 1035927981061849222) (lf 8264961094718503436332) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 792716005641420822) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657386792662171728) (lf 6494019616045590200356) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 837769595577647158))) (node (node (node (lf 1269899) (lf 1117015861950873696) (lf 1269899) (lf 1269899)) (node (lf 106114751766673) (lf 8265123229802647207990) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 8191147077034557440008) (lf 1794139) (lf 1794139)) (lf 3490077)) (node (node (lf 1220629) (lf 963875879145439256) (lf 1220629) (lf 1220629)) (node (lf 1581239) (lf 8486421113790339317824) (lf 1581239) (lf 1581239)) (node (lf 15369789635) (lf 6272586620770541846548) (lf 15369789635) (lf 15369789635)) (lf 3424613)) (node (node (lf 1318945) (lf 1026922976333217832) (lf 1318945) (lf 1318945)) (node (lf 15637995657) (lf 8634085150467459645526) (lf 15637995657) (lf 15637995657)) (node (lf 1071986469458690250) (lf 6272640667264605274138) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 123154631229464)) (node (node (lf 102816082665643) (lf 8265006130714777223212) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448519) (lf 127554489851942) (lf 14027448519) (lf 14027448519)) (node (lf 1085497268139327664) (lf 1044931881713664038) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 864793392096739386)))) (node (node (node (node (lf 1204363) (lf 1026926277485690944) (lf 1204363) (lf 1204363)) (node (lf 33538393350181) (lf 8634085127377715462188) (lf 33538393350181) (lf 33538393350181)) (node (lf 16175079633) (lf 1044916486537379848) (lf 16175079633) (lf 16175079633)) (node (lf 8121147447) (lf 1044949474571059248) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 94560953106456) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 7527136375461634375738) (lf 12282388627) (lf 12282388627)) (node (lf 794717) (lf 828744804203675660) (lf 794717) (lf 794717)) (lf 3424567)) (node (node (lf 2214797335) (lf 1080981565829988376) (lf 2214797335) (lf 2214797335)) (node (lf 4765294659) (lf 8486529200181396406336) (lf 4765294659) (lf 4765294659)) (node (lf 1062977070778040484) (lf 828750302432985110) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3482023)) (node (node (lf 11476983971) (lf 981902372551442472) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 8855473103149164445786) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177957) (lf 7305658338692754096160) (lf 16175177957) (lf 16175177957)) (lf 123154631229480))) (node (node (node (lf 13221568645) (lf 1117004866834595916) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 8264979114614571089974) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 6125039683181291503624) (lf 14698569923) (lf 14698569923)) (lf 1958111)) (node (node (lf 3288604689) (lf 981879282806915096) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 8412679170193105797178) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321423) (lf 6493992581253686394892) (lf 15101321423) (lf 15101321423)) (lf 3547567)) (node (node (lf 981886983751221386) (lf 1080992560946429976) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1459208065340948484) (lf 8265123241897275113548) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 131407143526599) (lf 1044926383081701398) (lf 131407143526599) (lf 131407143526599)) (lf 3375485)) (node (node (lf 15369281669) (lf 1035953265466703912) (lf 15369281669) (lf 15369281669)) (node (lf 51132458688525) (lf 8855491123045232099428) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507192058063) (lf 1044942876427452448) (lf 132507192058063) (lf 132507192058063)) (lf 963864887317676076))) (node (node (node (lf 1122313) (lf 1026940571136852058) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 8265060179407863906358) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 828753600028393480) (lf 122609976631495) (lf 122609976631495)) (lf 3162383)) (node (node (lf 3422773267) (lf 1116992771199516696) (lf 3422773267) (lf 3422773267)) (node (lf 11585104750433446281258) (lf 8634103149472806371386) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123709958095056) (lf 1044946173620207628) (lf 123709958095056) (lf 123709958095056)) (lf 3440987)) (node (node (lf 2080595991) (lf 963870381587218472) (lf 2080595991) (lf 2080595991)) (node (lf 12027736550504854511622) (lf 9150621000632472748108) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1117024664621465828) (lf 7674755344256643710998) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 100064618266648)) (node (node (lf 26940786663433) (lf 9150404810258172526636) (lf 26940786663433) (lf 26940786663433)) (node (lf 8117504253868195217548) (lf 765696606900404250) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192107241) (lf 7453277329477995986980) (lf 132507192107241) (lf 132507192107241)) (lf 963870385144250422))) (node (node (node (lf 5167751181) (lf 1053967666459263076) (lf 5167751181) (lf 5167751181)) (node (lf 864788446912544912) (lf 9150566945342316298294) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584816600607743361050) (lf 127555697967112) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162407)) (node (node (lf 30238247673875) (lf 1035933474257109016) (lf 30238247673875) (lf 30238247673875)) (node (lf 1532079) (lf 8265105220901695832128) (lf 1532079) (lf 1532079)) (node (lf 15504007331) (lf 6493974571253223391252) (lf 15504007331) (lf 15504007331)) (lf 3359079)) (node (node (lf 53330676293657) (lf 918839882200645672) (lf 53330676293657) (lf 53330676293657)) (node (lf 15638077577) (lf 8855464093750886432854) (lf 15638077577) (lf 15638077577)) (node (lf 1071985919098699946) (lf 828755800259641370) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 128651921014808)) (node (node (lf 129205167038635) (lf 8043699245025388494892) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 127555160989744) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 936849888703545382) (lf 974947) (lf 974947)) (lf 981886982677020730)))) (node (node (node (node (lf 1597587) (lf 1080969472745799744) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307602444) (lf 8634103141776224976940) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728595) (lf 6493929528659879837704) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 127556637884486) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 117653515862040) (lf 1433735) (lf 1433735)) (node (lf 12416606357) (lf 8412580091001303466042) (lf 12416606357) (lf 12416606357)) (node (lf 14832853197) (lf 1044917586317459468) (lf 14832853197) (lf 14832853197)) (lf 3391803)) (node (node (lf 1677893641) (lf 1117012562409111576) (lf 1677893641) (lf 1677893641)) (node (lf 13624713411) (lf 8634112159970596012096) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1044923084546768918) (lf 1892455) (lf 1892455)) (lf 3391859)) (node (node (lf 15235113123) (lf 1080981565829988392) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 9150666044325327929434) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906676909) (lf 1044928582776078368) (lf 15906676909) (lf 15906676909)) (lf 126453166161960))) (node (node (node (lf 11074183301) (lf 1008923973335646294) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 8855274924974350483510) (lf 7449468971) (lf 7449468971)) (node (lf 14161584277) (lf 7453205256490795139080) (lf 14161584277) (lf 14161584277)) (lf 3195139)) (node (node (lf 10805715085) (lf 1080958476085461016) (lf 10805715085) (lf 10805715085)) (node (lf 12282388647) (lf 8265123232001670463546) (lf 12282388647) (lf 12282388647)) (node (lf 14967070879) (lf 7453232280287582666764) (lf 14967070879) (lf 14967070879)) (lf 3211591)) (node (node (lf 1812111373) (lf 837764092583575592) (lf 1812111373) (lf 1812111373)) (node (lf 15369543875) (lf 9150566957436944203852) (lf 15369543875) (lf 15369543875)) (node (lf 1071984270166999206) (lf 1044928582104989718) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3473789)) (node (node (lf 30239724216359) (lf 1053968763756265512) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939109294114947084) (lf 9150639029324633423974) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943823) (lf 1044946174962384928) (lf 16040943823) (lf 16040943823)) (lf 1008900883859898412))) (node (node (node (lf 9740061023700435124228) (lf 1117012563415990362) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62125695672361) (lf 9150503894947532996662) (lf 62125695672361) (lf 62125695672361)) (node (lf 118211594469526) (lf 1044926382142177288) (lf 118211594469526) (lf 118211594469526)) (lf 3326223)) (node (node (lf 12013707411) (lf 981886979388424216) (lf 12013707411) (lf 12013707411)) (node (lf 102816283967642) (lf 9150620990736868098106) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709823778976) (lf 6272568606372032331796) (lf 123709823778976) (lf 123709823778976)) (lf 3318163)) (node (node (lf 1319071) (lf 1053942375476805672) (lf 1319071) (lf 1319071)) (node (lf 15503843527) (lf 8265123247394833252438) (lf 15503843527) (lf 15503843527)) (node (lf 109412288176133265261609002) (lf 6125039693076896153626) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 105562176487448)) (node (node (lf 1333091880732508168) (lf 8264979109117012951084) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8707854109071898083468) (lf 747685507328426016) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507191877809) (lf 1044949473765752868) (lf 132507191877809) (lf 132507191877809)) (lf 1026920779927552054))) (node (node (node (lf 112711552835717) (lf 1117018061242564708) (lf 112711552835717) (lf 112711552835717)) (node (lf 1080969475564880016) (lf 8855446061760190873654) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122610245066907) (lf 8191246156226359771144) (lf 122610245066907) (lf 122610245066907)) (lf 3424553)) (node (node (lf 84023517438318590189256710) (lf 981896874993221656) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864793395251757214) (lf 8855401031261475225664) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1876069) (lf 1044926382947483668) (lf 1876069) (lf 1876069)) (lf 3539303)) (node (node (lf 123158188531870) (lf 1026926274868150312) (lf 123158188531870) (lf 123158188531870)) (node (lf 127556637982856) (lf 8855491115348650704982) (lf 127556637982856) (lf 127556637982856)) (node (lf 7315742797) (lf 909828290133966874) (lf 7315742797) (lf 7315742797)) (lf 136348502523928)) (node (node (lf 8633859947400709554314) (lf 8633995055385167888428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 5682227753418909384712) (lf 1712209) (lf 1712209)) (node (lf 1007667) (lf 1044949473899970598) (lf 1007667) (lf 1007667)) (lf 1035930178205564986))))))
set_option maxRecDepth 524288 in
private def p26703 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa3416f4745823e046467247358e6a041a3a1c2ff04aa18e21f7c3ef03d51d062ca822e8e7f05a4756473d8d6a18c239dc40d0bdd1cde2c986348e6b03941534733819a05f2191c6310d6a0c12190c32306421832396c2ff04aa1c9625a86388e2f031432ac0331cb5013601c865480070134001405b82a6016a385c0b50805197e0658e5680bf019432f4047808e017a02ec04700b9158631385608abf189c2af455d8c4e157223ac62908e911c631484708a0b1844282407980ca01e20f4c06903d10d56026835486a701341a94357809a0d5a0e3c04b038d03fe02480fe81fb012407e4707880238ba310c60f0c410b5e31582d688ef18a423b44738c5211ca16dc62b05b50b6631582d88e030b9c71645078c22141a280c6110a01140e308850280c3014403046fb8e5a1bea34bc72d0d2d19fe396867e8ddf1cb437746e98e761cda346c73b0d1919b639d866c800f1c9400346b78e661c2a35ac6b70d691a9e35b86a68d231adc34846838d6e1a0a338c6b70ce11b9e37486e68db71ba436d46c98dd21b22337c6e90cdd1bf638b87068def1c5c37e46c78e2e1b1a378c7170de119063a286408dc31d1438046df8e8a1bda354c6a90dc119d636f8674884f1cd4213463f8e6a18fa35dc7350d7519ce39a86728c631d0c31847398e8218c239bc7390c611c8e39b86308e3b1cfc31846cf8e7a18c2302c7230c09190638e8604884f1b3c21340078c82001a31fc63f000d071602581c49d67014c759470d8c521c3235cc0710d710e8603983a0811301b4044408580da02120e5c05303950e8e03983a2874f01cc1d341cf80a6073a0e6c0530399074602981d0840b01c410241fd80e207f20ffc07103fd080603882009c8f01c4723420380e2080a083c051020d0436028810c810701b4041408180da0202043c06d010d042e028810a821301440844e3980de38e2099c06f026504c60378130826f01bc09b4ecf84aa1a12766c15d1d5b01447564ecb89f2008a32ac0bf00da020c0408e4102f90d9601880bd1cb504b6033812c83d701541b2412d825a19540f546698b2a08c232ac6550cd13b2670681d718e939e601a8e789d8f063c0dc4ec586c2117a761c3fb0a893b0606783f101513afe35e864c9d7b1c6c35b86b50615071611e81c4874b01cc1d2427384e602a21d4c07307513aee04a827e8cbf009403c408b8cbe022a328c6510d991c7e39d871f0c093ae62f2827e8cb3001c04586590c7d3ade06d865a8d8b1aa43624eb18bba09fa751c18f1d611c362478421095211ca34fc0531d45079e03481e68d170b9c12e830a8d131cec34f46558e1a1a22321c68b0dbe1952113c06d0182089c3214eb58e561aba759c24503953aae31086310e521cec39c46818e2e1a02753c091013a0182751c2451d451b5639d86d48d570994181469d8d3a1d14355472b8e5a1caa724c3030c97192c34e46c3862a02c605f80b08d83007400681b905511a161f980a88cf7024404b8ea68cb701440b482bd020d1946392865082030124045865b020119de3a2869c8ca71cd432946638c0a18c4724871c8cc3181475586ea8c8700ec040463d8cf21cd434240038cee19ec31e86430c9a1b0c001805e8cbb1c9436040618066018232bc6570115196e33087250cb5195e32e866301f9000e0018354816301b4753405b8092009c058811500b6022c32b864c9d63094402982bb03953abe15d82a48d7b1ccc35e46598e6a196209ac06f02693ab606d81069d571d1438e4ea980e23aa2731c0731cc51c0e39d87029d53093410041c5831a071232bc7330cad3a9e01c80809d4b014c1288ea3831e072a38ac5d10c8f191c38a413980de04e2750c3410d37129422146498c921a6a74fc1990336183274ec54f0c451aae35583049d3704ac0a446458e56191435783029d33095c1814e9785160a9a745c631099e3a2c39c4e9585961892359c6b306093a4e73280228c97192c3554e9184ca2882747c191007606e2746c6ab0d271d143494e8b8e761b8a744c49f0c693a1e07d82b4882b10542f54e85819a0c52741c6db0dd21a92369c7450da5152e2a586229d031554311472188e61b5e30286d70e5a1c8273fce7f0c1909b613a826d015139fe00e801f09f91ae612681fc87ab12942ce834b07a918ee19b80070d721ccc31d4e7d8c66110a0c9c19303220b7a73dc2df00e2064412681fe9cf3013c06380609ca70c947294e7780e60fd419283a89ceb024404a845f098939ce1fd816b08b21312738c095014a05f2331c70d0cc514c6298860c9cdf0a341524e6d813602840114e6b8b0639a630885071ccf18c4377872d0e7939960c981950c19398e1fb83a89cc3128c1ed4e5f8c0e117272ec0c51cb7013c030418589460f7a0bfc185012205fa72cc5a10c69395e13f80a303013956065831304fd394e03983f50741135626a863489a305840be84d10c69394631883030e721cec3564e4f836e06c40114e4d892218a41c7857f1c9711c431886d31c931d1439b4e47832e07f2722c60f0c42140c721c7290ddb1cec376468f8c621a3c38b873e9c83168471fc4a30c6938f63148491071e11da71dc407083202a271cc0eb026538de17482e5154938d6216842f004538ce2c382610ba938c6315828505c20b5a717c585092a0ef2716c2610b0e086a715c1c303b5) (q (ReplayFast.packedGroup 6 0x21de1038099011a01b4005801900de09ec31a85990b1e165c41887a303723f7c43b4cf580da01c40378ca519de35a410c830d1ae933be1518c8a994f01b403782110412329a208c1e517ad0f6e039806d08220f6a3c3c2cf185a0b8c31586350af21e1c6778c8b0926079467a87e51fb7185c6c5c60f1d5533d6095820701320234039800b00e20064769858f0b2606e413d8fe31ad61e3c0d3882c99df0b3c61686350f0e33bc65a885903ca322a677c2cf185a18d42bc820701320234039800b00e20064769858f0b2606e413d8cb50fb2215c4138617196d32d6039806f0966121a645c07119de322c09e813f19e9322e677806d00e2322c09d8cac97ff01b40388cb5027a362a3c3cfd3011a195400c82a30132072c036806f1fba1e1c3ec812b1fb61f4c03b8bff19413f6e3c380990032072c103808d0b3a164c2cc87df04f63f6a7eec5791fa6023432a82a30c2e0a147ee887b061a3f842c78cb70f1e209c09581a71ad532de0368fe510ba1e4c03b825f034e32da7f2c2e30c56183c2488eaa9fc701b4038806f025601dc6b58ca7041232927f0c07300e201bc7ed87930f1e1e8c684c12b1a1135860958d609fbf01dc0d38ca090f70a8c04686551fa60c341428fdd00e601b4038806f1fbe3b4c2c7882d0f36215c43d80770256097c6534fdf80da01bc7ef81e50f4620c47de80771ad62ffe65181d517fd3f7e142861705c60b5c350c6a10e5618827eec2070c1e0264046859d0b26166413d8fdf1fb6215c7ee88769fbf183c3c987a31fbb124c7df4fdb80e2069c6b58fbd03ca373c62381d71b893f661c784709fa701cc037849d1fa53f5e09587d89d0f18747434c2d9fa2201c616812b10c212744038fd1185a04ac430807300de3f4a7eac4e503ca0e3c2b04d6b80da01c40378ca11ad208346b54fd3885612226b7c30d046134260f28c2f871e35e2616c073001601c400c8fd3040e30b415181b91da622440f2830f19dd30b67e980990032072c3d5808d00da002c038806f0f02396c6178ca11a1235a4616820d061a0c3c08a8d62985f01cc038806f034e21fc769889103ca30bc0ea8d6e9fa70b943f682850f9a01b403882d90d421bbc1868231045a15e42cf8595034621fc7db88909fa3025c00b81068a5f14bc3064e578e3a191c2e74bd78c5601c403782db17ae395a7e7c5950c693f362cd82309f9716040f282db0abe1a8e37e86a28e2b1c5438e4fc98e3a3f1e37885009ac3070c6b94cef80da01c40378ca51ac2050c6774fc58dfa157a7e1c1b504653f0639486209f7f18ac1718fa09f7b04ac42c4fa580e601bc7d24fbb8c2e0a1415a86490e621882772c07300e23b927dccfb9111a161c3e24fb98af616043e44fb789ca140a7dacfb50b0615f44464fb590ee15ec43d4fb38d121a527d8c5850e713ebe32487309f5b12d426c4fab8c8e1c727d4c6ed0dd217f42814fa78c4a201a7d2c4310976122a7d1c24b032e07327d0c58103ca1c8c7cfc67705ad06760ce819f0c193e760cf82de9f37063c0e64f99819e10727cbc1d5030e06aa7cac19103f93e4e71a82809f23160c7b84f8f8a0e3e3672186209f1710cc194860c9f130d640114f7f80a23dfa7c3cf7b015201bc16f4f8585ce09847284f1b9e36157a7c1c5d119d3191c3974cdf89c613a454247458e8a047c08c8cdf0ab633a27c0c5770b260e827bfc05508c10ae61fe863885630ac42fd82b89efb091c17f4f7b80e209340544f798b2615c27bbc4b508b93dd631f864e9ee7010c011428189ea183213cc281012609e27b8c4e30a053dbe36f86ea9edb128431a4f6b8942110a7b4c43109093d9e06e81309ecb10ac7504f638856110a7b0c58f0c691c1637787049ebf1c7432385d49ebb182428d4f5b893a10ac2224f1d8afa3c727acc42b08913d5e0da82a89eab154428a4f53851a0aa27a8c3451e9f10a42234f4d868a112a7a5c41709bd3d2638e86fd0ac13d1e21484449e8b0d2c28d4f4383ee0b7a7a0c4ed0add3cfe24f839b09053cf633787388d971aec3654f3b8662140279cc4f109de008a79bc42b09053cd62d286389e67126c31a4f3189461cda139c26b04e53cbe30a86209e5b05bc26c45bb8b7602a2795ceb506093ca612a85c69e4f0fcc26b4f258af218d2791c6770cd53c8636386d89e3f09c42f54f1d80d601a478b4f1b8e561c1278cc17502953c5e27285609e2b01b405f80a89e27127c244403d807a020a788c3a507520c7c0c246538ca61afa75fc3551d7e011a787c4f30add3c36123830d1d7100c601880829e1709242ef83f30b8d058e0b180e302613c2623f8e389e0f03a414681309e0b058c083415b81ba056c0984f0383723c0614782a680f302bc01683bb00f13b4e2c88ed29dff04c409a80eb09053b2e27d8eca8a6f14dc3064efd89fa183233ac1eb06f90c9e19483270c19199633a86649df716e431c4ef985160a9275cc0cf1d713bde1fd81ea9deb0c446d74ef382d6041a778c5930ae93bbe74683029ddb16fc31c4eeb818e1952774c00b1cb53b9e2c78ee58b6215ca771c0a302f53b8626981809dbf05b417f4edd894a18d276dc24702da3b0276cc4f30ae93b5e2148ea09dab0c5c1a94ecf82d201447674ed389da15d2768c4a5088917862f08634845708ac31a4e578cee1c8a717ce65037138b618e81ea99cb) (ReplayFast.packedGroup 6 0x1e2401281a3025a32b440187cf00e601c443587fd0b06002c40085950ae615d42d284e109e6140c3ff86eb0c36070c36f8528801704b4656880310d61ff42c18789004a068c3ae87cf040e1a847e8806d00e2139428186f50de21a0c397800b07561684118825703b607840df81bd00b2018c69e8c9703ce190c02f40638f9e1a8415786211f4d002e0398fd10d421d7404c801903961e24046800b1cb6018c3f9838f18a5018e6a58df518ea3b2408a8ef4804b1d743a387cf025a1a847e88099011a01cc0368063001601c400c806f046618cc2d0859503961e2472d87f310020094152860b09121fdc1c78df503aa31d2012cddb1b8e32e46948c4b071a0e240df81bd01f203dc05680250cb1051e0a38e68825b05f410a880707161a843e786171fa218841ed86170c1e1ebc5ff807100de1ca4393869304261ba431485ff0c4e2fcc5e88bd9056608f40c6815701aa04b2109c8030f5e0264046806d00e21e2413d825f1992084c70043db8926314a1c5c6a102fa0854403860f0f9e1ebc5ff838b07b61fec61584110e52144c374806d00e2381c1098cd28a27189c3dc880087b705f41c586a10f5e01b41ed87f300ee334a208c48f18a50e2e350817d0f9e026400c81cb0f120e2c0e1854d0ffd0e2e3d7807300da002c03880191bc632f46fa820d042237a46e385e30bca06e428983d91bee37cc1d687f282fb1a843128871071605f435087cd17ae128c2088cb510c110463e683db112a161c17182850256124c798841111212f5e036806f107201dc43d8bd710c121c60be82150d420e2c14288711fa621843e6883900da01bc03b8bd7825632a2438c871094a2f5c39b889097af3f4c430848f0f9a16040f28fd310c20b8c0958bd69863152428a4c2d8c3613a433148598a2e18241524849834e141a421c57f1fa920c627186110cc520b62e386388fbb1f7464e83ad19311f761d883b51aa51f0613d83148f7f182c153438b82fa1fb410ac6a10c4905f6350817d071608543df87dc87b7128c1ed47bf9fa612843ec812b00da01c40378d771952079403b87e50e6e1f4a10ac6a102fa0e2c7e987bf042a3db442a42158c1e01b4038806f092604ac14282e30c5635dc65482150f811efe0be828505c6183c31585790f7e124c09587c18c621a9c16c47bf87163f4c42a876b1fa63f443df846910791efe2148f768f77102c26f47b98b1e3b923acc5970c690e2e1c5846b0eb10e2e7e886a102fa0e2c307849705c618ac3dc858b0d9e1bbc31886a7050a01cc0388fd305b204ac232883d0852117431b85770ae613843198f3b08850e2e307849705c618ac3dc858b0e461b4c7e987bb10b23ef4386838a8f770a147df47b98c1e01cc036807100de11943dc838b1da6210c7e9842910ae3a84095882d00ee32a23dcc285092e3efa1c5c06d00de21247e984291f7a3a841c58ca88f6b13cc2de85768f5b33e4678813d191905f63d686a11fa23f4c3dd807300da01bc3aa812b195235fc68680fb0f7210a40be8f6b023230c475083730f6a0ec46c0417d8eaa025c046806f0f7e05f40b98d648d430b3c61686a1191620c43d687c105ca185c3158f251fa61eec65bc4931b150f6e2cc83da8f830b9430b862b0c1e123425287b51d5601cc03885890afe1f0476987c490630c344184ca78932124c413486b80da01c42cf8fc2906301b40388231045a15e42d085950b3e068c315860f106217dc30b87d30fbe140c17284991ccd20c631586210e521bb44188fb710d620b2418c62b106221ae172886a99170b3c61687cf0c2e3f0435087af00da01c43768c8b0346329c6b74cad80da01c41388fcc994f15e42ca859f10023edc3fe4c8b80da01c4186822c90ef18cc11846a1859e30b435087cf17fe183c17588770ff6125c61587290dd218a4629cfd30fed30ae30b862097ff01cc03885810b16200476987fc90f7126c65a48778c2e3f4c25087f70c6a124c31482eb0af2362a3c3c4a11e8d0e2e03b8830870f0e1c1c586588d4301b4038806f0f0e1a8443b8fd3094a1e4c3c7812b00ee329243bc87705460c3c645487790ee026400c81cb001601c40378d691b8a0c3443d8dce90ef026400c81cb00e22ffc43b8c5303b20c346f0487780e20c3443b4bff811a3ba243dc1d7188e39745ff46a1861a07943c382cf185a0064171820700e6002c038887b194e35ac0dc8ed30fca185c14286a105b121ee0f28633040e01cc038806f185621ec76985730aea3b9431b85bd0c0e122c3f08cb7094a341a3f0c6170c261f82615c073001601c400c81b91da621ee24e8fbc8f0f0c3c3c3487783aa074c630486b8932362a3c3cfd1059e30b43c3887710d633bc43b82e30c56081c615887b1f7204ac7e988550fb2125c7ed487b90ee21ac31a85990b2e21ec5ff806d00e2069c3cb87510f1e05cc03b8cac90f7026400c81cb0fbe21ec6454c2b840e02640468cf490d7081c04c808d03ca21ac6158cf59ec209ec67a4c2b83ca30aa67accf51ec23f7430b8fd69fbb01cc0388ed3196e1cdc683c12b104d32de2c68fe5196e215a67ac07300e201bc24484870c0e33ae31b857698573f4c7de486b80e6002c038801903723b4c3bc846b10d521de103808d00e6002c038801900de33d40f28877194e35ac0dc82a31da6396c3bc886b02e6341c67581111855))) (q (q (ReplayFast.packedGroup 6 0x153c1c047e191020b3404e808f009e060c441876d099a30ec16587cf0a9e1f82441c09d011e060c44082cd07fe027c02a804f0c4a044c08b8c11054630d40e983810aaa09fc61c4881859a0ffc04e808f00aa014c028804f03060e042aa88811106307408b8c369107014c02881190242344a440c08f013e09fc04e818300a61d7c3b6877b099a09946c8487384ca0c2a438c4531a45217602a8053009e316441acdc903b237aa166c09d1066023c0c182cd0c46027c42e875f0e9a20d474085530a9e09fc3bd87710eea09942c185d50e221bb47c881d50eda014c0ba8d90906b1d343af883504ca3a043bd485d813a20cc04781830c4a014c028885b10ba046408f812119b6344c15181d51a21217604f805300a2013c42e8117023a30746128c0f0546306c0e98c291d72307a42ec09f00a601440278c37188230640898c11054630d40e98c431d7230e242dc79508ce1fcc3c848358142027c04e808f009e1fcc262842b1d023a8413f841d18d920ce16786248fff014c028804f0ffe307408f8cdc8fff014c02781190226304a3f9c05500a210a422f45db8fb6070c43342cd8bb601443ff8d59059a1fcc02880531a6a027c04e808f03063474090874d03ae356c75c8d44859b014c02887ff1a6a176c31282cd1d3a1f3c23388038fb6219c0e187948f9f1d343e787568fff01542ed84531c4e18e4050809f011e3a0474e841d0b8e1fee25287368fe70154028804f184e114c63f45db80a201542308053009e176c62e87fb1a69176e028805508c21e4431285db0fe6188c31c809f011e075c758805100aa11846a287fb82321d9a3f9c05100aa118418687670f22075c08c8d448bb7188c31c805100aa1184312804f190a176c786854f109631bc3c8884504ca070c40682cd0fa91fa608b8c208fcf074c63847e1809e310a08dc1150236339a3efc05500a616d42a147cf83861dd2237c46f18851f26029804f18ae37a40ec8dc68f47075c0ea8dd28f3f167c0da8f5d05491d1e029805105160b1a352c05500a61a8e27585408007000c0e346439d1a0c1226dc6070c16068223fc4f30aed11be6d381d71b3500ae015823f03120844003868703d104e623f813887730cb430642d38c26185c307846f0e4a0b4c1dc83670b4a1234251849b09b60bd43a38a4f14ba29d4174879e89b7169456e8aaf158e38dc2de879f15c10ee617782ed147d0b4e172846f0e4a095430987a3110a185c169874705fa220c5de85bf0152190c5cb86a3096a17ec2fc85f50c1e04ac16c86a50d4e19bc36d863108ee15e41c284a10772136c5aa47a388de185c309872505a61d1c17e86430d4617ec2fc85f50c1e170c2de8b9b02560b6435286a70cde1b6c318847709420e142bc872504aa222c44680a9096a0ee45ac84db8826136c78a8e6087730ee4796814a85a7190c35182d308de1c9412a85a5096a184c30b860f0f462a343f487e714ea170c3cf8a5d09461f240af84d88f93128c17f80a90f5705e420984da8f4712842378725096a3c9c23785fb0c1e17d43518fa10c861c942d287a30f9221743cf8e5910691e8e23784b50e4a095432182fd0d461e8c26b846f0e4a095430785a50f5602a425a87af819a13623d5c8330f3e216a3d1c4d708263dfc054464385a611bc25a849b0862190c7b44747951a16f454846a388de12341b3456987f215a419683a28c8712d4316c16308b90d9e25a84d70852116c1b3844288df184c30a861714d6212c4268b7b08de2d9c24d84b30c720bbc17d82fd05ea16942e185bd15fe2aec0548b7f05c2190c316842b0bf617dc242848302460e1416c86a30ab9190e24d86150c1e190c2bf8b330826135a321c5fb0bea17dc31887230d4e1b8416c855d02460e14243446f8c2618545bd861714d617ec2fc860f0c862bfc17d82fd05ea2aec170846f094e1d1c55d446f909a212c31c85a50b8616f4054849316fe17ec2fa85f71f42282c3cf8b330b4211ba3cfc5f50bee0e3c2bf879b8e3a1bf42ae474782560b6435286db092611ca390c6fd0db111be2098b7f08de04ac7e58a0b00fa3c44730464385de29aa2ffc053039a006405445e58e521bb42804513892618a4142812b0e4110462da863887df10a430643db86fe0fbc1c1438d89ca14020adc42b09a612140ad8f5a855f0bac157438b89d630c21c4c6c90de50abe2c680770e3a1b1c1e14215852203c415442138b4e13a42ae41bf86760d2401141bd8b160b9c0d3825d043d05f603980711db100963508625004902b637a868303b500960968cad004a21ac2ab405f9bc637d42ad8dfa804b026400c81cb025a32b435080250fd21e9c02c8884804b04b465686a100e601b4038805f004a02b476985950aea1e6c11882330ae613842c18257034616942e880630a0502b63cf809b01321e8c2e385a71c4900963f0812d195a1a8404d809900e601c40128e071c46188439486ed015a171c440855b1c4902b6039806d00e23b4c2ca857510e608cc27085830346140a012c0990032072c0968cad0d42026c039807100b200942e38ed3015a160c3ef4025813200640e58059004a3892056c02500e601b40388ed30b2a1f7c118823304ae068c2e88f9100c71bbc389402580e601c42d285a7004a1f9202fc0990032072c35088890fda1eac02cc1c31bf100962ca85728017) (ReplayFast.packedGroup 6 0x3e42105c4e50ba2082c10b8d45207d4106130900b85ce402a50fca1f0af616042be8a20a07f13942af4e678c4e399c1c6503d8d221bd275ecebd0ba940ee17382611c6640e635883029f8b1c742728fc4a06f13a430d85a7206b070c2945033898a20b21c9c4bd0726121a818c4c106ba11826edc4051bb53c46390855c9e133c24788502f864e07aa816c6111bf5407e200901e8d63191c358502b8b4a40a62538638a04f119c59a5025819a060c052841ca0470e3c70a4ce999d21752793c2e702ee3c9c318502187ee0e9280fc25f0ba94076219860c8e2b098438a501b8da611ca80cc1b70551405e13085d0a02b0d2428c470f8dbe1c3a809c26104be25f2808c3f707453d56275900c8d0f165c7aa42538b7210242f341e78dae38f20c4c2530395001e0c480070d0e079a807c4eb0a3140361b0853c8a3b165c28e500b82ee0c2a804c6290c4e2e22803c4eb0c194016802857f0b0227e2802cb450b1a285a78dcf1b0c41400e12e83029e830fdc7a0500189d2169c2af4fff9182119c5064ffd923e119c5b44e77812a131214dc2990536008a6f0ce77074a37842314ffb8c52189c5ce4ff98c52189c5394df39be60f727fbc26514a13fd630a861714c53fce39186d31c793fc618f83a29fdf154c31149ff93fe15fc2c0857b140128a651485810af628b27f6cfed0afe16045014fed945616345ad4feb883e110a5acc42908850efe2008077077d28a65e18587145527fe4ff8b590b1a28a24ffc5850b0e27fa5dbc42908b5287e5db85870b06287a5dbcbb70b1628a27f4c58b0bc9323e07d8c8e9fcf13dc3064fe5892e124c5c64fe18e563c927ebc6071fad3f7e16f824d03fd3f762cc8edc9faf07242a24fd586623e827e5c49716291ace33786b29f87126424b8b489f7b125c7de4fbf892e12645754fbd89322d027d3c49d0856010c01f84489e3f166c78f46458c8a18827d0c57d1f1a0e327cbc1a31c893e062c586e89eef18a47284f059e0a0e927bac6ef0d5d3d760d38e449e93105c2f64f4187f218e279dc6df0e4d3cb627186131c893c9e35a868a890312043064eab8c36184475543c187820e241c64f258c26188278bc03b01110ee619583b89e1315f47844f05814e02547824f1580ee0f02788cf110b1616244ff4f11943e16345a64f098b0215fc4fd4f0584ee3a6a77ac03b01053ba60ba83229dcb0fb426b4ed983a60c0a764c57f0afa2d0275fc57f0afa2d42758c0c3010500c601882349d370fb41fc85ea9cc310e409784849c8f16242f24e27864a0fd41d14e2386f200dc1c04e078842198a6fdc62709ca15f46fbce670a051e6e31384e50afa1e6a6fac17502e224826f9c3a907da0f7a6f1ce8305b5378605281069bb7103c0544dd78866008a6e9c57d1e2d352e19683a88c030ffc2e745f389d615122f8c6010be217cc2b0872108ed18063918d4b0da618026e7c60708b5053e79e814e9b93138c2c18fc89b8b1c0c38885ce9aff033c13f4d77886a18326b7c6b5060535ae39e83069ad3102c26b4d59881a15441a1837c9aa7160c6c54d4b8c4e3d226a2c7050a0534f62bd8bba9a4705cc47a488b8c22222a68ec36d0a8a155a683c1751651222e313857d09ca3d2243ccbc30b062ee243ac8750af615f443c487590ea160c445402b80ca00aa157c499055d304e1728c12815f165405744ab809612aa0adc4a102b533e60138f968e77166439d42138af6084a071c0e31e0933d62c88f4081d7059c0754cf182ce3c22677c24b1c8d31ae1d283a308560c7c22440018a4a0002300c60108ed313e6358c4f03ae375a635c1d303aa31aa66ec18f039532f61988f6a997310ac7b54cb58e22174264ec1a70b163dc2122c24503a119f60d3858b03ba3dc4376867c9933063c0e74c978b061402646cf810ae1322e18983368007030c04340018002000a642c4310976116a641c4bb1ed131fe63f8c830b0a160c5a64c8398fe2edc2c48b5898ff15ec2bf857d169d31be250844498db13ac29e4c0d988630340a18c1698bb160c283813980c61742075c0eb027100c605e803098a706440dc4c3188561212612c1671ecd304e2498e9a906b183419086cb89ee008a31fc83503ae18fa35fc59309f20e642b746bb84ee166c13f4337819605ea057c1f7045d00b61dd802d07c60c5c0578ed50d7e1aec19b40af877600b40578467066e1b2c2014c0b8b1214022f2c61309c617943104bff8b1239125f9c1d717b307646914bd785160aa25e8c4a5089119e62ce8e3e838f19e40e34bbd84c20b9c1854b97972e015442e863f83aa3752255c069031a18fa0acc60708910556028804f02aa056460c408b8956022a354c05500a2181c23144ab8d5212aa5cdc7a504c21e2a5cbc25703ae21725bfc59b0c692dee04f808f04fd2aee64183b5181522363208726910b13942be85028a2f13ac28b48838c0e117a3f3c7e718bd220627185008bc312342f048498fe621423f0c39b0add196624e8634800b3dd402e4001800a000475f40f98b16212207bc0f901ee19622edc59f0c690b36166885b0e990b3641988810bb6075c166888907fe015402787e1110a046444187ce91130b2c3a34885813a023c0c1809f00a23454740827e8fc31334090876c8bb7220416683ff013a023c02a8051009e189416581830fc2306426685db1107)) (q (ReplayFast.packedGroup 6 0xb9c12e8829010a38646f78e1317ee163466585a50b62148437483b710d1022e20188670c26188439886b50e5e1bdc409825b0e920154028804f008a19742d285b110d213a429485271006070417a87f905c218dc181830504c6075c0b78c8702aa32041f4808a8cbb096c2cd840310ce184c30f86210e621ad440980530bd2095c84e82d120f517ce2cd82710bd1148e041823489cf03ec69b440384b60d562a687de84b70d5412d862310dd096e20187db06aa21b483688630b06148c2d28055009e185c310872f0c8e17442e783ff06fa0cc43b68f8f04b6099a201c35520da218c81f805500a622242a085f310dd0d5681f854f10de1db423487f3107d099e12b81a303a6217212dc86d0a4616942c186170c421cbc32385cf0ba2099c3948703207e147c3a483e304b60c5c1aa865d0d9a16f42018869075a3e4a12dc25b04ce185c31087270d261ca437685831f1e14040d281a903a6180c27380f7056d41b681f85490d4a40fe81f886f20da3fbc431506d90ce40fc437886d0a46028404f88890fb6186c40185c70b4a023c27185290df21bfc37686491f22327415981a30f7a0a0c14282a50ff20b3c13f80aea07f21b443385230142027c2e385a50c2618843978647207e204c13285d10af2161c2c285830f7a20a4431834309da41d281fc52310ce184c310872f0dee169417788030a521c9c34987db1bd7180c1594523a0da148c6f588670c261884393869305de1f6c40182b3050a0bb43fc4deb80a601542a1854910c615142f9c4f31bd621a2291c05300aa148c2f9854509e621a443185430a9e21bc6f5c6070142023c02a8051009e220c41f8ea10c2a107481f452390da204c13288670a46200c6f5886f2173184c31087310d6a427617a8ff90ff1148e291906d90de37ae81482cc8a47219c436808f013e09fc029881304ca37c42d3886900aa37ac29180511a5a386405080150c3e155c310845319ea13b42c8872f107e1a047bf84bb03b60e840d18f449c3301540298e191c2614946f7503f9f420cc41bd4ff985c20c0a1c5c345071535a62518d689f53163c84e47bb89461eea7c9c57d20d90e4e24f83929f0315f481f438d8afa0e327b4c59d1e893d8e24d8f68985b12747b1436789420d9a32bc0211f2503de02480f6870f189c616406b80d60e1a1ecc0490cad0f5e1ec863307ad0176014805c9d9f00d47494a918c223e024afc6111f511f96137826901511f8e24886ce81971f8c06584a109bd1f8e3f1840b14b51f8e3f290bd0fc6257c3924a73886a196a3f1ca6911a61f8c85c495f8832105c25a8ece8fc7105c85e8e9d1e5242f45488585217618e425984b914e63fe424887e50fc610647f78e3b21662a144af8a4d0c2209948618e50a1771c9485d8a68a17b12dc85bc3f30c7133a667486209d9f095476785c706c211825e7c2651ca12f1e20885b50a8e3b6c2f4468585220a9a2ddc15f04aa135c06686848197032c0af90b7094243040bd40cb81962a4c25a85ba8197189406582cf1499032e25a84b314e63fe425c90bd1522128418082e90926234c0bd810d12be032c06282650c6a15e47288bcf02322f1a861c2e105ee28f2860c0cd09ad42f685e8e81152542fe0bc90b2a17b12841b385bb8b7629a2795cf2b0c4142ee54985bb88d2234a2dcc5b90b7542e62348a92a16f1f8c3f28179216612dc31c83f3216b128426b50b385e60bc405450b1a1622f0c2c28b5aa16315ec2bf8b5ca15f08d41198269040942b62b88cef0a890f76036807307b942ae0378073091142a60828882a14f0a546bb50a589de0cfc28a50a3846608d41358204a1430a2c140421b83ca086a7b4c4af1ed13ffe7ff8a1a876f0edc2ae509f867e10b4224509d8b5e15c2849c0732125426e046809904ed42661218200a12f10c43065095851a0a9a834cb6920d22e02849c31f004542461388234a11f0934102508d86560e82845c2c702d20422844c2e72005421e12881cca0230a2c3064dc7a022122262bce9b0749312e14a860c8f47315c62587a31b8d421616380e781ce1832633c28f0522008a14ac2952109315e62b8c66a10b0a5c0114c8198521154640508385560aa414582d0a1030854154828f0045315e0ec81d318ad41fe44c846b12d941f663b8e0f03ae37e2633cde90f46319a06fc0df01c2183283dc7950fb60164433507981ca117a83bc24904fd41d60da851aa0e70fec1c043c9879218d2779c45f1de6116a711c3811c46396a838ca4d11f203ec57e506f8e2e0dea2ecc4d70bb218e2836c4e50ab941ae20b8380a0d30e3c59a50678b4618d2832c3310bc9418e0d38138a037406c391503da07a087a830c2d1054919863308f90a0bf3e44591420b8b4e082a82ec92108d22daa390c7211c79416e232846b122137868108de0a0b309b418a4ff38c4e12447f950578c1a1b2e27a86caa0ab3f9c0114feb86623faa829c617209d414619e8448a09f13942be8f5ca09b185430b8a60a0971194235890c9adf15346b7504988660a02823c58b0afa28aa822c2610c893ede2da84110bd23b6c2f3420f898218e2105c58b0c22082c37487231bf61c4437085d1041240fa105c20b0e221bb43818fb7041e40fa821c2d11cdd3c8637a86831c550ef679083bc9adf0d842a141398afa099409c8fb69a8b35bc37a42178dde) (ReplayFast.packedGroup 6 0x228c0d3825f209e221430a86f50dda243c341871106c2078402b82590ba90afe30685451d3e0afa0cbce7d0856246c214860b0c0e107c4808415063a24843b780051d6603cc71a8ec3124a168c1c781970b4a3e4c38486db1c7a048c09588e103e60b7a0cbc31d1242181c761892509ca246c487860b083e184431c816d094e33c426283fb1fae151446681970c3a144c16f88e09d8716f431c816d098a0fec1fb8545032e15da759c42b0852182c303863308960aa415380431d6638d42de81ad0b453ace31c816d1d463b0c2624e7d8c661dbc0028e7d06720d1c633883501e2111234fc5a50b9d152e2de853c857f094415f81ca89eb00e404444158ede001420a860709ea13dc2a583310a9a3edc319844901e203cc011454b9146152c494841509e6249418e89210ede00141c686f50de21ad43978eb30d3e22e2759c6210c2e2334177908911e52fde0d388a2882b10542a58928882b10542c7892517ee22e42da831d1242153429e8361121e185482788a2882b00143b7841497ef1dbc002869f8b3610562a68fb687d70c74490876f000a15e42c585890afa160c45c8901124a249c27985bd07d6100c208839502da3dec1398414863b0c742a484eb0b3a0d2c28a431d9fde24a445180050ede2f1c4938fa9120216142a48f8111721a7c75988f305a209e4173828b200e2fdc7ec8d8b0c2a0c744874fd9892210ac48d4eb38d3e15247c088b91fde24a4002876f178e249c7d489010b0a13ac16488cd18561cbc32385d10b4a14fc125830d05da12ac70188e103ca249234fc5491f023fbc49480050ede2f1c4938fa9120216142758e0f04f20bbc4668c2b0e5e191c2e885a50a7e3acc34f8fc5851e0a927d4c0050ede2f1c49385491146097c45c8f818b3e06d428b4f5d851a3fe44704f1985da246c61588e10c521ef43944c6d894a0d2c221431d800a1dbc5e3892704ca13ac180831d0b3e16442ce8279124a2404145901d212e0e9c811891a863b00143b78bc7124e13ac28b81a3063a16942de89250af61744389867f03b606ec1b08540863b145c2758515008614fc63681c9063a3b968538022978f16d42a38597178e179a709cef9054e00fc002876f07de13d427b8023020a0b1c29d90a89b9b16f431c47e78b7a14fa05dc0bb0fce314205dc0bb03ae07546ec40bb9b9a07646f740b3816602dc05d8c4098bf074c62f47878f0e1284654c0410885328e2108fd88903120416f45af89e63ea209dc13b1c2632a21f5c5af1e1d04ee0a18ca880d3050c09d8ca280cf01a40338d7a80030fac0004e9b8c363a0e0e185209c9339247184e1f9bba383c0e98df89c33129422547af8f5e135a644cc8919da04f46794ca9996204ec6544e13827e35923f4c1210fd137160908117183d35660908117183503fe74f81cc81ab035407f4ce7833a07f266ec19d0d71321e1f68ff085b30a1416c416b82ce04c2086c16b021930c659a80fb14bd22261b984de8497065c12581ca90df337401a80931cb50fd60628182864b0fd419281ea8a5305d40b988ee8957164429441c78956071a436c59b045d121624d84b3090921a606d810a90cf05a408644b189623b94241486384ae175242ec49d190520fe250841709ad20a631c84bb10270fdc1d04803875a173a2d9ce9b0b6615ba3fcc43508bd1f6e1648e968f7b124c3cac2e50dd11bf61648ef882ab139437886fd02aa140a335c285092e0b9478c866b0cee0b623b6cdc50ab91d26021909288e73a0c239473b8c223f12366c5251c3d19762c48b5a8be716642d0827888af115c0ce45e19d3e073a1f3c07100da08b43c24353818a137a18dc3e706360d4a2afc20103fa067c2b7452989da15c2293c5b10bd1100e2d8857087d31274618431784fe1e8a144c05500a211843ea428782561c32131c0a1013e16542cd85c684b7138c5ff425987fe0dea0e0c3450d0d043e34482d681ef015402884310976118a045c111021e310a042cf6f0a5500160028794808b0144673400584b60014740886e800b100c43386130c3e070440986210e5e1c9c3408693000a095c85c87db100638ac29081a320861fe2002c00505ea096c04581c110260fa42cd87f90c560b842f5825b010a1544431840310ce184c310872b0c1e103441485890bc21b3a002c40310ce184c0e088130c3e188439386930fb6200c39786f704b602142a8886309c614ac29483eb0e521a04376874900a6013c02282b305620a241438005034600a616887a2800b14140ee81db062e00a412c826301ee0012290c28505650fa612d80850aa2218c045840310ce184c31087290b4a166c1db85b110d1070612d80850382169404582710b36100c433855110c6138c30985b110d20edc37c852905de200a1dbc57d0dda1c0c7b8815582aa3e020e0c08b04b63c7c206825b010a154443188290b12022c2cd840310ce138c309808f001239140d18083212105560d181e3045d022e201886704b602142a8886309c6184c3de858b1eb9021620188670c263f04201886704b6023c0048703011602142cd82710be61cec2d285b1105221a4274857f0abe078c0418230810b022c12d86ed0806219c047805500a6013c00487bd193a218c6ac8829010a0bbc40180771981022e12d87030806219c307809f011e015402980091026022c13b87bd0e76)))) (q (q (q (ReplayFast.packedGroup 6 0x5a421a8106998f0d9c2e285c30c2a20ec41e863705fa02a425087ae987718543098c3a9977185430985bd18772e1c1b38b6285a70b4c5c54c15945a286c2008a02841b08346658cbb0412331a5e6cb3d0b122e425e5cbcb19c6047c6104bcb8232044c60a414f97962f340a740638b06138c2e780630a010ef6248857f071e0ef465147e98fd230ea7e6c42918d93f262bd90009f6b169c2e74fa9868238626d4c59f0a35368e1738a909b3b06cc07982a8842305c41308da31b52156c6ce420d841a380c1088dd8841b08641068dd09f3f063c7ae447b88f604ca7cbc29d1eb93e3e2ee90769f0b13b428d45398a7218327c0c19d040915ae279856b0a7d0ff61fe81ea81cf03940734f73809e031c0544f5d86423dca643c15f066d0f161e28c868b7302a42dc8efb07e217aa562c62715891eb67928f3b1e3504ee09d87ac987730ec08c8d169e37138c2954cdb8232047c0908cda99233244108820919293246648820d1a4d2b16314862b15893c4625b8efa9bbb37746fc81d518ed33060b282de981b059c23d813482873c4c2378c0d0286075c78841438286330278ccf1902e605c44be4f19914605d444d4f139a0a305c0eb8cfe9e23050c6654ec38afe3fca724c1751825179e2cb85e68fe3183c72847b38fe21eca400c62b0c4e2002662c2e303ca098472448118b3a3b0a405c0711dcd1fc640e8811101632943f8488b871e222a652c1e500e601b4038806f00ee3314652838f025620020bec57902fa3ed2761c4a506960f7275ac34516b120ae2508f4c8fef18a431587f6904f3ad4415848f104d3ad6248849510a935ae1708d6a9d6701b4038866888e30e3c2bf8f1108e1179e2da84170bcd358e2ca817c8f3718443cd447f80e601c423f4cf78b0e3e12657c06d00e23f32624ccf7195e04fc6b14c47892e0b9431581751ad5301609f8caa9803311c6248c0104123012624c20d04223122672c099012e04b417f4c6180e201bc6724c479806311c10c8c608a9713cc2a54159894a0d2c0ac8f689d3f189c2bf84990dd105ae00f84371e2605ac2414e998926125c55f4e7d892e124c5814e6780e201cc7694e1383ee02bc6fdc2330182020a0d7c4f1035e3da2656c49709262e22264c4c906112fde25d8638906b39bc84a803f0829200e73c83148f7b32b409647098d6e0ac2380c5831f1d0f0e2c483c30712141a35bc6490dfd0f460178922817b3ad4792403d86fe0e0405e83d1007902d62718fc880bb02d402e468d8afa399a326c6171e5516b62608efa817b030c05e83808ac30d842a2441583ee07ec0dc43eb8c3640d21f2c4e90b4e3c6a195c5a71006084a18ec5bd0ae10a4e74c822e84b305b426241bb8c560b847284197a0f23bca017c1bb119a00bc0cb83eb063a24843088e9d12520b4461587290cb2246c31487bd05da23820ddc31d1242228c01783eb0c221dbc00281bb0346069c45c82cb05920a2c841892904b2243c30a86210e520854079865700463f9c0e4842b09b6246c0f986290f7a238212cc02f03760b2416581a321061dbc002828b07de085407986ca847313cc1f741bb882a249c18e8921114600bc1f5876f000a0b2c164828b125223cc132823909ca221409c8e450dea1bb42d286150d061c4448781e103b6175402b81bb07fe0d842a2837b0c0e42a441a80430082420a11cc415124e099418e892107d6147c49284f30b7a08e437a86f10d061cbc0ed8621037618542a28361121d08e628385030bee188439786810c8e07840ed85d10baa02d402e824107ca193435b85ac838f122c0b184628333094475281cb03320a92017c02f0c4a24a206cc1a7110900be0cb876f000a00bc49284f30b7a15c478780d9119a0a2c306832b1df23a5c01f819101bf037c01140d9832e00bc49285bd1e1e13cc2b8831d1242105449383eb0c22036447986390c6a11e478c40d98c2e078c31087290d1a1a2471888e103ee39bc45c81a30e0100be149831d124213941f5802f119a0a2c77c81a31c8a1854709890e805f096445c88e10ac20c7449084e50c4e156420a8927032e0fac308851f0e121bc41c68503034600bc15282ab051e03bc06c88f30c6a42bc24680750c6219c40a6812b093a246a06cc2850c2e188439487270e621a2438f86930d6a38c416c83190a423d7411c818d01b209940e347098c2e1cbc310456185260b9447042938ac2185c30a88cd121e0a4c7094561863a248427283eb1f2e39ba12cc2eb063a2484308825917ee37ea12cc259066230b41e6c4931235096618e892107d61844733831d12420e3437586e109ca0fac12c88e103ca15841c2848d0932124c480891b085611147898c2509050966246876f000a12642498901123610ac6168445067a0d3414d80f11069065e1f5831d124218443b780050c66065c2c985a1124a22e412c8331079a1c2447082eb1cce124c48d842b088a0cf41a68f130536037441a470984b20cc40cb85a11172164c492831d12420b8c0f287091cfa24a41c68415124e0b3c47990131a8939f67d0838d0bf633c67cf86ea8e13065c2d088b90b2624940f282e304b20cc420a8927063a24841c686eb0dea19dc34882d705060a1415288cd03461c2210dc2e304351c2617788f30e02079417a88e084b30c744908415124e3a7449481970b4222e42c9892507d6) (ReplayFast.packedGroup 6 0x184055811700ce03746c38365027a3362033c0ab01ba0194030886f06d6019c6c2813d06ca3352033c0d302a60ab407e86670d8a02e406e818f07c6019c28f810080cf3e8c03381cc8203114c1ab40ab806a396c0c7804f011a3b52030c86f009e02ac03080db058602347cf40ab8546353a032c36b0e2e36ec1b98dc107c600d40c7804f1cf221bc72d83651b4e0ab40468093015632cc7cd80651daa034c14b80db01ba038468f8d670a72114c0ab8dc30476040276ac2a11eb938967518e968b771614609416189be058426b4471892213a42d3847087cb3d2c20b906e876716ec26c423d8c5212446e442138c4e1bb438186e9071a0ecc10941e98c260f920c6c18d047a07a20fac59509f607d42b8466983ee19a2329c499092e2d1a03cced50ca601e2025c1651e0d0126024804b1a6d037e027803301bd1b3671286cd1bf1327e03b8c9e82d305a40834c2583221ae2606d0bf06292156173858b04ba069c42a40eb81d630946068444a08f411c5118581177140e6210812b207143b62c28722a1d707d40d050e998da181c7b442b385660c12873c583106143960ba90e382561a72870c6110b061e52777ceef1d353ece16c8fb31d351a36308868c8d3b1a7416c4c1388021752359c6b318253c3e2de8f0ea1bf0a5401184fb07dd145e2a485169f5b12d47d6815f0e85437666d811d21b7045c60750d983e215ca86bc6090c0e041407650d5955e162456c50d38b06161455650d195ba179456c50cf89262c2a239c47305b1433602a8380a19710a47b550c98f5e05ec26c4ee9892e3ba23d6c6130f59431e24b8ad2a18b09fc11650c399f643060458d1ea17b263c2c18992a17724842be892499071a2416c462d886212ec3168c82a17312ec42e90a382ca1d0a842c9030b062422828d0b9162205c44925017924e05d447d4d079a0e2ec22b4c56909053e063058f808573130415c40e581ca042a79ec5bd191931f663e848881d303a409b4c938b0e405a2f3c4f31925151e2a385e682d70e5c0b5421b8b02086a651c49119453c6e3098f1a98bf076462f4ee182c23b82258c49b096116ce2c785b29dab0f8c76a42d3898e0b4a1a6c0f306990b161628f3c9d1f088c7474ffd894a41423f3c4f30fcd21b6138886c8807163c20147ab89461eaa3c3c4290f0d195e00d86569d9f013c76745f18c5217c27dbc29721093a4e2cd90a2877f125c1df45d98c661762105c627041511ee3ef8fb687b3412c7fe4237807e3a4a06ac15701a907360e781cd055a08dc1ec416782ce037423d4c339ace048461950b982e605d447c50af8c22311a6b5c62b1ad53cde2528e589c4f12ec24e8c851c4e3cda854c6111ebd429e33b82d89df712f477d50a186c20dea716c3831c5a0e0284ecc9d1eea1a2a39dc5850e75425e0e481a09d0f0a147435091892604ac80d4f839f061882431c62f10c60c5283dc4e307d541e617585870d9d41de1748bcea0eb0ba43674fa788563e9c717468f896618e210fc2eb00ee1264347821e992716f478785770b2a33ba648c1b52105086610c8c91192541b622f80db1de5415664283691859413e0e180fb056d41360fd81a081ff0b1c12880fe9e4704ac172817118263c8c16c503f887a18d281ec4410c693e162c8860b085a10bc7278f85087e0aa281cc38f0e42157281ac12b05b1408e314832285673a34159501982ea3af280ac5911f09404631582850e3d3cfe25d84311e7d400e38986fb07d53e2625b85c38b8618e222dc45d08b604147c44d5185d60ba44f74d3b85d60b944f44c7d826204dc0b3848298f731f41d88c7a9a4b1f746a8421980ea324469282191a7540061288ede9dc7024c7714ff9817e021a3cac62b0f290fb672983ed06f53cf60b4825105fd0fb61f683a08303057c0c0809305fd3ac60f28fc89c7f1b3c718c5fd0a01375e0708dd68d6f3a0c35b83ea9bfb0a2c85090549b6f166c32c4d919e7206d46d44d8d85ca3cf46094d8981ba04ca671ccb3076a36da663c0391d6130ee05f8c358072020a5e8c1c31bf9192e21c84371c9d090e053824904863232183ce310c960c1a3f0c5930fc11afe01081fd0406093c35f4b8987363b9a595cb2b171230e40ea8d90971307640e98c369657363461a81d71b11243600e800d0371215681e8502907b16540fb82328e7710042e7432d865a0e9a2fdc5991c7d17d62be873a869b182c80c42d7869a2f420e5c4eb0a924052007c4f30022003c2a281cb0496029c646410f85a6268c169861714de0bbc58182f5157e0b8417e88550c262e1c30a8b5f000a17ec214828b202242847f384f317120b5c507900303ca043c35642d7851610a46ce8023020a03c409a80ec85a730ec30a86130c2e17ec3928a6110762d8c41e82f505de2acc57a82e119c612842fa8b61178e0b4c13283030d5a1a2416b81e309562d940f285db140917d661d87250c2a185c53082ef15ea338c17a85f50bee128455982e10c1e24346638a050c6a15e42d08b2b1fe705c418286b5093218c2671c61518761c944cb4cc7834e162c12e85030dea1ad4341868b0242078265dc3610d4530ee2d28cbb187616d41698cc7171215ec30b8a6f05de2c0c671861714de0bd455f82ef16060b8481c85d09fb3126459b4fd786c22eda671c2651345331e663904d08c312d41b0846108b6)) (q (ReplayFast.packedGroup 6 0xef42a0805500a601443ce854f0d4a0f143c687911efe220c31b8d1c8f1b0ef4041879d0d4a1e0e234874c8d4b153c3d443c581060ef42a0805500a601441e286a50f223dfc44186370a891a963f988448a8315243ce43c5878a150435187a08a83020c2348774878b185402a804f06f60cc47d08798877b01540278381077a015402880530f060ebc2a088830d461a9443a85430b4a013c1ff83c50f1a211c420837f0b9e0cc438886ed07191e3602a804f0c2a11a43bb87711faa0dfa1e2c77b08d2212a1dec05500a2014c3c185411106181c3518623009e1dfc428888f06fe0e0419883c507fe01540288467000a102c25088370f1a120c42f83bd071e113c2288d548f1b129c25983bd10bd1e0e041879c875f020c1d787df0c461dd4443881510310ebe2a6879c8107206c40780830f51084e028804f19b630640898c10810721bc04e808f0aaa1d343cc84e304261e0c041817b0f76216a109c7a50b06027c047827f0e9a096c02a8051009e0b9c5cd881f1b8a3af435683ff0dda0dec1988c9681071e3443787990aaa1e9412d82670596020c3d082e90425020e04f808f04fe027400480830cd20bfa109c5830c22015402786270b4e084c38885cf07fe0dec1988dc9075e0f22437c80f1036154c3d4481b901e188c3d4480f8e9a206c5bd86130f4a188439886b50e521c0c40f880f0f0606d42cf822f03c63f243d08821868a4052407c80f0f31207e12d8051009e09846e28bbc9037203c40d8055009e0dfc2a887989037203c1a28798902b0154027906a901f203c3a6881500aa013c3d2837b082e20662358004902b138c79287290dda0cc460583410f19203e79287290dda138c64b83310b9213fc30f851f00aa013c2ab837e9013155c05d47e380aa013c2a8906a8fab18a43f147d1866230b21abc35718dd1f2635787b18cfe38aa3c5c05500a233842298d0087cb2f8c39e428985121f52133c62504b6015402782670efe183c3c584a10fe61d9c30a87b1039a0dec1f28c2d08161dec3b487630c42161431484910e5641d23d8c62504ce1dfc3f987670c2a0cc41a283410ee21d8c72387750d463e843bb478b8fe61e2a16cc2e105b11e2e31282670efe1b3600284650ecd1aa62c48d8a8baf01540288d49089e353218bc4e31f8d0a2625a828884cf0274047817b00a2013c3f4425b862e206435488210c26096c2eb8557103e1e2c04f808f04fe099c02a8053009e1e8c0da87b10b0e097c7058de90a4a3e0a354c2670c490c5e18b85d784b6099c04f808f00a6013c3c5827f20f90c5e18b825b103e099c2a78549104220542c187470fa2185c72284e50d46206a1aac053009e1e8a18bc25b04ce027c0478053009e068c18b878a84b7096c1aa881884b7096c133809f013a39bc77c82fe881b10342f5425b8012004c2eb85510372166c0d1863504b61294404425b8bae154440a880f0c26096a2ebc2670bae015402986cc8baf175c3e882670e8d175e2d8881b09d21694133808f00a60024009878b00b2070c1f585511f1e175c3e486f9102a0edc0dc426784ce207c354880f9d022082354c80f000a1fcc354480f84ce207c1aa8819009e105c8668551102a138c50b88210c2601541bd83311f1a302c437426784ce1e2a406c57b1f691c2602a80511c52114c6ad426784ce20843f9880d0e12119400247098e12099c41087f3101a1854310872f0c8e128426b83ff081620243f7c5851e6a173a384c70904ce20843f9880d0c2a188439484b3101e128430782d105ea1fbc31a857917b3124c3ca470984ce1fcc00286a91041099e13382cd0e1220343afc4b51efd1c2674e8819013e1724047827f00a6014402782cb0fa21d7c07d81c31a5a1ffc1518bd91839099e13388210f161c247f788148e13320440c84e3094e099c4108f7f101a18e42d282cb0fa21d7c07d83eb03861c22640c2671d3a2082133c4a719362064351881b1e6a099a354c46510191a8e02a805309e616f42a24267993620643518549102a1e2c25384e51966160c0298051009e18547228f8303b2074c133845518391a8e64d8819094e172402a805300a2013c3f385430d4615042d2881510ea1384354880d0c2a32047228f8303b21e2a64dcc9b0b4a33540028725101a11a43af4cd5894e11946594c9b894e326c659cf7f1019326e2538465000a184c310872f0c8e35a440485850b9e0ffc85a4a17882e013c2aa90cc90df17ec40447dd89423d2a387c6111b911b162158e388ccf18cc29a42c389520b0a29dc42114d914e60218f028a6b15bc2ba824f19cd14ce1268f8088fb0b947344439a06e1c3c2e844378256285c0e1838f1ae10f8e7418faf1e490f261c687051f250dce5d181e515950dae2ad8e0c86af182c154421b8d22086a161c421212104f623e83f72119040624c902c8157369c665813d1af9018608082a3006a396c0498f9b011a063c027806106de14cc29a8e35057d018601a8e5b019201840558378852f117c441860b02a50a566718dbe839b128422541579c6a11220a9d01d1dc9040675182a7051621ba07ec3c70791037e21c84370045034e30a8d8a81731f746928c9b0776355a055c86f006a396c0498f9b011a063c027853b06b60a5406f82a680c30dd403040679c16114c6a040659392253c130898680c33a94712837300ca) (ReplayFast.packedGroup 6 0x18e21e4c38f0791135622a860c89a304ac03b8ca088df152c3f38e530bcd053603b814c88ab423409e8eec889f04ac07d8d0c857f394c15f444985ca362a1e2c6131b150ebe25a83b30e490d56170870e86230c0c3064289893a0a22181c0051d950a2600284b310f60ecc347426788561832131c40100c5096e27c88128427164c744415b893612cc26c815b09ad051e17484932035039e0b8830a81b718a4725409f867a1a6a047c311190d01e622a80788107036c084405581ce0422027cc7b180d00160418005059e18940024013836a167c42c4005802600143d487830ebe1e42009c013000a20643a64013800a1ea2004c3ad0776335a002c009000a004c232801300120014233877e8027212400987f30ecd01161d782a8802b0b9484840139032002602280090b363db2004c4a1008a105c02a804f002a002400986351ec21d640dc88150a9a178c27e835506f60d5c14f8067887e1832022c083008a0b243a38045808a1d5c3f584690511014e3148d8a80a3313c6e58ded03b2316a022c067008a027c3af877b0efe1d9c615860f0c2e1ca439787270dee191c349805109661da421081470b4a014c3ba808305da023a029c08300aa014c2a284e105da40443ad414798561c9c349872f0dee1ca436a86170ebe1d9c0a386a30eee15ec6518f830ec6097c2518e590ea5051e15687750f9e37ac1f540518ebe1d9c3bd82ad00a6014438486390b4a051c3ba87cf1a6a114c296414781061a8c2a4830f10ea180426e409f8ebe020c253877b0efe1d9c615860f0c2e1ca439787270dee1a4c31c85a5013e1a8c18782ed0eee13643ad857b091a1e5204fc2ad0eea1f3c1f5852d0c06115415b408f9d061d6a022c045013e019c04184a10c6a137c2bc840b011e30b45ac883b10a22094314849105da185c6c582e50fe9023e1ff8051009e0cc41b88345011e3d1c15183030242045c614408f80a6013c428884b1082185c6748c5f0e01011604f8045011e015402784d309a20e041bd83310a1e1fcc42888410c2e18847218212813f019c041846911260c3404f40f7883e32f204fc46901f6014c028809f01ee0a8c5f9826281ef047c3ff81d70f15027e25086350af2014c028804f183a2f1460f81c303a6097c4438c1b0f9630a42a482a30456168443e81cd181e2ff441b83310932051a022c06701060154028804f1efe027c42880fb216a128426c8313008a309c2278c22808b014c028811f008a0a8c5cb8263089e075c69a4045839a0dc4022409f9efe11a442590b518561cbc32383ff08161fbc412406781ee019c3bd8c2b0e5e191c3958617013e183c0418053009e128426f83ff0816218c3b185850faa33a43b48257185a0dc483e409f98561ca43768053009e002400984a1013e1dc412d87a3034606e444286350b2a1dda12dc3110105027e02a804f09420d1431a8f6b06fe182c28882a480cf03dc04f808f00aa014c0278067094218d43f98c2b0e521cbc376864704b60d142cf837f04f614443d1425b909615e402a8053009e210410983311ed60dec1bf860707fe1a7c68e4213871a03e442385950f6d03de3bf884900cf0024028804f0fd2128431a805500a6004c07d85d71a5e308426981d503ae0dec6948067068a08a40dc40a18c1631ba04ec49d1eb1020e04e808f02f602841338051009e020c15190dd0425020e07b80a10106014c028804f03072cac6e28121022e35640e98c1c81ef03dc3ee8b7a81ef03dc050808304b6027c04e808f00aa014c0278005030605dc10983c516562dec2f18eb9207a0dea206cc3902323452131c05300a2349c09cc1d51a5904466008119043103de050808304ce027c0478053009e044413b80bb05463c4c07b808f013e020c08882770272096c132825d102a1f1a088c0a10222020c04e833704c60c0c1e28cfb00a2013c86043c58546099a181c053009e363c166cc4303aa366a131c25b02e20282088c1110b360284041825b00a6013c09c85ef09aa05c423741398142020c12d809d011e014c0278005030605dc23741118106099c029804f013e023c13f80bb0546028412d811104ca188c44984690fe6212a088c04f013e020c047827f00a63c4c05080f780a2013c63881111a8d0286041825b0142027c0478053009e0054004801301ee1dc416686bb04c602ec0d181b9044a166c2ca85a10ef61ddc1d18265027238542ad8e0284c70c0c07b87710106096c2aa854f0ef61dd413282630ea60b9c1decd451939098e12d8083060615543bd82650a9e1dd404f808f059a1aec07b877100a6013c13185950eee169c09c8df103aa31ca166c3030fe61d9c7b68005059a12a432c87688607099c04182d101ee1dc43bf825b05ea1d6c31582e10fe61d9c30a86210e621ad484483030ea6095c132877b16fe166c2468d8b0afa16243bb87630b62103207bc267078a3fbc16882f50eb61dfc07b876904b60ef40028449192206d42cf80ef0a2e1dd479287290cda3922224c26701060f147f782d105ea1d6c3bf860f077a001407b8769091e18a412d809f011e1d4c13b825d037633dc2bc85810ef61ddc2a88526878b0f147f7877e878b1b341dec82b04b6020c13387e30ef6099404f808f04fe014c0278fef0efe0b4415182f501761d6c2a482e10eea02f418143af8c161122041c083075e))) (q (q (ReplayFast.packedGroup 6 0xbac17289e49b670ba46d94dc185d237026f1c2e91bae11a46edc2eb1161375e17589ec9b8b0b945174dc185ca23626ddc2e5153936ce1728a989b630ba417589ea9b5b0ba417288d908d22a6254bc2e905ca2a5a6aac2e905ca2a8a43ac499120d1216305829f1aa90e8e40783a3014a3d9c43a404b8c16012c2424dab86c236462148ef29b0b347c7b54d5b8d9621ba6abc493116d35567fe82d69a9b10ac25990a3090935262498fda9a8f3f6c53c42d7851e212c16b87629a83137c0b7864c8e9b0be417b874c9a6b125c4804d319b16185430b8d2f9fea11ac4644d2986620d0453285ed1f7a185c7d08d25892e12645a24d1f868e0ce442586a518dd056e0ad8ac494cb183c3678d8b0dde17dc30a86170a02299268acc2d091a209c671c44319c6112a680c36119f710a4673d06d1e9d0f7625283411d423ea41ee8ce3885a212a49fc2e505d624fa4f0c2e505d62782670c2e505d22a7a66cc2e505d6279a65dd05b20b9062665d81891ea9335e0788cd5885a1c22668c10b10d210bc6374ccf88520d840cb906d054d12c66168f65085612c47f88c2296cf2d9c7b28b32999b15e476e8c7e839706dc0e54cbd896a0c3c26e4b3989322ce265cc4990926262a659ca6508d2233a535ca6b08d22352654c40708321dc21f8c3f1216d32867948724991312644814c05897242d228ec3450a3901e66d98db1196236ac6d680791a2d2db61a3803f089508d630b8613150501ee0d9807b0469278e5b680fb1245224e44982e705c2278a034cc8900d230146af4a678c26299a64dc609051e0a44648c1bf0d0d321e45e846b142930261748c0899030bac17289e298f70ba417589f298e7012c0b28f67054d31c651b8a3388ca28ca633c2a718b70d1c19c876298970d84214906d1e8d10ce00f84331de5065e30581968bdb125c24c8a568a87126424b898c861b0bc40ccc4090bda0c3413681990a85310e55a846911c130fe1af84c4987b1264576468b82ea1a2a61cc4991321299e30a861714cd309e2488495170d15a624d8568956f2adc1174c23901e3d6a59ec49909262cf2610c33f051e212a607c0c31de9303624c849314a9302617589f09673124c59c4c078b3a3a22600c2eb05d2250223bc28508ed15a630384b30ad21a3a5fec3fd1dee18e25f9c4ab1da62f8e2df83a0978f2594095897a978b184c55d4b9b966212542488b6d19722d8a5cbc5870b0a27f23a3c9370b0222fa26cc4d90e8e137a5c4c0dd1cf52a462778a9096f7024c053841c96e33e64742841c96a702547164abb82e205d44914ab79dea08c2548c4f11095285e55b846911c5224e4f982e31541223e23584651225221e2c4857d16a521f617581488bdf09cc2f7487b85d20b9417589d88023008400881b888c710a4231487587d20fdc407c42b093a203a437c6a50c19218e17e82fb08111dfe81f860c88371a943bf44098812106c05446578022195a425c0f3109508ce2cd807b036608ca42fcca9088916de31985e88a8716dc1af854290b7124459640c18d9a030405448599d8e211a42ac0dd026d21464288b7108d2249a428c46b08ca245a14bc105052d087e2c6821e909703c401148498b0a1f52423cfb721152116352809e855f1004157484185d62a420aac57d02a920ee3ca872888ef079423b4837833a080a412c175029f01dc0a745178b62163c28b481f9e42327240dc4c50e85096e2d8863902da0bfc126825a903312a4210851285870b941614815871e03ec0e18d30901f03c463e47ff83ca35e2390c12b08421c8223bc38f084204ac6f184768feb05c419147218e42210a28bc51704b5058e0e18d7302c634da3f9c2f9096643223f7c4a708e51fae3058f6a8c5b127431647e58256108476147e3825638f23efc095014a05ea1ddc4c101510ed608c8117187e30f41d68c4087630ed41dd83b1075a33321ddce1b0776333a027c04f15760eb41dd8c08876b334471083b51c39170e26085c28f9f12a4745464382ee190c7434539853a14e21d9c3b30c711f2e0998d89121a3d4a3e3c5ad0ee103060bc84de810f030404347b789c601dc42a4157834e327412e8f20800b00140ab4297800a0a5a06fc00501bd0ece00283b282a700140a947a9800a437a11bc005046d1e960028c0c8f4300147c2464b800a192a3cec0051b211e660028dd68d9700143654791800a415a22dc00508b51e360028dfc8f1700147ae4783800a3e5a3a4c0050e9116e600285b88eff0014625477b800a3ce23bbc005178d1dd600287e48ee300148594769800a42fa3b3c00521251d8e0028c668ebf0014840475b800a376a3abc00520b10a6e002829a837f00140df4657800a195a3a9c0051ef51d360028f8684e700141394747800a3b6a38cc0051d8109b6002826c8e13001472740a9800a02a2366c0051c75008e00280228d4b001471a46a38df20faa264c71b0e321ad437384c9099d1a7e745902b1cad1a6e0ba8bbc8cc309942dd43af800a0eba301c16f09bd039e17480e68c0313e480e459985d23fca2afc5990b620e6c5c4824d0abd175e27186190cc10af615e8866890f3bfc243459f8b323a222a5c609051e1ae4201454189e642b218ec5930639086e10d88848a5b04ac8534527993a069c12e821b84361bd228bc24d0abe115466e425b9dce096c201450f8b62) (ReplayFast.packedGroup 6 0x391c5424167852603840b3836711f20ba4828864c8527185c070816711f2188439486ed0e56183c48a8465124a0ba40268907052624b41a28c2d1ed624743038849038224da149c9070b120a4a026c4a11f523d947508341081610b485a816109be013473183d68527241c43a87d51bd61f4448e416782ce11ac070829306ce0ba476b8b451c4e12648048fdb200a16247418ba2852703845888ed708c212848658af1163e3ad41988e471631059e235846901c22bf45b782b509422ae417487f30c6a2d942bc86291a9103de25183ae81c3038407b88c50c4e059c1498fcd118e15fc17484991b16184c4688581868a3402149c16701c203dc46286271192185423288cd068a30b47b588cb0c0e0704535857b05d232da0b3c0e101ee2314467829305d2059c30988d106ce233424b838d9a020cc4346429381c203dc46788c51192185417481678afa189c7d08d8b0662124c70540f788d611a407080f702ce0a4c1b38fcd0c4e17b452b82e9068a15fc6808d8b0c2629ea149c46b08d2189c3078a6302e20ba41a28c2d1ed629843038493038229ac2bd832282cf291452384a11d6903de235846901c2059c14983670c4e29e407b857d05d212343468d8b0662184c6808a7a852711a40b882930932124c5298f6514c10a4e1748cb30afa189c307832282cf29141b38a4681ef29e4531857d18962d648328a7a81c303dc30b86270c1e059c149838d05d2188439480e11f9a16047ed8e270bb516062c0857f11650f3640890e918da0d2c66b8e1881c3185c310872905d2189c3078345185a0f342c08fdb091a110c7a680e1085a176c408862f8e1243a21e6cc2d0c2e188439482e90c4e183c45a88b71d3e119424988b311723f6c2fd857b0e8d0e36149816701ee185c31388b11bb616041a28c2d196e23c2149c16701ee0a4c1c68ed705d2185c3138f090c5e3f6a1c6c0f702ce0a4c6f18617071a128431383cd0b023f6c317840b1a8118be31087290c1e32247d08331185a176e74f849311fd0f3630b86210e52189c30788bb1d3e15f44598fdb1eca355a149c16701ee22c447a90531135059e07b846908d6059c14983cd09423ad407b846908d6059c14983cd0c2e188439886b50e521cac313860f068a3dac61686070d0e378c2ed85811b1605c474f8493177a2d9a2edc627140a282c2498e1c879b185c31385db1f9a40141e68eb48bb7189c50382e70b020d146c58c2d07bb124c5af429382ce11ac23480f70c2e189c14983670c2e183c4f683451ed630b43038af50d0e2bfc310872b092641e2149c62713de1c7c2c0848d1aa2362a0b3c29306ce0a4c30b81670c421cc435a872908d203dc6f183dd0c1e28240b88e9f177a2cbc2fd8b7687bb187c149861707b90a4e30b81670c421ca4235846901ee0a4c3138ed71e12176c6048fbd1a8d176e30b86271f420cc45ac83cd891a0ba47ed42938c4e281c65d8de30b02368c2498d29185a2d7a0b3c46b08d203dc30b860f0c421ca40b383671bad059e57b8ed715d6354474f40f78c3e059c2ed8617079a188439481670526183c1748e9f01ee390448143cd852623d407bc4e50afa059c30b861f01ed059e30f8167067f06d44358da9067e0d3c3b1906082cf0a4c30b8167071a185c31087290c4e183c76b8e4b05d2362c74f8d34871b189c65d857d1f420cc461682e91b16125c1e6416791e623d4232849711de10a4272857d0ec2185c313860f0c423e847228d8b0e521cac19881a31b82380c7a78b59042a0a34079816685270a4c30f838d0bb706d443583571b523084830438d85260d9c1c686170c421ca4174860f1d3e0a4c23485db1c822cba2edc2930c2e187c1eec57d09ca03de07b8e450506068c830438d852612842ed861708d20a4c31087290dda183c3178e9f07ba432c76b8331071a2bb21eec29308d2185c57c857d01ee0a141ee462f8c5e0b941b383dd8c3e2a647218af8852711ac2348e4f056a3a0c30b862705d20a4c76b8ec91fb612347de8fd516b10a4e31087310d6a1ca43078ab516d63a7c2be84e51c8a2cb40d185a107ba07cc1494e4f88d611a430b8af71d06393c5864e83836a0d146d44e4f9dae3efc575857f0c4e362c6dd861f1c85392e2be857f1205390e2728e450346410a15ac6170c421c9c34982e1050a0ad408b864c8e3f3ad457b40f78c421ca4313860f09ca3e8407b871e9c7f00fc6294e3b82e627ba71ac4eb07dd38a649184011209389612f8e0e987b0a14827414d981227c461e814d15d938862528b7e9c3b15ec83a4e1b95760c2a70accc70bd5059e3068eb720da11741ac81671f3a008a709c19706b21d8a1ddc4c30775382e61688ca9c07189c37688850afa0e340d183311cde370446c86cf2022125c20f8f6b11e5375e31389ed15f2375c4208e9f09262b9c7b28af49beb1a940f984da95233ee44ff8f69152205626d4c2150f3a36a43048d9c9a4737d46918b0c85af182c16b4c05882e3012321c2e10c8537f61708fb287c7184c1f141e98af607a228ec5510a3914ce2c1888082d7127c0b542dd819a3b82160c2dd0a65039616080e49be318ac8484deb8c2238fa6c6c62b1b191ade30d86b68edb15ec3b645f58c4e17d2183c2e1060d09062ca8e128003090400043bf8b1a0efa3d0ce670f411e76435879c9bd321a4342810a93cb)) (q (ReplayFast.packedGroup 6 0x1ca439387310d261ad41ee8e7d116e18a469843dd87ba34c4314862b169e237c4ee9041157d0f763078e99092e2f641ee891b1d0e29ba28bc5b10a2e18e2446c28509c622320a4c171029122ee45d8b2c9a7327a44608643141934d64988a8915b6190c5bc465d9d7e197220bc417094232324f5c5890b1627aa699c2eb05d227d20cfc2b5033e3432694c611016934367ef81ff1b11339e181826699af30a447e4cb789322d6a0ffc0a303fe330265acb27041627d2659cb171542160c2244bbd9e5a00ea1f2cbbd04c20f9238ac2e70e290d861b081969953316c0224c7586c2065c11c4c1790a21c0465d4bd589e63de4677853e964b0ce442543cf879e168a2cccb510b322c72449cbd51275046e5928a2d0b06288a045c11b0116305a171c2e318e90c5e38e83171125325620c84de991b05840bd84de960b03cc61048bb960a160c45d4c8995b607945114c79864e39b48174c779b6a045c6a742e385c60b9c5534c7593d20b844fa4893912631ce3468bbe865f182c19747bf984e1d9c5dd46bf89f21afc1cc43c388020f0a335c12b0cd51d9e2c1858916b908be6fd822e849f164c778824f0add199e3338c7c8a6b40542c887670a69010615386090c1611143df8633008214d2631c49b1cc106162058593030930a60b981711629309e2c2858316a130863528d849813138c5bb4bd5952a03ec5c14735a10a16142c4892e82bb057439a4b37892e2cda5c8cab114be2cfc7918af296cb0a343b186bf16c92dde3088df692330ba46ed44bd910a3e445df43f19272246448f88eb1262242c39088c087231dc41f8839107ad0dae3b88c73097a0daa48ac92508ca24525b5cbb11706119c49d439f873e203a107c5bf041d2d9e314862b15912d9630483990ec52b06314862b15812d3e314862b158d2d165e1902d17750e661cc8ef0967731dc6da81151a9d2cbe1af84f31919280650085870b0a160c4fd4a01940228842c68b4e940316242c58a00965b2c1445f4b258b0e162c5dd4b0988d211ac5964b058b0e162c4974af587fa3c2c1bd4ae98c1216fc31c83f70aed2ae615286fd1c252aa670b8dff03a6377a551c32708bd2a2e5d489b1038629f2160c5950581118e3088d8c869f10a40788e65046e20440dc405f869e017a0b4c63702d2118a542c709214a18cc84f4a6b81e2364239acecd0e6929a66f0801f074d207640e89c68a6314c4836411b8236430a061c0c31b3d0fce39283f319410f061c783c083ab110c319851a8117022c614400183aa000248ec8ad123a258a361c60b085a212c154431f8d4a111a020c04100e60c7c49643b187622d6a0f4c1e503d1089e11386c2862b02647cd42c1862a30ec160822c925b1d8c4964a5b81e20a846ad47bf8f7e111a529cc531499093e12781fc949b15c42b98073060501a60e180688917139481c436b873a122a11bc03f1cca183411b84ef03710d3e1b581d7069d0dae700836b1c21282e2d385d08083010402182aa85930b2463086a0941301dc64a4a058552182c22347c1814e1f024fbd0e119691f0604a8e710f810cbe304832e925b212c153491d81f6268247fc0fb151120764ca838f13551a1648c817316e5156e49480fb1501041e27485a70d6d023e047855b06ce03ae419855b1dae42c407582c912722ebc0b981071dae2d6c24c88911c4e3adc7fd8f511e9e2ee41988c5b05da0aa457181a308f9041e5d78bc31dae2d6c2008499216210a454989c71c4e117c22e8b9d06c2129c2618bbf05da1784267813503862b8c371812b17aa1e52075c2ef0ab63b5c419889101d612843c390cb1eda3ad47098d1f0b4606b415240eb8ab620cc07582f3020e3ab434240cd819a1072075cbc31dae2d6c5d7840108520bb4713903108ba2b8c0758b9d16e204ac6c04769a0621da22adc833170224e4448855b08ce2ebc2508ca9061e137a124c2490b8d156e49c8b8105de2a4c07d8de908ce2ebc1768ae309622e740958c731a190f567c48ca90ed2137a1a5c5791dba27fa047cb2711f2023c588905102fe119c57e8e95149a2c944c18ed715e210042148e9d0c462c7c0e185e11b320dc41b68ce6835f400c39d408f964a207474e8b1f1d2a293430d84a11fde056458c8afd20e2334430884e31306070c14483b3096e12e458484a70842144c55182f70d9a07442e384df1a66023c69c85cd1a590566250862308523d1c5ac836920d900167ad8004818736fc2ad8dc2800b00140ac403b984e2cec2478b42800b20441a584a50b3a427c6f9803b000a06bc040809501860ea41ea48f195ce11a447648b791e211a457a43c18afa0f0243ac499092627da42dc49909262aa2169c49305a5212624c849315d1209e0958b90891304ac582410f8c2a216c08741678856059c18f84888827124c4d140b18162020420984de8fe70ba46e2457f8afa15fc52c464d82ea19323a3c62b1b1506262a481888e3f40dc58745219db21482343c77b0c1908fe09582d8800f3c747c98dd3047e001a320c1b1036e1a9422245db9fa6209a1a7cc7518f2156c631433b86760d3a230c04b0c190fa631384e50a023fac320434f869e1d8a1d7c1c30f590d5e14c81f3056b0b7c6608d888527073468f81ad06ad059e2158dc707d10386070816711a611a42358a6914fa3b5c25090cb08c2296c75a83311516) (ReplayFast.packedGroup 6 0x289c4f4856514211c567448ae28acb04ac6fe4487854e1c5439d8af28727243452940c184be3e0a037c06f1eb60302098c4b31e66121c17985a302620e4c3d58770890f121c2b2868e890f126c25982f3090d24ee485893b115a24d446b89290277169c27481ae80df01bc036808d012e00940bd82d1027529364d58a7717322b245088b9d038607946f3458d95ca2e7c44985518256343a153c58d1406161451640c1854e0b441548c99034603045268c171fba154448680111e122ef409b83a7111e34ec1f88b7912360f6423389a116fa29b455e906903862c260958d7092371c8450d488f9e1232ec4808f2d111d24065a488850dd61b8458488e111722404421891a96132c242348a07156a210c5af4b4996de11a44924a858d262a1453b8b9915922da4142861b209d2a163708a851086409a542c46715791c865b98ad3171a2ebc3908b488aa306c40db85510d4a38745424c179f52293415382d10696030415481a3182e2ef47608bbd158a34ec0758b7909ca2dda60bc2a9036206dc1a2831e949b1fec28b82a9054e0b443fd80c11d46068c75a890d0022155c60b8633149a00d402183da949b0c0c5264ec19976351c7968c811a613ae65b38b73171a108475c4c1794022ef42258331182e34ec5b38e691829305e5338c16977b3f0c5de8fbc9d732a045d68ad3174e186c14288309d6b1e841a284469d5b18a4315896a9d470bc47ca40c189420ecc25b84b905e203026d7cbf50cc90d4e1bd835319191cb61c78dae82cb3d8c0b2872c9d3f08546d543079776288c6448ba7163a2b6c544817504c20c1a744c0cb047e2e72743cae3019624e47918b9c9d0b0ba41728aa68a5b33842964b919722242a6f4caf31bd2242a6edd0010a7d33162158f5b1fa63f9c4254cb78d361f9a171cde31a6a0b8c3df8d331bae376c3088665181a21d442d8cc5196d39fe314862b11bd34f60fb82b490f321e42be8d3c8ab7156c5b94e7189262b2225ec4bd1689380e5b3871d0c621bc43538e029cc72df45cc82871759380e7308e0320be2c72730cae5152a40d45cf4e039c063dc456d8a89047e2e4a727c4931b19085e10b86ce830b3ea42518341009a02c40c24d399a7227d2705cf31014920b6754824d1c151f7e3ef882c8ccb21ec3324dd390f6374c0b8827c9c973cc40264cb59f9632d2416cee31059391e2498a109c87128c7d64e1d857a31940764e19a0e638b270bc49916ad0c5e308831698cf10a4633844680833c040204e1195be2df45cc8a8f16ae11dc5134e0b8b623642701cadf173240d454745d7850a175a296cb6716a22b6c5dd8a89172614b487645f19e1221ec5a88bb915b62e4c644812b071e17c2644cc8917712de65a88bb915b62a245c98a2308ee2de254dc6290c562a6a38ac715192618ac4f4466b96a22b6c5448ba71726288c03b866a97c715d42b785c11f2923f61d183b9101d20960bf88fc8feb328432e8fc302fe378c077887b09ea32d43fa88249073224440387cd1072329443047f5994221ec3fa44638f02201c411883910fe218424c817108c529365268be30ae90abe5008be71cd22d445118ba7055e2eea2ccc599126131260bf8a231a462eec1308c489c0310d473f427d85c60c8a108c08d013209f41084dfb94822a244eb8a7710862a4a647c17f13ea29446478af291fb209447e4c8f9602335c03b8c8e9a73275c69c8a1a9bef2e447e1817f02e2053a6f5d027169137a65a48ab114be190c59a4d339a6627d45288af316022a9c4248b0b08ee2c9a412cfc31182242c412892899ef05fc7e18d3319ed23fe47f8b788feb18443fa4dd797862d7454a8b83145a2cf45cf847715c9331e6918dd697cf05fc3088d2317cd21ae435877a987730ec66384de98e71c3c6394de38c56189c5714cb596522c7465a8b2287cb05c41f24de197861a345dd4a7394e6196c1488e7e9bbf18441914ddb82e2375e5c98adb21c62a226e9cee91251370e0f283069a6b23ac49d88c111ae23f466289388423026404d878110461f3444888950b8e0842650cd351639029665084b50149159e2b381a099ef370c4fa466599ee19941914dd187b22e326e3c8fd1602119c58a4c15974e2de423389308e2b395c38a8c149b8b2b9449d8b29152a2e0c3218bb09b532b9449d8da91651370e5798cd7029d36fe4fa89e91182275c7918a109a6b34d45d34da9952a3c8c5cf4d7b849a33e62b8857309f20e82632c165026919960b888c08b1b16342c38b5c81ab34fc6e88de718ca367c6bd811501aa199467c4039848200e441e4da38b063f6a6c8cedf0c712d1e5d28589168d362619d83ee814b02943a1484581e621144254d81961222ca409c8130c7112261ba8442829b2a7c244814c909b183c3fb8ed71402176c36786ef0a021dcc23588648f8b2134234877c8f8738cc2e787c50b4e1f0a6abcfd319cf3d6c1cfc39f1095298636f872293bb3f4c67348cb8926232c2348a608d3740046e640bd8c5218ac34d80bd15851a6e3158629169e277454d869b157d08267b8840105b608247af4b2d965a3efa559c6290c562acc2328abe9aa329ec468c46b11a128ee6c58fdb0c2628ea6a4ca671a8e378c5008d8b165a21226a3c6290c56237c2348ab29a8310a414f80f101e60c42596c875208a2cf21eeccbb14ce214443d85830c42))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a407881f9002204c475181b9032a100c1d181a3111d0a9e1e58325078e0de20f5c2a7192107a60048145054a04b4098806f0f820ee40f483cd068200442ab839b03d6103c1be41e980de00240a282a5077204c43e08b7103d200442ab81eb07010ee638b880287371f043b841e9828a0024152806f01e200fc09681b10ef621ba060c8510826299c0f48c8113ca169c06084da866f097462341f983622e720bccc17164d05160bc8131001201bc0a28b6f03f2328469c858b1fba091213dc17f1e32247468b42459a7205fc434887b01de13d46f48825191e05c403b8cb083f301bc004813102f205145b78fd301e603c443d80e114ce157c2d8858f0a1e0e7c1818403072612fc0fc84090bd6095c122827b1f7e362c3158beb12ca2a7c0d389d884f7299c43d86210e521c9c39886ed0d261ad41858f191a462aec64e81750add091612289eb161a119457c424590f619120a2c2790486155c0a2811b1b8a34e47128b68828b05fc407887b01c20e6c27a8a0117f634c466981451b69090e13c8fd301e2090c0708de31452371469c824502d618ba122c0ef09ea33dc7e18dd304c22fd2121cfd3073e06c441041fd81c22a4c5a48b2682f305e4098806f1fba21ec07784f50a2e03846998dbf1fda37dc412417982620024037886902fe05e42ab8be718ee39fc45d83dd0bae3f946e9417980de05e48748811036221120bcc06f00120d1407880ef09ea07f42768e670b2240545f183b90e1104c60048245066e04b4152890d02f212cc41f813082f3002419b812d02f220fc60284b704da1e920bcc2450aae01bc0048337054a00fc0dc81950022089c752812d0942392c7b688691566168c1ed817920fa167c61c417989b2090c0bc827a8b3f24fc42d433785120914004806f01de16cc0088f6d0cca17ec2c784f501c20e9c5c88dbf1a6611dc60287dd1d0e097419b859e8ccb01bc2d98009048a128401f8c9910d209e42ab8e4b156613d483e8d49187116ce00482a4848b00240378245025a0a940d88b048593279c5128e9b13a9091633c800900de03bc27a80f90592165c79980e1172234cc23b8dbf1e0a3a1c12e859f048a42641a581e5010d0d2e661834b1c09167e7068cc906970e3c5bc42c989ea03bc14481fd84f203846f18fed10f62e446998dd708ee36fc1328cc917ea2de4248866481f316447b6400980de0d2c07c800903fa167c1648c2d06720e8a2b7c8b9142a281c4e78c3d13bd0b262c7865883fb3f7416882c905460854079856f03fa16361f888c108ee246c7ff846716fa2e0464e8a850dd515be07982d10546085416481fd0acf0fb444785339976069c26dc4db08d6119445a44db917211a450343ed87da11ac232889e87db266423488a283fb163c2d88f61060615bc2b8844105e207f401083a107da3bac2d94009801201bc168825105920a8c3fd8341094a21142218ea909b500261a5806f05a20a8c12882c900120854079880f0cb2168c1cf83030acd002603784f50696155c15180f910d221540048c390b1a07447ff825f034e29947758dd883a323fc498400980de03cc1a58a0109ea155c15180f914ce2b044f088511a8e188439486ed18a2069c43a8d31190214cc1988c9f1dd6396c04980c903a20de455483250012360264fc21507b60dfc0108c7898a328045de8ec095832804209c93f1a8e34c4209848f209504566c78d2b022a31424f0ca0113c23ef45608d308f6f2b7c55887b7154d32565d38175163903e607c82d1061e1f725bcc077167d230669d8b3916f103e672580f88aa324744a7897503ca34fa07cc06f06960b4416482a310d213d42ab821501e6128458281310042215455983db01f230e453289d713d228344608a1101f61542532cc95126223ac532891e992b32540d388fe992b34ac08c8c5091ff2e4c56d88ff0aa130e648e8995193e253a07cc331140203e44f085e5190103e653383311402216c6a380f894cb069c0958d6c81f3188439486ed14ca21d407c8b3890b7280442d4ab38e2e325472d485b8662351c532887516723fa461c434b80de0a8c1688ab3079a14741a290150696216c075893b172e30b46484cd98b4e06ba648cfc31a76375c64884e90b4e305c4eb8a1b035e280a648cd3b1c21305e12f85a70ba21c4438987030df63ac481b8a40972f26d423389a090b7299c42d8cd91902279449f86210b4e1cbc06086f70c8e40dc40689cd0802273a42dcc2d03d32b146988b3d10ea216c69281e900752ace0378ab305a111de69d847695670b24151821501e63db4582877b0b223aa40d0825184a20742529ca671566294a13ecbf504f9276e5cb85870b0a27341f189da88ef11dc4a74b9d8ef632425b9ca81175a37f45694b6f8b2e19625b4c9b5137a261c4ba8065215d2d7e0708a5116462ca481b8b2684fb03846f18a2904fa41dc683466b90f6145c0708ac5208e34cc7f2866b0f56184448d84770c621ad434544779356124c4d589c71342258c4ba847713292d265718b9d0aca2efa043cadf14822b245588ae303860e3c03b8ded010e32fa3d5c7ab129d175e5b38b0b163a261c4fa8a5116462c045538b29084218442eb4b2d96ce2cb458e898713ea2bcc30881a7043e097c5944b2d9fca046c5b3866b0c2205d413e45d7834e175a529c87b14022cb46c547ab93ae) (ReplayFast.packedGroup 6 0x178474180250b2a1964022855701d218d42468f371eda183c533804b037e080c0f541bf94ce0fb40fc81bf018e04ac6b98d0f0386278a063cacd156a23840e184e680df02041478d5701020a0c0048e830b2a3db40378b6701423a1406080c701f2184410c8a6d14ee2a3c210828709c61b5a10cc0a11fca089c095821904ea2c0210cc12b084212a423941318142258c12289aa81f32e4c4de8bb51512159458e40c79d0a028456f89751482086c55340c184322b4a037c0810c1600242ca8f6d009601bc0f580c7026207ac3158a670c1e188423287291b6603043448ea1091e08fc374858915cd031e07c80c702561194172827512f1031e2328996813b11944b4406f94ce01bc04e87f3018d01be533806f12b1020600485950cb20202121c2d10297367415281ad125902060048e830b2a3db42ac808116ce028460a8611028e00940228f3704a2155c5b5876703aa058c1ec802b058629b2015c3d9048a0a1430883d91fca0b9409586cf0e721c8c377866f0db619dc1438e6305b6213c59a868509c637248738f91035e052c19984250055058e5c689b515022eb42ad812b02c5075655e8ad308ce23aa0a3c61116ce00240ea8219048629b453b8a51084212a409581470b12160c52f8e211529090e0508e850432089c308812b04ea2c8c1218b0084eb05d434e424f82ea335a122c61113862684121c4e31031089e1428b99161626ac10dc1c302ea0aca10ccb15171a26d40958b7283ab2b7c4ba8a41154e2b4c0e1817505a205fc1528c991b2502060048e830b2a3db43078a67009602040128635008a3cdc24681d503f228cc101d04b04063f020fcca6308d223320eac48d1e6e299c3078f6d03aa188439481eb03f2080e36a90e10f2a0a1c2c48b3283f343845e6879483d711ac23288dc83d3162485e41d5891a2144615872921c2310a0dfcabf17160b943158d528103299c2ca8f6d01021fcc063813188d6119446440f988ca255a063ca6f0c52124c6c585890b06295c7108a7e8103299c040809d0c421ca4344846b08ca2374060823f11dd03061f18b62813b299c3078c430c560a1404e80c1161e2bdc27181c308421814289864908a20ada060c2e10c421ca40958c82813b0f8c5c3408180de11944bc8db30c9901be30789a312da26644d78f250c521084446404b80123a0c2ca8f6d197501162d8801185e20bcc2048f1e80130024037804b025a02040088045013902860508a6d0c322a3a050c61b0c3a2df204ecfdd05ae12141cd816b012602440634045851e18242a5824f0e6e155c153401180120a3c00880f9040601bc060804b025a182c2f082911f4e127432c8c5b0216011463e85a3053e13d41d1839d06d60bcc13a8757018a1e8c4a7891d043100460608081002201bc2c640118096002414786b915d201bc2a5855701820204096860b0bc202743b88b7100220a8405081448183012c00480c1025a316c61640f9809604b4037800901cb0a3c7d3849d073e32a2060c0c1010201bc2b340c78f8240ca060c04b00120a3c35c8ae900de152c5008557010204b430585e1082602745b8877100220a84050cddd018e387a04ec009009604b462d860b053e111a040c04b025a0024305828f1b090046148860b055614e40088ecf0ce9012e004860b0bc201bc040809d00963f7414782030c16028424f816b21560b5a050c0e1060e184465a85571bc6411c43d8fe5149a1eac7018eb90e72069c36d8975050e2682025c0810bf60024025806f013a03842eb855704f20a3c101860b0bc20b4405080ef0542387c43485511d0d02760408009051e182435f824f00e60b5a040c06f001202040608f09013a039477d80e10522182c24e8c7d18d60a7c12240e5813a0204037866a813b020406080e11f86378c0378f0910f60c1c098831706621fd404e40c18012182c14886090182199c039828f19cd030604080090a9601bc500887b14a63f0c5968eb8810301bc004804b010203844608d3308ee1eac0fe825d034e086c3db408185a201bc004854b0aae09e414786b90c16178463782a109ea03cc70f820d0f0a3082037c00905220a3c037812d193606fc0ea81b70e120bc417980c10cf2301c5b29033012a02041c840c1818203e40f481d51e2e0024037812d053a039417982f105221c24150828f037e326c30587c10b8e2dc431c84c503d618cc2888c7d064a0de20f5c6090c6a145423c832f06de2f2c49d83b0818303e4004806f025a326c0f481d505420a4414781bf13fe027406041e983aa010400441d580120a44037828f025a06fc304860b03a905165cb88ac81f30024148806f051e04b40df87ea80df002403780f9054206dc0028e6716c903e62ce86091e8901be004806f01f2051430481c081f3002407c804185420a7402040f980de002407c80e10c1205142cb851b06763f4c41c41458c1604c424e90ab0676027414f82428263038423b81eb03f903e6148828f0c12182c80a83490a6901be0048291009601bc15080f901c220e438484a1213d01be004804b051e182c03780e110723612037ce6706764052004c1e91fba07a40a2800900de0a94113803f025a04c40788ea303f200440dc819508060e8c1d3837d07e2305448d8fff08ce2cd455e8b8103ca0d2a1dccdfb0e0a32721bec009028a0a94096806f007e)) (q (ReplayFast.packedGroup 6 0x16542de8dcd1e1e3ccc09e82be801700140048e83021a0384005811b823606b47e98c2d164a3d6a08dc6591fa610ac79b8f5b11fa0e8c14f82c104de0daa005c10d199a3cdc005860f023612342f68fbd195a3a6430b8c2b050a1ca439386ed07d1046e08d82e5025b07ac621411b958a34c2086c4f30b2a358c2de8f0f0ae207d412587e70a8a0da41ad8c2d10963ea4729400b894239047b6859501c212c456283d500160b946538f6d0b2a038425083d50af2390430786e90e5230ac06587d90fa61f943eb4107895633d42a4824b0ad503962de84f3040501362a68f48805328b45728bc316522e7c0f2812b04ba35d2002c009000a10442da8ce502da00a4178854d033100a60a38005001233943bb841102da400417f80a7048e00a42628fa705a2043413d854d1c3d00a60028009082205b417f8093082d00160a380291bc634ec0048a29000a0134180812d0396086c60a8fe5028a3ffc04784e5034e2dda026c0050052051c13c82d102fe371469c8d35009a097c6148da0809b26d44b189751342190c4c34005801212840988029028e001402640c78b4a1714054889511221f34411906310fd01366a6804d05c5001600484eb000a18e42a48dda800b16940a380291d52353463280c704f20b440028a291bc603948678e4719261ac484440e59a7603944fa82651b5d001669d8dd71b5203bc00240e584be17445fa8faa818f09e44a789c712ea01944d581e5025635d2014c009020e03940df8009020e03942de80c709e6051c014811a81cb16f4063847f09e60392014c5bd09e61a6c65b82790a8a0d6c1b4835f06de30b479e86b9032200a208dc11b1a76253c4e489bd136a25d44d08611092e18ac38e87230d8e1b4c14389ab08561f84133899505220efc1c28666828f00240aa80e1025a051c2da854d05e60c320a3c009028e0554070812d0396086410d8cbb158a089c12186210e52136c4658840848718546974227958a32ec50f861709b60bac8298cad1b15086e32c8f5b101e168c07983970ec6331210cc009028e0fb20b5c16b05ae33120e5c54903960d141c5900f0c6619040d88a5a82ab00240a384f30b7a11fc063815501cb18e417980e5098a080e1af83f70bce1512072c0e504cd07f64d6846b114907e6235889882ab00240aa81bf905a16ba0aac0090b7a13cc34d8545196e051c13c835b06d20d7c1b78c2d1e7a1ae40c8802907d9051e250810701c204c609683d4820f041c2de847f09420f52083cdcd097216f434784f30d360bfc2a2824d06b62cba063c5910715028627284e9136d02766158f3b206d01265588b5715e6159459f402b84ca4062004c02b00123a0c024809d16fe166c7ee8f6d093a02840128271002230542d2865d018e041c0988a6d151e2a4c52f8a7719be40e2098c1070262051c0d281550db2398a0a3c93908ce2e02098cbaf034a2eb2083cadf1482069457140c7936a04c44ba40a1801202745bf849d091a166c7b68fdd009202840158de31d063a1406080c703fa3afc07c8611028e13941418107043229b47038a76820f2b7c5208abd159210841c340f981f22b6a063c975026226f204ec02b009200247418557013a031c1808f3704a2219c0a28107037e29b4540846711ad06fe047893b037e2df42338bac837f138c0e18d370ab6224c2d381af186104ee56f8ae315a62b9455884e319b1041e5dc8bbb174e2ed4544813b16a1031e74188790142031c08381bf151e29045408a93152a29442d38497040506fe08386111d0a21e46f181bf03f23f0c7f28fd302d60b5c12141f98c2221e437486cf0d2a1ab437c86ef16be148425e41bf9bc62b7c57190c715ca298481b4107820e2b6a063c9b512c625d44d089870c8622b204ec0091d06027401281be813b00247208e830aae012401588791bc6027406381070c2207e40658a8f152a297c52885a70932080e13289f683f30b444338d4f1126073c6fc81c31c2e07420e7c1cf19323f120e8c1c320ee2c8a083cbb917762ed40838a88818f3a1443c8de315be29045718adb15ca2ac481b86110932298204ec879138e270c4ba89a1137a27244ca84e50b4e40e425889aa80930024741802b0c1e038453380251e6e06fc128804916fe166c6db8271091a2b1462b88670022169404e83ed1976074406381f90afe0554172871c83f311ac46940c794de29f453180c714ad074630786210e521cbc37b815520f6221c5ec8b94834b13941db86a2818f3b24245409d813a31c40f58abf159e23845668ab5102a2aaa04ec09d12d90126004802b01c23a0c01281bf04a23cdc533860f18fe155c4338049018e32ec1f681d10ca617b46928c2b09ca3e84394872f1c8a404419887030dee06a40d283191e3a40dc5cd8499084618ea0e8ca671e6e31fc063862b0891031e433825103d607e4063896c837f3cdc7b684a10b360a4c61d82f30aae03cc5828ab300420a3c0d6814b037e08b40f686cd1c3242d20dfc2690626058e36684de82172e648738b9e81d306d41a1901481032bcc83b899480df16242c18a5c809716242c181e907c62d52015c0090b2a15647b68e830102182c14182910bc201bc01286351e6e1964085848d01d201142ab804b16ce02843df81d116d607540b1802b07b229b4547842105ca20c2025c08105220024037810b0c16) (ReplayFast.packedGroup 6 0x194029895d12a2184c172808e80a7019430b805305ca41fa029c54300a607e4047c5430e8d014e02989a2810310a47a38b5910be03c46a08c5b046e2ae2025c007000a012c0c480250011012e00c8008806310c425d8bf704aa171c15c83f9038d00262148f5101e603c47098686800f0014004808f1c6e001c074804b01c2378c43c8b29177618447748e431761001e0478009000a001c0408b28800f023c71b8009000a001c02580e11bc621e45dd86111dd20d9c5d84007811e38dc00480050062038454a8ae5000e2ec413a8123025621745cf403189d616f434d8cf500621512047c08f000a0024074804b014a3a1408d8b27163a2bcc24c838c8237001400480a501d20d9c02590b91d0a046c3088cc682373a146f18c271f861b3c094852d0dde139428181a31d3d03a6004858100090296004800501030384025c4f30b7a1a6c2b0403186c616f44144009800a00c4742800917822a5457289c91652070c30d8dfd050a04ac5cf81651a0e0aca024c62d1fc900260028ed700123a0c018804915e6161424c8a511646186c4c381c3154e18ac7428005163a138c8708b7708521be40d1852b042a0d44779404980620024002804b1d0609947428c270092290452f8a890c5612643088f5f08020d9c540404984ca0d9c85c8fc3184e3a140608b6701f2012420090a8809700c40028963132a046c24c89750c563a144de861121da19dc31681468063001476b80810062001408d8e3706ce194c052804b151a297454386130d51012e30b8fdb0c423ebc02540a58c5a2d3a025d0d51d36012c5d94081806238dc0708005130a25cc4b080811c163cfc4d990e51351020601889730c5625844e08e370236264c4dd849903d23aaa018c0051dae03a404080070012001408d8557014a3efc0708595085218b42f08a9b02622a5c6708dbb0fe6100430b8ce91966095c79681a30062317a098c0a50c1e1b3c3958c2b1e4a292a074c0051dae03a208dc33f001103a60408265000e183c0048005085218b42f0833f0236155c07481310fe606ec005c00b146904c63078c2b0e5641d4086c6290c562fc40e18ac281d316142c190d316960f8c52c4081800e0384004808112a625f44b284970c560b94086897701d2368c4bf410d8b0a3f6a040c00701c2002404080e90aae0b440bf8f191b690206003810d0b0a150c174860f000a18b4040862b1fb61b3c7f0895c821b0ba44c6864d12a902962c2858315d901962c290bc8013001400480a501c201945168a9515ca27245948d07178609746e14065800a002405280e1145201940868b2302f227d2086c00500120294070806504f2099431682d11fca09f2004c08f000e0024002862d00822cb4060406584f2253c4da897500ca261c2c3849702ea35ac0c08be08013001476b800700120434307887b0ca604c40aa86af0d9e18ac56889e70d162a920aac60f0e561a5c79282c917562b7419b8b20826300140208a00821b21ec4c289b30c9a2582004c0052172023c0038009017a21ec002811b13b60104086411b807630341f18e98821b183c367872b1856032e6c585f70c2608d45bb81a713a5002600290b9000e0024047854280130024047ced70009002643d800700120014020860f0b0e020431586310d4e1b3c377808f12a626044be8bc712ee25fc1428208811f183c2c386e90e2238cc7ed895908022552020c42909da399c6c4860d00824052040ce9912d6002e3148a3a801321ec4a0893d0c9a2522003c367000b00240028007082216d45bf816d00160bfc3de80108017166c049826b049a2adc11883d30bd5001e003800b000a0024086808102363a12040c00500120434003811b001600147418009021a21e46f180cb010218440478bb11dd22ca2047c0090016032c0038fd3011e05ac7e1408f8012001400580cb000e04347418de310f2020430881310fa21a32040ce831941001e065800b000e0b940ea400780160024002810d1d0621e40658007182a02041808f37011e05546f5890a82ab37441c78b671fca04ac30887230f361b4c2d2902908e902067418c150c2221e45b38fe50c621c8c35386d31cc23cdc040413182522c9a040c6111fca05540408fe5025204c40958e3d05b214ea098d077135504a683b89c6800f002c0048005021a3a0c43c8b6701963f941038975157a2b8c4028ac915b610840038f371561032e00580090942032c74281cb100e0f52065c009000a002c72081311d0612840d481bf033242c41038129019622545cf8a9517060ecc09584210fdd032e0028e410352066406541cb8012001472081a918ca12841ea886710a61fb43508861089e1e020aac19902aa29420dfc19918ca3e241d28bb915b62e4c5a8887f02560e3c5ed83d50a5906a6215856908c1066624c8493167d0556142861101022c045938b0b0c3a1394095842103cd032e3088009000a04c4720815514da032c53b87e514bd055600480050262378c30886cf0dde1c8c250828502aa0f5444888530c3a0fa20aac2850c22378c0aa861d134241dc58041559bc6184431886a70d9e1bbc39184a102aa0fa438a41558c222c9c58584e50cc610845804147930e08fc4d541299bc642c44ba8abd15c620145648e7115621084003c38f0c221c8c816868d1d861b840d483330252001a098ce4109e6))) (q (q (ReplayFast.packedGroup 6 0x2844c389bd05d215f45bb40a584ca0ba45a24079864a0292007c00500f2003c0658357019b0a346308d9d01e2356a065c005011f0b4484a400f80f20014146800f056a023c71f80c1a0860012047c0050182410a007c079000a3d4c00280c1011e0644629800f013b0a3404e8fde801f16f40078e5316da18cc78740c1800a0a3427581b10c1a03042de810681833f7c0ff8e38816b09fc55b40a587fa15ca04ec1ff0f95023e14682df19821f2a043caf3164e0e3c5854079800a0a341689095056a021c04781f701c239bc110822503de088c0da8b7f040e0644434803f18c2052c2208b050d4a0c9c0bf827b05f210242dc85eb1cea169403c905119ae32540b88abb034a235a047c005051a0b447379095056a0644686803f18a613b42d884d519e9021e00282d1212a21a414682b5039e39bc04381b503ee08842ab8c7f01c206647fd8bf91c1e353c6fc891d112607447fb4087800a0b44737828d212a0ad40c8803f18a6343427687a10c1902067328efc80cb17042df80a8809724ec49c404992ea253c40e89c703ca3822022cdcd01ca0962012cb470b0a2d02005c639201a14f40b68c3e80130b8434e400783d201944dd4005800e0014005862d0011002e04b80990f7a0bfa004c007000a16b400484110b6a130c00582d1199d004e0d3902c80233a145538ee915a5002e136854d0b6e312a004c007000a319421483670bc2002c0048ed7002629a4029801101820d4402280491a7600940258081151e297c54483b913ad02060258f09158a02040438a031456289c0528a10810f069c04384e503ca02145ab8b99025630ba042c61b0386021464e408798122efa040cb51176a2e4c5dc8c8903860e3c6f2404b903a26ac4e3804b129d00965588adf12ea29045648ae315b600944f44045885229a41b380450c1e3c245628c6505ca020424b87230dc2021c0fe846b112e22a444e884311410206040808f013a02d2060c1971c023bca05aca5714de29f468489ce813b0b94142809d142a27e421b8a0e814b070c1c78b08813b069c04e81e519e2221204eca8b17523c6c7b78c9c811f2d045c28a1317460e3c09583731af1021e04385ed0195021e30b8d8b00760ebc59c4081931a268c4d88d091291012e09587fe80231f1c0048429002208cc4368e13035a18347008023065205a2022ca69008a11ac45788e31132230c82988e6808b2b344b68aab157e2b2c51b89df159e009603b838f0386069c65f8f171b95004e02285168017001c7ee800506ce05fc16884290bc2001c632825b01c22b145348e850182002c00980f90cba00940254053833a423a025caa715622b2457181750e59004e009879f0a123622005c0e101823a1456282d118ca3fb4005802582fe093c6b28be502563ba4585400b81c22a9c4f4897504ba021a003c0051dae0014003800b0b86012c1b384291fae3b1463a8c4b1b563a7c1b08e271a02129c261902101ea3f4463f8ac50c66123400e81a3121a35dc198908f0eea08c42708ab700ea303c05f802501d6014c5ae8bbb07822e7a029c05301020b945bb4081974e2d445c98931080205cc1c78dbc80a72b4c55883c315b500965628c7f004a014c7dd847d150d014e568846b11d100965628c7f004a3eec30782e51b162ddc2fc801514e1009601287010c2e28dc23588c2804b238c2358aca8017002c0258557000a10a431685e118ca00945e08b9f152a2b946b089c8804b001c002862d18ca002c5b384290bc2012c3df802500a63f0c2ab8081011e02745478a5f15122a0453b82e50256100430884e31ebe35cc0e98b76813b155c04e8b99126a2eb40b9812b1b060c3c6b3409d850a3f0c2ab844d0c36070c6b98bef0f7e0b94093812502562e3459f8b93123e100408580b502e6395c7458319084e16a436e84ac811f2b7c5208ad315622b6c47581c302e6100409d8dff1b36083c066408198ca25d44ca89b5135622b40b984010256359c6c3815f0e65002e00280070096155c005405996aa16245d940538e4a12d412a82f30d9a32f426e815d0ed1002e3078367085218b40058653011e02040298a8d147e20ec792405394d2319402985e1013a01645d5846b126501662f081c300b235cc539882708be0d443d6409d95c22b745578ac7071e2f42040c3670c5a3194005808f00a610a42f08025041e02040868d411e9e0cc462d83470c1a0aa42708303034603b407a90d1013a03a4546409d8c2e02745aa8bff1765027614281c31ae60adc41386950dda2202047cb4708d61cd2029c9b308d622aa005c62d08520d9c04780a500a602746a885ed19be04a4172800a825328f451a8a371462169c1c784010ed902765628617013a00ec6c582e50237046c566409d98561c9c34985e10386016404e8a7308be0d4474d87ad15ad02961b3862d011e00941078053010202940868d411e9e0cc46a880e98c1e3c942f2872914722f64538400b8c1e03a4005862b0dd21ca479288d0821b10a46338b7101e603c4836844107062ae41ac8ece81d329bc53d8629078902960128081091a18b463284290bc2183c615810d0e521cac36780a50f2a03a408dc46b11c903a60e180591ae635040a08cfe814b1bb421485e10c1e1e541b38acb159a220402c83311a823d3a040c6350b2a0202047c5850b061cd42358b4080a7) (ReplayFast.packedGroup 6 0x1d943bc8e4d0ed500de2a48029800603cc2508ab3000a0bbc17e90c9096e0a2c81780290aae00dc21f837e806f3a8427a855709420014177827901e603c4145860d1ed638bc01b8e2d1eda0f3c66e84fb06060834843803581da0f9a014c679000a128417782fd219212dc145902f000603c41448029087e10b409e80191d520bec4ff815b0942432443d835307fe134c36682110f66183c3e2903b0f8621d47d54029868a3daa00cce670e12405200ac20d01760f9a005c019003613f2001c00505ea3ea401e8607000a000c74b800b057600a2005c0050fb60054145800b1eae01ec01e8003016a31fc15481ad0366068c215842f1ab62b14036808d0132176c13f887708960cc401a8e851cd221fa01accbb10a204b41728e6a802b0014145800b007a000c30387db05120bf46328055055206b40d9842f1ab612847b6806d011a112c114817b191a22241b8808b002a1df43a882650ec100a62da854d0a7d002e0018029007a181c215800b000a000c01482fd0b6a104417d87db09423a5c047804c805300143ed827900f600f400180b5006a3c2443d842b085e04dc07c817f17ae068c78b80cb00ee02247e183f10052371c1f286111891022665d8125092e240201ac82b000600f400287db085600d417d84110b2e05b406f4035807a0d34044842b085e04dc21680050fb620ac0bf807b000602d413c8bd70e121ecc06580770a92097405540159a0a332c09f8d7c800700f403d80050516000c7ab82a9002a06b40d98607000a0a2c216842b085e1a9463c8e6d011a025c2628e5b006a100c5bf8caf0c7210ec57a40358aae107471140158006001401e860705fa015414582a9035a06cc7ab87db085a10bc25086a51eda39b42258b7f0456023404c8229006e155c0bd85ff0116050c3a84003802a000c00287db10f600f4303807b085600d42018ac51e12003c0d18bbd019601dc09283f10be2184448d84671e4e2c02092ccbb120211ac8168914817b06843524035807a10ac2168015000a1f6c001828b0aae003c0d18035066202f201ac3db006a027205eca01177a21ec05e8b67055d02f643d8cbb017a39ac4284087841a01de26d8ffe802b00f430380050516099c001803d0c0e070401e842f00f610b45f9834d000a0a2c15481b10e1239b404b80992065000e0028289007a03e4788908d00f6181c17e8055024a1f6c43d841f0942000c864844b094e0cc40938f09001e068c7a580370c6e05bc00a819907e204bc03c85070dd61bcc37a86d30d921a440948f1500ee20740de8086825f288c5dc8b5119121d1403b8c02802b2b1400a85070dd61bd437886d30d6a1cbc797830501a722dc4788a990fc62bf200acb39142e034c307801516c104a65158a1119462832093c4a10eb203e2092c2fd0512181c3ed84550aea15dc3198637219103e64158005007a181c17e807b0fb61284864813d19d6168c7b640cd8fbe1372005c5b50a9a002a05acdcd027a1ed203cca0316ae2d6c4ca8af30a4e2ac201eced1019a001403d8079001e0a2c1408fe70fb63a5c7ad8c6f088e11140218633037203e4086852f0b8a14dc2da803d070202d4067823081bf041c2628277013616e203cc005001e399463780cd0516183403d87db1eb6111c2228321008618cc27e81b900f2043406f8557007a0e040748230821b0d9473c823082171ab40734107812239da07cc6391c3a0bf473684c481d32dec6bf40df89f216c44098ee681bb05fc78c8d9b1b3e071431e818c819b0014145860d01431f6c050409d9cb60254064809c8143111c2869082813b40bc1bc408fa136322c38c84de80073fe400184de806f00dc72e888880f7001417a800505160aa40c8908f00f6001414582a90366064403886a500f6001414582a903663a5c038860d06063d6c70e407b800a0bd4612800f800a1f6c8414005800a003c03d84bb05da10c4146860d05a2425439f8e5e80f70014146807b05da0ad4047407b81d2001406e81ef03e607dc007828d18c21cfc04e82f90b5a166c13980a905da01ec16887991cde06d4050853108f502865518080813b001407480dd03e607dc06f82ed05a203847378fe5034606d411080cd02fe155c70780a1013a36d2074c00501f2425206ec005051a318407482ed05be0b447379095056a0374215823681d3003c00280e901f30bb416840e9851a31847379095007e06443cc8c530c1a08dc2768b8881cb3d0c70040df86ce003e00282ed001d032e1f68144818318fc62c81d318d102964558401113902864e386270141012e1748ee8801f03a4060800f000a0a34630804b01be052c19e8c2c809703a4007849d16fe032c06081ad01ca0384052800501f24254066817f0aae36d4614804a81f3003c06080df85463d6a065c00518c203a406081b3001e06b406f828d0966126c631848300460e7406540ed84f22022072c0a5001e001414680e91e861654097821301d606cc07240eb80723d4a074c00f014a3e9c06040e5800a0a346308415060612042ba40a5800a0a34630800f0182192c0db81b5014a39ec097868681971ebc3a640a5801e164432c409d814a335a007c0050196003c630809d06ae211204ec0e5000a0a3406582b501d202740c8904281d30014168883481cb0014065800f1d060a3415a904303221fec68640a1938e)) (q (ReplayFast.packedGroup 6 0x13e1b2837707ad013625a83f30199010601a800505de21ec008800305160fbc316842906ce03c407990e9152213c4277832d158a014c0bf802304221ecc2ed860f06462f146c54035800a0bbc008800305161804020855704f203c407987a900e201b4046820d1cb600d2020c0410005010e011804d02a500de04680368023000c002828b07de18b421480111eae0aa40ca804d00863d3c19087490f16202c0404043800a010c001404da1ae0bf409a404385160aa46ce8f57085218b41f787db1e9e0c840408c6521ae1ea40468099006f09fc75940118006001414583ef001e065400881b90033010c7a74011800610a4002828b01420fba001c00505ea000c002801900220a8c01f82fb051603c47ee908b005e3e6c0c782fd11fa104432b8e6d098a12842a38b7f0371004600c8fdd000a0a2c75780050516000c00c802f11fa2b1442a86fd006e013443d80cb00ee1474784804f1f8617c40088720809f14cc044404d81e62dfc2cd822f087a014a008c61110f605fc774801113ea261c66b8b0b034e04ac6ae4045817a183201bc00301e20014145908b003200bc47e88550dfa0bec17e8f111eda128404183a50af2165c2cd84f5040200dc2ec808f0fba05bc02283f1022228ac501894f1422019c4f4404590f6011443d8ac51b1617e402740378e2e1f72017c0f301e21ee42c783030efd006600c8f37000a0a2c00180370cae006401480f301e200bc0d182a3035a422c4968061011a025c6b1810905de05ec3f48dc10eca1dcc0808778805f00141458003006e195c00c802901e603c407786fd007a1e34365841b0856072484b90eb03c631fc026807504ae015469190510c2200bc0ea8fc30376371a02acac500aa183c09682e500f606ec3598ee91fb101d600286fd009a0a2c00180370cae03cc0788019007a1e3421586cb083607248758029212e078c03a8e5b020e18e42d280ef0196021c6919051005e3a147e185f4810f2b1463f808700ab3a147e180551b8d021e3078851025a0b9403d832304ca3ba40878f8280f7183c73e8d8d116d01d60bf8ac518fe032c5958d2320a2184403a802f1d0a3f0c5e78dc6805f04b4172802f1cfa22dc44588f0805f05c40ba802e80eb2144683404d800a0a2c00180370cae03cc07880190dfa00f43c6842b0d96106c0e490eb005231fc84b81ed087a107c07782fd1f12432405484a70832137c0b7804f03320132033c12b071e313c6b8404d9d0a015458e8aa7009a2c2a027cdad0c1e2b140228d8b06461c8c30a86d301a501161698f2b109100f6038806d011a0264862403780323cdc0018019005203c4002828b007a013c002828b00060064014803d0c1a00dc2ab80f301e21bf477c806700a608bc17d82bb008a01d435d8d7f16a501d605d80ca80cf16541818071045d013e151908b01fe3e6c0518082808b0d94775822c806f000c00c80290aae03cc078800505160bf42508f6d0212165417782fb007a432461d8ab301fe014c25b82a31c5a35fc116402981e603c4002828b10d6019c3ce4019800603cc002828b00320114750860700520a8c42c4029800a0a2c00180370cae00a40228cc5009e3aa400c8ea10c0e0bbc0bf827901e603c484b884b1cda01b404680971cb6042426286391df2169415d80cb00ee031c595811119761f1482890630ec1013e0018029003200dc0228ea1087e181c002828b0cae331425282ef02fe09e443d80f301e216f42c9831d17aa0e4c2a081e319de0db41b783df00ea19ec08480cb00ee2cac69186110b16069c10e8d590d2239fc0178631091e0f62022c0050516000c01b8657003200a4177807b0c0e10ac21f80451d52013c0e490970546211a027c87b10963454027407b806e0064014800505de21ec00180f301e20a2c306879109e63f4c2ed804f9072049429980ca806f006400282ef005209e400180f30aae00f47178ea1006d00f62ab80f3000a0a2c216843f013a0f6a01bc4f519ba021a00cc00505de00a40bf800301e20a2c01e80370cae401c275842b087e006402782a30e12211c04b806102121fa43b287550ef21dac652875c809f000c0788005051600f401b9007087e13ac2a48518807b31b4874881119a900de00180f301e20014145803713ba23f201bc00301e2001414580370c1a10b401e82a30e120c54423403d800603c4002828b006e1834216843f003227fc562802905de21ec7548ef9057606844258d150f6620e43f8885104ca0fb201bc0050052000c07980f1051613c4277877b18f239b40468e5b083a0d141bd4029800603cc0c2803700521284144803d08de419a01ec00500060a2c17e80f1021200a401b803d087e181c07984a120ce0014144828b0006195c17782fd219212dc1d084f51566319407787b50bce16f46298d1d09be05bc027808b13ea2c745798987154e01ec585408b8332280443d805480f7069c268405596ce0c8c3088b930d662b6a027ca0110f6351c02a884911e2362c05c804f0c2a046447740558c1e0c8c59e82d3208a21d2026c6111be100f6250860d09e6419a01bc0050516000c014865709420a2407980f1200e10fc00c8037016216746f94037800603c4002828b0052195c1449007087e006420f80f309422acc17782fd2192129c084887b006e403c1518709011a20e40bd860f1676) (ReplayFast.packedGroup 6 0x12547d840ed9d020ab40768159136503b6740862320aa26a43148fef1376001c308804a801f100400740498c6e05b47be85e8804b01240124079813601e202ac28d18c201543614089806e001456980af1d0225b44198088815f3a74001408991c202bc5688a9d04ca28dc55a80fb159a070c1288867011234b2057cfef15963a0454e82e915a225b413286110b06188c82a8abf1d323dda01ac8b1015e00d412b8c1311d903a627181c30a56114c15840df8c623d7c35a83ff0c060c2a06ed07b1ede220206ac2e90d19034e7908f9081a3169c1328438819f046461b40399ea600d401c409d802e007414b405d80ba194404e40cd800a24a2065c005115903267ba8c9c818f20cc00140c384be069c40f40ad815a3272053c0a7202d030646688c70802235205ec2dd013d02ee08c812105623a3418440b9851a0fbc214905509da14240cf8446816b1894001407b80f62c6c4bf825f13e102c64bf8177135902ae55d8173161d029e0b981711625028e2c182168143024c04882fe813b0f841d6870a8137026c04e88b080ff01fc05080a303a603042298c1c814731342298c1a814318fc0ec81d710e1027e66d809f0226047460c409f99b6436c608409d84ca097445f409b84be097447d4099864e2ff203fc07f08a6349c09c8c1e812f0dec26b83fb205d023e233899e811714a448740899efa021e123809104fd02160538eba8107256407d899880ff03046ea407d887e0dea03dc07b04ba3a4203dc94b04c226ea03cc8ab112e098444d40779e5218e203ac6290f9d01ce250816280e318ac31388e680cf1264033406d89262282033c493166d018627f85050a0e138c2c1805880bf3adc22e40358b2607dc41e807f00fa00d4036829b19821d3403283950ae501560fd82b480830a64020404d88023af2024c583168d010e2718084808313ec826403f893a059a01ec28b032d00de74a8002806b13e41cc4031885a027a017c585065500a6308823c803718ac1aa4019935e270439d8990802b1c4439d40118c7e0304626400f892a3d7a005c37109ad001630f8003800a0bd400180050016003c17782c508523b12007c0030016003c2da8d6e801f000c005800f002a06d400881b3035a068c002828b20920fbc1b384e1003203bc151884b00e201b4039808d01323e94400817d05de09fc72d82310b42176c231860f1fae18dc00d8d551b82017c235879680371ce45bb866f0ffa215c4328e49102d006600280030516002c0078015036606b482487db00323d6c021401980e201b4046809904fe21dc7a34015801e002c0018005051638d42148e2f01e60062008c4f30b7a1582007c0050dfa002c001828b07de08e427b800f1b3a08546ad806d1d2600f2007c0050dfa000c1b3800b05160fbc27b84e1085208e40089049106e003c07880f3109639b40468fa52136396c00a854d1dae006a00ac06d0029006e046887b107210744268331214100460018005051638d4005c00b0006001414583ef0336421a005c003000a0a2c008801b05fa0bec2d6802905460b1c177810507de18b421483671fba065401783a5040a00c42cd81b509fa002c19382731b9e08c431b8e14806305fc0ca82a3007e08dc0dc84f5011a426c286850b1cb641f478c82950f1d00a6014801b0022000c21480f300a600c42cd8f37045d00c600286fd00060d9c0bf8029003610a402985ad0c5a0a2c1f78d4b09c2004417e82fb01de21ec0188ef91fba13d4784800b0152018412b8f73019e3adc01b8035104a30a402482cd022900d6784887b158a00d41988382806f00440028ef91d6e000c00d82fd05f616b4014828b07de00c400580a900c2033c7b982571fba3c2427a86fd10f60d9c0bf862d1a9603bc2f18635091a110401b88250be201e41da80b8806f3c2443d8ac5009a0154020803680c300a4002800305160fbc018800b00363f74784801109ea3be437e887b06ce05fc21480530b5a18b46a580ef1d6e01d4033887b158a018203ac2fd05f616b4054886311060dbc0684067904a30a40248da71b36074c6c74061841a21d402a404d8c1e18c46c586b50c26386a020c60f1e1221ec56286310e3a362c33886f10c26053406c8b1e806f183c43d8f190a8641fc3188d6b0ce22f1c43e40358c1e018402640318a3a006a014c0050006006c008828b0c021ee414583ef09f6212a00dc011000600141458031005200fc15181ad036a0b1c2ab82ef05f604141f7803509fa006c19383210852116c1bf837901920eea01ac037060500a60018ed7000a0a2c0088003085200d401880290aae014c1b386fd17ce05fc3168ac510aa0fbc27080f3040e11341568c7f065a08bc31984430662010412b8eeb01d20e041ae82490c7239cc06a80671d0a3f0c6f08c730b31019e5f3817f158a01840268ce11b82179461982d50235018601d85e51f790136728871d1b161bc43098501162d01060bf8207045a0d9461a80bb0126025478c80dd0b8e030a01ac0050dfa0044018803d1df2350400140318022000c002828b006200fc15182c7020a0fbc2148367069e38bc11b850b0a1a023404d8e5b083a0e0a018c0031dae004400282ef006a000c0268031008210a4029855717ce287c562827910f613d410688750dd21c4402a8a2d1456289c50d85a7090d01566c58613190d)))) (q (q (q (ReplayFast.packedGroup 6 0x219c311836906ea153c1288fef0c4a0b3c036817f013e001400c8061002a245c46a8037126501864958911119e00de0e18d1308a6365a00ac019002a068c001862306ea3a5400488670c4a0b3c0bf809f000a0dc41b483310a9e094403685830a0e1bb4388803d1f5200da01ecdb91b32310468d81d708a6174c29289128033000c31280150346188c1ba8e950012219c167817f013e0cc47f7806d014e348c04585830a0e1bac37686930dbe1c4400c40378b06141c37a86831c5203040e180dd0b9a076a00cc583000a000c311854f0c4a0b3c74a8037099a175413288f70032231201bc00500063a541e888cd0033186c07440158006188c1ba8e950012219c31282cf02fe027c00283690a9e094400a8b2b00fe022a00ac0031d2a002431282cf1ea601b404280871eb6206a004c0030c460da401e80090551002e0bf801d014e2caa004c0031fde188c1b4803d190a3a5421983310a9e094431282cf00da068c03a8c6508523ea47a3803707de020422f80670c66130427080f50016023c2d28009003a2d3c71b801500322abc51f8ad90b12037200cc06d00322a1c5d28b1b104e03fa00cc06d0c22018437586ef0d263a6c52e8a7500de1f5200acbb300b239a2004c067001201a404e8061002a1bb43888018813b256c4bf89ad134a04ac07f401580c2006c3768977002a25f2034c08912de25c413189668013019c004808921a601a404e80dd18ba0994517409d947206bc556406995862b54550862905d239aa004c06700d202ac04e80a500c22c5c5c7812b0011029637a86ed0d6a1c440528aef0e762c3a052c2e110e502765258a8304ca3172034c62b00d21fcc7358d23149229e452c82650b0a0132047cd7b1b2101a6315817f050a070c30d82b70d2a1a6437686810dee3e440ed83eb1a4633842e58bdd0dd1002e03381a3000a00bc6e08e7f00d23a3c67c85a5011e002c735892b119e06bc481408f91aa1adc499407580061894642803d1d2a0be463080750ff204cc0c9878280eb196c07180e5121901a60bf8005005e370473f80690a0a1bac3498e6b11aa3a6c4994069925601a4467400b80160f42038c071116205d445c407182e238ea024c049124501ae0b8817315d5016e08f81210232340c6d28ecd1a8500be001807500b6000c0178e8111d100be01780890512237c001875d1fde3a7447188e500d62374210861909420ecc2538e4b11b6393404788e680d700bc1b38088805f000c017805b8c223fbc471402f80ea01b4474806b11ce15ec038849700061b3c3778fef11c6016c457806b00e201b447488e70af6125c03a871d0c8e1c8c370868d1e6e236c01780af11c901d603a800280d7000c035807590663702035c0030c46000c035855311c501ae03688e9000618442c1854f11ca001403a809d1cfe003c132806a813b138c03688e90b06308c616838506621c1c1c4850080eb1fec46d406d9d02000a035c83311b101762508d1f19c5016e06c8004809323cc46681c301c224a4492876f124242ec03188b90092034449340498386147c12884e90b3601242d280dd07d6069437c86ff04ae17742ef87030d06077c6ff805d0ab901262cd863900b61554024405b80b62dfa031c25d034e02b202dc2f70c7205b431985550812094c2f7403981924222005c0cd119a20cc479800b05d2099477786ab01121abc33f86fb1c5640dc0d180391249002e41988f304ca17240e188b904f20b9c6f78eef1a8a022464e80b91241001602d88a500c600144568e81003a3a74453800b113a12947508fa91cb240fc44b8593041622a2031c49900da3d9444e405b9fde032a005c7510b92016c005889f1152018c451862321961e1c1b4833902b202743d440638b92016c44f85890756138c30880a500d6325c03186ef0b4a18e431280c709761f54450406b8b92016c44f800b11521d441988f4f1a821892005c05b113e00741d584e30b4e002c45180a500c61db4198838f01d9002e25086232196002c19884af0792228202dc0a90756138c30c844d003a1624308874b11461254052805b114218a421084a90c4a031c3878075001e03e472b8b7721ce036c19a80b704761b6c0c5870d01ae0544035405b89c61d3c24e842b185a3d6c1988c9700c61bcc2d285a90b561b9c31c86250c460af425380c7054612241b884cf0e1e2fb45e4805b17a503b661688a0818f0b3c174889a815300743a882890942189445083b30842129c23888a901523f3c44b82e7059e226a054c289114210843a884a10766129c23888a90c321134047c4a1076612e425384910c521624308851f1a521c7487380db0662191c1418385075a3dac0e685cf0132181c08385a50aee0dec12686cc806f0da45db401d803a00144e4803712c202a44c28ed701d9007600e89b3011e22aa054c0051066272201bc0051d2a272200ec003006e00747f78611137500de25187a7018e261401b896101ee18946b48e9d0f76102c25c817b018a12141a08096803b0a244d487a7018e261401b896101ee267c210861d13263a747f789c11376138c25083b3094e12dc25c851312e60a3417b81630d9a02a406280970662347c605801d0dd604cc36982df194607ec4e240f781ee03b204ec00d0139013e1ba804e820f00cc55941058b0a407a080c2e9029103fe172827481f3) (ReplayFast.packedGroup 6 0x1a4c36f86830e2219842dd880d118a095c47c81c30c363a6c0ee852b005e015c1a88f530cd2303c1bd400f919e23d413280308017002400080031d2a188c2a78fef0c4a0b3c03682790016068c151890d0cb6003c00b80270056097c01980370802041438887130dda19fc7c881db03c2070c00c88ce806f00dc47688c702ae240a01bc25f006e2bb40618a42806f05dc805909d0d5e1ec452c4033802e01b400186231d2a18941678fef0a9e0004004800b03460a8c486865b001e009c015825f053a280413c8033120a2bbc5a582e720163514356850312be1384133803a8067097c24a8401020a1c44389867f03c2006449588f705ce257a00cc0570032016a015c06d0006188c74a8625059e3fbc2a780010012002c0d182a3001e005c0138a01000a00ac4c0899104c20b9c0bb804c8057001403680030c463a5431282cf1fde153c00080090016068c151800f002e009c500802b00663e444bf898f01620b9c02640338dea1bb435a8711201616ec4bb402b801e005c00581a30012000c7f78625059e01b403d802b1f22125420086f30dda1b9c388873b0b4a18e42538f19099d009e013800508ce3d3c4a240279402009c4fd807b143a2744018ce2b0b761a0c38d4027804e27f445e89f3080209940bb8c7b1d79009e7c886f50dda1a0c38880310386076c01380788063273433089ca804f076c13284671e9e27b200bc00f00063a543128fef0016243432d82a3034600240368a010002188c2a782cf003a005c51289d5117e28842718f710386186c37586f50dbe1a0c83d852b03ba16941a880570c7202f41bd4017802e2c6c5278b2111f6070c021867d06a2015c1bd8019a04a027a00bc25d002e24bc5d98a870f92402a00bc2e704ba005c5aa8933092a402c4af86ac802f018c84e81c302ee2352007c00b0346000c7f7806d0c46153c31282cf1d2a005c0078ba514322eac53f81571625003e00186230c4a0b3c7f7854f0016068c00b800f04be009a007c0030c4618941678fef0a9e00240368a010016068c00b8e95121a196c151827904a200c40078a1501a6273a007c0030c4a0b3c74a800f161e0b9c6a28018801f327437a868303b6070c0078a46806329e44908ba1038633f40898d2c803318447c88503168617f410f401780da007400c89ad129225f44d78f91001f0b9c6a2400b80061894167806d04f2000474a86230a9e094400b8a0502fe002c75b8031001e00cc00280191e321032019c031001e000c74a86250002281475b806d059e188c2a7825104f2005c0bf8fef030624841e888f3007222e2018c0031d2a18940008a051d6e01b416786230a9e094413c8017001605fc0048fef1b6200c40c1809b120a23b445983bd120500c60bf80051e3200ac206400f80da000c31282cf1d2a188c2a7825104f2005c000800b140a3adc0778009185a019c27a817f1fde280400780051e323004206807b0c22053c4a09023128d003e0bf81831656026c48c8d2300e218440d38be9001d00ae4a1826112ed005e001862306de005c32a80331d4e02340498095003d009e13289ee803f000c312829f0002188c2a78e9500da30b4078801f14d640cc02a8310803f000c16782fe802f0004502400d82be0fd2004c00100063fbc31280091d6e196c14886c100063fbc311854f1d2a219c312865b052238042c984350c1a040c00f800d002e038c75b82cf1e861d7c3a18459004e0dec07e840f0eb6019486c40278b26013c2b6810c8013000c00480010c46013c7a08c2d0062129439b83a88013000c31282cf02fe0004311854f00da0024002809f053e30b476b87fb01320dec202825900ed00668098948802b033c689400980123b72009c6290e7900260018625059e05fc74a86230a9e09447f785f30b260024024809f0546060a004c5a10b26000c31282cf0be63a54311854f04a23fbc00482a31f5100260bf8b2b0306348c03890510996246400940018682000c74a862500123adc14f82a30c460dc41b483750662153c1288fef059e01b421f844102fe41b4306863509c2005400c80370056095c0598b2b007a30646898d111a32009c0238001030e193c69086730ac606ac10385a2807b020c08c8467188210044c4402b881a15e40018625059e3a540368279010a1654124803d0a0200fc0158ba10b4e2e8a015c06113722d3458c82e9080200aa030c5a708ce2dd201fcc450232348201ec6eb0dea1bb436f86b50e220c2401e85bb0ba22bbc2d38af0807b2c44523871f12f900de2bc817f1e32348c05581830a02095c13c86ed0b2a1c44505905080330054001862500123fbc14f84410c6a15e421f860d09c2188c1b48e9520da3adc15183750662153c12882cf00da001400c8d2301161844280807f0dda1bbc12b82790e22165402490510b76125c313907511d900660028015000618940048fef053e110431a8579087e1834270862306d23a5483682cf02fe3adc151837106ea0cc42a7825100da0184595850104ae09e437586ed0b2a1b7c3888049007a16ec0608e29206e241a00ac0030c4a00247f784410c6a10fc31183691d2a41b416782a301de0dd4198854f04a201b4053800b0ca6095c13c8085010e165403b84c5007e048c00a88fb125e035449b4015802a0c24356866d02010056589846715fd00260018e950012)) (q (ReplayFast.packedGroup 5 0x29c6ca400b801a000c31282cf1e32003400f861100020024005854300da000c7f780070c46153c31282cf001e2604616801312f6259472782e501de005c502401f8002000c7f78625059e3a546168013013a25ba007c611001d006631582e10645003e007840100020024006854300da000c7f78007185a004c1748ead0d3d005e616861103460a8c0d981ad01461fdc18f4013801600040018625051a31846ce8013054606b418f401380160a346ce8c6105ee0be40008c2d0012000c74a86230a9e094431282cf00da28146fa83570886183442586330652007c04a80850a45003e0008009001a150c03680031fde001c0028625059e263c4bb861102ee30b44c582e92045003600b8175002e003c00480031d2a188c2a782511fde1894167806d001a1cd448288c71206070c308817f17be012a006c01704ca003c004800100063fbc74a800d14b218442c18c2d0bda2954174801301cd0036007800b0012000400186230a9e3a54312806d08ce00340e1882f16622d647a78a6b1a820d6431982a301e203cc15c80770046115c117400d8002000c74a86230a9e094431282cf00320ddc1b2836f001a36646558d97005a365200cc01704ca000c74a86230a9e094431282cf00da005432f80bb18a9005600a8c371d6e047c6794017801e002400080031d2a188c2a782510c4a0b3c5778a4311da070c00b846715ce3d3c535817f1d6e0dbc00a401780061894167800f001201ac476400f801e000c3118017004e10040008e950a9e09447f78625059e05fc00c8a491a46070c6cc846706da33ec57c401980061894167800102fe003c3118017004e3a542a7825102e6138c311801708021254312802b099e119c25386390b4a06bc00c8a448057100437186e50dda191c7c885bb0346074c12b8b2b06ee3662013c5850016002400080030c46153c7f78625059e3a5458b8611185a02ac58380270dc62f645508467051a2bec1f78d9d08523d3c151824120da0d5c7c584fc804f100424a8625099e119c2538afb003310a402f8f4e802f100424a82650cc205dc264400f8016002400080030c46153c31282cf001e068c00b88f704ca198438d86b515760c2200bc0031d2a189416780170e361ad438986fb0d2e006413281750611006646290371d3623e4075802e802f10042c282070cc216ec39d880d04ae169447c87410c7200d40f88ede801f10042c282070006188c2a78fef0c4a0b3c74a8019001e005c7c882a30dd61bb434987110cc2203446288f91d3600d40174019892a161449588f70cc21c44174895e802f10040018fef0c4a0b3c74a800f09c63e4437586f50dda) (ReplayFast.packedGroup 4 0x1044c1401199721284130868d002634a400886291315004e4a68fcf137d004600d8029128e25ac4d38d3d0525003e4bc8989132e26744cd82e900510036008807f08da1b4435e831b00a1002e00180b51e1a188a004c003016a0b2c74e8250800301b400186230c4a0b3c7f7854f000200240058025001a30b40098067011218ac00782e1002e00544d68f191bbd005e4918ba10156377a00ac2e11bfa3a6c34b86af0d5604ac5c5400f8016004c0448003000230b46328625059e05fc0068e950c46153c12888f312fa2c3c58181c30256357c08e811719da3adc685400d80063a54036800b14fe18941678a4712b209947f78a790c2223340048025002617b404487950215002e004800100063a54311854f04a23fbc31282cf00da002c00e800d150e293c46a8a5d151a184403784e302ee1254616801302fe38dc6328b4f14ea28fc5bb8c470256074c6af400d801600240018fef0c4a0b3c036800d0e6a242447d892f092a004c30880a7003200ba006c00b0012000c311854f1fde1894167806d014e00345d98b5500b22c8430884950026006456e400d80da002c00e81c30006189416780a7001a000c74a86230a9e094431282cf02fe00541bb836506de3664655802d1b2d0036036800b0002000c74a86230a9e094431282cf02fe))) (q (q (ReplayFast.packedGroup 3 0x187c04680930122025420c87af00ba01cc2538021051e395405f80c517fa0e8404b8331001a0074002800f002a0044003895b1296263c07d8a08800f000c0368001051202d416582cf0c4600241b38fef0a9e392c046805d09421ebc25384190122024c03980c5051e025c198861f098e334472a802117fa02541d0800d003a003c00a8011180232e400386110026037c6a28e308023001c00e801100f500560008367000602d4311854f011a01740108bfd0122024c03980c5017e01b472a841909420a241498fcf045a0d5c03e805280230a3c00982e90021004e308898112f625dc4a9861909c61084289847112ca) (ReplayFast.packedGroup 2 0xb3c1658289098e187c250836719a2392c0028c8d06ee0dc41b6840700163dac846800d000e31841f387930f123f8c3c74007816a000c0008623059e12840028c8d06e23dac3038a0501e60a7c20380090766011425c8752800b000c0008367016a188c2a78e4b1fde0b2c66884a100120b3c14484c700da)) (q (ReplayFast.packedGroup 1 0x58421786c5011a00243c5400b816a001415181cd000100260c980a0800f02d400282a30006000431182cf039a0dc464640058006000405a86230012) (ReplayFast.packedGroup 0 0xb5000a0a7415180030002188c16782cb001612841b88c6f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26703 : (runProg 6 (evenMask 217) (s26703,get4 s26703 0) p26703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h44 h52 h64 h76 h84 h90 h94 h95 h100 h106 h108 h123 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26703 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4408,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1073,Z5265,Z1073,Z1073⟩,⟨Z2044,Z6717,Z2044,Z2044⟩,⟨(R u57 Z2945 57),(R Z7633 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4696,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1234 u84 84),Z5492,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2339,(R Z6867 u52 52),Z2339,Z2339⟩,Z3512⟩,⟨⟨Z519,(R Z4852 u76 76),Z519,Z519⟩,⟨Z1606,Z5623,Z1606,Z1606⟩,⟨(R Z2581 u52 52),Z7121,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3801⟩,⟨⟨(R Z808 u78 78),(R Z5122 u84 84),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R (R u100 Z1869 100) u108 108),Z5812,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u62 Z2781 62),(R Z7357 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4462,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,Z5300,Z1103,Z1103⟩,⟨(R u57 Z2095 57),(R Z6754 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7754 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4760 u76 76) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 Z1322 90),Z5516,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u126 (R u106 Z2386 106) 126),Z6918,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,Z3593⟩,⟨⟨(R u44 Z564 44),(R Z4883 u76 76),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u65 Z1694 65),Z5644,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2629,Z7201,Z2629,Z2629⟩,Z3837⟩,⟨⟨Z859,(R Z5163 u84 84),Z859,Z859⟩,⟨Z1919,Z5838,Z1919,Z1919⟩,⟨(R u126 Z2818 126),(R Z7434 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4174 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4598,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),Z5429,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u106 Z2180 106),Z6788,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3321⟩,⟨⟨(R u71 Z363 71),(R Z4782 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u95 Z1379 95),Z5560,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u127 Z2444 127),(R Z6969 u52 52),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3645⟩,⟨⟨(R u14 Z658 14),(R Z5060 u84 84),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u106 (R u100 Z1749 100) 106),Z5732,(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R Z2663 u123 123),(R Z7238 u28 28),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3878⟩,⟨⟨Z924,(R Z5184 u84 84),Z924,Z924⟩,⟨Z1949,Z5866,Z1949,Z1949⟩,⟨(R u127 Z2866 127),(R Z7481 u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩,Z4232⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4644,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1197,Z5473,Z1197,Z1197⟩,⟨(R (R Z2240 u108 108) u123 123),Z6818,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3425⟩,⟨⟨(R u65 Z422 65),(R Z4819 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1504 62),Z5581,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2507,Z7042,Z2507,Z2507⟩,Z3757⟩,⟨⟨(R u71 Z740 71),(R Z5099 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1799 100),Z5790,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2744,Z7295,Z2744,Z2744⟩,(R Z4000 u76 76)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5229,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z6305,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2916,Z7567,Z2916,Z2916⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4426,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,Z5279,Z1077,Z1077⟩,⟨(R u100 Z2062 100),Z6725,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u121 Z2962 121),(R Z7676 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z298 u78 78),Z4704,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u57 Z1251 57),Z5497,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2346 u125 125),Z6888,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3522⟩,⟨⟨(R Z541 u76 76),(R Z4856 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5628,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2589,Z7174,Z2589,Z2589⟩,Z3808⟩,⟨⟨(R u1 Z817 1),(R Z5139 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1874,Z5819,Z1874,Z1874⟩,⟨(R u62 Z2789 62),Z7398,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4526,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1115,Z5307,Z1115,Z1115⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6762 u52 52),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7830 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4764 u76 76) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5534,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2402,(R Z6922 u28 28),Z2402,Z2402⟩,Z3613⟩,⟨⟨(R u14 Z606 14),(R Z4887 u76 76),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u65 Z1701 65),Z5650,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u52 52),(R Z7205 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3859⟩,⟨⟨Z880,(R Z5169 u84 84),Z880,Z880⟩,⟨Z1923,Z5843,Z1923,Z1923⟩,⟨Z2831,Z7443,Z2831,Z2831⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4608,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),Z5437,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6795,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,Z3339⟩,⟨⟨(R u71 Z367 71),(R Z4804 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1421 90),Z5564,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u44 Z2461 44),(R Z6982 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3677⟩,⟨⟨(R u14 Z675 14),(R Z5066 u84 84),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u100 Z1754 100),Z5736,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u100 Z2695 100),(R Z7250 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3947⟩,⟨⟨Z958,(R Z5190 u84 84),Z958,Z958⟩,⟨Z1953,Z6011,Z1953,Z1953⟩,⟨Z2878,Z7494,Z2878,Z2878⟩,Z4244⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4658,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1210,Z5477,Z1210,Z1210⟩,⟨(R u44 Z2252 44),Z6832,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3446⟩,⟨⟨(R u65 Z430 65),(R Z4823 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u14 Z1516 14) 62),Z5600,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨(R u57 Z2518 57),Z7052,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3763⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5106 u84 84),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u100 Z1847 100),Z5794,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2757,Z7308,Z2757,Z2757⟩,(R Z4018 u76 76)⟩,⟨⟨Z1046,Z5233,Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z6359,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2926 u128 128),(R Z7578 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4440,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z5290,Z1082,Z1082⟩,⟨Z2070,Z6733,Z2070,Z2070⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7696 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4716,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5503,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2356 62),Z6903,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3534⟩,⟨⟨Z548,(R Z4870 u76 76),Z548,Z548⟩,⟨(R u95 Z1640 95),Z5634,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2599,Z7188,Z2599,Z2599⟩,Z3827⟩,⟨⟨(R u65 Z843 65),(R Z5143 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1898,Z5825,Z1898,Z1898⟩,⟨(R u126 Z2803 126),Z7412,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4540,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1126 u94 94),Z5420,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2121 121),(R Z6769 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u7 Z339 7),(R Z4771 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5540,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2429,(R Z6936 u28 28),Z2429,Z2429⟩,Z3617⟩,⟨⟨(R Z646 u78 78),(R Z4892 u76 76),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1712,Z5720,Z1712,Z1712⟩,⟨Z2642,Z7221,Z2642,Z2642⟩,Z3864⟩,⟨⟨(R u90 Z899 90),(R Z5174 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1928,Z5850,Z1928,Z1928⟩,⟨(R u127 Z2853 127),(R Z7448 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩,Z4202⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4614,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5441,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u44 Z2196 44),(R Z6804 u52 52),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3353⟩,⟨⟨Z386,(R Z4808 u76 76),Z386,Z386⟩,⟨(R (R Z1445 u76 76) u84 84),Z5569,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2484,(R Z6996 u28 28),Z2484,Z2484⟩,Z3725⟩,⟨⟨(R u7 Z707 7),(R Z5088 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,Z5741,Z1765,Z1765⟩,⟨(R u100 Z2704 100),Z7266,(R u100 Z2704 100),(R u100 Z2704 100)⟩,(R (R Z3980 u76 76) u84 84)⟩,⟨⟨(R Z968 u84 84),Z5216,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1963,(R Z6195 u28 28),Z1963,Z1963⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7510 u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z4318⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4668,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1223,Z5482,Z1223,Z1223⟩,⟨Z2316,(R Z6837 u52 52),Z2316,Z2316⟩,Z3458⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4830 u76 76),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5604,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u121 Z2542 121),(R Z7058 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3780⟩,⟨⟨(R u14 Z770 14),(R Z5110 u84 84),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u100 Z1856 100),Z5799,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2767 u125 125),Z7326,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4026 u76 76)⟩,⟨⟨Z1053,Z5241,Z1053,Z1053⟩,⟨(R u71 Z2012 71),(R Z6443 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2935 57),Z7587,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4450,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,Z5295,Z1088,Z1088⟩,⟨(R u100 Z2074 100),Z6749,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3032 57),(R Z7732 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4754 u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1279 121),Z5512,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6909,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3577⟩,⟨⟨(R u44 Z555 44),(R Z4874 u76 76),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u1 Z1668 1),Z5639,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2610 u122 122),Z7195,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3831⟩,⟨⟨(R u65 Z851 65),(R Z5158 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1903,Z5830,Z1903,Z1903⟩,⟨(R u126 Z2812 126),Z7418,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4548,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),Z5425,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z6782,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z343 7),(R Z4777 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5555,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u127 Z2437 127),(R Z6949 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3632⟩,⟨⟨Z651,(R Z4899 u76 76),Z651,Z651⟩,⟨(R u106 (R u100 Z1740 100) 106),Z5726,(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨Z2652,Z7226,Z2652,Z2652⟩,Z3874⟩,⟨⟨(R Z913 u84 84),(R Z5179 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1934,Z5858,Z1934,Z1934⟩,⟨(R u127 Z2859 127),Z7469,(R u127 Z2859 127),(R u127 Z2859 127)⟩,Z4220⟩⟩,⟨⟨⟨Z158,Z4636,Z158,Z158⟩,⟨Z1187,Z5458,Z1187,Z1187⟩,⟨Z2233,Z6811,Z2233,Z2233⟩,Z3384⟩,⟨⟨(R u1 Z405 1),(R Z4813 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1470 u31 31),Z5574,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z7029 u52 52),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3738⟩,⟨⟨(R u7 Z723 7),(R Z5095 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1793 100),Z5747,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2719,Z7284,Z2719,Z2719⟩,(R Z3992 u76 76)⟩,⟨⟨Z982,Z5222,Z982,Z982⟩,⟨Z1973,(R Z6255 u28 28),Z1973,Z1973⟩,⟨Z2907,(R Z7520 u52 52),Z2907,Z2907⟩,Z4340⟩⟩,⟨⟨⟨Z270,Z4682,Z270,Z270⟩,⟨(R Z1230 u84 84),Z5488,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2323,(R Z6847 u28 28),Z2323,Z2323⟩,Z3500⟩,⟨⟨Z499,(R Z4834 u76 76),Z499,Z499⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5619,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u121 Z2550 121),(R Z7072 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3786⟩,⟨⟨Z804,(R Z5118 u84 84),Z804,Z804⟩,⟨(R (R u100 Z1865 100) u108 108),Z5805,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2772,Z7337,Z2772,Z2772⟩,(R Z4036 u76 76)⟩,⟨⟨Z1062,Z5261,Z1062,Z1062⟩,⟨(R u71 Z2019 71),(R (R Z6561 u28 28) u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),(R (R Z7595 u28 28) u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4412,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1074,Z5266,Z1074,Z1074⟩,⟨(R Z2052 u36 36),Z6719,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2946 57),(R Z7641 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z295 u78 78),Z4698,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1235,Z5494,Z1235,Z1235⟩,⟨(R Z2342 u125 125),Z6869,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3515⟩,⟨⟨Z532,(R Z4853 u76 76),Z532,Z532⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5625,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2582 u52 52),Z7123,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3803⟩,⟨⟨(R Z809 u76 76),(R Z5123 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R u100 Z1870 100) u108 108),Z5814,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u62 Z2783 62),(R (R Z7360 u28 28) u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4464,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,Z5301,Z1108,Z1108⟩,⟨(R u57 Z2099 57),Z6757,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R Z7757 u28 28) u52 52),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4761 u76 76) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1328 90),Z5517,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u126 Z2388 126),Z6919,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3594⟩,⟨⟨Z599,(R Z4884 u76 76),Z599,Z599⟩,⟨(R u65 Z1695 65),Z5645,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2630,Z7202,Z2630,Z2630⟩,Z3841⟩,⟨⟨Z864,(R Z5165 u84 84),Z864,Z864⟩,⟨Z1920,Z5839,Z1920,Z1920⟩,⟨Z2821,Z7438,Z2821,Z2821⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4600,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),Z5432,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),(R Z6791 u52 52),(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,Z3326⟩,⟨⟨(R u71 Z364 71),(R Z4799 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1381,Z5561,Z1381,Z1381⟩,⟨(R u127 Z2446 127),(R Z6972 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3649⟩,⟨⟨(R u14 Z663 14),(R Z5062 u84 84),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u100 Z1750 100),Z5733,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2664 u123 123),Z7243,(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3879⟩,⟨⟨Z926,(R Z5185 u84 84),Z926,Z926⟩,⟨Z1950,Z5869,Z1950,Z1950⟩,⟨(R u127 Z2868 127),(R Z7488 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z4236⟩⟩,⟨⟨⟨Z194,Z4650,Z194,Z194⟩,⟨Z1199,Z5474,Z1199,Z1199⟩,⟨(R Z2241 u123 123),(R Z6819 u28 28),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3427⟩,⟨⟨(R u65 Z424 65),(R Z4820 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1509 62),Z5582,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2509 57),(R Z7043 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3759⟩,⟨⟨(R u71 Z742 71),(R Z5100 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1805,Z5791,Z1805,Z1805⟩,⟨Z2746,Z7296,Z2746,Z2746⟩,(R Z4006 u76 76)⟩,⟨⟨Z1023,Z5230,Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z6307,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2917,(R Z7568 u28 28),Z2917,Z2917⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4428,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1078,Z5282,Z1078,Z1078⟩,⟨(R u100 Z2067 100),Z6726,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2963 121),(R Z7690 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4710,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5499,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2347 u125 125),Z6889,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3524⟩,⟨⟨(R Z543 u76 76),(R Z4857 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5630,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2590,Z7175,Z2590,Z2590⟩,Z3818⟩,⟨⟨(R u1 Z819 1),(R Z5140 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1876,Z5820,Z1876,Z1876⟩,⟨(R u62 Z2790 62),Z7399,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4528,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1121,Z5308,Z1121,Z1121⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6764,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z334,(R (R Z4765 u76 76) u84 84),Z334,Z334⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5535,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2426 u63 63),Z6933,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3614⟩,⟨⟨(R u14 Z609 14),(R Z4889 u76 76),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1703 65),Z5717,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2637 u52 52),(R Z7213 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3860⟩,⟨⟨(R Z885 u26 26),(R Z5170 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1924,Z5844,Z1924,Z1924⟩,⟨Z2832,(R Z7445 u28 28),Z2832,Z2832⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4610,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),Z5438,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),(R Z6796 u28 28),(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,Z3341⟩,⟨⟨(R u71 Z368 71),(R Z4805 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 Z1424 90),Z5566,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u44 Z2467 44),(R Z6990 u52 52),(R u44 Z2467 44),(R u44 Z2467 44)⟩,Z3690⟩,⟨⟨(R u14 Z676 14),(R Z5067 u84 84),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u106 Z1755 106),Z5738,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2697,(R Z7251 u28 28),Z2697,Z2697⟩,(R (R Z3977 u76 76) u84 84)⟩,⟨⟨(R Z964 u84 84),Z5209,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1955,Z6041,Z1955,Z1955⟩,⟨Z2882,Z7495,Z2882,Z2882⟩,Z4246⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4660,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1212,Z5478,Z1212,Z1212⟩,⟨(R u44 Z2261 44),Z6833,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3451⟩,⟨⟨(R u65 Z431 65),(R Z4824 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z5601,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u121 Z2535 121),Z7053,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3775⟩,⟨⟨(R u71 Z749 71),(R Z5107 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1848 100),Z5796,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2761,Z7309,Z2761,Z2761⟩,(R Z4020 u76 76)⟩,⟨⟨Z1049,Z5236,Z1049,Z1049⟩,⟨(R u7 Z1996 7),(R Z6363 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2928 u128 128),Z7581,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4442,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1084,Z5292,Z1084,Z1084⟩,⟨Z2071,Z6735,Z2071,Z2071⟩,⟨(R u57 Z3020 57),(R Z7716 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4722,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1274 121),Z5504,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6905,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3572⟩,⟨⟨(R u44 Z550 44),(R Z4871 u76 76),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1649,Z5635,Z1649,Z1649⟩,⟨Z2602,Z7189,Z2602,Z2602⟩,Z3828⟩,⟨⟨(R u65 Z845 65),(R Z5145 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,Z5826,Z1899,Z1899⟩,⟨(R u126 Z2806 126),(R Z7413 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4542,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1127 u94 94),Z5422,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2123 121),(R Z6777 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z340 7),(R Z4773 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5551,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u127 Z2430 127),(R Z6944 u52 52),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3618⟩,⟨⟨(R Z647 u78 78),(R Z4895 u76 76),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1718,Z5722,Z1718,Z1718⟩,⟨Z2643,Z7222,Z2643,Z2643⟩,Z3866⟩,⟨⟨(R u90 Z907 90),(R Z5175 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1929,Z5854,Z1929,Z1929⟩,⟨Z2854,(R Z7450 u28 28),Z2854,Z2854⟩,Z4204⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4616,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),Z5455,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2198 44),Z6806,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3373⟩,⟨⟨Z387,(R Z4809 u76 76),Z387,Z387⟩,⟨Z1447,Z5570,Z1447,Z1447⟩,⟨Z2489,(R (R Z6999 u28 28) u52 52),Z2489,Z2489⟩,Z3733⟩,⟨⟨(R u7 Z710 7),(R Z5089 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1787 u36 36),Z5743,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2706 100),Z7267,(R u100 Z2706 100),(R u100 Z2706 100)⟩,(R Z3982 u76 76)⟩,⟨⟨Z971,Z5217,Z971,Z971⟩,⟨Z1965,Z6215,Z1965,Z1965⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7512 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,Z4328⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4676,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1224,Z5484,Z1224,Z1224⟩,⟨Z2318,Z6838,Z2318,Z2318⟩,Z3489⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R Z4831 u76 76),(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5606,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u121 Z2544 121),Z7069,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3782⟩,⟨⟨(R u14 Z771 14),(R Z5112 u84 84),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u100 Z1857 100),Z5800,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2769 u125 125),(R Z7330 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4028 u76 76)⟩,⟨⟨Z1054,Z5242,Z1054,Z1054⟩,⟨(R u71 Z2013 71),(R Z6455 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2936 57),(R Z7589 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4454,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,Z5296,Z1098,Z1098⟩,⟨(R u100 Z2075 100),Z6750,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z3033 57),(R Z7742 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4755 u76 76) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),Z5513,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2377 126),Z6911,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3579⟩,⟨⟨Z557,(R Z4876 u76 76),Z557,Z557⟩,⟨(R u1 Z1672 1),Z5640,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2611 u122 122),Z7197,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3832⟩,⟨⟨(R u65 Z853 65),(R Z5159 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1905,Z5832,Z1905,Z1905⟩,⟨(R u126 Z2813 126),(R Z7421 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4590,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),Z5426,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u106 Z2167 106),(R Z6783 u28 28),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3317⟩,⟨⟨(R u7 Z344 7),(R Z4778 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u95 Z1372 95),Z5556,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u127 Z2439 127),(R Z6957 u52 52),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3633⟩,⟨⟨(R u14 Z653 14),(R Z4901 u76 76),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u100 Z1741 100),Z5727,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2655,Z7227,Z2655,Z2655⟩,Z3875⟩,⟨⟨Z917,(R Z5180 u84 84),Z917,Z917⟩,⟨Z1937,Z5860,Z1937,Z1937⟩,⟨(R u127 Z2860 127),(R Z7472 u52 52),(R u127 Z2860 127),(R u127 Z2860 127)⟩,Z4224⟩⟩,⟨⟨⟨Z162,Z4638,Z162,Z162⟩,⟨Z1189,Z5460,Z1189,Z1189⟩,⟨(R (R Z2236 u108 108) u123 123),Z6812,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3385⟩,⟨⟨(R u65 Z415 65),(R Z4815 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1472,Z5575,Z1472,Z1472⟩,⟨(R Z2504 u128 128),Z7038,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3739⟩,⟨⟨(R u71 Z733 71),(R Z5096 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1794 100),Z5748,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2735,(R Z7290 u52 52),Z2735,Z2735⟩,(R Z3994 u76 76)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5224,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1974,Z6269,Z1974,Z1974⟩,⟨Z2910,(R Z7525 u28 28),Z2910,Z2910⟩,Z4342⟩⟩,⟨⟨⟨Z285,Z4684,Z285,Z285⟩,⟨(R Z1231 u84 84),Z5489,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2325,Z6857,Z2325,Z2325⟩,Z3505⟩,⟨⟨Z503,(R Z4835 u76 76),Z503,Z503⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5620,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u121 Z2551 121),(R Z7080 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3787⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5119 u84 84),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5808,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u62 Z2774 62),(R Z7341 u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z4038 u76 76)⟩,⟨⟨Z1067,Z5262,Z1067,Z1067⟩,⟨(R u71 Z2021 71),(R (R Z6563 u28 28) u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),(R Z7596 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4396⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4413,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1075,Z5277,Z1075,Z1075⟩,⟨(R u100 Z2057 100),Z6720,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z2948 57),(R Z7646 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z296,Z4700,Z296,Z296⟩,⟨(R u57 Z1248 57),Z5495,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2344 u125 125),Z6875,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3519⟩,⟨⟨Z535,(R Z4854 u76 76),Z535,Z535⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5626,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2584 u52 52),(R Z7126 u52 52),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3805⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z5124 u84 84),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1871,Z5817,Z1871,Z1871⟩,⟨(R u62 Z2786 62),(R Z7381 u52 52),(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4518,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1109,Z5304,Z1109,Z1109⟩,⟨(R u57 Z2102 57),Z6759,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R Z7768 u28 28) u52 52),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4762 u76 76) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5518,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u126 (R u106 Z2391 106) 126),Z6920,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,Z3595⟩,⟨⟨(R u14 Z602 14),(R Z4885 u76 76),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u65 Z1698 65),Z5647,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z7203,Z2632,Z2632⟩,Z3854⟩,⟨⟨Z868,(R Z5166 u84 84),Z868,Z868⟩,⟨Z1921,Z5840,Z1921,Z1921⟩,⟨Z2825,Z7439,Z2825,Z2825⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨Z88,Z4602,Z88,Z88⟩,⟨(R u71 Z1161 71),Z5434,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z6792,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,Z3333⟩,⟨⟨(R u71 Z365 71),(R Z4800 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u95 Z1384 95),Z5562,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2449,Z6976,Z2449,Z2449⟩,Z3651⟩,⟨⟨(R u14 Z667 14),(R Z5064 u84 84),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u106 (R u100 Z1752 100) 106),Z5734,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R Z2665 u123 123),Z7245,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3881⟩,⟨⟨Z938,(R Z5187 u84 84),Z938,Z938⟩,⟨Z1951,Z5963,Z1951,Z1951⟩,⟨(R u127 Z2869 127),Z7489,(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z4240⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4652,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1200,Z5475,Z1200,Z1200⟩,⟨(R u44 Z2248 44),(R Z6827 u52 52),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3428⟩,⟨⟨(R u65 Z427 65),(R Z4821 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5584,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u57 Z2512 57),Z7047,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3761⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z5102 u84 84),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1817,Z5792,Z1817,Z1817⟩,⟨Z2748,(R Z7297 u28 28),Z2748,Z2748⟩,(R Z4008 u76 76)⟩,⟨⟨Z1032,Z5231,Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R Z6309 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2923,Z7572,Z2923,Z2923⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,Z5283,Z1079,Z1079⟩,⟨(R u100 Z2068 100),(R Z6729 u52 52),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7691 u28 28),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4712,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5500,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2348,(R Z6891 u28 28),Z2348,Z2348⟩,Z3528⟩,⟨⟨(R Z544 u76 76),(R Z4868 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u95 Z1637 95),Z5632,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2596,(R Z7178 u28 28),Z2596,Z2596⟩,Z3823⟩,⟨⟨(R u1 Z823 1),(R Z5141 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1877,Z5821,Z1877,Z1877⟩,⟨(R u62 Z2792 62),Z7400,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4532,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1123 u94 94),Z5310,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6765,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z335 7),(R (R Z4766 u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,Z5536,Z1341,Z1341⟩,⟨(R Z2427 u63 63),Z6934,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3615⟩,⟨⟨Z625,(R Z4890 u76 76),Z625,Z625⟩,⟨(R u65 Z1704 65),Z5718,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2638 u52 52),Z7216,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3861⟩,⟨⟨(R u90 Z895 90),(R Z5172 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1925,Z5845,Z1925,Z1925⟩,⟨(R Z2851 u63 63),(R Z7446 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4196⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4612,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5439,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2189,Z6799,Z2189,Z2189⟩,Z3351⟩,⟨⟨(R u71 Z369 71),(R Z4806 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1427,Z5567,Z1427,Z1427⟩,⟨(R u44 Z2472 44),(R Z6993 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3691⟩,⟨⟨(R u14 Z677 14),(R Z5068 u84 84),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u106 Z1756 106),Z5739,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u100 Z2698 100),(R Z7254 u28 28),(R u100 Z2698 100),(R u100 Z2698 100)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R Z966 u84 84),Z5211,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1956,Z6043,Z1956,Z1956⟩,⟨Z2888,(R Z7499 u52 52),Z2888,Z2888⟩,Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4662,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1217,Z5479,Z1217,Z1217⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),Z6834,(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,Z3452⟩,⟨⟨Z436,(R Z4827 u76 76),Z436,Z436⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5602,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u121 Z2538 121),Z7055,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3776⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z5108 u84 84),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u100 Z1850 100),Z5797,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2764,(R Z7318 u52 52),Z2764,Z2764⟩,(R Z4022 u76 76)⟩,⟨⟨Z1050,Z5238,Z1050,Z1050⟩,⟨(R u71 Z2007 71),Z6383,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2929 u128 128),Z7582,(R Z2929 u128 128),(R Z2929 u128 128)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4446,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1086,Z5293,Z1086,Z1086⟩,⟨Z2072,(R Z6738 u28 28),Z2072,Z2072⟩,⟨(R u57 Z3021 57),(R Z7721 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4724,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),Z5506,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2362 62),Z6906,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3574⟩,⟨⟨Z551,(R Z4872 u76 76),Z551,Z551⟩,⟨(R (R Z1658 u94 94) u128 128),Z5636,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2607 u122 122),Z7191,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3829⟩,⟨⟨(R u65 Z847 65),(R Z5146 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1900,Z5828,Z1900,Z1900⟩,⟨(R u126 Z2807 126),Z7415,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4544,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1128 u94 94),Z5423,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2125 121),Z6779,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z341 7),(R Z4775 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5552,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u127 Z2433 127),Z6947,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3619⟩,⟨⟨(R Z649 u78 78),(R Z4896 u76 76),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1731,Z5723,Z1731,Z1731⟩,⟨Z2646,Z7224,Z2646,Z2646⟩,Z3868⟩,⟨⟨(R u90 Z908 90),(R Z5176 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1931,Z5855,Z1931,Z1931⟩,⟨(R u127 Z2856 127),(R (R Z7451 u28 28) u52 52),(R u127 Z2856 127),(R u127 Z2856 127)⟩,Z4212⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4624,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5456,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2207,Z6807,Z2207,Z2207⟩,Z3378⟩,⟨⟨(R u1 Z398 1),(R Z4810 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1455,Z5572,Z1455,Z1455⟩,⟨Z2495,(R Z7020 u52 52),Z2495,Z2495⟩,Z3735⟩,⟨⟨(R u7 Z714 7),(R Z5091 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1788 u36 36),Z5744,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2709 100),Z7272,(R u100 Z2709 100),(R u100 Z2709 100)⟩,(R Z3984 u76 76)⟩,⟨⟨Z973,Z5219,Z973,Z973⟩,⟨Z1971,Z6241,Z1971,Z1971⟩,⟨(R (R Z2904 u52 52) u64 64),Z7515,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z4334⟩⟩,⟨⟨⟨Z247,Z4678,Z247,Z247⟩,⟨Z1228,Z5485,Z1228,Z1228⟩,⟨Z2319,(R Z6842 u28 28),Z2319,Z2319⟩,Z3495⟩,⟨⟨Z493,(R Z4832 u76 76),Z493,Z493⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5617,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u121 Z2547 121),Z7070,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3783⟩,⟨⟨(R u14 Z774 14),(R Z5113 u84 84),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u100 Z1860 100),Z5802,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2770 u125 125),Z7332,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4030 u76 76)⟩,⟨⟨Z1056,Z5245,Z1056,Z1056⟩,⟨(R u71 Z2016 71),(R Z6493 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2938 57),(R Z7591 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4456,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1101,Z5298,Z1101,Z1101⟩,⟨Z2080,Z6751,Z2080,Z2080⟩,⟨(R u57 Z3034 57),(R Z7743 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4757 u76 76) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 Z1316 90),Z5514,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6912,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3589⟩,⟨⟨(R u44 Z559 44),(R Z4879 u76 76),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u65 Z1689 65),Z5641,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2612 u122 122),Z7199,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3833⟩,⟨⟨(R u65 Z854 65),(R Z5160 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1908,Z5833,Z1908,Z1908⟩,⟨(R u126 Z2815 126),Z7423,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4592,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),Z5427,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u106 Z2169 106),Z6785,(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3318⟩,⟨⟨(R u71 Z361 71),(R Z4779 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u95 Z1373 95),Z5557,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u127 Z2441 127),(R Z6961 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3642⟩,⟨⟨(R u14 Z654 14),(R Z5058 u84 84),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u106 Z1743 106),Z5729,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2660 u123 123),(R Z7228 u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3876⟩,⟨⟨Z919,(R Z5181 u84 84),Z919,Z919⟩,⟨Z1945,Z5863,Z1945,Z1945⟩,⟨(R u127 Z2862 127),Z7474,(R u127 Z2862 127),(R u127 Z2862 127)⟩,Z4226⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4640,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1193,Z5461,Z1193,Z1193⟩,⟨(R (R Z2238 u108 108) u123 123),Z6815,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3386⟩,⟨⟨(R u65 Z418 65),(R Z4817 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 Z1484 95),Z5578,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7040,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3752⟩,⟨⟨(R u71 Z736 71),(R Z5097 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1796 100),Z5750,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2740,Z7293,Z2740,Z2740⟩,(R Z3996 u76 76)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5227,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1975,Z6297,Z1975,Z1975⟩,⟨Z2911,(R (R Z7529 u28 28) u52 52),Z2911,Z2911⟩,Z4344⟩⟩,⟨⟨⟨Z289,Z4686,Z289,Z289⟩,⟨Z1232,Z5490,Z1232,Z1232⟩,⟨Z2332,Z6858,Z2332,Z2332⟩,Z3509⟩,⟨⟨Z514,(R Z4836 u76 76),Z514,Z514⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5621,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2556,Z7096,Z2556,Z2556⟩,Z3789⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5120 u84 84),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u100 Z1867 100),Z5809,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u62 Z2777 62),(R Z7351 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4040 u76 76)⟩,⟨⟨Z1070,Z5263,Z1070,Z1070⟩,⟨(R u71 Z2022 71),Z6714,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2942 57),(R Z7621 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4400⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4416,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,Z5278,Z1076,Z1076⟩,⟨(R u100 Z2061 100),Z6723,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2961 121),(R (R Z7650 u28 28) u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z297 u78 78),Z4702,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u57 Z1250 57),Z5496,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2345 u125 125),(R Z6881 u52 52),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3521⟩,⟨⟨(R Z540 u76 76),(R Z4855 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5627,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R Z2586 u52 52),Z7173,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3806⟩,⟨⟨(R u1 Z814 1),(R Z5125 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1873,Z5818,Z1873,Z1873⟩,⟨(R u62 Z2787 62),(R Z7390 u52 52),(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4524,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z5305,Z1114,Z1114⟩,⟨(R Z2105 u42 42),Z6761,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7824,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4763 u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5519,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2401,Z6921,Z2401,Z2401⟩,Z3596⟩,⟨⟨(R u14 Z605 14),(R Z4886 u76 76),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u65 Z1700 65),Z5648,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u52 52),Z7204,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3858⟩,⟨⟨Z877,(R Z5168 u84 84),Z877,Z877⟩,⟨Z1922,Z5841,Z1922,Z1922⟩,⟨Z2826,(R Z7442 u52 52),Z2826,Z2826⟩,(R Z4180 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4606,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5436,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6794,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3335⟩,⟨⟨(R u71 Z366 71),(R Z4802 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1391 u123 123),Z5563,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2454,(R Z6980 u52 52),Z2454,Z2454⟩,Z3675⟩,⟨⟨(R u14 Z669 14),(R Z5065 u84 84),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z5735,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2693,(R Z7246 u52 52),Z2693,Z2693⟩,Z3918⟩,⟨⟨Z940,(R Z5188 u84 84),Z940,Z940⟩,⟨Z1952,Z5985,Z1952,Z1952⟩,⟨Z2874,(R Z7491 u28 28),Z2874,Z2874⟩,Z4242⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4654,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1201,Z5476,Z1201,Z1201⟩,⟨(R u44 Z2249 44),(R Z6829 u28 28),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3430⟩,⟨⟨(R u65 Z428 65),(R Z4822 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1515 62),Z5599,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u57 Z2515 57),(R Z7051 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3762⟩,⟨⟨(R u71 Z746 71),(R Z5104 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1845 100),Z5793,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2755,(R Z7305 u52 52),Z2755,Z2755⟩,(R Z4014 u76 76)⟩,⟨⟨Z1044,Z5232,Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R Z6341 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2925 u128 128),(R Z7576 u52 52),(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4438,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1081,Z5285,Z1081,Z1081⟩,⟨(R u100 Z2069 100),Z6731,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7695 u28 28) u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4714,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5501,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 Z2351 62),Z6902,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3531⟩,⟨⟨Z547,(R Z4869 u76 76),Z547,Z547⟩,⟨(R u95 Z1638 95),Z5633,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2598,(R Z7186 u52 52),Z2598,Z2598⟩,Z3826⟩,⟨⟨(R u65 Z840 65),(R Z5142 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z5823,Z1879,Z1879⟩,⟨(R u126 Z2800 126),(R Z7409 u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4536,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1124 u94 94),Z5418,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6767,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u7 Z338 7),(R Z4770 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1361,Z5539,Z1361,Z1361⟩,⟨Z2428,Z6935,Z2428,Z2428⟩,Z3616⟩,⟨⟨Z644,(R Z4891 u76 76),Z644,Z644⟩,⟨Z1706,Z5719,Z1706,Z1706⟩,⟨Z2640,(R Z7217 u28 28),Z2640,Z2640⟩,Z3862⟩,⟨⟨Z897,(R Z5173 u84 84),Z897,Z897⟩,⟨Z1926,Z5848,Z1926,Z1926⟩,⟨Z2852,(R Z7447 u28 28),Z2852,Z2852⟩,Z4200⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4613,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),Z5440,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2194 44),Z6800,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3352⟩,⟨⟨(R u71 Z370 71),(R Z4807 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 Z1433 90),Z5568,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2478 u64 64),(R Z6995 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3699⟩,⟨⟨(R u14 Z678 14),(R Z5071 u84 84),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u106 Z1758 106),Z5740,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u100 Z2700 100),(R (R Z7255 u28 28) u52 52),(R u100 Z2700 100),(R u100 Z2700 100)⟩,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨(R Z967 u84 84),Z5215,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1962,Z6189,Z1962,Z1962⟩,⟨(R (R Z2899 u52 52) u64 64),Z7501,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z4316⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4666,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,Z5481,Z1222,Z1222⟩,⟨Z2295,Z6836,Z2295,Z2295⟩,Z3456⟩,⟨⟨Z440,(R Z4829 u76 76),Z440,Z440⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5603,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u121 Z2541 121),Z7056,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3778⟩,⟨⟨Z758,(R Z5109 u84 84),Z758,Z758⟩,⟨(R u100 Z1854 100),Z5798,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2766 u125 125),Z7320,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4024 u76 76)⟩,⟨⟨Z1051,Z5240,Z1051,Z1051⟩,⟨(R u71 Z2010 71),(R Z6441 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2930 u128 128),(R Z7586 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4448,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1087,Z5294,Z1087,Z1087⟩,⟨(R u100 Z2073 100),(R Z6746 u52 52),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z3022 57),(R Z7725 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4751 u76 76) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),Z5510,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6907 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3575⟩,⟨⟨(R u44 Z553 44),(R Z4873 u76 76),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u1 Z1663 1),Z5638,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u122 122),(R Z7192 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3830⟩,⟨⟨(R u65 Z849 65),(R Z5157 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z5829,Z1902,Z1902⟩,⟨(R u126 Z2809 126),Z7416,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4164 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4546,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,Z5424,Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6780,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨(R u7 Z342 7),(R Z4776 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),Z5553,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u127 Z2435 127),Z6948,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3620⟩,⟨⟨(R Z650 u78 78),(R Z4898 u76 76),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5725,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2651,(R Z7225 u52 52),Z2651,Z2651⟩,Z3873⟩,⟨⟨(R u90 Z910 90),(R Z5178 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1933,Z5857,Z1933,Z1933⟩,⟨Z2857,(R Z7466 u52 52),Z2857,Z2857⟩,Z4218⟩⟩,⟨⟨⟨Z141,Z4628,Z141,Z141⟩,⟨Z1182,Z5457,Z1182,Z1182⟩,⟨Z2226,(R Z6808 u28 28),Z2226,Z2226⟩,Z3382⟩,⟨⟨(R u1 Z404 1),(R Z4811 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1469 u31 31),Z5573,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z7025 u52 52),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3737⟩,⟨⟨(R u7 Z716 7),(R Z5093 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u36 36),Z5745,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2714 u84 84),Z7278,(R Z2714 u84 84),(R Z2714 u84 84)⟩,(R Z3990 u76 76)⟩,⟨⟨Z976,Z5220,Z976,Z976⟩,⟨Z1972,Z6245,Z1972,Z1972⟩,⟨Z2905,Z7516,Z2905,Z2905⟩,Z4336⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4680,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1229 u84 84),Z5486,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2320,(R (R Z6846 u28 28) u52 52),Z2320,Z2320⟩,Z3498⟩,⟨⟨Z496,(R Z4833 u76 76),Z496,Z496⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5618,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u121 Z2548 121),Z7071,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3784⟩,⟨⟨Z777,(R Z5116 u84 84),Z777,Z777⟩,⟨(R u100 Z1863 100),Z5804,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2771 u125 125),(R Z7333 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4034 u76 76)⟩,⟨⟨Z1058,Z5260,Z1058,Z1058⟩,⟨(R u71 Z2018 71),(R Z6527 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),(R Z7592 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4458,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1102,Z5299,Z1102,Z1102⟩,⟨Z2083,Z6753,Z2083,Z2083⟩,⟨Z3071,(R (R Z7752 u28 28) u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4759 u76 76) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 Z1317 90),Z5515,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u126 Z2382 126),(R Z6915 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3591⟩,⟨⟨(R u44 Z561 44),(R Z4881 u76 76),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u65 Z1692 65),Z5643,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z7200 u52 52),Z2613,Z2613⟩,Z3835⟩,⟨⟨(R u65 Z856 65),(R Z5162 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,Z5835,Z1914,Z1914⟩,⟨(R u126 Z2816 126),(R Z7432 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4594,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),Z5428,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u106 Z2171 106),Z6787,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3319⟩,⟨⟨(R u71 Z362 71),(R Z4781 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u95 Z1378 95),Z5559,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u127 Z2443 127),Z6965,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3644⟩,⟨⟨(R u14 Z657 14),(R Z5059 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u106 Z1746 106),Z5730,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2661 u123 123),(R Z7236 u52 52),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3877⟩,⟨⟨Z922,(R Z5183 u84 84),Z922,Z922⟩,⟨Z1948,Z5864,Z1948,Z1948⟩,⟨(R u127 Z2865 127),(R Z7477 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩,Z4228⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4642,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1195,Z5462,Z1195,Z1195⟩,⟨(R (R Z2239 u108 108) u123 123),(R Z6816 u52 52),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3390⟩,⟨⟨(R u65 Z421 65),(R Z4818 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5579,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2506 u108 108) u128 128),Z7041,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3756⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z5098 u84 84),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u100 Z1797 100),Z5789,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2741,Z7294,Z2741,Z2741⟩,(R Z3998 u76 76)⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z5228,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1976,Z6299,Z1976,Z1976⟩,⟨Z2914,(R Z7559 u52 52),Z2914,Z2914⟩,Z4348⟩⟩,⟨⟨⟨Z292,Z4688,Z292,Z292⟩,⟨(R Z1233 u84 84),Z5491,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2334,Z6866,Z2334,Z2334⟩,Z3510⟩,⟨⟨Z515,(R Z4851 u76 76),Z515,Z515⟩,⟨(R u95 Z1600 95),Z5622,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2560,(R Z7105 u52 52),Z2560,Z2560⟩,Z3792⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z5121 u84 84),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5811,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u62 Z2780 62),(R Z7356 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4042 u76 76)⟩,⟨⟨Z1072,Z5264,Z1072,Z1072⟩,⟨Z2030,Z6715,Z2030,Z2030⟩,⟨(R u57 Z2944 57),(R Z7625 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4404⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26703 ok26703)
