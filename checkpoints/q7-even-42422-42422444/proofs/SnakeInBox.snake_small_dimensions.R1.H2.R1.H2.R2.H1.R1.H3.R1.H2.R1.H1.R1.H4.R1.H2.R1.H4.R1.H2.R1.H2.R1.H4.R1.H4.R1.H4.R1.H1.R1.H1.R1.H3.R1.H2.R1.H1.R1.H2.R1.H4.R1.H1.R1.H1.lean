import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s31513 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 57349) (lf 57349)) (node (lf 4228112407) (lf 1008889887871205400) (lf 4228112407) (lf 4228112407)) (node (lf 1414164371814629402) (lf 8560199054298754662412) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 105785658228184424664186958)) (node (node (lf 10268778629) (lf 3285391) (lf 10268778629) (lf 10268778629)) (node (lf 12148056197) (lf 8412724202890844700724) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595545760) (lf 8560226086891635212320) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 135805726957799)) (node (node (lf 10805715085) (lf 98964502642699) (lf 10805715085) (lf 10805715085)) (node (lf 3288703019) (lf 125359358771296) (lf 3288703019) (lf 3288703019)) (lf 44535388921869) (lf 974899)) (node (node (lf 18143619768341) (lf 116554004594699) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388627) (lf 999900281473581064) (lf 12282388627) (lf 12282388627)) (lf 5704818709) (lf 3547567))) (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 10625612834976808763408) (lf 837764097147093036) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1548475) (lf 8191075027137100775446) (lf 1548475) (lf 1548475)) (lf 6510223393)) (node (node (lf 9887797121270128132100) (lf 3359103) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 15503515811) (lf 918834387058524214) (lf 15503515811) (lf 15503515811)) (node (lf 14161633475) (lf 999900283486847014) (lf 14161633475) (lf 14161633475)) (lf 9076870068535266164902)) (node (node (lf 12013707411) (lf 918836583665713163) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 8412724216084984234060) (lf 3288719399) (lf 3288719399)) (lf 990906280989720716) (lf 2007221)) (node (node (lf 101715631349897) (lf 119854284357643) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638307581975) (lf 7453151215494289850380) (lf 34638307581975) (lf 34638307581975)) (lf 5839167513) (lf 3244303))) (node (node (node (lf 2483101701) (lf 3244363) (lf 2483101701) (lf 2483101701)) (node (lf 123705863905425) (lf 8486421102795223040044) (lf 123705863905425) (lf 123705863905425)) (node (lf 96114251522628260181950494) (lf 8191120065332397817882) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 15369789635)) (node (node (lf 647179) (lf 83570400100363) (lf 647179) (lf 647179)) (node (lf 12416589989) (lf 123158187999296) (lf 12416589989) (lf 12416589989)) (node (lf 954875284410613892) (lf 8191291214212866113584) (lf 954875284410613892) (lf 954875284410613892)) (lf 15235375275)) (node (node (lf 99516071190675) (lf 105561572507659) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 126452293746774) (lf 12819226791) (lf 12819226791)) (lf 13893198023) (lf 206716307161192)) (node (node (lf 14698111123) (lf 819738703521300504) (lf 14698111123) (lf 14698111123)) (node (lf 105015642742935) (lf 7674539165976971395084) (lf 105015642742935) (lf 105015642742935)) (lf 1558295504352788506) (lf 3195163))) (node (node (node (lf 13221666949) (lf 3490139) (lf 13221666949) (lf 13221666949)) (node (lf 15235113123) (lf 8264979113515059462196) (lf 15235113123) (lf 15235113123)) (node (lf 175926223028272) (lf 8560226083593100328986) (lf 175926223028272) (lf 175926223028272)) (lf 128108474179749)) (node (node (lf 1433759) (lf 1026915282369413164) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 123159530176596) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 8781695118660283990078) (lf 1663051) (lf 1663051)) (lf 69826438291535)) (node (node (lf 1237015) (lf 1106032) (lf 1237015) (lf 1237015)) (node (lf 11879686289) (lf 134704134553680) (lf 11879686289) (lf 11879686289)) (lf 123159329751244) (lf 1720444884563640382)) (node (node (lf 14832377997) (lf 10201464856) (lf 14832377997) (lf 14832377997)) (node (lf 16711622839) (lf 8560054939110678544396) (lf 16711622839) (lf 16711622839)) (lf 1810651) (lf 3309863)))) (node (node (node (node (lf 548869) (lf 3522871) (lf 548869) (lf 548869)) (node (lf 10805829783) (lf 8264952087519248678956) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559979) (lf 8781650055176219508748) (lf 105016045559979) (lf 105016045559979)) (lf 123710025195727)) (node (node (lf 106507) (lf 3391859) (lf 106507) (lf 106507)) (node (lf 125905692565637) (lf 1008905281033994292) (lf 125905692565637) (lf 125905692565637)) (node (lf 1597507) (lf 828755800930730020) (lf 1597507) (lf 1597507)) (lf 128108608413863)) (node (node (lf 11879456905) (lf 954863182198259723) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292645) (lf 126459138850916) (lf 97318390292645) (lf 97318390292645)) (lf 114912724082885) (lf 2007267)) (node (node (lf 2214797335) (lf 116555749425163) (lf 2214797335) (lf 2214797335)) (node (lf 1482805) (lf 8191246156226359771144) (lf 1482805) (lf 1482805)) (lf 1098999269653364884) (lf 3227913))) (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 10625756967207516176400) (lf 116559775957036) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 12685058221) (lf 1044936278686892054) (lf 12685058221) (lf 12685058221)) (lf 141302345490593)) (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (node (lf 127005875298467) (lf 125356808634426) (lf 127005875298467) (lf 127005875298467)) (node (lf 11953868503918561476612) (lf 8781505954281794551846) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 66527500755045)) (node (node (lf 14161207443) (lf 1026922976333217803) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 1026937269984608340) (lf 4228243499) (lf 4228243499)) (lf 6376005711) (lf 8121147447)) (node (node (lf 828746454143238280) (lf 123153758814219) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11437512784544503480342) (lf 8781316788803793485836) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 8120967253) (lf 3178773))) (node (node (node (lf 4630618117) (lf 3244369) (lf 4630618117) (lf 4630618117)) (node (lf 1335331) (lf 8265096202707324796972) (lf 1335331) (lf 1335331)) (node (lf 106115691372719) (lf 855785094605422618) (lf 106115691372719) (lf 106115691372719)) (lf 15504007331)) (node (node (lf 81605370723245044590002182) (lf 837764092583575563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15637880997) (lf 136352327729216) (lf 15637880997) (lf 15637880997)) (node (lf 1630279) (lf 999903583229689918) (lf 1630279) (lf 1630279)) (lf 15168258218)) (node (node (lf 117110136283283) (lf 14228185172) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446959) (lf 9150593986731289870426) (lf 62126769446959) (lf 62126769446959)) (lf 16040714439) (lf 1153058410315284712)) (node (node (lf 8043618172539877081226) (lf 837753101091291160) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651925158) (lf 6272631652368769122316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 122610245066955) (lf 3326235))) (node (node (node (lf 319495) (lf 3277151) (lf 319495) (lf 319495)) (node (lf 55528894341157) (lf 105565196386356) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691421873) (lf 7674593220167616217120) (lf 106115691421873) (lf 106115691421873)) (lf 1099004218327990436)) (node (node (lf 1187857) (lf 819754091852234763) (lf 1187857) (lf 1187857)) (node (lf 10994520702000933650442) (lf 14228111444) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 12175256455500821782538) (lf 13503584176538181550126)) (node (node (lf 84023517438318590189256710) (lf 1106046) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 5460866824533992112136) (lf 1466419) (lf 1466419)) (lf 123159329751184) (lf 17248821441)) (node (node (lf 990895282853200020) (lf 918817894384107544) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 136902151184565) (lf 909828289194442764) (lf 136902151184565) (lf 136902151184565)) (lf 14832804045) (lf 3244331)))) (node (node (node (node (lf 286731) (lf 3506491) (lf 286731) (lf 286731)) (node (lf 12819095707) (lf 100067101294636) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844221098) (lf 828750302298767380) (lf 855787295844221098) (lf 855787295844221098)) (lf 123160269373598)) (node (node (lf 1155211) (lf 3408249) (lf 1155211) (lf 1155211)) (node (lf 56628540203047) (lf 8412553067204515938358) (lf 56628540203047) (lf 56628540203047)) (node (lf 5570617411) (lf 828755801064947750) (lf 5570617411) (lf 5570617411)) (lf 135805726941383)) (node (node (lf 14027202705) (lf 1008906378532012043) (lf 14027202705) (lf 14027202705)) (node (lf 97318390243469) (lf 15435956326) (lf 97318390243469) (lf 97318390243469)) (lf 121510062301381) (lf 2023603)) (node (node (lf 1677893641) (lf 123151745466379) (lf 1677893641) (lf 1677893641)) (node (lf 169328347742228) (lf 6051198665889813790732) (lf 169328347742228) (lf 169328347742228)) (lf 5839151175) (lf 3178765))) (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 106113677910169) (lf 126455380754476) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356244535) (lf 7674566195271317061658) (lf 35738356244535) (lf 35738356244535)) (lf 1153045214564941984)) (node (node (lf 13758734477) (lf 837753097467133963) (lf 13758734477) (lf 13758734477)) (node (lf 11208532105) (lf 7822338323837052616762) (lf 11208532105) (lf 11208532105)) (node (lf 117111747289283) (lf 999900283755282474) (lf 117111747289283) (lf 117111747289283)) (lf 136904835916005)) (node (node (lf 1220629) (lf 918839882200645643) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 1008922872280514644) (lf 7449600047) (lf 7449600047)) (lf 7449731147) (lf 7986798679)) (node (node (lf 50031738740763) (lf 136347495825419) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091751) (lf 8191029985643268849676) (lf 105015777091751) (lf 105015777091751)) (lf 1549291054145634328) (lf 3326229))) (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (node (lf 11208532131) (lf 1026915280557473836) (lf 11208532131) (lf 11208532131)) (node (lf 7084410014100092207262) (lf 1044936278955327514) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 57731139264549)) (node (node (lf 1433745) (lf 11543085067) (lf 1433745) (lf 1433745)) (node (lf 15637815433) (lf 13690912844) (lf 15637815433) (lf 15637815433)) (node (lf 12027736550504384708614) (lf 1071965575314260038) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 925741)) (node (node (lf 99516071190661) (lf 15033491552) (lf 99516071190661) (lf 99516071190661)) (node (lf 11215908654132681342992) (lf 123153758945376) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 62128917192781) (lf 1153058410180968632)) (node (node (lf 10403094669) (lf 864774699795087384) (lf 10403094669) (lf 10403094669)) (node (lf 106115288719541) (lf 6272640659568023879692) (lf 106115288719541) (lf 106115288719541)) (lf 999920078253867210) (lf 3277089))) (node (node (node (lf 1368199) (lf 3391845) (lf 1368199) (lf 1368199)) (node (lf 12148056227) (lf 119858847760436) (lf 12148056227) (lf 12148056227)) (node (lf 106115691323553) (lf 8560081971703559094304) (lf 106115691323553) (lf 106115691323553)) (lf 61029942616103)) (node (node (lf 5435957261) (lf 918833285130780683) (lf 5435957261) (lf 5435957261)) (node (lf 12550774955) (lf 15435874390) (lf 12550774955) (lf 12550774955)) (lf 13758980291) (lf 7584210993)) (node (node (lf 100615582834835) (lf 981896874993221643) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187603) (lf 828744803935240200) (lf 3557187603) (lf 3557187603)) (lf 6107619411) (lf 3195139)) (node (node (lf 1302559) (lf 954846692342661144) (lf 1302559) (lf 1302559)) (node (lf 12953526425) (lf 7305766414088694906892) (lf 12953526425) (lf 12953526425)) (lf 53332690034775) (lf 3211569)))) (node (node (node (node (lf 548899) (lf 3326271) (lf 548899) (lf 548899)) (node (lf 14966841503) (lf 102266124582956) (lf 14966841503) (lf 14966841503)) (node (lf 855786745484361882) (lf 1044936278552674324) (lf 855786745484361882) (lf 855786745484361882)) (lf 1843297)) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 10847144912193109417990) (lf 125356540198966) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15235326147) (lf 882806693175001126) (lf 15235326147) (lf 15235326147)) (lf 9076870068535266394310)) (node (node (lf 1812111379) (lf 100064014286859) (lf 1812111379) (lf 1812111379)) (node (lf 846771849111306380) (lf 1032304) (lf 846771849111306380) (lf 846771849111306380)) (lf 990906280989769924) (lf 1108019663920054450)) (node (node (lf 88520954929289) (lf 8456421387) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002839869819446395028) (lf 828743704692031500) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 5839052823) (lf 3293453))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15100813465) (lf 7822338316140471222316) (lf 15100813465) (lf 15100813465)) (node (lf 69823350956079) (lf 828755800259641370) (lf 69823350956079) (lf 69823350956079)) (lf 6913040483)) (node (node (lf 385041) (lf 954846689523597323) (lf 385041) (lf 385041)) (node (lf 15637815463) (lf 1008908578629353530) (lf 15637815463) (lf 15637815463)) (node (lf 117111747289221) (lf 855785096081817648) (lf 117111747289221) (lf 117111747289221)) (lf 136355080093924)) (node (node (lf 10182836929063844724740) (lf 981890277923356683) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16040468655) (lf 1117012562409111638) (lf 16040468655) (lf 16040468655)) (lf 14027448523) (lf 16712130743)) (node (node (lf 10671579283) (lf 8412490000317058220056) (lf 10671579283) (lf 10671579283)) (node (lf 135802102669479) (lf 6272586616372495335436) (lf 135802102669479) (lf 135802102669479)) (lf 52232909840411) (lf 3277079))) (node (node (node (lf 10000375941) (lf 3277145) (lf 10000375941) (lf 10000375941)) (node (lf 11476983971) (lf 100067638165556) (lf 11476983971) (lf 11476983971)) (node (lf 864796144030826654) (lf 7674728324857902694426) (lf 864796144030826654) (lf 864796144030826654)) (lf 6778560549)) (node (node (lf 1695883) (lf 94563771711499) (lf 1695883) (lf 1695883)) (node (lf 1044931881714614408) (lf 136353133035596) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1035941177349128326) (lf 1071984267011932264) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1957999)) (node (node (lf 14295408773) (lf 15301959780) (lf 14295408773) (lf 14295408773)) (node (lf 11879702701) (lf 1117019159881777254) (lf 11879702701) (lf 11879702701)) (lf 12396716473473078771728) (lf 1810621)) (node (node (lf 14832328845) (lf 119856968712216) (lf 14832328845) (lf 14832328845)) (node (lf 12953526455) (lf 7010528436916257636364) (lf 12953526455) (lf 12953526455)) (lf 999919527894007962) (lf 3162407))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229436579) (lf 12080513076) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197695649) (lf 1044936279357980704) (lf 141300197695649) (lf 141300197695649)) (lf 108203214782563847118798918)) (node (node (lf 3288604689) (lf 981883680853491723) (lf 3288604689) (lf 3288604689)) (node (lf 6862972516324592599178) (lf 123159932829786) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14698504387) (lf 7584161873)) (node (node (lf 819738705199775878) (lf 112157702848523) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12148170915) (lf 8191075019440519381000) (lf 12148170915) (lf 12148170915)) (lf 14698569923) (lf 3260675)) (node (node (lf 6375612447) (lf 83570400608280) (lf 6375612447) (lf 6375612447)) (node (lf 9150449853405433594008) (lf 8191246158425383026700) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 52232909938767) (lf 3326257))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 90117) (lf 90117)) (node (lf 6375596055) (lf 1026904285441196056) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371814563866) (lf 8781559983183671934988) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 105784551419033653416149022)) (node (node (lf 10268844169) (lf 3309935) (lf 10268844169) (lf 10268844169)) (node (lf 15369412773) (lf 8486511179185817124916) (lf 15369412773) (lf 15369412773)) (node (lf 9445602264933595480224) (lf 8781587015776552484896) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 131407277777095)) (node (node (lf 11879456909) (lf 837769590141796363) (lf 11879456909) (lf 11879456909)) (node (lf 24741897609229) (lf 15033303136) (lf 24741897609229) (lf 24741897609229)) (lf 42336231399437) (lf 811059)) (node (node (lf 13745439023113) (lf 981901273039798283) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824099) (lf 1044936277747367944) (lf 12550824099) (lf 12550824099)) (lf 1531270608053633044) (lf 3383707))) (node (node (node (lf 1597573) (lf 3522881) (lf 1597573) (lf 1597573)) (node (lf 10625756950164884619280) (lf 105564659515436) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12953559221) (lf 828753600967917590) (lf 12953559221) (lf 12953559221)) (lf 123710025212113)) (node (node (lf 9731940485) (lf 3383707) (lf 9731940485) (lf 9731940485)) (node (lf 12282355879) (lf 1035927978309894198) (lf 12282355879) (lf 12282355879)) (node (lf 15235375299) (lf 1044936279760633894) (lf 15235375299) (lf 15235375299)) (lf 9076870067985174806694)) (node (node (lf 14161191059) (lf 954865381221548043) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 1008918474234003532) (lf 4228259887) (lf 4228259887)) (lf 1695823) (lf 8523817079)) (node (node (lf 6789122479188201341064) (lf 119855223881739) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437260579116744491030) (lf 7674512144379207122956) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 8120967255) (lf 3260687))) (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454617) (lf 918828889500385324) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691405495) (lf 828759098794573850) (lf 106115691405495) (lf 106115691405495)) (lf 15369789603)) (node (node (lf 385055) (lf 83571339624459) (lf 385055) (lf 385055)) (node (lf 11879620745) (lf 125357211287616) (lf 11879620745) (lf 11879620745)) (node (lf 1026932878448541828) (lf 8560289146082511536176) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15973761226)) (node (node (lf 117108257235091) (lf 13691314252) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 8456634454) (lf 16040452263) (lf 16040452263)) (lf 14966972619) (lf 141303956300009)) (node (node (lf 14698373275) (lf 7084387477402337886232) (lf 14698373275) (lf 14698373275)) (node (lf 135802505322663) (lf 8191048000041778364428) (lf 135802505322663) (lf 135802505322663)) (lf 12765570287405265141786) (lf 3244315))) (node (node (node (lf 13221798021) (lf 3162463) (lf 13221798021) (lf 13221798021)) (node (lf 8338730055520019054755) (lf 8486340042399976734772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926223028256) (lf 8781587012478017601562) (lf 175926223028256) (lf 175926223028256)) (lf 1099005867797004484)) (node (node (lf 1695903) (lf 94565516541963) (lf 1695903) (lf 1695903)) (node (lf 90067113590792198824411146) (lf 125358553464916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50033081294923) (lf 8781587038866296668234) (lf 50033081294923) (lf 50033081294923)) (lf 13503521126143398363182)) (node (node (lf 30238650343447) (lf 917515) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751766673) (lf 134705074077790) (lf 106114751766673) (lf 106114751766673)) (lf 1008921229322190992) (lf 1720444884563509310)) (node (node (lf 12684796045) (lf 136349643374616) (lf 12684796045) (lf 12684796045)) (node (lf 136901614297241) (lf 8781415867995595816972) (lf 136901614297241) (lf 136901614297241)) (lf 15101305045) (lf 3326247)))) (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 12819112095) (lf 810742498443296812) (lf 12819112095) (lf 12819112095)) (node (lf 105015911276715) (lf 828744804740546580) (lf 105015911276715) (lf 105015911276715)) (lf 123710025195679)) (node (node (lf 221195) (lf 3424627) (lf 221195) (lf 221195)) (node (lf 125906229436549) (lf 1035926878798266420) (lf 125906229436549) (lf 125906229436549)) (node (lf 4765294659) (lf 7453250307880231714852) (lf 4765294659) (lf 4765294659)) (lf 131407143526599)) (node (node (lf 14026940553) (lf 100064618528822) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292621) (lf 15301738596) (lf 97318390292621) (lf 97318390292621)) (lf 114912724082829) (lf 2007251)) (node (node (lf 1677910025) (lf 116556688949259) (lf 1677910025) (lf 1677910025)) (node (lf 29140480991253) (lf 5534689831825006821388) (lf 29140480991253) (lf 29140480991253)) (lf 1098995421161226388) (lf 3260681))) (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 10805829785) (lf 11543429164) (lf 10805829785) (lf 10805829785)) (node (lf 1548469) (lf 8191210135125922136086) (lf 1548469) (lf 1548469)) (lf 123709890896033)) (node (node (lf 11610988677) (lf 3539327) (lf 11610988677) (lf 11610988677)) (node (lf 8486322024707295297670) (lf 12483166266) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940561512599404548) (lf 8191246172719034187814) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 66528037642343)) (node (node (lf 12013756563) (lf 102262098051083) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 116555749441620) (lf 7449468971) (lf 7449468971)) (lf 7449747535) (lf 8523800679)) (node (node (lf 828750302635278472) (lf 125351842578443) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015777091763) (lf 6272568601973985820684) (lf 105015777091763) (lf 105015777091763)) (lf 6510256153) (lf 3195157))) (node (node (node (lf 2483200005) (lf 3260753) (lf 2483200005) (lf 2483200005)) (node (lf 2617548835) (lf 954857686519414828) (lf 2617548835) (lf 2617548835)) (node (lf 106115691372703) (lf 909828290133966874) (lf 106115691372703) (lf 106115691372703)) (lf 1859779)) (node (node (lf 1187979) (lf 864785690750451723) (lf 1187979) (lf 1187979)) (node (lf 15637717129) (lf 12885934144) (lf 15637717129) (lf 15637717129)) (node (lf 56630687883331) (lf 1044939579503476798) (lf 56630687883331) (lf 56630687883331)) (lf 130857051963562)) (node (node (lf 10268876933) (lf 1106006) (lf 10268876933) (lf 10268876933)) (node (lf 35737416605713) (lf 119855224062042) (lf 35737416605713) (lf 35737416605713)) (lf 16040845519) (lf 9445854497302812360888)) (node (node (lf 10805797013) (lf 837753102030815256) (lf 10805797013) (lf 10805797013)) (node (lf 9076653869361651925142) (lf 7010501415318493364236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 122610245066907) (lf 3178785))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 10773132750418740527108) (lf 8265006135112823734324) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115691421857) (lf 828755800662294560) (lf 106115691421857) (lf 106115691421857)) (lf 1099005867796758692)) (node (node (lf 1140957193) (lf 837768490630152203) (lf 1140957193) (lf 1140957193)) (node (lf 11745468587) (lf 14630469718) (lf 11745468587) (lf 11745468587)) (lf 12175256455500754599946) (lf 16040911055)) (node (node (lf 84023517546404981246148614) (lf 1032203) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691421747) (lf 7453115184498247565320) (lf 3691421747) (lf 3691421747)) (lf 123159329734800) (lf 141303889002688)) (node (node (lf 990895282853200012) (lf 954846689658306584) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12416622745) (lf 999900281742016524) (lf 12416622745) (lf 12416622745)) (lf 1810645) (lf 3309867)))) (node (node (node (node (lf 548875) (lf 3522875) (lf 548875) (lf 548875)) (node (lf 14966579355) (lf 7527091331768779194412) (lf 14966579355) (lf 14966579355)) (node (lf 855787295844221082) (lf 828753600833699860) (lf 855787295844221082) (lf 855787295844221082)) (lf 1008928926708908190)) (node (node (lf 1269899) (lf 3424633) (lf 1269899) (lf 1269899)) (node (lf 10846928735012479320070) (lf 105565330604086) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13356277955) (lf 828759099599880230) (lf 13356277955) (lf 13356277955)) (lf 135805726941351)) (node (node (lf 7674638256168252833928) (lf 1026920777309929483) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 846773498580123812) (lf 136354877866086) (lf 846773498580123812) (lf 846773498580123812)) (lf 114912724033677) (lf 1859795)) (node (node (lf 2214797321) (lf 125351037157387) (lf 2214797321) (lf 2214797321)) (node (lf 101716973625493) (lf 6124985642184786214924) (lf 101716973625493) (lf 101716973625493)) (lf 6376054855) (lf 3195149))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 123708011454623) (lf 11543642156) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823350956091) (lf 7453223280784909303834) (lf 69823350956091) (lf 69823350956091)) (lf 9445746397716005126304)) (node (node (lf 7527046280383705464964) (lf 837753102903230488) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15637733541) (lf 8265060181606887161914) (lf 15637733541) (lf 15637733541)) (node (lf 125907840311491) (lf 1044936280029069354) (lf 125907840311491) (lf 125907840311491)) (lf 15638257893)) (node (node (lf 46732801122323) (lf 954868679756480523) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 1008922873220038740) (lf 11879702699) (lf 11879702699)) (lf 6375989319) (lf 7986798647)) (node (node (lf 10404224882845061103626) (lf 8456634379) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015777091735) (lf 8781325796003048243212) (lf 105015777091735) (lf 105015777091735)) (lf 1549304248956272664) (lf 3162391))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (node (lf 11476967587) (lf 9150611975841031946284) (lf 11476967587) (lf 11476967587)) (node (lf 864796144299327662) (lf 1071957876719599642) (lf 864796144299327662) (lf 864796144299327662)) (lf 6778806309)) (node (node (lf 1695889) (lf 918828887084204043) (lf 1695889) (lf 1695889)) (node (lf 15637880969) (lf 123158993305676) (lf 15637880969) (lf 15637880969)) (node (lf 12027736550504854511622) (lf 999913478834339920) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 827469)) (node (node (lf 117108257235077) (lf 15033171979) (lf 117108257235077) (lf 117108257235077)) (node (lf 11216124826914795126800) (lf 1117015861346893920) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 12396644407632502292496) (lf 2105589)) (node (node (lf 12684845205) (lf 112160387203096) (lf 12684845205) (lf 12684845205)) (node (lf 12416639157) (lf 828753600296828940) (lf 12416639157) (lf 12416639157)) (lf 999920078253867162) (lf 3326241))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (node (lf 15369281699) (lf 123157382692916) (lf 15369281699) (lf 15369281699)) (node (lf 141300197744817) (lf 8781442900588476366880) (lf 141300197744817) (lf 141300197744817)) (lf 57731273252903)) (node (node (lf 2214731785) (lf 918833289358835764) (lf 2214731785) (lf 2214731785)) (node (lf 11745452195) (lf 917590) (lf 11745452195) (lf 11745452195)) (lf 14698520779) (lf 62129856913489)) (node (node (lf 100615985504407) (lf 1008918473160097803) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959873587) (lf 8191029983444245594120) (lf 3959873587) (lf 3959873587)) (lf 14698586323) (lf 3219847)) (node (node (lf 2214846491) (lf 981868287690981400) (lf 2214846491) (lf 2214846491)) (node (lf 16711688377) (lf 7453340366678639755276) (lf 16711688377) (lf 16711688377)) (lf 69825498701915) (lf 3244337)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 7527109346167288709164) (lf 1318945) (lf 1318945)) (node (lf 12953559227) (lf 7674755343157132083220) (lf 12953559227) (lf 12953559227)) (lf 6510338129)) (node (node (lf 9887652990688889487364) (lf 3187075) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 88859811120685952352403462) (lf 12214730806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624729795) (lf 891813892429758502) (lf 13624729795) (lf 13624729795)) (lf 9076870068535266394278)) (node (node (lf 1812127763) (lf 864793387331960843) (lf 1812127763) (lf 1812127763)) (node (lf 846773498580074636) (lf 16644030584) (lf 846773498580074636) (lf 846773498580074636)) (lf 936861435992506508) (lf 2040053)) (node (node (lf 101715631349911) (lf 9329164374) (lf 101715631349911) (lf 101715631349911)) (node (lf 9002857884217955877012) (lf 7010429357724455305228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 52232641372183) (lf 3326221))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 12953329809) (lf 8043699245025388494892) (lf 12953329809) (lf 12953329809)) (node (lf 34638576148527) (lf 7010528444612839030810) (lf 34638576148527) (lf 34638576148527)) (lf 6913024067)) (node (node (lf 647185) (lf 83571944112152) (lf 647185) (lf 647185)) (node (lf 12416508041) (lf 112163071557696) (lf 12416508041) (lf 12416508041)) (node (lf 125907840311429) (lf 909828291610361904) (lf 125907840311429) (lf 125907840311429)) (lf 16040878283)) (node (node (lf 10182981044251920580612) (lf 1008911876090232843) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11745452199) (lf 123152819290198) (lf 11745452199) (lf 11745452199)) (lf 14027448519) (lf 16577781943)) (node (node (lf 12550660251) (lf 774702706307989528) (lf 12550660251) (lf 12550660251)) (node (lf 135802102669463) (lf 828747003226963980) (lf 135802102669463) (lf 135802102669463)) (lf 1558297154224275530) (lf 3293463))) (node (node (node (lf 11074117765) (lf 3342681) (lf 11074117765) (lf 11074117765)) (node (lf 12013854883) (lf 8264961099116549947444) (lf 12013854883) (lf 12013854883)) (node (lf 860289795624386718) (lf 7674755346455666966554) (lf 860289795624386718) (lf 860289795624386718)) (lf 13134550210374361710628)) (node (node (lf 1302663) (lf 981879282806915083) (lf 1302663) (lf 1302663)) (node (lf 1044936279761125512) (lf 13691240524) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 126457193447558) (lf 8191246185913173721150) (lf 126457193447558) (lf 126457193447558)) (lf 69826572574823)) (node (node (lf 14295670933) (lf 15436144742) (lf 14295670933) (lf 14295670933)) (node (lf 106114751783085) (lf 1103463281961631756) (lf 106114751783085) (lf 106114751783085)) (lf 12396716473473078755344) (lf 140753864720572)) (node (node (lf 10805747853) (lf 123155503644696) (lf 10805747853) (lf 10805747853)) (node (lf 106115288719513) (lf 7305676342096147333132) (lf 106115288719513) (lf 106115288719513)) (lf 15101305051) (lf 3211559))) (node (node (node (lf 1188959098322862084) (lf 3342697) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12148121765) (lf 136351522422836) (lf 12148121765) (lf 12148121765)) (node (lf 141300197630113) (lf 7453340377673756033056) (lf 141300197630113) (lf 141300197630113)) (lf 108203214782563847118798886)) (node (node (lf 5436088337) (lf 1008905279020367879) (lf 5436088337) (lf 5436088337)) (node (lf 1417261) (lf 125358956118106) (lf 1417261) (lf 1417261)) (lf 8043708269824413548682) (lf 7584161841)) (node (node (lf 819742003801809030) (lf 1117004865827602443) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12148170899) (lf 828753600028393480) (lf 12148170899) (lf 12148170899)) (lf 14698569875) (lf 3318163)) (node (node (lf 2080595991) (lf 83571340132376) (lf 2080595991) (lf 2080595991)) (node (lf 1531963) (lf 8781541968785162420236) (lf 1531963) (lf 1531963)) (lf 69825364451415) (lf 3375413))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 155653) (lf 155653)) (node (lf 6375858207) (lf 98967589650476) (lf 6375858207) (lf 6375858207)) (node (lf 1414162721943142426) (lf 8191291194421656813580) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 105785658228184424664121374)) (node (node (lf 684626317392527492) (lf 3342703) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15369281669) (lf 1008905280094470196) (lf 15369281669) (lf 15369281669)) (node (lf 9445602264933327044768) (lf 8781695102167609573408) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 131407277777063)) (node (node (lf 14026940557) (lf 864791188308672523) (lf 14026940557) (lf 14026940557)) (node (lf 26941055082509) (lf 136354475212896) (lf 26941055082509) (lf 26941055082509)) (lf 44535388872717) (lf 679987)) (node (node (lf 1677910037) (lf 1008922873824018516) (lf 1677910037) (lf 1677910037)) (node (lf 12550824083) (lf 1071957875511640072) (lf 12550824083) (lf 12550824083)) (lf 117112149942421) (lf 3178761))) (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 10625756967207516225552) (lf 7527136367765052981292) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953559213) (lf 8191102048734865047574) (lf 12953559213) (lf 12953559213)) (lf 141302345490641)) (node (node (lf 11611021453) (lf 3408255) (lf 11611021453) (lf 11611021453)) (node (lf 15503581351) (lf 105565599039546) (lf 15503581351) (lf 15503581351)) (node (lf 8338874188302428700867) (lf 1071957877524906022) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1908841)) (node (node (lf 10403111059) (lf 102260353220619) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 1026932872743518284) (lf 7449485359) (lf 7449485359)) (lf 5436465227) (lf 8121147495)) (node (node (lf 720660063086346376) (lf 1026943867054456843) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11437512784544503578662) (lf 8191020978444014092300) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6510272537) (lf 3293455))) (node (node (node (lf 1409392645) (lf 3178833) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454609) (lf 918828890439909420) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691405487) (lf 7674638252865355120666) (lf 106115691405487) (lf 106115691405487)) (lf 1892579)) (node (node (lf 647199) (lf 810742494416699403) (lf 647199) (lf 647199)) (node (lf 15637815461) (lf 126456722931776) (lf 15637815461) (lf 15637815461)) (node (lf 1026937276495052932) (lf 891817192172601406) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15973761194)) (node (node (lf 12147925139) (lf 13690830859) (lf 12147925139) (lf 12147925139)) (node (lf 16040583343) (lf 136347898544214) (lf 16040583343) (lf 16040583343)) (lf 16040714443) (lf 141303956299961)) (node (node (lf 120409073901723) (lf 7527109335172172431384) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322647) (lf 8781343810401557757964) (lf 135802505322647) (lf 135802505322647)) (lf 122610379350219) (lf 3277083))) (node (node (node (lf 73735) (lf 3211615) (lf 73735) (lf 73735)) (node (lf 1351717) (lf 837768494254080052) (lf 1351717) (lf 1351717)) (node (lf 175926222913568) (lf 8781650062872800903194) (lf 175926222913568) (lf 175926222913568)) (lf 1099005867797004452)) (node (node (lf 1695919) (lf 1116987273641295883) (lf 1695919) (lf 1695919)) (node (lf 10994466657705893576714) (lf 14227996756) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99739700883462732043010058) (lf 8560289163674697580624) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 13503584177088541343790)) (node (node (lf 47832447000599) (lf 1138800) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460881) (lf 134705745166440) (lf 12953460881) (lf 12953460881)) (lf 114912791199888) (lf 17249018081)) (node (node (lf 846764701211852940) (lf 10201579544) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12953526453) (lf 8191147079233580695564) (lf 12953526453) (lf 12953526453)) (lf 15101305037) (lf 3162411)))) (node (node (node (node (lf 548871) (lf 3391803) (lf 548871) (lf 548871)) (node (lf 14966595743) (lf 810742499382820908) (lf 14966595743) (lf 14966595743)) (node (lf 105015911211163) (lf 7453178241490100633620) (lf 105015911211163) (lf 105015911211163)) (lf 123160269373646)) (node (node (lf 352267) (lf 3252619) (lf 352267) (lf 352267)) (node (lf 8412526040113556504708) (lf 98964503134260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5033730115) (lf 999900283352629284) (lf 5033730115) (lf 5033730115)) (lf 131407143526567)) (node (node (lf 11879587985) (lf 100061329932299) (lf 11879587985) (lf 11879587985)) (node (lf 103915460059301) (lf 136354743648356) (lf 103915460059301) (lf 103915460059301)) (lf 121509793849541) (lf 2023651)) (node (node (lf 18143619751945) (lf 119852807929867) (lf 18143619751945) (lf 18143619751945)) (node (lf 169328347856932) (lf 5682263784414951669772) (lf 169328347856932) (lf 169328347856932)) (lf 9003002017000365523092) (lf 3293449))) (node (node (node (lf 1204363) (lf 3260741) (lf 1204363) (lf 1204363)) (node (lf 12953329823) (lf 119858310889516) (lf 12953329823) (lf 12953329823)) (node (lf 1548461) (lf 6272613645666841002010) (lf 1548461) (lf 1548461)) (lf 141302345375905)) (node (node (lf 13758472325) (lf 774702701744422923) (lf 13758472325) (lf 13758472325)) (node (lf 11879637157) (lf 136351925076026) (lf 11879637157) (lf 11879637157)) (node (lf 11953940565910645915652) (lf 909828291207708714) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 66528037642341)) (node (node (lf 14161240211) (lf 102263037575179) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 116556688965716) (lf 4228243495) (lf 4228243495)) (lf 5302214727) (lf 8523800663)) (node (node (lf 828750302635262088) (lf 1117018059967332363) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 101717107957927) (lf 7010438364923710062604) (lf 101717107957927) (lf 101717107957927)) (lf 8120868889) (lf 3227925))) (node (node (node (lf 4630683653) (lf 3293521) (lf 4630683653) (lf 4630683653)) (node (lf 2885984291) (lf 1008900880974135340) (lf 2885984291) (lf 2885984291)) (node (lf 105015911309487) (lf 936849887898239002) (lf 105015911309487) (lf 105015911309487)) (lf 1859747)) (node (node (lf 1187975) (lf 11543085063) (lf 1187975) (lf 1187975)) (node (lf 12416589961) (lf 954868679890862144) (lf 12416589961) (lf 12416589961)) (node (lf 12027664488512300269574) (lf 999907981276201030) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 925797)) (node (node (lf 12147957909) (lf 14630469643) (lf 12147957909) (lf 12147957909)) (node (lf 62126769446957) (lf 1117012562812010586) (lf 62126769446957) (lf 62126769446957)) (lf 1712209) (lf 1153058410315284664)) (node (node (lf 10805797005) (lf 7822284261949826400280) (lf 10805797005) (lf 10805797005)) (node (lf 9076626847213796245654) (lf 7453223273088327909388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 122610245001371) (lf 3211553))) (node (node (node (lf 1122439) (lf 3342687) (lf 1122439) (lf 1122439)) (node (lf 10773348923200854310916) (lf 116560312827956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691389105) (lf 8191120068630932701216) (lf 106115691389105) (lf 106115691389105)) (lf 1892455)) (node (node (lf 2214731789) (lf 864790088797028363) (lf 2214731789) (lf 2214731789)) (node (lf 102815948431523) (lf 15033172054) (lf 102815948431523) (lf 102815948431523)) (lf 13893214411) (lf 16040911023)) (node (node (lf 84023517546408279848181766) (lf 954875276826345483) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959857203) (lf 828743704423596040) (lf 3959857203) (lf 3959857203)) (lf 1728595) (lf 3162371)) (node (node (lf 990895282450497676) (lf 8412670144302153367576) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 16711622837) (lf 1044936278015803404) (lf 16711622837) (lf 16711622837)) (lf 1810637) (lf 3326251)))) (node (node (node (node (lf 286739) (lf 3244351) (lf 286739) (lf 286739)) (node (lf 12819095703) (lf 819749697698054188) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844155546) (lf 7453250299084138692628) (lf 855787295844155546) (lf 855787295844155546)) (lf 123160269275294)) (node (node (lf 1400971) (lf 3449251) (lf 1400971) (lf 1400971)) (node (lf 10847144907794593103878) (lf 112162400469046) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13624713411) (lf 8781442903887011250214) (lf 13624713411) (lf 13624713411)) (lf 131407143297191)) (node (node (lf 1204243) (lf 1035927978913873974) (lf 1204243) (lf 1204243)) (node (lf 792728653582860428) (lf 15436071014) (lf 792728653582860428) (lf 792728653582860428)) (lf 121510062301325) (lf 1859763)) (node (node (lf 88520954929301) (lf 7516897291) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002857885867424759972) (lf 6272559594774731063308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6376054807) (lf 3244301))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 10805780625) (lf 136350985551916) (lf 10805780625) (lf 10805780625)) (node (lf 35738356211759) (lf 6272640667264605274138) (lf 35738356211759) (lf 35738356211759)) (lf 1153045214564843680)) (node (node (lf 139275) (lf 864774695634010123) (lf 139275) (lf 139275)) (node (lf 12416589991) (lf 918836586081779770) (lf 12416589991) (lf 12416589991)) (node (lf 125908377182403) (lf 7453340383171314171946) (lf 125908377182403) (lf 125908377182403)) (lf 16712016103)) (node (node (lf 29138736029701) (lf 105562176667712) (lf 29138736029701) (lf 29138736029701)) (node (lf 11879702695) (lf 1035947767908483158) (lf 11879702695) (lf 11879702695)) (lf 7449731143) (lf 7986667575)) (node (node (lf 10404368998033136959498) (lf 6862963498122637312024) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 135802505339063) (lf 5903651734897633214476) (lf 135802505339063) (lf 135802505339063)) (lf 1549304248956256280) (lf 3211543))) (node (node (node (lf 11074084997) (lf 3178841) (lf 11074084997) (lf 11074084997)) (node (lf 12013838499) (lf 1116987273641852972) (lf 12013838499) (lf 12013838499)) (node (lf 864796144299327646) (lf 7453340374375221149722) (lf 864796144299327646) (lf 864796144299327646)) (lf 7047258181)) (node (node (lf 1302667) (lf 918828891312324652) (lf 1302667) (lf 1302667)) (node (lf 828759099600830600) (lf 125358016593996) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217821735768159698950) (lf 1044957171689521246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 827437)) (node (node (lf 117110136316053) (lf 15033524320) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494649641645491191824) (lf 1035953266137808996) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 12396716465226540220432) (lf 2105565)) (node (node (lf 14832328853) (lf 116558433779736) (lf 14832328853) (lf 14832328853)) (node (lf 101717107974297) (lf 8191102043237306908684) (lf 101717107974297) (lf 101717107974297)) (lf 999920078253801626) (lf 3195173))) (node (node (node (lf 1122313) (lf 3457383) (lf 1122313) (lf 1122313)) (node (lf 99517413499043) (lf 125356405981236) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197744801) (lf 909828290536620064) (lf 141300197744801) (lf 141300197744801)) (lf 65428391780423)) (node (node (lf 3288473609) (lf 954862082686615563) (lf 3288473609) (lf 3288473609)) (node (lf 12550791339) (lf 16643981398) (lf 12550791339) (lf 12550791339)) (lf 13893198019) (lf 62129856913457)) (node (node (lf 6715326495144419672198) (lf 1026932871938015243) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282405043) (lf 7453178234893030866952) (lf 12282405043) (lf 12282405043)) (lf 14295916739) (lf 3227907)) (node (node (lf 2214846487) (lf 1008889885857857560) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184537) (lf 8191210129628363997196) (lf 136902151184537) (lf 136902151184537)) (lf 69825498701911) (lf 3260721)))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 35736342700049) (lf 8264979109117012951084) (lf 35736342700049) (lf 35736342700049)) (node (lf 12685107381) (lf 6272586621870053474326) (lf 12685107381) (lf 12685107381)) (lf 6510338081)) (node (node (lf 9887797105876965343236) (lf 3219847) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11745419427) (lf 136351656640566) (lf 11745419427) (lf 11745419427)) (node (lf 14161600707) (lf 909828290939273254) (lf 14161600707) (lf 14161600707)) (lf 8781695141208057757862)) (node (node (lf 10134659219) (lf 864793392365174842) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 8043735291414593568844) (lf 1433647) (lf 1433647)) (lf 990906280989769868) (lf 2007269)) (node (node (lf 101715094462601) (lf 1008926169741606923) (lf 101715094462601) (lf 101715094462601)) (node (lf 9002857885867424645268) (lf 7231790286609372577804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510272597) (lf 3162383))) (node (node (node (lf 872488965) (lf 3162443) (lf 872488965) (lf 872488965)) (node (lf 15100813457) (lf 8265060173910305767468) (lf 15100813457) (lf 15100813457)) (node (lf 69823216705591) (lf 7453250302382673575962) (lf 69823216705591) (lf 69823216705591)) (lf 15504023779)) (node (node (lf 253963) (lf 981868287690473483) (lf 253963) (lf 253963)) (node (lf 15637880999) (lf 116561118134336) (lf 15637880999) (lf 15637880999)) (node (lf 125908377182341) (lf 1044936280431722544) (lf 125908377182341) (lf 125908377182341)) (lf 16040878251)) (node (node (lf 10182981059645083369476) (lf 1026926274868150283) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819226795) (lf 1117015860944044118) (lf 12819226795) (lf 12819226795)) (lf 14966989007) (lf 136356019617974)) (node (node (lf 14698143899) (lf 6863008534118911098904) (lf 14698143899) (lf 14698143899)) (node (lf 105015642841255) (lf 7010456379322219577356) (lf 105015642841255) (lf 105015642841255)) (lf 1558297154224275482) (lf 3326231))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 15235080355) (lf 7084387492795500675124) (lf 15235080355) (lf 15235080355)) (node (lf 1581121) (lf 8191264180520473935898) (lf 1581121) (lf 1581121)) (lf 128108474425541)) (node (node (lf 1433735) (lf 1008900880973791243) (lf 1433735) (lf 1433735)) (node (lf 1044936280432230536) (lf 14227783764) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 126457663250566) (lf 8781541996272953114686) (lf 126457663250566) (lf 126457663250566)) (lf 62129856897071)) (node (node (lf 117110136283269) (lf 15435874315) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460911) (lf 134702523793446) (lf 12953460911) (lf 12953460911)) (lf 123709085573325) (lf 69826438225983)) (node (node (lf 14832378005) (lf 125354526933016) (lf 14832378005) (lf 14832378005)) (node (lf 136902151184567) (lf 7453250294686092181516) (lf 136902151184567) (lf 136902151184567)) (lf 14832853205) (lf 3227943))) (node (node (node (lf 1188963496369373188) (lf 3162479) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11611185285) (lf 12080627764) (lf 11611185285) (lf 11611185285)) (node (lf 7121298999747529801888) (lf 7674701306558673305632) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 131407277777123)) (node (node (lf 5436219409) (lf 1026919677798285323) (lf 5436219409) (lf 5436219409)) (node (lf 26941055131685) (lf 14630649946) (lf 26941055131685) (lf 26941055131685)) (lf 1679437) (lf 62129454063665)) (node (node (lf 819742003734659206) (lf 112158642372619) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550856883) (lf 8191102041038283653128) (lf 12550856883) (lf 12550856883)) (lf 981901281160872082) (lf 3350935)) (node (node (lf 4228112411) (lf 8265123213309972791320) (lf 4228112411) (lf 4228112411)) (node (lf 34638576050203) (lf 7674755338759085572108) (lf 34638576050203) (lf 34638576050203)) (lf 69825364451359) (lf 3391797))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 286725) (lf 286725)) (node (lf 10805829787) (lf 7527082324569524437036) (lf 10805829787) (lf 10805829787)) (node (lf 11584834533905444192282) (lf 8560289126291302236172) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 105785658223678075989245982)) (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 99517413499013) (lf 9150593965840568942644) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602263833815416992) (lf 828753601907441700) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 135805324288199)) (node (node (lf 10805715081) (lf 12214919222) (lf 10805715081) (lf 10805715081)) (node (lf 3288703013) (lf 15033417824) (lf 3288703013) (lf 3288703013)) (lf 5436448781) (lf 1666396739890462770)) (node (node (lf 18143619768329) (lf 1026937269984591883) (lf 18143619768329) (lf 18143619768329)) (node (lf 6863008549520194945170) (lf 8191210127429340741640) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1098999269653364932) (lf 3211529))) (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 87046201075363972919787536) (lf 112161729380396) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1581245) (lf 999900282413105174) (lf 1581245) (lf 1581245)) (lf 123710025113761)) (node (node (lf 13758505101) (lf 3441023) (lf 13758505101) (lf 13758505101)) (node (lf 15503646887) (lf 12482953274) (lf 15503646887) (lf 15503646887)) (node (lf 1613893) (lf 8191210143922015158310) (lf 1613893) (lf 1613893)) (lf 62129454243941)) (node (node (lf 12013723795) (lf 981886979388424203) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 112158642667596) (lf 3154468903) (lf 3154468903)) (lf 5436465223) (lf 8121147479)) (node (node (lf 828750302635278484) (lf 123152819290123) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11437512784544503578646) (lf 8559955859918876213260) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 8120885273) (lf 3326223))) (node (node (node (lf 2483134469) (lf 3211601) (lf 2483134469) (lf 2483134469)) (node (lf 8265006124671624741008) (lf 954857684774584364) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691405471) (lf 8191147086930162090010) (lf 106115691405471) (lf 106115691405471)) (lf 15504007363)) (node (node (lf 647215) (lf 819749693805658123) (lf 647215) (lf 647215)) (node (lf 12416491657) (lf 12885819456) (lf 12416491657) (lf 12416491657)) (node (lf 1026937276964839556) (lf 909831590682116158) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15973564586)) (node (node (lf 14295408787) (lf 14227767303) (lf 14295408787) (lf 14295408787)) (node (lf 1450033) (lf 1008926170815397978) (lf 1450033) (lf 1450033)) (lf 14966972615) (lf 141303956185273)) (node (node (lf 120409073868947) (lf 8412553050711841521688) (lf 120409073868947) (lf 120409073868947)) (node (lf 7010591510958326464662) (lf 7453205258689818394636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 121510733373595) (lf 3293467))) (node (node (node (lf 188423) (lf 3244383) (lf 188423) (lf 188423)) (node (lf 55528894275619) (lf 837768495193604148) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691421881) (lf 828753601639006240) (lf 106115691421881) (lf 106115691421881)) (lf 9003056068993060733092)) (node (node (lf 7600842271574581133446) (lf 94566456066059) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 10994520702001000833034) (lf 136353669906516) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12175202411205714526218) (lf 8781650092559614853200) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 110621361578709332299202606)) (node (node (lf 84022336846697872777953286) (lf 16644104312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864788446912544912) (lf 134706147819630) (lf 864788446912544912) (lf 864788446912544912)) (lf 1008921229322190992) (lf 17249018049)) (node (node (lf 990879889287708812) (lf 8412634115505134338072) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 106115288703129) (lf 855785093665898508) (lf 106115288703129) (lf 106115288703129)) (lf 1843421) (lf 3195179)))) (node (node (node (node (lf 155659) (lf 3440955) (lf 155659) (lf 155659)) (node (lf 10671579287) (lf 6863008545114027376684) (lf 10671579287) (lf 10671579287)) (node (lf 102816351084699) (lf 7674539170375017906196) (lf 102816351084699) (lf 102816351084699)) (lf 1008928926708908190)) (node (node (lf 614411) (lf 3375481) (lf 614411) (lf 614411)) (node (lf 1368103) (lf 102266795671606) (lf 1368103) (lf 1368103)) (node (lf 5033746499) (lf 1044936279626416164) (lf 5033746499) (lf 5033746499)) (lf 127008828350631)) (node (node (lf 14027071633) (lf 981884780365135883) (lf 14027071633) (lf 14027071633)) (node (lf 95119232770189) (lf 15301853284) (lf 95119232770189) (lf 95119232770189)) (lf 112713566560397) (lf 2023635)) (node (node (lf 2214797333) (lf 123154362794070) (lf 2214797333) (lf 2214797333)) (node (lf 169328347856916) (lf 5903624713299868942348) (lf 169328347856916) (lf 169328347856916)) (lf 1098999269653250196) (lf 3326217))) (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 15100813471) (lf 125355869110316) (lf 15100813471) (lf 15100813471)) (node (lf 1564735) (lf 7453205266386399789082) (lf 1564735) (lf 1564735)) (lf 1013431976714698912)) (node (node (lf 112711552835717) (lf 819738704125280280) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416508069) (lf 12483280954) (lf 12416508069) (lf 12416508069)) (node (lf 11953940565911115702276) (lf 936849888971980842) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1621357445551800420)) (node (node (lf 7748434236364146507923) (lf 12886007872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 9150566961834990714964) (lf 7449468967) (lf 7449468967)) (lf 6375989323) (lf 8523800631)) (node (node (lf 1269787) (lf 125352782102539) (lf 1269787) (lf 1269787)) (node (lf 101717107957911) (lf 7453160222693544607756) (lf 101717107957911) (lf 101717107957911)) (lf 8120967193) (lf 3277077))) (node (node (node (lf 4630814725) (lf 3342673) (lf 4630814725) (lf 4630814725)) (node (lf 2886000675) (lf 94566456410156) (lf 2886000675) (lf 2886000675)) (node (lf 105015911309471) (lf 999900282681540634) (lf 105015911309471) (lf 105015911309471)) (lf 1876069)) (node (node (lf 1302673) (lf 11543830572) (lf 1302673) (lf 1302673)) (node (lf 15637881009) (lf 105561572900928) (lf 15637881009) (lf 15637881009)) (node (lf 12027736546106338197510) (lf 1044943977549987910) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 925773)) (node (node (lf 14295441557) (lf 15033171975) (lf 14295441557) (lf 14295441557)) (node (lf 62126769446929) (lf 1026943867859796064) (lf 62126769446929) (lf 62126769446929)) (lf 62128917192783) (lf 1121531563521933496)) (node (node (lf 14832378011) (lf 864774697110732824) (lf 14832378011) (lf 14832378011)) (node (lf 9076653869361651826838) (lf 8781388846397831544844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 120410684874907) (lf 3244321))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 11611185315) (lf 12080300084) (lf 11611185315) (lf 11611185315)) (node (lf 106115691389089) (lf 7674638256163890004000) (lf 106115691389089) (lf 106115691389089)) (lf 61029942616135)) (node (node (lf 3288473613) (lf 12080701492) (lf 3288473613) (lf 3288473613)) (node (lf 11611234467) (lf 15301640278) (lf 11611234467) (lf 11611234467)) (lf 120410282221763) (lf 131407076245678)) (node (node (lf 84023517546408279781031942) (lf 112155958018059) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187619) (lf 6493929528659879837704) (lf 3557187619) (lf 3557187619)) (lf 6107603027) (lf 3187075)) (node (node (lf 990895282853150860) (lf 954846691403137048) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 136901614280857) (lf 1071957875780075532) (lf 136901614280857) (lf 136901614280857)) (lf 1826911) (lf 3178801)))) (node (node (node (node (lf 548883) (lf 3309887) (lf 548883) (lf 548883)) (node (lf 14966579351) (lf 819749698637578284) (lf 14966579351) (lf 14966579351)) (node (lf 846779546229620890) (lf 855785094202769428) (lf 846779546229620890) (lf 846779546229620890)) (lf 122610177917086)) (node (node (lf 1663115) (lf 3473785) (lf 1663115) (lf 1663115)) (node (lf 10847144912192639614982) (lf 12214517814) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14161584323) (lf 855785095410728998) (lf 14161584323) (lf 14161584323)) (lf 135805189808295)) (node (node (lf 1543675923) (lf 100063074762763) (lf 1543675923) (lf 1543675923)) (node (lf 846773498580123788) (lf 16643981424) (lf 846773498580123788) (lf 846773498580123788)) (lf 121509793800333) (lf 1728691)) (node (node (lf 84122774184073) (lf 9060728918) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857885867424759956) (lf 6493920523659648335884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7986667591) (lf 3260685))) (node (node (node (lf 1597603) (lf 3260743) (lf 1597603) (lf 1597603)) (node (lf 12953329817) (lf 11543756844) (lf 12953329817) (lf 12953329817)) (node (lf 69823350956087) (lf 828753601236353050) (lf 69823350956087) (lf 69823350956087)) (lf 1153045214430625952)) (node (node (lf 253969) (lf 10201653272) (lf 253969) (lf 253969)) (node (lf 11879637129) (lf 8412724206189379584058) (lf 11879637129) (lf 11879637129)) (node (lf 125908377247941) (lf 8191210146121038413866) (lf 125908377247941) (lf 125908377247941)) (lf 16712016101)) (node (node (lf 46732801155093) (lf 105558888153099) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 119854284357718) (lf 12819243183) (lf 12819243183)) (lf 7449862223) (lf 16712130791)) (node (node (lf 85232590957989897410068490) (lf 94568200896536) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101717107859607) (lf 6051225687487578062860) (lf 101717107859607) (lf 101717107859607)) (lf 1794139) (lf 3227927))) (node (node (node (lf 13221568645) (lf 3227993) (lf 13221568645) (lf 13221568645)) (node (lf 15235063971) (lf 94566456623148) (lf 15235063971) (lf 15235063971)) (node (lf 864796144299262110) (lf 7674701303260138422298) (lf 864796144299262110) (lf 864796144299262110)) (lf 57731139018789)) (node (node (lf 1433739) (lf 954857684640038923) (lf 1433739) (lf 1433739)) (node (lf 1044936280432230564) (lf 13691125836) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 113263053914246) (lf 1071978769453793374) (lf 113263053914246) (lf 113263053914246)) (lf 630829)) (node (node (lf 12147925125) (lf 15301927012) (lf 12147925125) (lf 12147925125)) (node (lf 11216124835161333678096) (lf 1117018059967430756) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 101553901350691461298487312) (lf 2105533)) (node (node (lf 12684845197) (lf 10201251864) (lf 12684845197) (lf 12684845197)) (node (lf 136901614297269) (lf 828755799320117260) (lf 136901614297269) (lf 136901614297269)) (lf 990912328639266970) (lf 3227941))) (node (node (node (lf 9739988966106397196292) (lf 3228009) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125905692565667) (lf 126455917625396) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557105825) (lf 999900283084193824) (lf 106115557105825) (lf 106115557105825)) (lf 61029808136231)) (node (node (lf 5435957257) (lf 98961818288139) (lf 5435957257) (lf 5435957257)) (node (lf 12550758563) (lf 1032278) (lf 12550758563) (lf 12550758563)) (lf 14698537163) (lf 62129856716849)) (node (node (lf 711652314142883974) (lf 1026932874555457612) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550840499) (lf 828750301493461000) (lf 12550840499) (lf 12550840499)) (lf 14295916691) (lf 3252619)) (node (node (lf 4228128799) (lf 1026904284635775000) (lf 4228128799) (lf 4228128799)) (node (lf 16711622809) (lf 7453376395475658784780) (lf 16711622809) (lf 16711622809)) (lf 69825498701855) (lf 3309873)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 53330676293657) (lf 837764096207568940) (lf 53330676293657) (lf 53330676293657)) (node (lf 12685107373) (lf 828750302432985110) (lf 12685107373) (lf 12685107373)) (lf 53332689952801)) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282290339) (lf 12214845494) (lf 12282290339) (lf 12282290339)) (node (lf 15235342531) (lf 936849888703545382) (lf 15235342531) (lf 15235342531)) (lf 9076843046387410583718)) (node (node (lf 10403094675) (lf 12482723851) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 954875278705459276) (lf 3288719403) (lf 3288719403)) (lf 990904631520952460) (lf 2007253)) (node (node (lf 88520954912905) (lf 1026940568519524363) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499191) (lf 7305577262904345001996) (lf 1499191) (lf 1499191)) (lf 8120885333) (lf 3211535))) (node (node (node (lf 1409359877) (lf 3195211) (lf 1409359877) (lf 1409359877)) (node (lf 15101075617) (lf 8412634126500250615852) (lf 15101075617) (lf 15101075617)) (node (lf 96111964126363120197550110) (lf 7674611231267590848538) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1876195)) (node (node (lf 385035) (lf 1026904284635267083) (lf 385035) (lf 385035)) (node (lf 15637733513) (lf 12885606464) (lf 15637733513) (lf 15637733513)) (node (lf 1026937276964839618) (lf 7453340386469849055280) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16040681643)) (node (node (lf 10268876947) (lf 105560632983563) (lf 10268876947) (lf 10268876947)) (node (lf 16040452267) (lf 125352782102614) (lf 16040452267) (lf 16040452267)) (lf 16040730831) (lf 2039929)) (node (node (lf 12550627475) (lf 7084369463003828371480) (lf 12550627475) (lf 12550627475)) (node (lf 105015642841239) (lf 7453178237092054122508) (lf 105015642841239) (lf 105015642841239)) (lf 1558297154224209946) (lf 3162395))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (node (lf 12013887651) (lf 102266661453876) (lf 12013887651) (lf 12013887651)) (node (lf 35738356162593) (lf 8191291202118238208026) (lf 35738356162593) (lf 35738356162593)) (lf 125909316706469)) (node (node (lf 1695879) (lf 1026915279751708683) (lf 1695879) (lf 1695879)) (node (lf 1044936280432214152) (lf 119860995244116) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1035941177349128326) (lf 8191291221909447508030) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 69826572574767)) (node (node (lf 7822230218758660702340) (lf 917511) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953460909) (lf 134702926594110) (lf 12953460909) (lf 12953460909)) (lf 123709085556881) (lf 1720444884563640414)) (node (node (lf 12684894349) (lf 126454038577176) (lf 12684894349) (lf 12684894349)) (node (lf 12416639129) (lf 8191120057635816423436) (lf 12416639129) (lf 12416639129)) (lf 14832853197) (lf 3260711))) (node (node (node (lf 1188963496839159814) (lf 3244399) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15369347237) (lf 918833287546896436) (lf 15369347237) (lf 15369347237)) (node (lf 9445602264933595545776) (lf 8191210140623480274976) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 128108608643271)) (node (node (lf 9731940489) (lf 98963563118603) (lf 9731940489) (lf 9731940489)) (node (lf 26941055131661) (lf 14630764634) (lf 26941055131661) (lf 26941055131661)) (lf 44535388921925) (lf 974931)) (node (node (lf 1253401) (lf 116557292945492) (lf 1253401) (lf 1253401)) (node (lf 12282388643) (lf 855785093397463048) (lf 12282388643) (lf 12282388643)) (lf 1744981) (lf 3449251)) (node (node (lf 6375596059) (lf 981868290106933272) (lf 6375596059) (lf 6375596059)) (node (lf 1414164371814629418) (lf 8191264172823892541452) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 69825364418639) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p31513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df404f4e4986ba039a3d7c8810f5d391e37b85549c8b117c1104e43811a3702720c8310f0938fe3e088329c7b0f7c1e44e3b80e21a2426e4e3989fa159271bcde5044d38d624784ea9b3336640644e33864e35ca718c193044538be0888e2a9c5b20cc41fc89d107d38ae04a833301cd366e03280c90f3a226c3c2807b000e2222303c75d0c0d20d60648d9b02d11e86064879d0f42226c4468785106a01e400484cc9c4f03243ce87a1113622343c288351c4e1332714c3c108b5371e038833501cd01fe03f8dc7044d388e0fe808b1c45389e004807a9c4b0e843f04e23823638861d08dc09c3f02c42904e1d807a027a70dc0f50a5a1dda70cc52500ca123c2674e1780ca133a70ac8450aa935e66bc80c88f4f1e9c06444418eba1102709c0c90f3a226c3c2807a9c2301940c381689c1f187c6864d759b8a21223bbc0650eed227e3ce80c8911335d414a4707913e22243834de7830e379a702c0651c0938361fe843e9c1737143f94e0981e6381e032807e9c0b010403b4e03830e03cc19087e09c03187c4c84dff80ca36426fec45f06ad360e30f85588fc301946d3886b0fc20a4c00a80071b05369e032878d0f76369a6cccd990531362600d80c91b121dc26fdc86b0fd520ae446882a9bf3094c18b483b903620ea3bec77d01911e7e3cf80c89b170ff40648d8b0365343606485591a1a1e726fbcdc7044137d603280eb013601e46f9cdc50f2937c608d81669bdf08446f6c33708ad0b8e04682e29bd710cc2304de9914a203644f880c9bcf019407981f50442059c6f2c7b70f9d378e3f5886b0f31378644988208ef71dec4274ddf8e461d026eec8a510bf227c42f4893912a224a3d2c7a50191214e44f88529a6b06041c7480b86da0e3a3f2c7e51a6a0d423c1c4610f06202a6edc72d0bea1d8a6ecc36d0719375e108845a9adf0dcc21e84009143228c4508d6e8f571eac44e87869bab0db4200880b1146223c3a04dd38a7e039a6e8c54b0c25373e0378215076605d26dfc36d1b7d373617280c91b121f9a6e5c89b0fc9372644687dc9b8f1f3c6e2c88d0f11370e0c382209b83019c0648d9b02dd36fe1c6825d080136f6451880a9b770e346dccd6b0e8136de3f38da106a5067e029819e9adb35b43a04793913a1e4a6a9cd5306a536ae0468069049e36ac17287db1b6b22743f34d999b321f726cac23f090d1f660348daa8efb1e7444d87908ef703243be87a68edf1f643f0876f0ef61e1441c8d949b671e84064477781921e743d0876f0eee1e1441a8d959b2a01ea6d8c0c9099e1e846d7c88d106936b63f0886b107136ae12782949b53123c2cd84d49b4f01dc00281669b4b026c1a88da38f26368644e87f09b3f025c6cec53901cd365e6cb80c88f6f22343db4d9b8f6e366644687a09b2f1e8c69481668fef1dec3fb4d958012133a3d9c89b0f651dce03387729b27019c02080f3030e364603b8cf3819233cc3c247c591021f126bfcd7f0fb1363e0fd81669b1b226c3ec47c1913a1f02418c89b1061362e3e08d89913a1e7a6c3c47108ad36163e582229af335e43d24773823603243ce879f0f421dbc3b987770f961f043db8223036a17c40b447b98f7222043ef4d8382ce01dc6c0c7b31aff226c3c24d7d8f9a35ee44e87aa9af30a4c6bbc77b0fc135d63f080c90ef61e920e4c093039135ce1278292839304940e44d7186a2354e06487ef19e7226c3ce48098126072222ac72319e5114e22a80e108a51e063c0880884bb354c405425b84b6097438c4d6f8e461d8a6a3cd47101535b61c78d6b91221ff644f87fc9acf1c846b3477f91261dfc41084609ad30d1c2304d6786ea0e5a6b2c131071d358e39c871b0ece0f743a64d618e0a0e3a6afcd2300711e0e3c1881c9abb1cbc3b14d59884205346ac4d5b843e118a401c8a31005356638d837707de0e5a6abc235029e07a23ffc7ff08c61dfc4104d559142354e45187fa9aa30dac1c74d4f82ca0e9a445c88b0e0d3536096812b0e31352e430886f10212176451885c9a9321746a3c8a3111d351611f86369a871dfc40383a69a8322543ff4d3f884e1d6a2b5c33d05f108761a7821d08c915862b080d30ad5198e38e86629a7b1cbc21b83a49a77007c01a84c0861b094c18682f88c5b126c31647518eca1d4269cc3531a6f1f6469ac89b0fdd34ce20f84169a63033c06986129a5f151c10b860e9a5b10943ad44d780e6135a0cfc06d020e067c04240018012001400085270b3213340b48d2b906e34a644087b889b3136433f86870e31349e20e83770729349606c80df0071348e12a82570e313486039854109ad347e2a580e69a3b179428e4d1b8ece1d4268cc7370e9d218e44d88629a2f1c6c3a84d158c4e344e29e85689a2304341b34d0f8aa620c4686c89b1089342e19c86ee8c5b025c2a084fa8c5718b4315875a8c4b1894311875a9a03025c24a8d008c2301cc24984d88c1b1844071860c9a1314ec2b44d07841a189c29e86129a0b01b429d84d89a0701b408580849a03142429c84fa99ff14ec26b4279851609e401c4cfd885a1d6a67dc5ed0eb533e612c82f890e3227c4384cf78d2a33a267ac123025a07a2679c7410ec2223c678c8a311412cc66788b310b3e2cea678c5a30b522caa677c5750aee00e2676c701071933ae1b9843107fd33a612c833b0555) (ReplayFast.packedGroup 6 0x3c246c14f0b8d161a4438c4f098d9e154a783c5eb0eb53c1619b83669e07127c24e87189b1702341948d8a9e0310ac1ca4eff8bca146277ecd7f0529155e1d085570f720a4a77dce51098111de23d84770eb53be629d84de9def057c2f581ea9deb092c7028d7f05253bce386874a9de30dd41ca4eef8a8e137a776c52910dd3bae037821501cd3ba631382469dcf00f42828ee580f23b8e6f9809c9dc3085c0ba4edf86720d9a76ec46d08a13b6e31f86629da7115c22c84211da539760378e5c9db303ac01e80789daf0cac6d94ed587fa0ca43df8dcb1daa00541744ed587fa07f40d94ed386fa105a768c44701cd3b3e19b82191c993b3610c8d1e9d971bbc764c6450d913b1e31085529d8b122c2664ec390361f8a760c11d02f9395610a806f1ca93afe111809d1d7b1e4c3e64ebb8a9639e275cc3210ce21bd43714d1f868a347a75bc54709b93ad631f86c89d671eb43ca4eb18c8a1a7a757cd750aa53ab62a384d69d571efc0da4de381f201146f14ea986da0ffa753c50501393a961cf84509d4717a42c44de385fe378a750c38d0ffa207c2304e9f8c42088a00dc1691a52006a74ec53b0ac50f3e08083ce9d37034406784569d3318847038e978f1636fe3e88222827336fc09c4de58c3a16541118de502d13a5619086710dea34e669c82949d1b03ec7464e938b3605ba70ac86f1c293a460a2827100713a3e2c0813a9d1b18846c2c86f1b093a2e10c8e1a9d131b2431f864d051937f607a82ff1bf93a1e1278d8d1b960a4c174839f1d0b0fec2284e838b6e06d2740c66d09bd39fe6e2807a9cfb15243084e1d81ea387273dc66105b939e61a286ee9cef122c26749b98d9a26e273ac3451ce715240734e71808a026a6dbc31f1b6e0b92737c34508ad39b63d98d8e9cd70fec22e84509cd3371403c4e67820a144c0594e61892613126f1c09b1bc60b923f2c08d05fa09343f24e578b261332728c499092e1c6271ac1ff10dd388e03c8d811b1d387637b852b0aa9386e1a284589c2f200c3fd4da581de011c1828da49c23061c6c743cf8c5615a21e3c3c70e220f3a701c2991b5b36b42674dfd807a026a064c0fd01911dce0ff877280ff019403f47e5863e1f926d2c0891b4937d60448e568efb02243be488980d222226ccc0691b3137563948dd489b301cc26c4dab811e386a3b7c06b0edd364e0fa8d929b5303dc2a94d838a52360a451c3231bf9227e0478e348c0f14dc303489d865a388a44dc52f1b5122560448df4911b07d4730488b80e63942443c1f51c2122160fa8e029107149c70b48818112387243ec3271b5501ee032807a80fb019403e407980ca01e20d9c08b03650a4e0348292813f022404f40a181120282172c08d05c906d604581b4836f022c0db44d180d61342267c06b099d026e044809a89cf023c27344cd80d6133226ac06b09a9134e03584d2852f01a414b429b80d20a6a14cc069053105be033816e82d3019c0b4416b80ce05aa0b6c06702d9059e033816689cb023c27244e9811e13a204ec08901390ba604682e889d7023c27542e7811a0b9a43dc8951115201e44a88068eeb22343ba4877911a21da42bc88d10ad1f5e44687d68f5b22343d6486f9136227a3b6c89b0ed920f644d887c904b226c41e4823904a208a409c82510252006412880090c321bc4304875910e21d2439c8a310e5206e40d888490f3206c43d486d903621b242dc81b10b5213e40d884e905f206c417486b90d6220a434c86b10f1216644088689053220442c47d191021f423b8c89d0ee11f5644e88288ef322743ea401b8ef2006a3bac77500351dc63b8801a8edb1db400d407781e6019403b4e3380d238ca6c7c11b00ce363a6abc5eb1aad38360f98e0c9c7714ec71d456b812a15aa3a8c71b0ea1346638d8d18861b02541864d1b8e36346a67fc07319fd39960858d089a2b043c68a44fb812e13ea059c0910165199638e866487331c841cc439b8e420e6a67bc07119ed0aae03882aa85f3025417c4cf9812a33e23a4c71b0e91162638f858882eb01bc0ba417b80de05ea0bec06f02f90216036808482f301bc0bc417780de05da335c71d0cd5199e38e86668cd31c74334458f8e3e163a2c5c71f0b15161e38f85868b1b1c7c2c643978e420e5a1cec72107390e5639083948e971c6c3a5474f8e361d3a3a6c71b0e99136e03984da89bb01cc26e4d278e42349a690c49b1a4133a60388ce89cab0d146e947e58fca0b926fbc06f0412066c0ba40779bee01da706c08b1ca901fe310807e9be3192c01c4da18a2615923f5c76b0eb51e263c4888d0fe60d44368835686030c043f341e780de08240cc817483cb079c3ac81e48fcf0c8c07c845f06a11f1e6d087e68f3b022c0fe83fd02360cb412782e90fd621ac3e381b28aaf07f403483a11be1032606485290c3e1e7444d87cb108a089c1a6855689bf01cc26f4d73841a185a40bc86b102d1216196806903fa38342428d728fbb1d543ac847e890b1f74446881488fb12143ab847c9087206c42147bf91361efa731c08901de0c14023809a9cc3045c0c081669cbf024c1098e4c9cbb08240734e5b82e204ba72cc0571a05395e18280ef1ae10a560348294819303f429480c88f471e8c0644e55823206ca729c06907423662728c1111c9f14ec0734e4d8222392e29e80e68efb)) (q (ReplayFast.packedGroup 6 0xfcc45d85991216062c613893507c201cc06d80711956037445783a108b2336a49ac3f7184d242e039806f00da2dcc2cc8b889177309c06e80db131e2df44cb8c25126a2de445d83e308b22e1c4854b7981b60334036817f043e091c5bc4c2580de01b45b983f507ba22ec4858189170e11bc5bc4997984e0fcc0378997131e309c06e80db126a309465388bb07c6116448584371855329e06d80cd00de05fc10f82471841309661383f7031622ea5bec06f132e037406d807100da2df4612818b11760fd41f1893508b2242c21b8ca6984f42040378073199a309c2cc894aa103037c06d8614982306245b841838306061c0c68c0a830730440c18c1ea0ff0a6c3dc816ea0fb109c1234b8780de01b45b983a1170d41ee03980710e6e3ac283cc0dd01b601c403783c70e720f3480d837d08ad41de2309075904622aa7ccc42d1f3141ce2f081c303d141c63fe838ea0df254445b821f125d41b62158cfaa0d717843ad506980e601c4833c63d0d3d419606f80cd0ad1418e3c58837099a002403c50618d7e1b0434c4f2583ee3c9282fc32111111dbe3b78294a0bb1c4c38b8262a0b704ac09081e8a0b3092c82bc32f052941562a98e7f9cfe2122829c05101fe0212828c023005600c401b8cef0b15413e2a484de9c530d04714504d8a1e412e24a84faa0930c940778db2a08f172c40450458166410e2108cfaa08316e40db4441840a0cc4220503f83f6046c0b7503d80ce080c3d244a389461c6281dc19502ed40e62e6862ca06f0c9c14d503590361b8a7cdc41b1f3540ce0378177005a039a818c41b0eb540be3568dde9a5b1da4696502d8e720f843a646338bce18ca815c3d51f4940a61058fb6a04f13cc28f4f7d8cca198c0318f7ca04b1d54276851ca0470dec0a4839a8b7717cc2dd5021885a02c418b501f886e118a764c097012a3b2280ec73720371d9c3a5501984f60e7277ecefd00f5405e6598bed05fe32f280ac70f0e99404e2118394a007036406580970122400a121c243090d403e04b80951d6a0244018801d201d40462f6851c92ef1b5c4bb48e1812e025475a48d591c22352807c4c50a3d238604b80950da63ad44705009884e02440499008a01b10f422a500b91221ff46ec50098bce08fc0f54977812e025436a8976a00f025c04985dd200d353e39a8d4e9def0244016801d01263bdc0f250078ae6175a33ec67d0e31401621490049e6314b479849779d6a25da802c27b0631350e6a188a69edb1c847b650038ad214722dec5f30b7937ce01e80791be62202800c23709013ffe04880930bce08e40f54ffd8db21b1a43dc87b114d3e4e2128f929ff736040b34ff980ba02ca7fbc25f04c21c627fac42d1f013fce296848f09aa38b671684ea9fe314c4247867709a93fbe08d88349fdb023c297886e9fd70cb41028db29fd305441ce4fe782060c2c0594fe58e561d827f1c10d1fc3082c0734fdf821a3f7610680e69fb7152426e4fd98a7615927ebc33306123f5612982f89fa701540424fd18d5a2c427e7c6ab0d522c2a450c8a1111d3f367db80e70126105a7e5c50109fe2e7278ecf1d09993f260c58b8a9f8f37742de4f2d821e04045d143a98a4e3cb426943a387461c041d44fc5807a140404e4fc38b7213927e0c05f02bd3efe34a82aa9f7b1d943ad41b383f6046c0d94fbb9aea15527dcc79301393a3e0268e8e9f6f025419e80e68f5716043d580789f6b045c08d8b8c8f571eac09d4fb38256202241ac06710693ec603180389f5f191c39d871881530d8c21280a9062d1f1e18f83510f8e0b8a7d6c31f049a0bf41724fab8a6a19bc2674da39b460d4a7d4c6f706ad3e9e107812502f93e0e2a08f829f4b0dd421583969f470844206833d08a13e86206856a9f3f040c0594f9d9a8220827cdc44306fa10427ccc5ed016207ba7cbc4871d9e18da7cac5e70c613e4e1af848687df0fbc7c8c14d072d3e3e13d83949f1b1d9c3ad4f8b8bc6161a7c4c33d08b13e1e2b985869f0b04142b34f838936137a263c0b1063512fe25f8023098d3e0608280b29eff01742878f7d892a13027bdc5dd0ae616227bcc377082d3dde2fd85c29eeb15cc2c64f738866100a7b8c4b70b193dbe1b58437074d3db6211875a9ed712dc3344f69901e35044054f6785e234ca7b2c63f0d853d8e11f84809ec3177c27985d09ebf17840e185d29ebb190c01c45bf8be616fa7adc33d08ad3d663ea88469eaf05642c64f558c86190401c4f538ae617427a8cde108c53d3e11e822f01cd3d360ad839a9e97053c2c44f49885e118a7a3c2f10d893d1631f86649e870bc42084f4186da101279fc35f08fd101e1b9843d080d3cf62b785c09baf0cf42068dd69e7701a441c8daf1aee36cc00882949e73023c298886e9e6f024408080e69e6b177c2eb4f338f2620ca798c48f1e5f133c796ce4100f53cae2a382070b9608f43074f29841a043c7254f2780ce166c44d8d2b02dd2236022806701da026c44687b30f213c96191845f087d3c8e32286c29e43179c0f74f1f8086133c78ece4100f1079e09281e68c6b1bcc33786e28c5f18d43aa862e9e37026c75e82229e33117c0fb80769e2f0f7c0be4f1584020e840b34f13835a05d2788c4931d5936de17e824d1b6d35e60458069065a07f46bc4f0f83be1d6a786c59502dd37c63268df09e13) (ReplayFast.packedGroup 6 0x3e9c0d351918b3e2bb28c7c4d70d392a8e39187290e4a2a8a8c6c177078d462e32182730cd1355e2f5814f1aae3fe40f65189884245e4209820b03d1461e2f5858ea30b104c20a80952301460e049809508293bde2d785a313ad337e06580d5048e3bda63fc9db0b4e2bb263ecc7d19be188463f4c7d8c3a186c63e518187060e1401c517f812602440f6517d8c86098a8bdc24703d545e60f481ed0202091a8bbc13b1afa088a34dc73b054e18f4359869a9acb15b43828d64a0ef41dc3b051758bf6336a34fc69f0d3645ce2a484d6a2e31c748214d659aca16328b7c6b50e95407635a901ca2db1ad468c4f878bba3e1a8b5c4371bb545a615b869ca2cf1cec3248718967b17ec2f98b3ca2cb17a405684b90a41458e38a8410a2c31c6c1be87390e311dfe3bf8740a2bf0df420c515d886e242a8a9c34722a5456e4358838a1bf0a9c86f51598b362e92434c8691071455e39c83dd079121ce439888e9e93086c7a44f5d8cd6199425d8f5c9ad310bc6b451558e760f328a9c21b08c945461f0874aa28b1c948a2514f8db2447a8a6c26922970dac1c650ed8bc2108487644a38942128a8a4c41b06fa110c20950df8e76437a8a3c57b038e174a8a2c6a90e8135866b08582a28709fc1895141892a442a89fc5390ad144f639b86a29523202c1c7836b152144562129114a277025c67785870b1212540a38038a2731ab453c51378b5e277289ac0e308b135266a485c09eaf17a425c8f56a2670f641e35131884a3e32897c33d225b084422b512b835e3d02894c0331011449e38285c0a24b10b405891069f7b1c6c7de512384363e62890c7050719447e39784370ec108ae11580e69a8f10cc6ef8d471d5135ae4058d6b1bbd443688688a6a23b35543b0511b821e15a2883c35f220d1d7e39586db0ebd446639b8698a20716ac88151178b462b727cecd511f3a119270ac0fd1c293e3638d8f8c84bb3d0412e8dd8a22b0d7c18d51138d661992888c4bb221f0a24334510d9126377a7f2c6db1fc9442e13f8668a21309fc332510784fe0c6a882c5a90b3a2bd2881c59d13ad44066f48760a1ff16a453d505581ee415278dc0ed1e353c4e10b8f129d230a047484de583f237926c5c1fd1b153a6607b8e9880ff03dc03f50fd81ee432a84ec0f92139418e07b9062a09302248244fa981fa3ea27f5c0691fd538c60798e30875303dc1d44f2784063c9a31ac5350c69155e19685569bc70c7c6f14d1f8122347a04fc047013d41060ff9040a04f177c8134f0d84063c327cac2391f293f463548fd09d4f03c47534fe3866e3f8a7bbc5711eed3b9e0788ee69b0703ec6c148a381f2228a87dc53109d543e6296889e8c0f0814303489b80d6226a877c5e121dd43862ee90e0a183149486050b9842642e27c8c42b1f21425e02290969c3f17b470f500f8bca403a81dc209207538a610a8e2887df10ac1f74fbf86863efa87bc4371ab922060758880a1bb0ddc86e50478426411a186c33d061940ae0a6902a99f30cec67c50f580b60a32879d0e9125143c633b876ea1df070c2ea50ed838643ae2e98717082d43a6045808d1e81439e2a590e5867e039a871c6ab0e8118ce11f8632a1c3070c86350df86fa0f2286ec41d08211e863d0800300263c725c4cb89052d436e38a869ea1b3061c79750d781ea1dba86ac7170799434e6c08078a1a30ddc20e841289a3122c2684ec182f63b040d650cf85fa1f9a3b7cb890edd43362a582190c2540de127903696b3178c2c447318e621c9c3968b588307060c5b8818303122dda589c6a70d5a2c4a7e7cb0d1f9e2c2244ac03d1129411e09690469a3f01b407f8d1ea19718842ac50c984960cb414950c78ae6174a862c6490071430e2498cfea183123427f84e4a17f116c22c841b082d42f6341904ea17704b42e788088957013c32b84aaa173150c2e68612a16f192c27886c2a16b09441554f5985e20c4a686c32301fa1bf4686498f8a0a012407885270916263c76288331b5e1f5442484a90b56154a4c7c505009203c42d085a509523d642a9498580ae02124bfc98f130a168c4bf498f8b52167c4c750578cee415a859c5ed03dd42c63ca87d704d942be2f4858c861b102418650ad83ea03e441a50ab873e3e8a854c0dd019a0fc41b350a78afa1c62852c2032147166c0b450a18a12340484fcf7b09814276182809aa1370d3423250999cd21f3a84bc0ed013942563d687c2984b01140768c24a1271c4c2c650918ce60c8407c8f3b09aa004c00c905ea11f0e84442508d8f0a01e204fc305013d422e1cf8d98a113092c14950878db610dc7f2508581ea0c8443788350f0a001403c5083849e222274bce9700f141e633890588fb30c9c3ec48a19142377a3f8c7790fe141ce6e48294a0df1ca46dc8d50a0db070c1be84129fdf22443fe8d509ee31c848364f2f865a3892350c7fd07211a76350870d0d393c7e00984d49d671ecc0b34ea18bd23dc266dc7230ebd333627986c29957092c82f4ca78842115a615c48f09c9309e0fd8fee984b0274759813a98430f8483c4b898032001c7974b87884241ca5bec6cd12ad2de64ab8b738d9a25824cbcf33013924d639c83dd20350a467028785052221ba485c36b1d4122ee2458f1e915f420461388af11760fdc03780db019a091c8378c2091770fcc61348af984e))) (q (q (ReplayFast.packedGroup 6 0xbe413086c2a50b18740fc8e308f5700fc3d5447583f605a2235c47508d61d6a749c2031d254a0e31f86c4a4e749cc40f50c78bba431a940c42724ff1c7c783527d81ea01ea93dc2650d4a0b6a936c6451e8d25463968d431bb522be936894b12a2168c4578966a4db49b44a85279a0ea480a8dac5e1236949de21084129b5b14d41258daca4eb13843615273901a49c61b68400a4df168c4a8526d929617d44b4526b8bd2161a934c37308620e927a1c41f1e85499e7a382f122c5441e2129106a13b011484e4fa9864a3ea2932c18124c945c60589170a3c710ac8f151d78bc2475a7a5c5eb1e9518ce3b486329a3f086468f4f59883e3d6204fc0ef013d3e563b28f949ce303b473850818bc2420290ac41d242940ee08e903aa3771ce43b291ba852301a41484e69830a39a2064c1f90191365e0338d969d0f0c9c743477381161dca6d6c6771b5a415a932c1f52421498e0218078a0c71f7c3c58079000e0a5278ec18720c634a44438017000a3c72613c08b184d498602a8d5e86b70d8c1ad80e6a4bf10b42af525d80a602127c7c4291f1d496e03084c0a4b3043c6e94f519ea21d0292bc3391fbd49562f98d5ca2f7024c048917aa4a7024404b851e985714bc2dc8c2aa4a305c41e6524f8e1e1c44097524d896e198a012c4210126025406a80d71da60092925c73b054e1a7a924c0ff0165491e32084b50cc54916321827324870a7c13152418f821e1a91fc6930e3148f6213823f1e4126f621989bca477086422b52398ae615dc40452379eb6082c10881eaa46b190c13b8664a467081c4044b4980c2057a59ec38110112ce659e8b39169141a601c81bf2309396e09f8e5a8e631cc483451fd829e08e431881e5208e1622145c28b23f948c61ba8faea23b10cc88e8dd8957b2af42cf8abea45f323c5f68303196548b60a78f7aa4570bf42305229896a15d42c652278126025420b52258eae07ba894d12905f145ee06580d522f5206604b88188c27184c85c92238432104a507c4370866283a910c5d5243f14f430a50818382420290ec33306721b1290dc33305f146ae06791aaa43310bc22a5217841e05da753c0491d4d48561bb8396a42708444044819892a00e2372c6e510362062908c11702d1483e25084faa41b0f341e4920b842a05da566c63f15991ffe3ff838ca38b033c8e251fd885647f2904d1170bad481e0e681d103593dbe3978f6ea40b166c61352038866118a70bd14b1c2e3dba900c1bd0ba547f613c91f523f947fe39d91ef0e3147f60a28396951f10cc5474ef7807e01e263fcef718fd47ee1e691f982521c628fbc145007147d61bc837b007147be1bf91eea3e745044044e6780ba399a8f8c21703552b3656686c4a3df0e0401c51ed8a7a158a2d7d1ed13aa16bc57051ed8b5a16a44ed508580d2421274cc1931d312ce62fa8b38a323464457351eb88661d8c6f48402a047408c1cd8379007147a60ad839ca3cf17ac6778039028e16224fecb1b13fa2ba28f2c0b12021478e0a6839ca3631c5c1e45101886644042014ac195922af42d48ac093fb16a458349f588660ffa4e5c431139527ce4f989fd0bf627d2881d103236127fe4ff85f113f51e8603587a0914f201c45351e18242048c38c51df81a6038c12351dd87020f2211ac20d0c2908ae11a822aa2e317b428f51418bc21742886c3e30791402e8058dde959b18fc364854504fe2b32875c4331fc942062bd85d2a0d31c945a04a8b8e82377c5454acd885a199418986b31a1500ae216863f05e21b140158acd038617848758415068a08647694acd959a45022dec4370b792b36178842d016209fc18c49cfa21a336a290cdcb0f9500ae31f82f10d8a1b2404b871d159a42048a0871d159a0bc431f86c90d8a15144e7802b0e22025c21680b10bda444481084f10632460468590690cc215a4290514185e218fc36486c50a8a450427d4ed1888a3b42840c9cf085a070c2f090eb082a42047664acd8bce34b2015c097085a34cc20881bb03861114073802b09f645c42399020939f10b40528363062d27364e6859f139a16b44e749ef8b4e27ba4e6cacd0b4e27322d0cae713c6168457a51db9452167c5154adf95be167c57551d99f4e07a282ec29f20b9475e0e185d6a3ab0c1444a502d8eca40b28e9c4ff20a9474624984daa39f0b747e982d6a39b47041ca51cb886e11828e4c0f300f5471e41f8846a38b034c30b455f8bce3ef22aec55f0aba039a862c5eb0b11191e32390c4a2cf459c01c51c38386104a523c5a30b52291a8e0c271050200e22dec5f30b7a37746ae4fc78e5a15c42fd8fc70ec546fe0d781e8a03b0fcc80e4b378be617d459b51bda1ee35548a549f38be617d44f951bb87c61d328dcc15b03dd39ce0398e72a36f00dc2be51b5838646220eac1d50eb546ce78184dea3632b742d289d4a35f2bb42d089daa35b034c30a51ab81c6159a8d4c3eb1f210fd61fa8d1aa34f466c8d2c05d03d9468e1f0874e9f13105c7c48412a3431cac578519f885e3f928cec3f10359119610f8464a33707a40f68101016546660108037098116f62b785bca32346444f151978e5e1d828c8c5ab160943fe1b5872907492a2e3928a8a94e729cc87f8a6ca22f150c30a4025812600948c25105a322441488b8ae6a32b4604208519195c24644582519383d2) (ReplayFast.packedGroup 6 0x2e3a1d8c3b117314dc603487a71112210c00c84ea8613034c19e830906cd420e0469082a6df2e549b6cfa317194dae14c8d991b1a000c846535fa6ca4d7a9b4c6770a6a36bc6e484cf26cf006482b536581fa0cbc8784ecb843214f4036810b1f6e0d1476680971d95392e296852717422e8c04b8e4aa6c7064c70350358dea19c41909361002240d414a5361864201a43d2886b0dc54d7e5b4935d858e2e6281ad0350fc53bf600180111df94d6e6908ba0a563023c2928d9a9c4b2e2c7e48e249d871084859423d9d762e6c0fe8b8d047a42e243bcec305291fbe9a98b988c6b1bdc19280fd0c6a0d4c33785270fde21fc95847ef8dee0c9407e863506a619bc43b86d50d5d18d619286350fdd4d5e5cb832501fa43c45c9935726b30abc5cc5357972e4d5c5d3832501fa2e44020807b0f0a18d641e8634a6af0c9407e90f117264d5615e8b98a6a707c49a98b8f033605ea9a9c1f31f4e2e329a8d057173d4d3e1698b98a32306745cc4c6ba6521bcc37a8ba3172e0cdc4454c1f8cee122c29a84d49443093417e826b05c63da49384409881210b42b546818622399a33ec6810cf9285e21680a503dd16be2d79190941f187c63549d1941e285c2188a20939726f44e589d0938342d416f49bd937a27025bbcb770316307a6e1c0f31b8526fe20f89bea403178490045198bda146260dd34f1836140c5d1534f8a0a13fc5d0534d87fa0ba273fc0f71cfe4a9a9a5c1f50b3205b2865c52721954cde04693369be703ac6f9534989fe4a9c9a3c847268b20fc27352a789fe4a9a9a1c32f1b3534ce07b85591aea01e24dfcd33042210424dec9bd137d1456082851523d944f6322913ca683042c92e51a18cae2b8a547c437151d171639691a08a1b14342e292d8a67f056c99f4f17835a3c5c0d2533f885617ac8bf533d829a45fa99dc097012a024c20a84190eb21c5c2eb50058122025480253398bd212dc9294ebd9d7a43da99bc3291b2d4cd620d9226a6671c4438a8698a3471ce48d150db8e22436a998c2fd172d4cbe5c8865717394cb630a85db0bad4cae04b80950d913cfe2128f3e9ef3106c20a4e3f812a024c20e8f789137226c71f9040a653025404b80d901ae3b2c3634ef99f063be428e5327806e00d41c3532584f6478a849c5e9096e424c7b55323883e0c2c19b84170422039a990c039038e4612277c4b109de147a887c4bd221d190e32182771ed54c7e13f8f6aa63b151473c531b820e3f4a98cc46f1d1505ae08b816a852f092c14b4db98e5236e48a553179062215298ac1c322914c4e03e8e4125114b5e285810525ad4c461788316969f08fc3184b2385e23e6a590cb2316421b3c5a74b238da61b34591499781e24a242808996a61f0804908530d821a0c6a985c0f724c54c2628090549ea31ca47a85307834a0b4c0d35305961a1b3458b53038b5a278435689dca33b2b8c3568ae4940308dc8ce49f78b5a27da4ffc10303dd27ce4f989ff14014c0632286c4a5ff328c61483a119954bf61f98f3e9e0f1c7c2168f06a5f703d470252f98bd212dc2c352578a96495a8a8c73922a143be27990eea5ef152c2a18f22a447084c9114c9586560c9c18f8c94a5eb187c11252f380ca03d418f87a29b4b117c1918da49c17382c7024cdb8be6336a8bbc11703ea45da924c05124914bc621e837307fd4bbe1e98ef0a5db025419f9258a5d70cb414c51b18e1e46c2974c673256d380e339832d1c0543c629a90f0a4cb166493252e781d601ea972c53b09b91e0e67584310f053af683a901e9d633ac4377422981da425c75e8228a163011c18290b1013d1fd63e887f49823064c6084b6f832606245b752e3823605a2970c4270abd4b7e08d81b4a5bb109c0f54ff79fee0be296dc5430b9a412a96cc5432095382e7058350a5af14e42b25099a132089a96ac48f0a5a133a969c6d10d9a28ba968c0cf01c61592967c59913ad10061b98400a59b085c0bd52cb80c600e425a92a4a59302340458bb88f8f093417e87c68fcb2e5c5c887e517291e765cd8b8b171a2e4c3ce8b94a58f00dc01a83871ca138de0fa8e36a58b07d49618e379c6e059a961c18117314b0629e8564a57f14242b252bd905e1e6a95dc1070412091a74fc0fb1d3d1ac631e86b10cc945e68bc820903d1485e0929216a573014c0af48798ce241643f188790d5d4ade79d84cf256b004c959c01911114ac636886e2a2b7456c37152af8a6e1ba2956d05305a93cd62798f34a55704740bc52a9842a05ea838c13720e14a9e2928554a54b018c1464ef387da0a0c95283950eae3bcc33252a58e2a19920a0d1f5007205041cb439b883a0e6a951c15b1f4921ee43d8762a543150c27d52318e4248c2432c603036a1f04432529f8db61aac806529d868e0b72118c231089611f294dc35f1eb1444e31f9112a53313e42e8529799d20b5a6b3c3db046e11f21e8c3d11acd4a5603188189f0b142c7c247498eca1d22671c52f0a5214dc6714e178e5e385a949c6770ce2333a86bc32121ad350e3978d431ab936761038093021e3672787c1e11e1d391e07e8e469b0f082c6c34e1380ca384a920c03f023203cc0da924100f14a46101859524214a3e2998ec4a51b149c2cc8ec49c97042c03682191c954a2e04a833b01cd4a26296848f09994a1e08c81f303693b962818ee484c3)) (q (ReplayFast.packedGroup 6 0x19cc5c45331821a3972786c5251c0712342734d0d85722e5a357cb9d09161aba3f8c2b7057e2e5c31a8ba68f3b0adc23e44d18342121615d8b9883434f0c5c9934f174e4ca4083806d278a2e743f88ba30a7e4cc45cf848b03422e54814833f17363ca472e8ba5171614cc1d08e0283432e4c9a78ba726622e7c33993c30fe22e8c9e28b9d2652041c036879d01c20d145cd81a11a1a1f645c587e3107613442c9817b242e2e941cf8b8d1dd211742424d0d874238cc3f1883b0b3213423cec2e10a7e1e7492c47f1a78a4f0c5c9934f174e4ca4083806d1a1a2e7c2a48f0d172a1fc4073879d9cba082c103879c8fe34f0c5c9934f174e0ce45cb80fd0dfa4d741278327173a2e44997804f05fa4ddc3f8826ca6632e4c9e18f0d172a093c9a78ba7278a041c0d08fd3010a2e4499780230076413c33687d90fb61de45cc826d059a4cc29e1d3c3278b068402b810701094f0e9a78ba717262ea49e2935d27854f169a78ba70dea4dfa9e1cb91265e21e29e0cb97277f0b3c5cc53bb89be124c5ce4f0d8a92041c036809520520cfc5cd80e71cba0cb4106820717162e941d08fb51e1a1eec6bb9089275139d699486730ce22e7c73a8ba88537080403383a120fe36cc6e08dc9002a0a6a83fc00f002241fa69bc6f701fa0c741a0833d17262e549af8b910fb234dc9bb505f811a093c82f503f863a0cd419b8b931736093c1d0829b0f7240fa70ac6f71c294ee69d88226a1fb07d40fb8d9397160f045cd43a98d2a2e7c3428ba701d2034c06780d101960ea45b4810b020e4e845d18b8f172e1bf418f82fd06a61fe442790ca875303a4020807b0f0a372c1d48fad172d0ea60888ba30752149c2958b9f0d2a2ea21d4c10d171e04445d180e901a6033c3d98831008219b40468b5b21fa2e7c1d4888326f2005c3c587d11b26030c194832b17362ea4346869327722e2c0c3859b02ce2e941cf8e8b0c2a117430c8226a7730f040be91f9824e47e26c9c0651b2621bc5c581f303ee2e345cd83c11f4d43f60868b8f02222e8c02093790cda1e143c78d8d109e4ee45c986950d122ea45d386f321f94ee61268327052935fe6bf807aa76b04445d193b901d204245b48111174604345c793b51726023406980d116b64efc5cf93bb0556364c1948b9b077a0f0c8d953bf821a2e3c0848b69030e07d4046806502222e8c0748f1d0b3638145d287851b8a21bc9ad832b17364ef675d8ba8a77700dc06984dea773149429393b797423e0c5cf53b5811a061c0fa83271dea364c797839f0a5214ac5cc8b9b174a2ea49d9c46d1d154ec60bf81871cd705d45c542e3863e0bf47058e6b05c545662cd915883cf080c0ff81f917162e345c781e727174e2c5b453af90620ec467b8ce9173e19b42694e0f8a52383a9d6c219265b1afc9968616a75710348238219067a116c2a38b5b077a0f0c38c868f23653b7676e8b9894432e641578b9082db01b43ed87df1b6a1de4694816d02d20e84002811b1f6a2e645cd8093058e08447db8b9101ce2e5419b8a21172d4ea69ae8b90a74f005c00c81690f720a529d2c837107234a46bb8169002a0a529d1c66d0ddd4e86036810901cd4e7e5d28593174a20c4975817f01d213340098009173201e41db83b31b8a2e4c7f58b9aa73707dc191886ea6b702341948db2a5d73c5c975819b83362e62717c321064e2e5c7178b949e2f06649ad8f1717454d6e293852526b62e7a975c1ad076e2e4c5b4817f073e02ec2918b5b035a0eec1d783b317363c5c5d18527173e381c8d987850cda4baa78bc17102e64e6c0858f16a73705cc037817f073e2d6c8c88b69035a0edc1dd83af17264e6c5cf939d9e0633fa975cd8d25d54e6e05d80c70a4614b429a8ba11752025c073833f172a093c14993999afe381a9cbc49b19fd4e565cc83b717253ec67288fb0a72701c45ad8e0500f22e4401d8251008600e47288b9ca7232e641db8b8aa71f0f045c9538d842e05da9c4d34f174d340e12583210a4e01ac07e854b0a8a2e945d0808f1a062e3c0fc8db31b5e4e22681c08f0a4e01ac68188391b5e35dc6d98293040607fc1cf8b8b03ce2e32681c48f1a06133c3398ba6a7172e5c07e804100f61e1441893571752152c2a28ba517424e262c99288a70f041c7968b69270b01049bc538380823cc28acc17d171540ce76691589c9714cc7258ba49af30b445cb4d03891e14b494484cf1a062ea433b82bf1725340e9c1859917160824083819902ee485c0bd9033003e2e341cf8339068a0cfc1a18d03172e2e6c5ca8b93174603f41278d78a707152c9c0c59317494de607b807a834306845cc4d0da652041c036852700d64e040098019091e2e849c193790a8a4e143398b930686039c0f8820d04162e945cd861b1a1a4dfa9c2c10700da149c26985990b262e2c5d282090332485c81992571d9a2e341a18b97173607f45c980fd20bd4e069c09383975218d49bf5381820e149c9bc84cf099a19cc2cc859317262e2c5d28343041206642a59032a6f34ca4083806d0a4e20e46d78d7710924e049be8b9726f24dea9c0cdaf1092149c2a58ba50c364dec9bfcb9726fb0b345cc537b81fa1bf42ac53798c362e9410680e7063a0cfc1a18b951726093c3398294a6ef0bf41a94869876e2e62357c66f265e3eac43486aea6eb46cc5cf5373840e) (ReplayFast.packedGroup 6 0x1de43de884f0aa61b3c8654779831200a45c9934b21463c9223ac779172e11d49be8b68910f16645c5477988ea2da44438ba701c6033c2b486190ef2309c37a8ba916aa00a45c98321173200a45c980e301c20b1c5c8824b27460a525aac17f09a22e3c07c802917260c840f880e3019e1f7c3e8822708be2e645cd819d04322e2c5d2859502d91de607180cf0ad24b442f2802917260c844438ba708ea2da472c80851fa64cbc335802300762e441258d05052a1f6c3bc826d05fa2e5428f86bf1752463c37a8b549a0b19b43398d05173d309e0148b9308ea2da44438ba726ba2e44125834705ae13445c780f9064201a40f880e3019e05fc0ce8b8b184e1fcc4518b9b042208645c68ba5011616546d9816d269a14bc14a8b9f210b2e843368f82984f00a45c9832101c6372414a866d0ce613745cf488788ea155e9a78b6888eb00a45c9806903e211d45d385571736082c108821927ae2e3c5c68ba501e6022c6138b9f110e2e6416790c3172e2e7419080431b21221e29b852f1752221c5d04c278aae2e6c1088b8d0116082c5c780f304322e9410a8b8b1f6a4f5c23a8ba700522e4c0f885330b3642948428d29172e1e2c70290c88aaf11d45d385572781221e24d90bc8aaf4f3c2ab8b8b04122e3c0798217174a07c422f88870c3a089a443c557171608245c780f3041e2e340458217174a00a45c9832d00d207c43e687cb1b6a21bc9ea8c2717511f9e3f386d11145155e9e7802917260e841968475174e221c9b98b8f01e6423c77a8556a1930b145c848878f7635dc0148b93074211d45d381f11e5e432407a855797220b145cb447580522e4c23a80f3171e0824103820b17162e345cd83a1279e4dcc2ab8d29000e1e2c03e4475910e00a45c981f108ea2e7c33992b7065a2e6c9eb90a31b02381a23ad3cf08e94f5e1058215171e061c5c544759a422e84047888700522e4c7df8ba51c0e1e146e287b31fd62e6c10a821117162e342ca8fb508e9221e9ea8ba901763efc5d28533173e221c3c293cf1c0d3efe0148b9303e2085c10c820d17163efc5cd53d58176031c0148b9303e214dc5d28217043238945cd534d818e00a45c986730a660a645d2821704322e2c792c3a11735221e6c687b3018e00a45c98f250cda1f6414a8299172a00549a68b8b07422e6c1058219171e221c5d2534d842e2e9429790d98d7e2e82792cdcb017600a45c981f11e4a2e6c6138ba5042e08345c58fbfa1b22e3a792c219174a14bc6b8cf831741309e05d80c700522e4c0f8852f174238941078b8d0d7e2e54127934c902f3f245b44029a7864f3c9e580290bf303e407a8435971e13445b44029a7ae07c45cc82bb057a0abc5b48ba7172201949ea8d710f1a2e943fb802917360c8c7f68ba1086a2e2c1048b8f08be433c8198b950d7e2ea221acb99057600a45cd832316d24f543c687f7057a2e9c6b88ba51b8a019479282af17224f5c3df87b3184e205c5d48b8f040e10d47da8351214a0bf45cf8cf7172900a69eb87b31e4a07c410a821121462e2c7da8b9f184e05a45d480291f7d10d60f88209040e082c9b98b8b171a3ed45cd8435086205a404581b70bf236ca851c1f1042a084410c8b8b1f6a428c5d253d78f0a4f549e15033864a40ca9ead3cb27a703d47034f25a6b22e4479293caa6e708241038b8b1b1e2e32792c48516d201041cf80f500f21e143d98f2517320af41db8ba71716388c40b937317193c96105821504222e3c7928b8aa7a30ec45cd4d799af22e9a6b8c217043208345c58817171d0c1e9e78b6903e213445c7818917162e6410782bb059a0b1c5c68b93172e2e440458069065a117c07c83071ae1216642c8836a79f3f240c98209171d4f3615e8b929bff166c2694c279bfe082c5c78c27030e4f0e2428b689bff12145b48dff01162e341038b8f030e4f0a6ffcb6917360cc40f88dff030e2e645c782b5055e08345cb8b91174a03d402085371c2537fe5b48b9b06624f0c5c78207041a2e345d28537279a01045c882ad1bfe03d45cb53cd841a2e9429b833100ce07c46c880f527974f245cb53c3902e39d69aa8ba6984f121410c8ba50a6e08445c68b6901e639d46134817a792205a792ce111719205e9e58ba916d203cc5cd81f101c603845cb845f1c160e7c6d388170fee3c943f383fb05f633e43778b950d2a0ff45cf87e5171a4f0c1098ba49c172da45cd845f064603cc9ac8b910082382c17e8b9519ee33a45cf866d0d7e3cc45d053cb96d203cc5cd93c9172e1bd445187f326b237147028b90a7930ad45cc53c381e607c42cd85330f420c8c1568b96a0671bd41ab4dff811607c49e18dfe9ceb038c06780db16d202e41958331064a2e545cd8b97205208541088219171e2e2c7da8ba5030e0ab45c8804100f21e143d988878b2a221a613c595184d17de039932901ce3edc18e8341066e2e545c98b97049e39d414a87e310363ae21d4c32f0a46151c29d85410dce2e945d18ba101ee4ac42fb8558805309645ca8251172200bc01493c90d2a0ea48198b9ea79300dc8278599173d4f1634a904ea76b0cac5d4831f172e0ea49da50b5818e02e418e80712652123c9e2866d19d20aac85a8b9500662e4418f8041172e01ec3c28831099a4f1c5c5859b276a3b345d253c7842a05f29e2c0b91e624f0e0208a209713)))) (q (q (q (ReplayFast.packedGroup 6 0x1d741b192ae96ab38b401a8eef173e2e642558b930cee01a40928b8d01160d8c0fe8db31b8a36bc84592cd02fe06745aa8b68a11712ac5c98677024a2e34045836303fa422a716c5350a624eda374cba909562e4c0348125006a00a4716873b02f61ba4864c52b0a6a2e8c67f8b9e8dd319b45d48b8d03fa022c1b187a50f4621ac3e287d10dd21d745d292f702fe07f408a8027005a00a407386170c2a16dc30c8241036e2e3c21982269c5b04a40938b5b0c8a1c62255c86909551a5e29a87f116d24d5c15c87770cde2e9a255c129024e00cc5ad82ab09562e7c347c68f0d2e1c62255cb5b0252049c01982ab0d1a2ea43368125171a0d8c26490c9090a2da4716916903fe2e942a1853d17422e8c25593569c5b14d421a8ba30a7214f45d08ba5091e16e471684cea2d32d6c346848516d22ea429a866d01161dda864cb5b0252049c01982ab0d1a2ea4013802d0052039c8648b690fe2042c5d150c9805a009c01480e701d22d6c094812700660aac3468ba90a6a19b40928b8d01160d8c8648776a1a70acc5c850c9805a009c01480e703fe07cc5d28b8f1e5a3f7c9ab436380662d6c18e836321922ea48b482ab21a62e2c09381290d19434e016831d004e00a48648ba900660d8c8b482ab0dd6039c3428ba70cda434c5cf80c7018604548c8923f24c62da49628165030e134c5cc8b8f10760abc3c7938717214b162cc8168a4c7134415d82b70216020c5c78b9717464b0c37e89e0a47f16640b75191863a00cc1b19169055619b48698b9f018e1ef441d859909a5463e5d18f2d02162e3c5b481871c0d45a61b193c9172e0c8c9e844ab973e0aac156866d09562e449c18b68a1a70d8c86990c91751434e01a93c4a19343241b14e4f804e00b40858e4ea1930c949e55041a0822e8283cc16f1b0f34ac944468d8d1a48fa1b1cb93064e2e541968b9b06c610346c3832f175200a483c8ba521474eb42bd8616a0f32e4c1938b95065e2ea435f8ba1065a2e6c1b1840d171a0fec0638115006a16e482087c9108613ac2479173173d0d8e5c98321172e00a4016831d1b0e0cb45cd802701ce0c9c5ca80330ad60d8c7ad4d87804e2e4c7178ba3064e2e541908b97065a2e6c1978ba901720c7408a802916b6152c5d2907908b6361c22b839f07022e3c22e846d0d7a187c8fd83c5258a2e2a83cc32f175215145d08549173e123c2a58ba5064e2e541968b9b018e04541fd840d171a16e482087c9108613aa717c32f175200a429f8e2e9fa708149a983b31735206e0fc8e0e875319c419782950fc6213c40d83a89f7f019c034938f17153c5629585350a622e8c5cf8ba1012e222a784c18703ea001403b4ecb8402019c21a8785001e21bc196832327962e4a757c66d0d2a220c5cf4e53808235e61568b909a0b19cc1698ba693bf2e4c1258b9f20ae1f8c41d89df270205fc1838ba3086a2e4c5cf824b20ae1f8c42784d1171e432c37b86f31af1277e29a867709a51de619c8dd28d3b1b6426493bf0d3912ae168916888eb0cac1724307821614f40b68b9f09a22e3c0368029269e2e9c99480e726fa2e5c07c83071d960d0c19f8b9b17262e540fb845f0ce61f643ef87d1044e18642b44307974e2e7c5d4866f172e01b408580292652039c18e830725160ac41528b95062a2e4417e8a30860f2e9c5cf8ba90cde14d42688b8f172e03e45c9869d26ba4adc4ef82d703ea06745c5416da7123ab424d8ba109262e74244816d1746146c60d8525174610d42688b8f0c42154c424882b09562e441618b970dfa2b5a0b6cead0046042c042816d23222e2a0b6cead092600a4828806d0a8e00c408580e7063a008c04286a5093e13445c78161034e0b1c16683f107ee4cbc3338b9715862c34571845f1736167c7658ba909a22e3c0fa82bb058e2e4c5c8816d20f108566bb903683e313440d0c189171d00a623a8ba3086a06842948ba500523efc5b4402980522e4c23a8ba3034214a45d282191736085c5c583a1041a2e3c1098fb5086a18840c48f151c6d068623a8ba3086a07c40d08b8f060e2e6c10a821104322e2c7da8ba50c3e06242ca81690f7a213c784430788ea2e8c21a8d050ef22da475781a1171e00a45c9806903e20cb43d187d11ca62e2c10b8ba50c3e3c5418382269e2b117c9bf4e5380522e4c23a8ba3086a3abc0f8832d1ca53abe23a8ba3086a00a45c9808b017e2e34107821104262e2c5cd8ba50b2a0a6a3bcc1a1171e11d45d1843500522e4c3bc808b0006003c5c6820f04222e2c5cd818721a63c523bcc1a1171e11d45d184351a0a00a45c981f10ef22e9c7df8d9b174a0cb45cd93d71c0e1e3c42786f98df2360a3bcc1a1171e11d45d184350ef22e7c0148b9301c63f4c5d486830c222e74851832d064e2e6c5ca821927ae1afc5d292631836187c75750a388ea2e8c21a8d0500522e4c0f88d9a9fa711d45d184351a0a00a45c981f12685068623a8ba3086a34140148b9303e20684103820b16d22e345cd808b065a366a21ac0f701f610d2682c66d1a093c969a385529a0b1de45cf80e309b9309e046808f21b22e525aac0790012133a3bcc47517461de45c58209171e085c5d2861f0c5e164c576489d85a64b0a3bcc4751746149c0148b930b321de45c781a1040e082c5b48b8d173603dc44e477988ea2e8c29380fb0c42) (ReplayFast.packedGroup 6 0xa92163c685174606bc16383410d320c545c581fb03422e7c08a8027005a00a429f925901ce2e3c8c7810b0f0a2da43d9818725891a1615393c9172e06bc16383410d3219b418a8b8b03f6022c0d08b9f00ce0d8c29386970f4a1e9c5d487f710761a145d386fd1bfe0d5c5d2845d1d151a660d083150bf21ba45cb82b905490b1e1638e748d2306845cf83151716022c0fd811506c60c262cc8dc0858f06bc0d08b9f062a2e2c013802d00521a9415283430dd20b1c291852701ce2e8c796918f0222042c5c78785172e2da43d98e11030e0e7c70542c7862a06840d786a5054a0d0c374866d062a2e2c0fd808b03422e7c1b18b9905761ddc5b442a5a49e4ccc34c8713025d068618a8b8b00ce0d8c5ad81a11b1619b486482c717261a543448ba9174e0c245c6808b03f60a943d287f710d61a445cd93c9172e1bd481986e7886e1b9a348c3151716019c8648b5b1b160b1c5c98309171a07ec1b1808b054a1e944358689174e1a545d4866d005231ac37142a59b160b1c5c982a5004e00b401480e9086a039c29d8ba2861304ac096868e858f0b1c5b48d8b0cda06841cf831517160e841848b9b173202dc0fa81fb02c62e3c5c6846f1f462e549cc87d88c0f1e147034309806a00b418a8b8b03420e845cd83631b1619b4864868b073e00a45cc8607172e11b44458ba3086a420c5ca8fa3171a022c444824b17220c2426b4607806a45cc1b185f92192362c3369083172a0c545c581a107422e6c1cf8ba90c0e4d84348808b08ba4db2303cba9006a1bdc30346918bf24d841ab801120e61fca345c337067a2e5c5ca85f921050b1e0d08315171646448b480291b16432418a8b8b09a22e3c0fa905f1c9e2e8c21a866d16b62e6416682c705a62e5c5c88ba7195640d40458ba9171a1a443458d4ca0bf19b419b82a5067a2e5c5c98b950bf2417a8c8cb9b074245a62428b92a19300d429184d6a06f0c545c58027005a00a481b4d8b806a362c26f50379d9e04445cd8dc707422e4a785c6f7277939fe02184351cfe15545d084fd207138b62068b949b370d8c6748b95011a384a6c5c31517160d8c08a85230a8e150429d8ba517422e8c101808f086a362c41a81f183e22e2a6c5c3151716151c2ca8ba483430c545c58363022a068429185470a8214ec5d28ba11746080c04784350b2a37020d0c03509ad05b626881a102d9205e40b807a96ab49f440bc007052507c60f8881693a33bf46cc47b98f7240da3e3d3c917251a767e48e0689571f0c6e4824f08330e841494315806a1a745d48b55062a413c5cf431589561a745d483431726362c19f8b95049e0d8c19c8b97052a19cc5d38345173638cc5cc839f024a2e341fe85f9024e10641648b91062a0bf44e887c69b1712ac34e8ba906862e4c0928b8d068a2e6c19f8b9507fa093c1b1916896ab12ac34e8ba906862e4c19f8b95068a2e6c0928b8d0cda464234ec4ab0d3a2e5c1998335172a2e4c5aa87db1b1619b43ec4d8b96aa1f6c255869d172e0cd45c98333172a093c9a884ab01ca00d426f4b55824a2e34255869d172e0cdc5cd8333172a0ff419a8b93049e0d8c5aa469d8d3a2e4c6cd8b6900ca04945c684ab06822e6c19d8b950bf204541528e2d1b15366e0928b8d09561a745c9834117360cec5ca83fd173613445c7845f0bf21f1c1588b90966b17e433b8cab275121666cd8e130cda010c9dd469d806a43242fc869d00d204945c6808b06c636cc25580e5006a135c9b48b9e8d3b12ac07280d1024a2e34094812706c600d4013802d016e03140ff81f303fa2e945c78b9b1d9a13441a08ba916d22e4c34e90f1173d1a760148b5b0bee13645d344ab806a1a7425584d7173d181e67f8ba28957181c5d4802d004e00a434e80e701d212ac5c98125171a0d8c33b853510b22e3c0f992b690b303a435dc4d121e22da2303c69d0dde2d6c0148125024e04a43038b9b0d762e843368f0b166a2e7a35dc6bb0d7e216438c4b35805a009c014869d01ce03a42558b93024a2e341b1852d256e07cc5c784d10ede2da244fc3b3173121661e290be8d3b21642558b93024a2e3409484350dd22e8c5d4853b0a7a14e45cf8ba50bb22e8433b85b9113e2da407a8b970b261a7459a489f89a2079242cc607173621645cc83b326a5216629184ab172601a40928b8d01160d8c3d28db30f4e35dc6d7884310b22ea444f8541173e19dc9b38523099d227e0928b8d01160d8c29184ab172601a43d3884310b22e845d4852301160d8c03487a7108636cc6d78f65113e16e45d28547173e19dc91fc48f099d227e2918035003e13ac274848d09fa130c5ce48598a4615242a58545173e2e9444f8ba08c0f12ac5c98069024a2e34045836303fa181c37488590a4615242a585450f4e2e7c5d28ba11086227e2dc889e90b3181c3748125171a07f42558b93011604a4093836300522d6c42c866d1e162e7c8c88b95265a1afc5d28ba10a6616e49b8519186c6093c1fe87d922d31f6c5aacdb505d1216637786068dd3009c016802901d210d4073853f1745181e0928b8d09562e4c013802d00522ea437480e9086a039c5d1853b0a7a14e45cf8ba5174216e42c98ff110b2181a374cba90dd22d52845d2b309a92d560928b8d01160d8c0fe84ab172601a471687a510d600d45aa8ba5211619dc26d8b9ea117)) (q (ReplayFast.packedGroup 6 0xd8c19a8b970bf20c545c5806706822e6c10087a710860b1c07280290c2d0b1e0db8b8d03422e7c2db85cd21f22e82096c2af174a06dc5c6812d02560c545c58363022a009c016803300522d6c15d8309058e2ea43468c270a960aac073839f1b8207d41008b8f1736471430a81c7048a115a163c2c7059a2da40d08b9f27924d5a184c1a1173e0c5444342cd83421fc45cf42c7855e2e9415d81a1173e0c545c58027005a00a45d18f290a7a2e3c07381f502162da40c3859903422e7c1b187a08577009c016802901d210d4073853d17450abe1668b93055e17e49e542af836e2e3415782bb073e00cc1668b9306820aac6eb8b95011a19b418a8b8b040606845cf806706c61e9c41d8dfe85770b345c982af06820c545c5820303422e7c2cd81b7171a04b40958363022a00cc5ad8e930f7a20ec15d8dc1011a023c0098b951742135433682ab0d820f0c38c42bb83422e7c2fc86e9058e2e5c1848ba8855f0b345c981a1173e009c0168029055e0aec07484350bf22e8c5cb8779066a2ea416383098cde0ae45d342bb973606845cf8115062a2e2c15782030b360d8c6e08c2717521d744cc42af859a2e4c18a8b8b040606845cf859b06c60e7c9e48b97173217e415d82af16d22e44020807b0f1e366c709883b0cda3c7a166c309172e06845cf82cd175219dc3488315171600a434284ab058e0e7c1d08edd17351a460d08b9f062a2e2c08a8333066e2e545cd83a10f723a4a342c1b7037e2e32255c1a1173e0b345d48677062a2e2c101859b06c60a92166c309172e0c545c5820303422e7c2cd81b7171a0d8c08a802906721ba46138dc1059a0e7c1d08b8f173611c40df8450859b0c245cb83390dd20c545c5820303422e7c2cd8363022a20d40c392c3059a2da2184c3151716080c0d08b9f0b360d8c08a85f906122da42688b8f21222e9c2558ba9184e227441a44ab8bf20c545c5820303422e7c2cd836308cf19dc15243098bf20c545c5820303422e7c2cd8363054a19dc5d48c27062a2e2c1b1820303422e7c2cd81151f9220d2152cf3b256a13520dbc1a1173e0c545c5806706c6022c0fd82a517261a5c5cb84670bf219b40db8ba50b3614cc3d3883b211506de3428b9b005a1a5c5cb84ab004e00a42fc869101ce0c245d482a517260c540d781a1173e2e2c01a801f036e14b42938e4b17423cb45b48b8f110a0e7c34c41b78d0a2e6c0168697172e12ac01380290bf21a440738315171607ec045806706c604543cf87c10eee0e7c22d83fb036e16dc8e2477781160a945c98315171607ec34b8b970bf2119c33683631b311a1634b8b97054a2e4c18a8b8b07421a1234bc30917520a945c98315171607ec04581a1173e0d8c08a8027005a00a419c86e90d22039c9d0810d02222da45c78ba3030e149c5cc92051b2e2e941cf83a127662e6a348c30917520c545c581fb011606845cf806706c6148c2a2854b0f4e2e845d2883b0d21119e1848ba9062a2e2c0fd808b03422e7c0338363172e17e43bb87a71076119c2a2854b17422e94348c48f0b361332233cb97062a2e2c1528b930d220e845cd839f095606bc01a801f004e00b40148697062a2e2c01481af06122ea45cb84ab0d220e7c1528b9307422e6c5cc8467174a17e40fd83630116019c3bb879f0f820454014845b0d7e0fec8204467805a009c01a801f1d16116c23391812146105a3bbc31517160a945c9869107422e6c1cf8b9709560c245d481af03422e7c01a801f004e00b4014852d17421a6635f869788b6460485f4691972e12ac1528b9303422e7c18a8b8b004e00b4014868517361a4429185271c96039c7968b69110a2e3a348cb970d0a2e6c2fc830917520c545c581fb011606845cf8363022a37042cd868b9d762e92342c4ab0bf20a945c9869103422e7c18a8b8b004e00b401485230a4e039c5d1810b1e5a2da48478b8e895717e41848ba9054a2e4c18a8b8b03f606845cf8363022a00a40728345067e2e6c5ca83a107fa12ac34881b70a6616dc30b8ba486130a945c98315171607ec0d08b9f06c619dc29a83090d2e2e5c2fc868507421a2c5cd4697861206845cf82a5172619dc18a8b8b06662e542cc903e861306845cf82a5172619dc18a8b8b022a009c016802906121a5c07484350bf20b1c0738ba3172e0e8429e853917362e645d28ba108da3a1444d469783422e7c29a82a5172619dc18a8b8b03f6022c03383630f4a1e9c6bb883b0d0a1a5c5cb8b3520ae2da400c800709aa05946c84697862a2e2c1528b93173206845cf853503f60d8c04580670f4a35dc33b82c120b22e42342c1a1173e14d418a8b8b03f60d8c04582a5172619dc6cc430983422e7c29a82a5172619dc18a8b8b03f6022c1b1839f1b320b1e0d08b9f062a2e2c08a8027005a00a4074843501ce2e8c29e8539174a3c9c5d042a583422e7c18a8b8b022a009c016803300520a9416380e9086a17e45d18b97066a371c3bc8e4d055614e45d48ba5073e0ae45d08ba70cde3c9a163c1af054a0b1c18a8b8b03f6022c0d08b9f06c60c245d48b99057a0aec5d38b690cde1dda184c08b062a2e2c0fd8363035e0a9416381a1173e0454019834305560e7c18442c783422e7c18a8027005a00cc01485230a6a14cc5d48ba506860aac0738381025e15ec8e242a5835e0c540d082c726aa) (ReplayFast.packedGroup 6 0x2e4c5d483431ba505b68b4934f174e1bf4096802902da2e2c342819d0ff2213c9bd817d1e2e05da0cec4d1171e04b44518b9b173206746e7416d864217e49a78ba709a22e3c0fa816d173e149c974416d8d0a1ba42688b8f03ea0c84034934f174e1bf42fc8e0f02da2e92374c321269e2e9c04780c100222e8424d854126f621246e48e8105291aee2a2833927411a162688621171d12ae2938e76859b2e7c5c982cd17221aec5d493650c6a12aa166c32100d610d4291812d00524d7c5d485450a962e845d2808f091e1a1495b87a510de36cc3398d770f0a36bc5d384cd22b20e7c40b82cc8d0b04b401481f904062e3c5c584d10b262da49448839107635dc3c78e07102e05fc34246bb868e340c9c541e7868e2ea42a28ba10a962e94047806b086a148c128825917222e5418f81e70f4a37ec7d641e78d2e079a34ccb970dfa17e434c825104b22e446db8b948d3315045d08547174a15245d485f9025a0aac34b84df27851a5e10182051b25137e032808f064a148c70a8e131f9600ec2498d248813151c26f8493173a010c24d8ba10a8e10d4204807a8d231a4487e821b073e2e5c2fc812d07622e6c22f869717320edc1dc83ad17164e4c7848ffa8d2f2e6c5ca8093171a457c1fe88b3123a0f7c23e4691830e4e421e0c12d005216645c583c102f900666c6883120ae00647d54689864217e409680291b8a37247038b5502fe3f24342c39f02e9155e5d386831751133e5c582011c4910263c288250a4a18445ce8fcb1c050c0631f866885a71afc0478ba0855f2e645d393cd174e0c545cb8b9908122e3c2fc802900d20c8416982c916d22e4412581931dea38141cf87850f1a372c6c687f7052a0c043f3866d17363aec1718ba5172a0abc86c4301868a0cfc5cd8301172908560fb82148813043c2fc853f099e1a145ca87851b96155c2048b928d0b134411ecb69025a00a411e8e068aaf04b40148d8d1c660e7c6fb8b8b07422e6c1a2846f1d0d133e2688b69021e14fc0148095067e4bb472e807317162e7c7e485991c0e390494490d8881300a4038928b05662e547d68b9086c7124c85e4315a77e2e9a183c0f306c62e3a05cd3290bf22e5c21a8ba3005201d419a888b173e2e2c2cc8fc917164ca42fc8b97086a2e8c0148075066a222c5cf80bb016e02e41838ba51c9a01c45c98673274e4e9426743079f922e2c99485f9172e10d45d1802900ea0cd44458b9f01760c541838dff00e219cc5c94315906e20ec694878f062a429219acb6901e62e3c19a8363833604b40148176866b2e2c7e485f9172e0cd45c9833717360e8419c8ba90ce20ccc5ca87d91b1a1e143ef8d29016e059c18ac00500f90c1e01480e9086a2e8c99485f9172e1de45d4888b01ce2e7c29c8fab091e2e8215dcdcb060e0aec5ca43078a62343412c808f068e17e418382b319d20f047df8b8b10de07ec5c683099f42102418d4307906219b4344923f173d0aee15d8d0c858f20245c642bb9f5a434a157c1f91fd908f60bf81771f91085622f8226834304443bc416f971e2da40c380bb018a031c0d0807102de2e4c5cb8b99042a2e6c9d9839f0fc1085605d80c500e206de7978b9283434ca401481a1067239320b7c18701760314096802900e22e4c442908f073e2e6c7038e8b0f1611743e893b90c3205ba0d0cb8f16d22e5c0c380bb018a06845c981b71736117c11e839f042a186471b8227000a0a963e7829b9b8a472211ecb69030e382a0dbcb8f16d206840db8b92842b00a40b741b7971e2da40c38161034a3aec34a92cf173d06860c380bb018a031c0968029110a423c1cf8b9b1d1611740b7861927723aec3e8866d20c505be2918614825b00a40168027006a0c545c581a1173e06dc5c6812d0a4614d4299852d0a4e2ea45d28ba11746173427d8d0721722e3c2ae834306720d140c48b93172e2e6c183908f16d104b60db8b8d062a2e2c1b18115004e00b401482af174a0c240b782151752309c2a580e7025a2e8c7968e5f02162e3c5cb8b69030e42b2096c16f055e2e9410a8ba9184e0aec184812d172606845cf831517160d8c08a823d171e07d478e82a5106a2da468292c2847b05bc10a8ba9184e0abc5d282bb061204b45c981a1173e0c545c5806706c6009c01684d124ae2da45cb8e27047a20e441d8d770f1e2d540b18e06847b06845cf812d172600b4013821517520abc5d29257172e13445b490d70cda0c545c5836300ce0c240b782bb184e389c014854b01ce4a2411e8ba0842b05bc1578ba503422e7c0968b930cee0aec184831517160d8c15281f50d762e3a0b7c309025a2e4c0d08b9f062a2e2c1b182c702de155c5d4867705362e6c19b833d172e2e5469b87d917461f8c41d8ff1183e2e846808b9c82df0394184812d17260abc5d281a1173e0c545c58115016e10d42fc8ba3172e40dc19c833302de2ea45ca87bb0cee08522abc309025a2e4c18a8b8b06c604541a2833f17362e5410083a11c850b1e184812d17260abc5d281b7171a0c545c58363022a17345d0808f058e155c5d48345173608047104557836e2e341578ba50b9a2e842db8309025a2e4c0d08b9f0cee3fca163c0e506120abc5d283151716045405b84350bf22e8c5cb903702de1ed441f82c68957155c5d342cd85962da2096c2af174a04b419d8b95011a))) (q (q (ReplayFast.packedGroup 6 0x2da45ad8019172e04345c781ad056a0ecc1dd83af17262e6c8d9832d03ee19b44e8401982da1534096802902ee001c1a3819b0225001e0f38b9f066a001c2a383071749001e0f38b9f003205d45c98335000e2e2c1008b9b057600a40fd8b8d012601cc1018ba51d9a2ea42fb8ba703622e8c37b8fb7172a0c842fc83a90f1a1fdc9bb8b9905922e42003c1b117460aec0f38b9f003205d45c9832102da2da4096802902fa0e7c1d487851b1a0a4c14c80070cda3e0c3088ba1047a2e721d4c1b11746079c5cf816d16d20ba45ce833b8926135a19ac2bb03ce2e7c00c817517260c840b68b690bf20cd45ce80431c263bf40479084866b079c5cf849303ce2e7c26b81b117460aec0f38b9f003205d45c985f90a9215045d48ba10dee023c26d866d26c10ba602193788363079c5cf81b10cda4b92163c1f5171d06c619a8ba103ce2e7c29d802900e60ea419d8fb7172a05d45c9824f05760064190812d0fb21f6c6da883f05d20fec2b284fd09d216dc0d882c6875300640ba8b93064217e419a8ba1011e05b45b482bb03ce2e7c29d885886772e6c10281f7174a34545c7433583ce0c566908b9e8577079c5cf831505762ea42988d70857700a40f38b9f00e60c54291801902ea2e4c19085f902da2da415d84cf17363edc9804315862a2e9400c817517260c842fc816d16d20aec2678b9b03ce2e7c03993291d990c5600c817517260c842fc816d16d20aec2678b9b03ce2e7c03980290a5214dc2978ba317522e841a28d9e857704b4014831483cf04b401481e7018a0aec18ac17725d605f20f3c1751726079c5d182cd00320c840b68b690bf21dba0b1c39f025a00a40bf81631cd50b4e29c92be859b19dc33982af17510aee0f38ba3003205d45c9832102da2da42fc802917160aec33682cd175214fc3b78533174a05bc3138614859b05b45b4801902ea2e4c19085f921e10aee5c5801902ea2e4c190816d16d217e403282bb175219dc29a846712ba22246cc886f000e059484642bb83ce2e8c00c817517260c840b68b690bf20abc3398dab17421afc5ca87d91b1a1e1434e41e7899200640ba8b93064205b45b485f900524d94166852717521dbc33681e7172a025419f80e700de2e2c15d82d300ca21bc6d98e131c4e1e146e480071c0e059414942bb84020c545cd41e782ea2e4c0b68b6900320c8429385f90ede19b49b28ba909920b3412781e717360d1415d831517163bac0498097171a2e8424786890fd2210417481b109d50c56101868a857705d45c9824f011a149c0b68b6900320c842fc8065025a00a44378db31c4e1e146e48e07052605fc0b282ba83cf05d45c9824f011a149c0b68b6900320c842fc8065025a00a40f3886f1b661e146e48e07052605fc1d082bb82ee2e2a0f3c16d16d200640ba8b93064217e4096802904022e2c0f382931b1a1e14703817f02ed079e1008b8b073e1fba0bac17506762e541a18ba9003217e49aa8ba70dea4d646db8b9082eb01c401481e71746367c5d082bb02ea2e7a15dc1e7174601c4014853b057505d60f38ba300e200a40ba8ba50a7a0aee99480e682eb14b404781e7174601c400c85f902da2da418a8ba7055e2ea419281751c260104869417582da2da409680290d2e08141018b9b17160aec0ba878502fe381a18ac01902da2da4014932901ce14fc5d4866f064a36ac183c3151731079e0388019068e05b45b4802926aa2e9c99480e7060e1a645cf86351752079c2a5854505562e945d0839f0d2e4e442cd90792512001441d878f26f10c1e0b68b69174e00642fc812d00520cd45cf86950a8e15045d48ba517420a9c150817d060e137a19ac0190c6a1bac5d443159fa60c1e1018b8a80332e5c00c8314847b153460d848d26f21e1441284e681734ec45c740198f8e006499480290ce219cc5d48b9f067239ca00cc16d16d208f4037807100e62e2c05c8b93173e0c1c19a891507422e6c5cc82c11722092c020807b0f0a20c46c68019052a2ea406393b31bfe2e9219ac23d02da2da40388b9300de02e41cf833517220b045cc430782da2da411e807300e22e4c03780b90d4a436c183839f0e760f341608b91066b0a5c0208d7e860f2e6411e830701ba00a42368458860f05b45b48071172601bc05c8b9b065a133a11ec7c7086a2ea4994816d00520c1c71580e7172a0cd43ec8d8d0f0a05b411e4307865e4ca40b68b690052039429183070ede2e7c44585470a822e8c5d28ba10de64ac41d481ff040a093c5c68b9b172a10347eb824b17210c1e0b68b69060e02e221ad32902da2da401481a106722e8c07384350a4615242a2854b173e2e845d28e19011e20e46d7883b1aee1e3c798804117220ab45c9816d16d204b40148feb1712381c5cd839f276211642388b8e833b0c946d9416da6fe4d742428ba9265201b40b68ba3021600a40ce853b01ce2e448b4934f174e1bd418e85f909a22e3c338824b052a3a546e482fd0fe62e54451833d17351216994806d02da2e8c0858029033a14ec07385f9068e13445c7833f068a2e6c22f935d0fc906760b68ba302164ca42688b8f00da00a45cf819d090a2ea429f80e706860cfc1a28b93172a2e6c3ec8dc90fe6433c9d44485973e05b45d1934f174e1bd49ae8b910d5e396424289de833b042c9a78ba7265201b401486730cde) (ReplayFast.packedGroup 6 0x5b45b4801302de02e479685290a56059c5d28ba91726133c5cc9319173502e6009816d02ea001c08980b91742058c18a40b980322e2c0b685310a5e02e20bac16f0026031400c8b8b000e03a4068816d16d200a4088810d1e2a2e8c5c78ba90a52059c0c38ba517262e649d98f2f173505be009839f02de2e4c06280191716001c074816d16d23f243f0416f873e058c5cf80c500322e2c00380e902da2da49ac8b9102ce2e8c7968111171e061c11e8da70d223ed43fb8e3b174e05bc5d486951fb505be0038167174604445cb8f2d171e058c5cf86f50a6e228c5d293ab1735059e0b18b9f02da2da4294852b174a2ea434a840882c700645c5800702da149c29a853317463cb405ccba902de2e9201dc3770735004e0ba8019171600ec163803b04a21e144188dcb00322e2c0fd8b8d0026058c5c9816701722e5c0cd83bd078606dc5cf81b117223eb45ca8259061106c60038f2d00322e2c06680cb025a2d6c0d8928d173906de0038f2d00322e2c1018ba503f62e340b68b6916b61024795868e8337001c01d82510f0a372c00c8b8b03f62e3400981631726059c05c8b9701d203440b68b69005206dc5ca819b144106de11d8fa283370934171403b8026058c5c9816701722e5c00c8b8b000e03a40b68b6900ca364401d8005008601046cb8b9d17220e7c0f8416780322e2c00380e901a205b45b4812d00522d6c046808f011602f4001800f172a2e845c6807904b210343c28fa110121ecc2e38167142e11ac7524163802600645c5816d16d209043c587d11732058c22e846f171e07d46e1416382da2da401481e71722092c00380e901a2004c12087851b1a0a4c1cf81631b96066c5cb82e3172a0a5400c8b8b036e3e8c14881fb1719058e00c8b8b03ce2e4412582410f0a36341498b990026001c074816d16d201940c38163171e21bc23782b48483079c5c8816d16d2010412041e7803205b45b48fc903cd0ad6046808b00222e545c690ab0525079e00380e903362e5c0f3845d0f1209420f3c19b172e004c00c8b8b000e03440b68b69005206dc0f381fb040607d45c68ba5171e3cb412887850f1e363442782b5173e4d945d48e8b073e115c7198e2c856b001c00c8b8b03ea2e3c7968203174a07ec5c6801301a60334065816d16d204b415a8b9d1cfe1bf437b85571e150ad603184930072092414a82998cda1842128c00701d205b47038b6883cf001c074816d16d201944378606836f00645c5800701d205b45b4808d011602f45ca8b8d21561f820cdc01300322e2c00380e902da2da40868b8f03ea1f845cc839f08da02e4046808b26dd02e600c8b8b000e04345c781f501d205b45b4806510de1e149b1401380322e2c00380e902da2da45cd820100262e5c0868b8f030e06dc9e58013800e03a40b68b6900ca00645c58b9b0402004c6d98dc910de1e1405c8b9307422d5205cc19b00322e2c5cd820102da2da4032800701d2004c437878501722e740f3803b00822e440f8c251000e034406680cb02da2da409682ab0cda00e440c8493174236ac5cf41e780322e2c5cd820102da2da4032800701d2004c4378785053102e60b68b69008602e2009c19b173600645c58007019a04b4046808f000600445ca8ba100262e441299295173a02e43c28d8d08324d645c940b9800e03a40b68b69025a00a417480791e5a02e2009c0191736001c074816d16d2004c2678b928027001c5cd819b03ce2e3c796816d16d202345ca8019171633a40c5866d02da2da4009800f00322e2c100800701d2381411e87850f1a20c441e87f717323abc15e8ba9174e1bd43738fa883cf05b45b4800300322e2c0c38f1883372e6c0cd8b9303ce07c45ce812d011a2e5412c808f1742001c06692951722003c1cf801917160804074816d16d23f2411e429982da2da4120c00701d201ea11ec1671b0238120f8c1e7001e000c1cf80191716080400380e902da2da40f88b97021a2e3c0c38ffb00f107c60f3808f174202345ca800f073e00645c58201000e05b45b481f11e5a2e3c22f8de683e30e7c00c8b8b000e03a40698b5b03e21ecc0b3817f17320eb41dc823d0f1a1e3c3fb884f057a2e9c37e937b06ae15541a9861908ba13f417d8cf9236a1b049078718847b05b41748b6883e305b45b4878505d1079e00c8b8b0402001c074816d16d2019443787850f9607c40f382e9173907c600c8b8b0402001c0b68b6917463cb40888b8f172e117c6e141e780322e2c100816d16d2001c07480cd019604b45ad8b99075a0ee40d88b910082384a0d8c2511f61066e00c8b8b1736080400380e902da2da4797817583e20066096802902fa4e540ba8019173e04b4014817d02ee05fc00380e901a605b45b4819b059a044c1208e070f0a18549cf419b82ea2e5c190816d16d200645cf812d005205f40bb92eb000e03a43b74175825a00a40be8175113e2e6a0bac00700322e7c096802902fa05dc975817f073e03a40b68b6902ea2e4c1968ef5172206c4339819a8363001c074816d16d20cb40868b8f03ee27420cdc2c5174d05d6096802910d205f200cc12d005205f40bb92eb02fe0e7c00380e901a605b45b48b5b00322e8c7968111171e06b45cb83b707660eec1d78b93173646cc19081f70cda4daa00cc12d005205f40bb92eb073e001c07480d302da)) (q (ReplayFast.packedGroup 6 0x9f401c422781f20d443fa822693a310c420049cba27229ea4e1c9c318de1bd464149c38dfa1bcc63949c18c7e1adc88449bd93ce1b344f4432d8d821c62194c32d06523242155cce905560d0c94143ab8756114a093c127278d24d621e8dda923b10f46ae491596722d32459c14302a600e23dcc1f30f71137e0f984de854b010c15248a38a6637fa44fc0fb219513be2ee84ee913b109497e489b811a4bca445c20d1dd122262958e46910f13fc786469582221a5234ec7690d3922162938ec48c470fdc8b645158c46145235dc0970d7521a60888ede90b30fac9924855807a4b9a41ec199257520e629c8f84906b061494848178b264a3a118c3db0461009601880248d1f1cfc34747f98bba3d4a3f9c0892591072610781c88fe31adc77947ef8bc6163a3f3c06d24c1184e2a186128fcb108483447e3870247ea3f0c5e723f91cc62f5913a81eb03d4798407f832601fa012c01d00491a3e39187308b431a3c2d047df892612742c647db95d62bfc2fa8af88fb31b0c364854921c91f1e4e082dc8f77017c6af47b981da088a3d5c1fb25c51e9629784ff0c3e43048e38da88f430474905479d80ba125428784c28f1b015c72c85131cce09fc26184bf092e3d2a239c2111f6d11a623484730eb51e260c48de48ef303bc6d1809a8eef1c3c86a460b8ece182a383c4310e0d08ee21383650476121a3b7c43d06e62542236c42708d90aa615482628ea71d943a6470786e6353a37cc72d086637ac83a87628dd31da42f384271f2e0af2373c131237d1abe7b5871325f11aa615391328d3b179c5a7469987ee1d4234bc42506be450a34ac53f0ad11a4e59685ad13f51a4636486c3067e1bba347c68f0b4e16b456e468f93aa167c4eb468da20646bc570468b811a3732344c10d048d199e17b82628ca71adc49a461198ce308c0c38b7a87fb32441fe8c9687af0f5c778460b88460fa41ca87110e9916a651485a9146a1adc96946078ca61c1a2fbc04909524af404e45c78866376a2abc5eb03de0794210923884b70a9c349868d04b60e1a22dc6670ea6181c2ab85c70c160d1410c85f7084e08641a291c50386116c1ec86108d0b1ab458d46678b8e182c213854b049618d63b4875a8c230d942434607868a08642e385f70c16184431a86a5085e1b643034635a03a3aea308cebb00e601c410c83450a96185c0e1845b0e763ac2305c3450432171c2fb854b08ae070c30b460792ce11544b445f983ea088a2fbc1eb25ba329a2e3c5e10bce43322abc219068a152c7668fb701263b4c96e90090bc23742275c18f1d3d13a60c78e8e89bf063492044db8d521c946dd44d18a62380a267cf0309ad1216019803723323d74262446f8ed240c2236c3db200102ee2d8885510ae20c43e784cd018a02ec11144678a6618742c984cd262e16c221ac431087a2b2a20cc53909f50a9615292848813063c74f8d7d1d1d0f5608c87aa87a314bc7e143cd83d601640f443c38f3a44ca1e0c3752462459a1dec6c90632151482643bb96722d4a1dcc60b24010ede01b82f9067e42da1dac3eb23c50ec67aa8666875f0bc420f83188077055c01d43ad8aea492a1d4d14b1aaa447a1d0c4b9215d0e661ba83d502a20e621cdc42d03d10d5e214827b25dd00ee143803a866b025c2a18fdc865f0cbc67286f519810cbe37986f719850c862f88b42862b2d1c59b8b4a86131b3459f430788361202171c37d16790b361668c0b03222dc2166c18b030a2db2163c70f0e2e0f2a15ec769084e3d8a15dc767126a455c15c847e856b30445bb42af8db24a0a14bc42b1e990a4e27c86c284a31084128429181f2354a12cc3a70b2a35720d1d1d9034509467af91d72446445a125c2190c29090617886c8847b00e432682f703e313cc36441e78962162a0dbc42124fd06c638a870d0791067613f9112833714a4102886e82eb0d147f0416f81f206720b6c9bd139610dc21e89c282cf1d54912416381f63bb2096c42307a1044e7e78fd116262c5a063c05d103102e637785450d9100a60488421015a41a200cc4ed1e45004e2878ff8800f004c0b38b93000e2e6c19193ca800f059c5c993c900320e7c0b38b9302da2da40b18013000e2e5c0898325063e02e45d48b95173e0abc67490b50d4a1a4c8308ba08033059c5c98019171605b45b48163171e061c009800701d204b401480c7172e0c7c1918b9517360964703816f0f0a39b45c640c782ce2e4c00980191716001c0638b95276a35e2063c0c71736059c5c98019171605b45b48163171e061c00380e9025a00a412c816f171a394c71140c7800e04445d18167172600645c5816d16d2058c5c781870026031c06180e91ca601e43c28ecb1d6505be2068fa11012178450b41679732004c1968b9b065e2ea400380cd1c5e2e8c1908b9700322e2c0b68b6902c62e3c0c380e902ce2e44702878f109e0b3c5d3816f27661be45d2416f80260c845cb82cf174e00645c5816d16d2058c5c78187000e03a40b38b911c0a1e146c6832d1736031c0698b5b073e0ed41d58297171219b49ba416780260c841608b9682c7004c003810d172e0c8c5cd831f172a0c945d483211726031c05c8b9f02c61e141e093ae82c7001c0868b9700260c845c99387144102e6009832317360c7c5ca832517520c845c983b119ed004e00c800701d2) (q (ReplayFast.packedGroup 6 0x68e16581a2955b2e945564b7d8bd6056c57c8588875b1c4c1d644cf8e261c5c26747e18bd61f847a5814f0472461c31b863100ba144c8238b7c973b0d946bf406d80da2e72524c06d14912e560368b9496a701b45a94b8d80da2e323ddc06d0f752be60368af886a301b41a848b380da22ca59fc06d167d1f6603687d888e701b423946e980da1ba21d8c06d07610cd60368334890b01b4242464780da191a1e0c06d078100a603680289b2f01b46cf40c780da031a6cac06d1f61364e0369294834301b40d0417580da05d26c8c06d2645363603691fe9b1701b49904d8180da3d526bfc06d1c9135f603692ca9af301b49764d7780da46521adc06d06b535c60368d9c828301b40a04d5f80da495a3f2c06d0fc908ae036822a903301b440c428b80da0a2a6aac06d1da1354e03691e69a9b01b48fa455d80da15726a5c06d2045351e03691ee9a8b01b48c04d3780da4612686c06d1eb91cc603687309a0f01b48144d0580da38aa681c06d1fbd33de0368fb699df01b47e64ce180da3f8a66ec06d1e6d330e0368f4e998301b47664ca980da3b3a653c06d1cbd320e0368e4c84f301b413c40e780da039a01cc06d007131ce0368cee8797485c1e54c6f8d9e2b62635c8b71e8d309e42c85ad13b930863668af2983f1b4451a4c1b87664aa256ac6cd15a9304603680b11f32387c8b88d9d03d9302e3668ae492d325a456b4bdb88621ca41b68d6d1baa1dfc7a88131035e0d3410d839b145d2b564b48ad4977f109c2f68f8c974f2e9c5d4c6cd0daa28ca5d3d2d316152e9655486ad15552e8e058831897432a6c3568a9c95932b1c3568ac896f31184170834720412dce01991b696df2aa4592c6cd15552bae2dc8aea95bb25a456b86cd15a925a636789678da62c2a4b0c41f1649256e17891630481255e90e894b82060d9a4a1c943081a3cd24a4c54b0c29250e27981f10d8e191475d492f884241aa483c06d171a4a6401c423d80da130c79a81c70479233e38c88b780da37c2457c06d23991d260528b5a8b4b169456e42af85c20aba31ad23303dd0b66258926a858301b40ab91f681bf04740bb40cda3f205da036c8af019a4b8403640cd819a01b41af89610da2233a066c96700da109c16c80cd05821c7c2f5863520c9033603680df019a0a5c2b442d985b222bc2f1806d0ed2351216ccba312cd0b06036894907e216b445b42978ed2109c6ca41a982b60a5c38b858881bb1c5c5ac40db8bba3dd2039c7490e1e2d62038c42120d901be29384cc80db01b40378b790d66256a037c06f20f6259c4a582d90b4e22da037c95b00db2de4036806f0d6e259a037c06d125e037406d8967184225a44838459086e25844b4866d01be0374039807117421bbc6708ca90ce63372036c2d903521c945b989610d561d0444c8823116e255c0378f45058209fc03688ce80df06a439286ab0e82226441182d9116e0b3c03688cf0592131c4a1406d925e01bc036834d16de426a5cfc431245633aa5bec1e91fea079216cc1a907be06a416c83f712cd0b6616c8ba291df09947a242d992c22df40d48961120e24bc1f588ef05b2099413f88cf069a45744b442d98352241c4b083eb11de0dac3948ba512c201c403686a50d560b645cf895a974b35b4098909312871b3c4a14b9f833a42a2263c42d098d25fe05b8078859b07e411141ab82b610ac2c58717072d06a64978b9f12ce01c403781a9078e1ddc21781ab059a25fc4a5872724de086c038806d16b204c40aa88ef08c6207c41087fd11260e4493d874092ff0b345cf81ab12fe259a166cb9f12ce22dc2d3894a835701bc03681aa835301bc03681a9035706ac15a88b683532e7c4b38907125e01bc036821b035222dc1668131174e056c4778d510ffa207c5d28462974f22dc2d689488353086c4838b9f12ce01bc03681a9174e25fe11c897e974f04c45cf89670e5224bc038806d02aa23bc1b58d6d1f3a1a9494e4ba5886e25a25d1c94b0b3e25225d0c07300e21b6436d913d12b52e7e5cf86b716f12e7e3a888ae973b1c5c5c682f7082d2e6e03091a4964b0bc47b384150e2a0df410c8e1b1e8d103e38c840f1fed294652886d71649293636186c9067e3fda524c71f23c216143dd4a47948e29342cf8a48804f00d40138aff1d224bba5ccc42d06252e5e044808f177d17262e48543241d035606a8e3f08ad134e29a84d2972b33bc2c64b9380d614d46d84b918db6336a256c581009a12b25c6c57b17192e3e11c85e707352e362bc8038971714ac37b85588403080499b4471821a11c41b347f58c7e1fd43484b898d6e45425bbc2410a8a3d1a5b8c63f22152db65638b17163229e46a38aaa96d3193417786c496b7107c9884429885240624f7c59f13dd2d562bd812e96a702548734b4f811638d25a6c5950f552d2e06780e30ad12d1e2f985f115ed295620d841094a7294c3668a54967f114c8c08f88967b07940f785e124252cd601f80f3031a01e2596c08d063e36ca4f1c1110ad1169663f8b050b4a278a58dc08d01122f6a589c2f125052bfe1e98fa495f31c5c2ba857723820a5a56ecc7f15e92abe177864d248529ee04182d4899f133c35149e7835e279a514c63f263d28866a585be93f71b3456349e9951e2aba4f3d27308c5277e2a284fa93af118c6f08dde8feb1bb4791435184de) (ReplayFast.packedGroup 6 0x175438b922297b707142eb4ba18b120a0413882788b1310ac780839d02ae353213cc42b058235341cb40258e7e00920d4c5eb02b648a40d485890aee09e25bec63d24990ed614183b496df04749c64b55896a354a576c05b00be07ba115c22b03dd1a7e31e906709261a7a4f8c4b513e10eb657683ac964b1a9476d43ad875a1a9431f91091db62c9425b8b2b94661b5c56b4b298aee2b12506c6d1141929fe36b8a7e964b2be4576caed075a1a9431f91091649290636886cf14812c9635586d114612be63038ae495db0eb43528edb0c7e1cec15390670926492a565c5e70ed234fa564c28325dd2b1614282730071159e06880e50acd27c631e84bd13e12ab61608afe94c329842198a6a87b70f6c2258173078d2a961088e6e953b12cc33149f78cd612cc68643c1878227dc59449cb8262272c0384a938bb61d6a538c01f01650f361e680b325b9296613086c693f7033c8d649f980ba07ba38fc71f0ae61c624f8c71f18e636320aec44d089e039a0a4c15d029127b6249917293d317a44f485890b0e12c445949e98bd215d463988b30972163a349c6150426175a304c6930b3e169c4f845fd8432039a1d6c6090bfa1ab457983ad0bfa1ab42d389e093973d245c343ad8d4a0eb42cf919c929b152c19c80e690f72cac2d689f88293052401c47e398e622cc5ac4245848a1dfe1ec836508f90c1e22183068783169c2cf89ec84fb1cec15383df0efe1c8413e83c08eff0e0492845fd8bfa182639f81128bfb379c6e086a5075a2b8a222c3d90dd110d630484f70ba10e660e08b54869f110c1ec90de85231f8c906427d85020e62054c41f24cd00961d38025083602a4994811315ba2e9c1af827c81532e9c1488a9b1bca2a4c44887fd004a0e9c56e80a9069e29e2054c2f10152106c1bb90dd137e10bc2228cef08aa13b47fe42918d9a0a421f8c1310b150a461488025074e2e9c089895908360d7c56e827d85e23d6493686450d9202a413e86eb09e235546bb424387e2090a148c3a7004a0a445d38a75152622443fe8a99069f0dac1c6826525350a466f28a93074e2e9c4478cf116160bc414890dd233e2c22148c2f124da1b6490c90dc807717b460840259ba60e9c6f2887b00760d3c01286ad13962b241b5843705222bf487085730bde350c75e81891e962782148c43706d61ab421a8af2804b21ec6f28dd3074e00944fd8ddf111e33c43948437223e43dc29b89e912c6257c57e85fd0daa1dfc4eb832505210d3e01d887b1bca374c1d3834f004a467435686078b3e2bca012c1c30842377c0128ac70da2288c303842f05e21052303cddf111e33c422a8fe50db249b45624025911e33c40e185e1004a108487b85ef1ebe1c5c8e18f89041615be1e6806c869f0d3c08986ad13962b2436a8a3315ba02c454e434f93f6377c447880319e21ca421b911f21ee14dc2b78afd14e225348438db90efe3dbc87f89d7069e07d4655456f9bbe224439489e915ca29e42b7836b0c0e36e20c0c18122ed00ee1d3802516fa0e9c1bb803b23522a9201dc3a710f637946e989fb1bbe223c6788025223e1b645d3837700763d9c0df8c6a90f737946e983a7158621ec52c8a74953f0d1c8e54a9da4da0ebc36c82650751296658586d1145e27a456e86fb0162457413283ae93d310dc39484550de21dfa43dc3a7004a2df45718b0b0da2309c51746858fb617cc2fd8aec8ca34cfc57c456d816217b40f543a7874e4c1221ac72f0bf615c432843ff887a33c46de83ff1ab910060b2895087ff17bc20081af218d0e9e60583a707fe10d43568da70ed21f843b94435886a1da43f08dc087ff0e9c5568a9d0d0a37c460583ff1b562b2435689cb06e610f43918773029e48b45ac8af315fa15b42fd865190f619448de477393c2169c57943ff874e044c99486a518160ffc21acd9d16010ffe6e1814f04722d643f091870e1e1c4c2ba816700ba1a7c1508d52874f302c2f58df1074e109c5b783ff1b9e2e8421e86cd14f237546b586d5035e04c451981ed01622b721ffc4270bd62c3c54c8a75087a37546b581af026207a411f82371bc10e9e60585eb1be210d45ed8a931122223c3fe880d10062c944f4872906e610041ff83a7074a06bc1938a59201a228429b86cd14f22b1c7a8877f1a6a03e43b94a598e5229f45658d6d0daa3d440988a3704360e6a4f4ca931122203454f8a9b14b227a43688d6b24e2086c5088131035e0e6a6f8cc0b1b9b4cfc5be4d9f9b3e02c46e642438ed2090a605d3051be2302c2cf8af30d9a37c65718de78b3e2bba6f2cb0f17431b3458c46e9847e4024374869c954b4c0c8ce4a9d97422a62342cb0f0d0a2c62549c7411bbe1ca454f4a8f869a472a4f4ca9f153a275c54946ed8dd61bb4073443593d22a4c4f48435154927a64f48431151e2a7a6f0cb0d226e2c021acc35906c2039a6e9ca991b9f1b3454d435b83760d6a6e6c5eb1ef616242bb86358c6a07b26cfc5eb1ef616242c785770aea130c6cf805d0c69371e40492dc9b872c346e0c9dd0b4e2bba6ddc15b242936de8a58d5104ca04c46cd4db18b4e2b426d5c6ad1b4f2c0c6d1c5a315e50eb61d68f4a9b3f2e6c2614d9d8b462bba6cdcf9922a6131a5d1c42d17452f6e5548b0d16162b0c54c8bdb14e936664c282d49aff0b6c16b8057021202125d2d21722f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35a0d1d01516b1060e960863082db280c2c64149a27e147a06bc0d7116d03d68cd81830c6903760a4855f02da05242af80dd072e056c7c780f50292068c5d0900f11a9068e39e8f0105063e3c3908e510946129423540dd81ea052438a932b1742008c1a18859029a478c11c81a301ba06ac79043438e2a4cac5d08023068609ec528874c8357309c059924903550d0e0a4855f1a6a16820c1c0b3019e202207ac149093e03d40b6cdbb06ee3e442d040f581ea0e5c0ad8f910292127c2d040f58292179c07a814d0472464a07ac0f51d922e8207ac149093e179c24c80f50fbe168207ac499073a10a41d38149025a436c156839d21b60ac49998343004600c41bd817908a619b42f386eb14a2330c6aa8f21030602cc0b680cf101213e45bf8c17198a32e4663803f01e912660a48499093f1d946ff43a78d661ad41d341a38bce05348f18239034512660ad85a083ab070c2f0857909f2175a0aac0e5226905260a48d27050638fc1bb8ba11f1e055485b846a82ab052471f83771f1e48546938283025a1c8424c839502aa104c5ed81d503a214fc48a4499a2da05241bb8f911b7616ba0eac1d50825055673c834522690526096814917420a042f684988293052485b8154835703443e341558292192c361849503562b720a8c6b522310526096814902a205542f682811742124c252415582aa2e8424cd00511a90a0699e917a82ab05240aa849f02a215248b6869083570a0c180415582aa2164390814902a2127c24e8e131f2105560a48493035616ba0a8c09709362e820a4c15502a20a043f884a5115e05242628037006a126459b827b1ba61a5426344a58bda494c8b883b79742192c1dac3b7147d0a0609681510ed63dc20aac151012e13c45d0415182aa1fc40a883b51f1e09ec1408d35097d0ed65698154872b034406986ee85031c5c38a828082ab05540a88f910e2e216438a87211c250a06252932b174105566e685ae82a3054442c83b508d5054604b8ba1092a06ac346414189f2129206ec0dd050233448078151028209c43258b3681bb055406e428185023fa20a8c39d072a054438b87110e2a293206bc09501ae290a46ac97711a92cde3648e0b0d8529363908cd1149926ee2ed9146937326e44dd4a038e264cac63949bd937a1b3c3698a028bcb17947de4ad38fe211aa06ec0dd072d29461bb8d4d076e2942529c0e1019e0d9a528c715147e3532365c5410d95290e3258b511a4a1bba51fc4f10d9128060ed851e8ba748242e94915a04a11aa3a6c28308d516263aa847b25b9120e5c18c79030e30a2235c46b0da21b3c3668a3e88d7294436986d51485108e52986d10daa2d5a1ddcb39077624542f88b4487cb0be405c4287804a4c1213cc58904ea0a1c13c432189fe2b4a0eed04b0d2104b621181dd07ca04b4190846b168e0b0c1688b3688d74c6c59d412d87ca1ba423583e503ba108c096839d072e0b0c1bd8483090e11f40b393c70c17069c8294483846e4c6a235c14d0b490fa60b38b3d09050776500876707d21d3468d860b058a2d1c2118711072e0774390846b08fd28061f28a010dd216920a4d33f02b60522500c14d14012c1658b8ad90aa22c1270ad217078d384e3888a4c9c2334847ed8f649c1f17a428f4cd1812e13c40a0418b8316308a339ce0f0ce219cc6684e0f993619bc65240b981721b12705c33f05f1381e5a88d0b0172192c6924b518d8a1b1c04b88b6968f108c1f48767090d2cee0cf839c966f0fa480d871120250c0e6438bd3060632421f3cfdb09490c861f383211a35278e39d8e3c8fb714ec4f146858d0a1f6c5a38b0686430b2c30541498962052218ac32116762d442fd831486432cdc19083149bff1cdc1f6916e9bef12f40ac80da90e721cc3a04df19ff23e048e2862e8c8f191c6c64de7a672424c7b5814302a63602536c43d1fc9190e84984b70c860a245ca47eb885a1c742f087ea8b3f29bc2cf8a6c9bcb03dc03c47e1958a444a0d2c1a50eae10843f041a59ffe179c11c8f4b029e07bc0f491871f4e12f425b81a518e649249839234829305241cb4ad18d9e2b426e9ce1f103247926cec19d04fe36726e1c4bd16a929865308a889b4f03ec0c04d9d86260c6c67492ac971703ac6e941498e2e0522013c42b004d121607e8b8a805f00bc2424b97817e370a54ec0fb1b4d256e07d8d9c83534cfc0d4489d883e256a238c33708e1222e3b3889c8c83043c44543dd8c822a721dfc08b172d049e1df812683cf15d40f342598e5a09621dec3bd0d890aee1ee82ba9bc314949a44dd587ee069a6c8c0911b21374e0248ee490cb07fc4324dcf807e39a2242c02109090f560c883d487870f641e14dc3817a41fa6e0c0f92735058e0fc81629b5748e47a54d8ba676362a6d3c5271d8d36760fc92f49aef291c51a4d6da30635da145c28b0b112df63598b7c9aab330c0f44d3f8e3239442c2925a9a6b10ac8f440d581ae0352574caf70b3e2ba2686cb590b4122be140806107390de638b81e702930de40a483a11a9905061f58d4d028121ee11f85e7247a047c96e42a1854221ea34ec5ef0d3905060a08033115d33be3ab8312984f0c447cf49ef82f24aac2bb8b5890f70bb4131442593de21ea121c42506be090a608c05f0b1d302e0df803897b7434486e81bb05ea039a0e2c1c517b6) (ReplayFast.packedGroup 6 0x35425a8d4701ea1cfc040876b1e0e18fc0db82a307be3d2c6a991b10eee05cc13142b38e7e020488241a5829627e2040c081034903767bd80a382620fb440580d6810309f418082390d1e1d0444888530ffa0acc01380a30102028c253837715f2167c09886cf1016358455840818c7e035418082b30101028e2538421005603740988b871e423fe40518df086ef34ec216863f0bce3c840f480ab1efe13047b28691092e038c2a591f28103466469d83df05460f94072921d0d220b54040881886af1b6493a42b3847218fc47084bd096a48b40a78f4b0fc6077415980e31be2155a155c6d1146d06963b986cf03490aa636b8a32853b1b445794283853e199a06ec0dd1ac20fb213dcb070b462bda0eaca7103a9094611f85e7084e0f32118c37f055108b61ec829683ab08fc2f3887b1b8d03d607a835f07ad03d606a863f02ce08b418084b5097a23846a38c7f0462075421385eb1e96354c0a78577053e199c13d80f483ab15cc2ee81d51b56174a116c1670e7e44120eac41b08863e6c17b8d8a834b36c44e941678e3a2b2a06ac0d515361b3c54a40d5834a0c0406a88e10c7e10b40b3827b0771059e06a81a50e7e059c0ea876b1e0d07560d2857301aa0c0425a873f085a18fc88785eb11c2059c0ce86970e7a0bbc38f80390256416c11685d2834b1cfc01380d50056069431f8301085a09ec0ce8d3b070e34ec31f871d0505069606a8167034a1cfc3f541a58e7e0354180802b11c2009c38e9115033a466469d842a81ab03540b3872904fa1cfc3b587411122223c3fe8cf103aa09440db84112296444c1e981a51555094613e87290e7e1d0444c882315822cc44fe8a8f1aed075613e81670e7e03543b5871d125e444c20887290e82223c67888910ffa452c1ab80d7034b1ca43a0889910462244406842281ab109c180863f01aa0694889829d03ba0ddc22c80e501a6038c8be919922523fe42f592811aae4b742c4898503a9069606a8167060218fc470911303ba039405c82f71b860aac52340d584fa009c0b3842706021c7483581a522260a7412885e10e521d041f68fef0262469c0d780d50e521d041d38891101a35bc06b40d58e521d0406a888e84a3444c213863f060234ec8cc83e501a203941ae87f50026125440c925b00ae0fa40eac47905a9069621385e1060223840e181d517363514036825082cf059c38e80270e7e2384180863f00560acc0d29113077234ec1c382828773443c5aa41a584fa1ca40b385e70e822264411871d085a34b4159802b0c7e0c0447080270e7e444c0d28d3b07720fe46ce89cd153e18221dcc3870472126439e8d3e834b37dc5aa41678e3a2b2c31f830102ce009c39f83b922260a740ee845901ca034c8cc8367034a0fe46cc43b984fa1ca438e8acb0e8222644118425157a2ba48ed8a8f15f1059e013871d1596238418083b90e5209f439f874111221ff42088d5102623dec0b3441184fa1ca43a0888f19e22244406802722261294208841d14191296546841d14c9126621685e707363c840e0842b81561cf49638038884b0c0425e84b511c235146a9863f0cce444c14e41678e3a238418083b9159618fc2f39113053a34ec8cc83e501a2039490e87f51ff2206402b82d507f208e40b381e50b9a18c2211c41d159e2e7c52b441da01a0abe15792f08823299c531908714b90ee656585e70842070c0ea8b9b1a6e01b41dc8b3e87db0fb453f8a0a87ff1b3c3688a3c87db1b3c3688a0685571b44598429d8c7e33a4155829d01710f5e59586cf0da2289a1e9c6cf0da2290451d8a3d172229121dec41f05e20ef2113c32308be089a1d0c2ef16d23ad437584fa81ab035c06a83ff164e1b5c52b437783ba1164072825f01710dd636891da86af1b3c52086d1148a28948438a1285670bbc56642878dda0a4a141c73d084905ce0b98f5a85031da4549427d8d4a3d1206bc0d714361b3c50f427b85de0ef20d4c4ed01cd055e7c1904f0d8d051602d8c2681bb037458f86d71495037636886cf1471035e36b86d11569035650a86d71541009e0ab80d7004e1074143835707a62b248b68422804f104406b812d0e42009c14383750e760a9c8aa89e302e6035422b827d01ca0d1426740278822035c096828706ea1cec15383c9241a035401340d781ae0fb406e83771a4e48541438d59028a0aca06ec0d707da0374215828706ae0dd48158aff07ae0514141828081af035c20e828715920d5c24c40d7850e0f4c1ab81a901ae03720d4c15701ba06a499f815b0ca20e8421581e704f6352a24fc4bb0cd112660ab842285671ce490682b30e9d0a0e39c87650e960acc90640dd882203741ab828308d511661f280e503b90a8e14f82a307c905060a0803888530c0423543b58d8a1b1c32584fa82af055c141c283050e0f4c1da44259ca2429a1e0ce15082505065c68140876b0dd4780429396a2025445b8293007109c653d80e682af0a1c20892a302ae0f04366842482af40ac14340d786ea3c041388aff02ae0514140900f01ae0ed455643b78a961a42140c42b025a17b414083b688230f4c14343eb8312118a143c28701ba0fb41f581a90b410e9e36886cf14890e761dc80e6872f104422c84110422105a143c0dd07da0a1a1bdcf831cfa1b0a1a1c54b0c2d09ee13d842281bb10ac06e41ab8c9a)) (q (ReplayFast.packedGroup 6 0x171413284ab20ee2bcc1a3834d1eb228aa255c437152e10bc14ec2fd154e0a74243c5bb14550bf620885c506da10cc243911d0ec2099445288ab101a208c4fa8deb05c20d1c17e8b991455121e2088af109071b6c579444b804e29ba208c41115e61b3457744358e761c744f8837d1df51046579819d0da228aa144c7411bbe1c9458a4277851209dc01c43c78bea1be21e1c7191a4604ac6c9435780d6023c2968db2864f07bc0f5811f25710c363428cd4851b094c013828c860f3d9c38a8240838b10842f084f3086a43bc0e2870b0e26189425d42df9d6a0acc7ea42d5883e18fc58982f122220e846b68d45068a1042163c05b1fea189215fc5051a1e12aa15ac891111e217c678835685631a0c7ed40ef81de2cb2153c52509fe36a214fc04300f24c2c0798c6885230bac18c424583de1a240f64233894613ea0eac53f0ddd01a603486530b4201a4329871d07b216943b485e30e9a1cf42138cfb03a908b62f085d284031c3c148406987b201a43e3876904663e4c15382010896112439d8519088615ac11683650c2d01a6100844308961f1c3b48d6307b20e7c1198f9300d2414c122836505860b44089808518f22fb4010801f00a615ac0bb8c19245e2234614424580d209141ec8769090e414c35c8113239e328c16b80d3072a0c3426e8cd91966405c949887c80d30914221844b07b20e7c14f8b9d0d72044c2918ca305b62e0c63c80691fae03cc659808d1c660c9c6e48db303ea07cc614921718a10a7e35c82dc848b0f643b48f930886112422e8e2919f2091482982b7057e0ac40898bed18f232cc3ef8cbd1852323c18f806703ea37d2122c44307b21da47c98cf91c520a7c30c824508ba0ae4156811318f22e0c6148483191e03cc02081f52131091635c811305be120c87a9017137108ce11f87c684031f1c3b48d6307b20e7c79f8233060e11f4240835d0eb218dc3188c83194e085c35483c707860ad435c811319f231e45c18c510fbe332c6148cb301e6046c10042338f8e0f6411982450e760a9c35491dd02ed09163e38233048a358c1ec82d5033e021400f8177058e343216ac7c704660f646b182d50d72044c2d08b650bc611da16ac76907b23cfc3ee87e3078e0b540bb8033003e0a323f1c3d9053e1ae42d082df051a4a946084533993614cc65047df8a4613743778ccf0a6a33623e3cd630b491dde1d68454825f04bc46747738d6e468a3a9cf5b1bda0c5a345c9c31902321437b8c70849f093c193868a8d13081c344474f898e028a3a6c71d1a591d2e2f187e318e612d42c347498e721d4a39ec71d08dd1c861558b188e3f18fc05c46e784e6354a1f3c63f096e17a46f3918b050a31cc5ca83e711651b2e359863d07ba492a34fc73b0d660a9c34f8eda8d470b643578b2925f11a5e31f8ccc8d2315043ec441389262b121e5c37d0796104a347cb0f0be62bea333c4f714b1194690e8e068c9313e41db84a4829305242b04635977e11aa30bc6450dda039c36586a282e70df47a18f67089a16240b983610e91182606f8ba48b13192c0df88b706a202ac1d742bb86fa110c20d82ba8af30dfc2c44297876e1fe211dd2170ba50776304857883ab1da414b82bd04760d7422581dd03a9182679a81c103550a4638987170521175e2789170887310e46c445bb86fa3d0a2d7c5dd0731167e2b08b0502261ae467241538286054c45983511a8e2aba2c4c26f155d15e67b08ccd03e23cd44fd821316a50e662b985d285db053c7a589e9073a09bc176905c8107020c782417182e20e62276c4ed14b10a0e1be828282eb2d44364854502e915be1b38d1113fd155e17784a489634c0436486eb241d0f9e25890b709e20f9a28cc03306fe0a7c90644cf8842459412884b109e2146223cc0b1085a17b47cc847903d513161778ba2897b0a341298e888977347436186c9014e2d4a1dbc3b70d8510ae21084350e2610aa252c5e1210203d224ccc73119d11e608f8b48836f06dc5ad4459a16e1b1417b80388053109c38a92270c9a192c01487e508b2018485944598c9a192c38a85ed14aa00a4360851e886b13cc8eb41a98d8a1b0c17a81a8885717b42798ccd21de07144a444258c9e0092211c80b0dce49c21f4c1c30bc215bc7af425187d21f920eec57303b9075612881d51011098e253865a815f107c1788f59075e0e8404880af1a8a35b40aa8262883b0ebc1e680af1a891046178839687d30bdc6b643dfa29628121d3c6d924d90d5e66d83570b750d6e2798241113a1c4c1ad438387060e9a1ebccf1100609621e9c37d079b3d0c6b48f588773042c2b243a78c9a199a150c649054100ee216803a8463192411843a18c9628fa16cc57505b1096e013825a845745fc115439d885a367a1c3c0fb10350dde2468de085430e0c15040f581ea241a1adc94321dd0ace07287f484c7040c6c841dda012179c21a839c836f0bc444e8f79015215141ad417385e23d1c4df86ed017103d604980970ba90376213906a81ab1c7431e910f096a03541d089f081ab401c2b98d8c8147444c040c2b301ea1cfc040876b004e09f447083010c7e3c1c0db84bd096a1a3c3a088910ffa03546a9803301ba077406980e323be3fe440480a303c9037615980f50e7e02043b58f07036e09f4347874111221ff401380dc81ab0acc18084bd11c2) (ReplayFast.packedGroup 6 0x2e0c15c8b7a8103009c470806902262dc4883805d0af2194c4708445010200e425a91048103044c8928381006a044c5b8819d04fe194c470844507b234ec2b0815302e20202089c8e1004e01a4329863f11c211141ec80290d3e0a8c08983db04e60dfc92282f3034a0dfc92282f3231609cc31f88e1029a06a40ea808107ce4412040c60d010106a63068f6509da3404040c08103510536179814d0ccd06965ce8270829b1afc14b910482271a7c31f802907ca112490e8d668053110c1ec82bd022605341be9335069e009c7cd82f508860aec034823700521b0c0ea84cf2209044e8a481bf262a106c1be9335057605341ec834f1f360bd4591844307f611740f484810efe11f43aa8113034a11ac31f8081076e0b1418641a585763e6c17a834f07b2053498a81a50c7e3d941db81d50351069615d834f262a0eec306859e82270eb408981d5194e1b0c0d882ad0349044e35282a91db6044a0d2c3bb03490aa61d68ff903de018445b83b7035107a61be9335004e08dc03441a987762c1466941a5873e332466b8c8d18ee07dc198843f102a37146e4908919420adc5c08041239105361be9335004e110c1549149037606fc15a841b06fa4cd40f487551f361afc36083d905ee2c8c1b2847b173a06a427a803905da0ae40a681a508510bb68a481e90ed24c5415a834f05763d1485c83d902260c3215ac1e90eaa3e6c17b8b232292106c0df8d93056a11ec1628aed1db60a3215ac37d266a009c22182a99ace01a20f4cf9b08361afc1ec82f52292110c240847f1ae20d9419a841b07b2110c23f848122920fec1cf846d039e053481882b916ce2d8c5b08b5f16ca1bcc0d1c3310a6e11043ae86e482cb0edc2e8414d8886106c1be83c080e30564639403b80761a940a68b17075a00947a282650e3a2a6c4b1895f00e218645658ac702ca2b942d68b19086e009c13f8a7914660dac1d491bd22ba1ffc29b832503f20d2c6c241658076053458b83ad004a1a949238f451db6018c4b286e680e32c0c0a68da3162d00ee58c814d162e01c4563812d02ca00ec012416583462b5c0388ac7025a29e40a68b171bbe22443fe816504ca3764555802b0551068e0388ac7025a29e40a68b171bbe22443fe816504ca3764555871d0bda11bc58188910ffa3764555814d162e18fc2158afd22420ad20b2c071158e04b453c8427029a2c5c6ef8891101a1ff405185ed02ca2aac6b5813121262b942d689e1046e07a421181af085e10f47a08a9b05c2359c34f835d0e3d05960388ac70c7e1c740a68b17014617b42378f6b166101c60a68b171bbe223c678889110be05940d1842f08662aac21b8a9b06fa49dc0d7807115fa053458b829d0ae245d436c875d1eca13842e141a382ca11740a68b1712ca115445089d70db217bc10d9283004e0b845b6842107d22bf42fd829c82cb053458b8025004e00ea0a6c2fd1606020c4f0814d158e087c1b6414d977e068a041c08316160d7c0a68bbf158d053658c816505fa2c0c14e8ddb1156208c45287fd05da2a6c0418b0b029a29e48a68db71465053614e8965029a0fbc1bc83a515c90bb614e8083161625943698ad7074a2b941768ba6874b0bf42ce8b0286db2c6417e8b0302ca120c23142fd8106497c5d341a3810625a20b2c083174e2c640b28a9b086e112a0b2c42f02ca2aac0418b0b0b762ea20b2cb190866358c56340838ee60bf414e808315560db45638b19153610f41b981a313c205941eb87fb103a354490181310436069c0b0876f1a862c0c2f78f9481072a6c041834706da2b1c0138a7902ca0e941e586b71a2d0f2e58c8765160617d414e43a5963210dc1b58165074a46f414782650d6e0b5a1b6c1a313c21adc1fa408395361c6c0418767005628cc36b904315ad020e0138a7906d62c64397864f158e10dc8ae907708c2099436c8821100e3dbc69e8161051e21e458981a313c2059435b82db05ae020c97f41a385fa2c640d18aab06da2c0c22682bb158e0f2c2178d5b090720746788ddb05390f2e0d18aab02fe11340b2873917121d5c1e5444d86da2c0c58c8a9b089a120c21b8ac70ece4a02241c36b1632100414e444d86da2c0c57284118b3a0a721d2c72f074a229c6ae436d82ca1adc3a841a382ca2c641b684110eca40b454d829d087a353c40287fd20e23544572813103451046581844d06da2c642088a9b053a10f4200416587c20592226c5ab15c9059614e8b191536009c53c83f713c2059435b83f3158e23bc70b444b885e222c56344119632112c8168b0308222b1c3298634889740b45818b1908962b1c208c21f08220a72225c5eb2261104693c85c685fb009c53c403b96322c2c39183ad0e82224417e8b1100760d7e3698ad685fb0eb458c87230e8222445858a790daa28cc4b2864512ce2b5c05882fd04ca402c3508aab026216ec5bb8b5b19c23e6201dcb0b0c722c6453c86d514660eb443882fd04ca402c26d86a10cb62aac1b48131094e3d0c226803a85fb02c439f8ba3075e0b8488a8b6c853b112c14e8abf05fa2bcc5df8ad085fb2bcc14e8abf18422bbc57a86d114560d7c13f874e853b2bdc2088af109060bf455384110b8a308457784ab07522a5c579848715ea0a742179077069a2704515429d89560ea414e8a96890f1ddc21786d1090d12ae17e8aa70822))) (q (q (ReplayFast.packedGroup 6 0xb947d68249190e364c1bc80ef03fe080c61b81251845041615f808900d6017c64f852901d207e4186838702c636cc3cf8845053636d42a98b7b09fa14042828109193a326464980570dfa0414651430d857e017c64f8529061a2dec0848c9306460c7c64b8c9106ca21244238daf107e1afc64e848f0a024a241e884e50b3630dc2db8c23081a07221b2c05f193e03a42a9850106bf1afc64e430d80be327c29480e9053621242838552853700f414d42bf80be327c29480e9057e327424785011e490afe652830d192604245bd810d18ce01ac02f8c9f019e0d7c15f8d831092371476c817f06ca184215fc30d1926043463381f902122dec02f8c9f0a5203a406986dd0dbe0afc64c837f1092219c2a9860509fa16dc825437f819e36bc6e288a31db2308c0bf8365831a0bca1afcb7b007a319c044805f193e058c3c291c8861b0224035805f193e14a407483250dee12141c38849108a319c6e2886f169e041c1018c3716f6308c76c817f242d01ee0068c9b00d6328402f8c9f020604046498c6700f63274047830d194a0c9437b8386861b327407f8b7b00be327c650835f061a32621afc5290086474a186cc9d091e040463381f90206324c035805f193e14a4074830d19222cb46d78e56861b017464e810301fe2dec02f8c9f061a0d7c1878e7b05190d7e5bd9385190d0c3602f8c9f0f0a20c41868e1880f7040463381f90206324c035805f193e14a4074807b0f1e37144278b2d090a0c4a03dc10118ce07e40818c9300d6017c64f852901d201ec2428ca50d7e324459683651b5e0d7a1b2c10118ce03fc5bd800923910d7e02f8c9f0206324c2428ca501fe2dec441830d8cda0e5203dc10118ce03fc5bd806b00be327c29480e9108a0d941868b4f02fe184490b8c36801b3284006835f193a01ec5e9836582060d9203dcca1001a0d7c64e807b16f604241b2cc93064a0c7c189c313194901ee02f8c9f0a5201ec649810d06c901ee03d884906f3371442a436598ce0d943c587d125090d961bc8c6686bf017c64f852906be21244238dc50f260d946498103021a04245e98c6716f60de601e91c886cb017c64f8323192e0d945e98ea706db326419dc0d306750d9607f810116f6319c9e98b3502fe18443d08c1286bf017c64f80e90aa6140427f8bd31932040c649832506bd003602f8c9f194214a40068bd301fe040c0808c9300f62dec633805f193e03a40c9830d80ca21244228dc502c6000c03c407b80be327c242937b194a0c34651400d80be327c650852901d202240068c2300ce080c43787a7108a21b42a984fd0a02327431685b70b2a180a006c05f193e328429480e901a60344065800d18ce041c9988b7b192600f403d90550f1e14144278c99090a0d7e9bd8ca506c6328a12bcb7b007a017c64f852926110036044805f193e32842948257104a058c0068d21193a1404273425780be327c07488450aa61404088cd211939042e0338c22820b125435f84c3192219847d68c8680bf04140858bd316f6095c02f8ed8821f0a34648405f8f0e1e4c02f8ca502162dec0828bd30222324c0878dfd06250d76367803a86970bfc189c6bf1921043e64e810f0626326a087c7851062017c652810b16f601940828bd30112043c6338111192614b494492d51b82164c3368c971d763282189c05f194a042c08882dd061b1a0c1ca425782162dec087819318cd017e0888c93064a042c5bd8065020a2f4c01e8089021e319c07491c90f0a017c650853703f221ba02fc0e90222042c0828bd3021e319c12b8c9916f600f48e4830d0f161f443c387931b8a064c0328c9301a603445ae8313186e07cc5c58dfd013a026c11083d52092327464884fd05f6117c60985350b923f5464b805f1936102c360828d0936136433143138f0e1e4c3c2825719320444649832502162dec032810517a600f4044810f18ce03a41898dc110de325c0fa8c23013a140c64e85cd039237f42068c908627033c06880cb0a6a14c464d8c9d207217342ae8d30861b1e1c3c9830d1925095e0888c93064a042c5bd8065020a2f4c01e8089021e319c0748b5d2186326c29a91c90f0a1e1c6e0886f0f26325c0fc81f303ea328461b8c2304ae0c367318c8684af042c0878257035a485a12bc1250216043c06780cb1d82049c1e28d951ca2095c6918a490b962dca179c0df18250b7e16f8f4485c31ccc21b86db20ed0b7e27982de856f02c481382f309e633345b486c70e261c54384870d05d63cd415b8d9506350aa60f682e12255070e0e182f105510bf613f80a285e707042bd8f3485db1ce4886426f84de129215ec42d06360c4c05585568577099413e42b987ba2b144fb42b78bda479465385d0856b10b415a856d1f32047c15b863f2222238413b84c500710ade25985d6856b10b42f682b50e3a1d6c89289c10ed50ad647085ed0e3a10b43ad80b10c562b3481282eb19850aa64b090ec85471d5421680a5261a285a14bc2970262202c3fd87fd1b7a207c5bc8ea8852f17b4058842d1f3207b410d89e684e33b2437641b18b2606c20f4c05d012239642898e67027e053c25f8d81221106c640b8837105216ca0d4c5cd2541069629e85fc82e32a143538a8082a7023476b414d9a3e116a089c4c902260b4415b82c30ce6323c6518dad19b1044e5c2866f0cee) (ReplayFast.packedGroup 6 0x2dec0c581912076304a006cbd30a0a0124253854d00aa027c00680cb012e327428d848d0952009c2bf802d003a05fc479815f026e304a065cb7b0a0a03c403b8c6701960ba43c3878f0f26213c0828880801b01545bd8bd3105e003204fc05516f6324c5e983790a0a1e5442088491102222417f8ca519221afc7868c9c80ab2f4c077802300aa014c6438c13013e328c32b8505009203a44158581095d03a63ca8ea6813f14141688c93013e1e6c4278889194a42f407440ef82fe000c04240e9931e326a065c52b0a5232946af8ca0814f14142fb407b994a1aec64e407780ee063c609407782fe064c5bd800324b9017e013815e801b1e3c42a400380f6000c5e9400980d6326a001c05f193e0024650800301d203fc081810116f6324c63380650c3e00340938c9708fa117c191895b0f96066c317893a801b017c64f800919420404633861f01fe03a461186110bf21f3c6e2807e8013002464c8003020e319c065805f193e03a4006810901fe324c5e985051d4e1e5c3cd87d1109e2224652814d192e117c3108224801b003461b80091932000c0838c670196017c64f80e916f60bcc14f80431dce1e143c5807717a61efc3e881030446324c30c845f1a62325c2db8127036a011e08d8c22801b002464c8003020e319c06587150e221c5c02f8c9f01d203445ae800d16f60bcc032829f1dce37145e9810301de02940538c93081e40e46488c9d0a4a2cb2006c0091932000c0838c6701961c54388805f193e03a40678b5d021203fc6498bd30092141475382150f2e1e643cd87d10fee213c4448ca5029a325c22f8323044a08841aa817f0a9e0334085877c801300340048b7b01fe2f4c001810718ce032c02f8c9f1d3e1f4c4278121008e124c24a8c9b193a140454e412180be327c006810718ce000c0658e9f0f9a1e4c310800916f603fc5e98109192603a478d809d04aa140424a8c9c819707dc0fa8c97024e308a023c0ff17a6000c388871701962d740238045190e304c09087e6801b041c63380030e2a1c440678b5d02fe06240668c228013041c633805f193e01d41798009184607d400642f989be30da004c003024e325c083800918cd0bce08380030e2a1c440678b5d02fe0334308410780061c5438880cf16ba041c5bd82f30626326406580d301a2340c64980cf19ba2f4c0838b7b00be327c1868501193a125444a82558006034406582fb060a0bfc6438c9104aa018c6a282f8861b3b643c38793007a0c32189c0d301a2033c66e8bd3020e2dec02f8c9f1dce033c0838b7b00061c543888b5d05e705fc066818a842b000c38a87110e2e03445ae82fb05fe085215fc1cb18cd08562078c90801b1884006807f9c122dea004c1f700122f4c02f8c9f007a1884036d1c9001b1e2c3e88e308013017c64f80ff020604045bd8c9318ce117c0fb807e800700245bd807b17a60404633819300be327c31081031926019407482f31936149c0068ca5064a1bdc2428d33108a000c01f886f182607cc0e88c36801b01ec5e9800916f6040463381931c12017c64f82f31936149c03d8bd3057e326402e800916f6040463381930c42040c649800d01d22d743c5878f0fa2213c9bd8ca300da085464b406d81a6033c06591c5049639e42ed86370cfa1d5c3b48e6f0b9601b2179c36d057f00245bd807b17a60404633819300be327c310800d01de0a7c086c78f109e0a9c088407b80122dec06782f300f6326415f80cb01a60034068810d18ce340c649800916f6017c64f8ed91be61e143c782ff104a213c6488e1d194a1afc4438c9c80f70afc06580d3001a03440868c671a06324c0048b7b00be327c1898ed91be61e3c17d830505fe213c6438c911c3a018c1468ca50cc21afc03d833b8a4a3272189c00916f6033c179c17f0316064417942bf80be141c64f410d80122dec01e800d00be327c31091c903261e1c3c587930fa21ee461b82bf19320c3427e850102190afe0048b7b007a47243c3879300be3a9c64f400981fe2f4c02f8c9f057e326428280091936041c63386210212324c0748ea70f36213c2ad88890dfa32941588ca2857f002419d8c9a801303fc5e98089020e319c0848c93001a017c64f80e9057e326400484fd0a02327424a92d9035216dc61b81f306264a1c0da8c13022a046c611819727190c4e293806b0c421f243e287bf109e1e8c3e5889f06920892004c05f193e149c0838c6701fe2f4c0678a9d1092211c6d78793212e304c1898009099a166406fcc23032e037a189c0ff17a60c36074809c857f041c63380ff17a6017c64f80e90a0a012454e8fb9108d0a6e37b803a84af1bf401d416f986e043696d8c9c820b1b442aa40ef8202319c0818c9301fe2dec02f8c9f1936149c03580e9008622ec03c866d0f0a1e3c6e28825109e03bc37b8ca51d76325c0fb935b110e0d7c64840ef80be327c0808c670206324c293806b01d24a9c2ac8c9d0c3242e461b808b03e605bc5968312801b017c64f8ca10c36003203dc05f193e03a465188550dfa3eea006cca1001a326c03d8bd3020a319c08380ef04ae3272077c10716f600f415f805f193e14a482a810d1926041c5bd808900d6017c64f852901d2033c28286bf1932324418f80ef0fd236d46fd8dc50f3e40f476c81ff184605fc61b812502ed03be17f831f00d6)) (q (ReplayFast.packedGroup 6 0x179c30c800d000606bc3dc81eb0f9a1d5c3c9809d09fa060c2f3863680ab00140248c99003a072c117823f186e015481d8c2280ab00340fd80550c4e32845a687b50f824b7c2db85b91a02327202acb7b01d601940448c9f01be015429385250222326a06fcb7b001a1e1476c405583f600343d987bf10de363c0d9831d08760e7c1fd8451192d001608e8005193e00740248c990246000c04c85e70c32003410d862f0c6e1d5c0f5821300aa326c29380df00cf07d42fc8599020e1f2a02ac06101de053c0424005803a012464c81230c32003403b8e59033e308c0a78c670bf21f3c3db80051936124c07780cb00a900160248c9900ee308c006801d0c32048c0cf8c670bf21f343c987cf0f6e1f2c0fa80671cb2053c00186e9011216640b480051e36027417d84fd24b6125464e85650a5a039429f886f06ce32941928c92824703c40768c9f18ce08e472c4049809203ac0768b7b023b067c6334049894e00742f38b5d0246308c024811d16f6014c0cb89ef0402161a08ecc37003a18640068ed90f161f443dc903b18cd01260918c23003a2d740e581d318ce047464d848b0092141464f812716f60a940a1c6251941049e0cb92168093012400681210bee2dec2bf8052823b072c63380930246308c08e8049003a1864006800316ba050c27e809d0f2e1f4411181f903ee328464b85471f4e1e8409383c502ba052c8d98f03208e191a0a1c1cb18ce012400e8619001a050c04e87910f2e20943e88223018a07e465090391c0632720a1c505029a327a091c049003a186400681230b32165464d8ca10286072c63385f90f9a1e4c04e84fd0a0640e464e4143986e046c0fd8547003a012430c800d028602743c887970f7e1f440da85f90b6e35cc63341438a060442091c01d0dd201240a188370f2e048c753809d1936327c0afc4fd029b14ec00185648287007430c800d1a521f443d585f9057e30da091c48b00921864006928d102e13349448c9f1942031429a8c9d0c4e32946338f1b05f621a41a58c9282433b640758ee2821b0c74073410790621ecc266801702d1032607d800d007a3b643c3878b0f261f4404e8fc50f7213f40b7405f993e074461b81f31d31014e08e8053032e017a020c659190d00be366803a803b0074882802f1932007400180410d1a344c64f829d0192042464d916d1d6d032630685b7001a2dec9858785104a430464e8543046a47c430a404199421cfc02080c918cd010681d8040819300bc64c800d000618740d88c9b1a423274246852f01922dec02180f300f21a143c285b7104a1e942728c9f09fa3a72064c01d0d1a065c020cc230b2a0a72017c02f1936010465080838b260a72020c01d220a1a340178c9b094e04c400185ef1a26327c14e81090b32165c2c88b7b184603dc0ca821718ce185431085430a962b844a98b07193a32942c1848f10a2020c67886db0dbe1d8c0fb8b92805f00740308493098217b4801801d00c239842498003005e010432f84d701c61a42020c003027e497400e80611cc2010432e82da808301847308b5d23c21994343837a805f00740308e6109260a2c26082b5020e30dc04584fd001a00e40af8413005e0d8c6528041033e065c1688c670d6e3ab46118c931aee39946508067064a032464f4041882600bc1b18ca5190e092424984fd0c9e2dec020810d0fc23ab43ed8f831942327c671861b20a904365bd8c8709fa003464992fb21621e3c5e9884f0a26387464f4107803a03be0308e610126047c24984c10bda07443f08ef8803b003400e812081971654077401d820e326c0658493003a327c30d80ef9d5a3282065c0cb16f6007464f8107193632647c380ef02170034086930a8197007464f81071936042c61180670006067c029808518ce050c07d862103ea254c0658c99029a048c24d82d9064232720a6cc9f18ce1884651814d027b0b0c09e414d994632644aa8c870762195c58040cb803a327c0838c9b0216308c0cf8c670c42254c0fa80fb00ce124c0918ca313da032c652413d84ae324a091c2d1217a324c65284850a560c943bd410b803a327c0838c9b0216328430d800d0243053c4ed410b9e223e1c6974107853a053c08341098b32041c0cb8c22820f164c2cc8ca116de308a082c62118cd03be310861b18ce328410685470c1d007600e856080ef065c72c40558f5630da00ec14f0afe000c00e8c6700aa142464e80771a12326a03bc00d0006123c2338d13194101565ae926b0e1e1c5c091820102f2308c0068b5d273a4b3c64d401d8bd2003400e8509193a34542c285d11942072c61b85b913b1007688d85391401003603b8c67003a01dc633805502fe000c117800d1826061461180e9810a007c0bb400d801a327c0bf934080ab003464f817f00aa4d046094055801a327c0bf8e59193201dc6338003026206142c08c230412461c07485ed0bc2073c61b8055193a159c6cb405580aa2f4c2818b1d0b72183465040e982fe04c403b8c67030a308c001820920fa015490b81ec80ab01dc63381db182603a402a400d801a01dc63381db182603bc02a410380d6000c4c282cb1932321c245804d0b02221441987d51af61dc42568267027903be00680e982fe414a065c6f30075027e19c85451cb901560c88b7a801b003464c817f0006261403b8c67003b) (ReplayFast.packedGroup 6 0x324c00b800518260114006809d00f6328c168856116f613f4090409d990e0c14649809906060014001833305f648f41b3407b800a304c0228063190e329403d8c93002e026404e830306660bec002800316ba158416983670a22098423b841b03dd027600b8005182601140318c87194a01ec64980030fb615841698c9b0ce613f464e92d51e66028203dc305064a1bd43bc406380c62dec1618c930df600ea031c0051826011400681210dae225200bc07b013a0b7404e8c9300f62dec053801700c60034330889505f60bfc087409f858a328a04ec07b023a0bec5bd80a7002e018c0028c13013a046461b8093022e308c0058115193e03c4022800d0006048476c84fd0a02371464e8495103206a41298ca1192214a40648c67013e11c46528c97040a054a03dc017193e0b2c09e8ca2802f0014609809d022e308c08c8c37041e029c64f80990006321c00b80c3020a0bec181830519260ccc1b3845d19460014609800d1afe06646338621007608a4379850100f504160618ca3002e321c0028c13013a045c6118015014e327c0788045001a026c3ca87d710ae09ac13681331afe00ec3568199020a16d2061c017190e0014609809d023230dc04981171846029c64f80f1008a003400182d1130a324c0cc83051cc6319c3cc86211e3636943fb80c303f2325c1a98ca11982049a00bc017023b2dec0068894802f04745bd80051826027408b8c23023230dc1078017193e03c40228099001a000c1818d0500f21e143c388310f263f1464e85410a86326c650859300dd02760918d21013904fe24a909f0c59027664f8507193e326c29380f1000a304c022800d013a1e543cd87ad109e04ec20885528247327c0788005182601140068c9d0a0202743ca87ad024604ea093c6f71949048e053800d000a304c0228c9f193a14040908b7b00ae15fc078809d0f36213c29280990aa616744cb8c9b0926404426040a7993e3264006800518263a9c3ca87ad01e216047478017014d04765bd8c87001a475464940c98c3e032206fc005182604643c287870f7e1e4c0da800303fe07f46508c970a86341c67080de82373b0c0e440ef800a304c08c800d01de3a3c5bd8107193104460018d970a72001460987c31c1a04446498d05066e0ff2088c005182604640f987c3036a16dc00680f90446186429c861d0c1e3282084c00d06720d14649805f192d041e24a8057214103be0028c1303e613ac64f80f307aa326468085b709bd02560f9800518260464611809516f603cc6e783d50f8632640da80cd8b6e340204ac21b000a069c6118c130232003472c8c991d1e1ea43d9926500ff4e5c64d405f81f2391202ac0550f6601ac649800518260034001886f064a0c7c6528c91012a3304650805f1caa308c08b90a480bf1efc00186bf193a02546608ca1000a304c02f8077986e04642dc81b480bf0254660863304221034737405580060234044808f011632445e98c9d186e0cf424a850f035208442068d970c6644b2029c4fd0a02130402e8bd2809f124c26b8547194245cc652852301c6474464f8b7b000a304c01f8619001a2d743178d33053a1bcc2ca8ca318461a1c33f8239019901260068217041a308c2fc8c66808f4c2c6ba82a6808700146098581001a08e44ea401d80864722002c01d000a2f4c02a800d009232640238c9f03b6319c0e88c3703e6186407d82230f9e37149858b7b0fa6213c6d787cb0c5e014c0278c9b02122212027c04f0c5a154c27f8c9c80a700340248c99008e327c0028bd303b6319c0e88c3703e6007430c80fb04461f3c6e2930b16f61f343e085b71f0e4b7c0298c22809f14ac2928ca5009e327202ac00d009232640238c9f000a2f4c0ed8c6703a230dc0f9801d0c3203ec11187cf1b8a4c2c5bd87d3109e1f2c27e862f1dfe154c2958ca5009f347c35f8c971daa3242023c049193200145e981db18ce074461b81f3003a1864006804716f6010c0798e96808f00145e981d1186e078c02c801d0006011c29d8085032e308c2b2811b0c322d742858c9d0c4a32842dc85950a5e2192023c00517a6074461b81e3003a179c5ae8c9b008e142c64e8625194217542c98aea808f012464c848b00d600145e981db18ce074461b81f30116078c02c801d001a000c5ae80b300aa0c447f38625190e3244650804f049a205c23388330afe1dc4029804680ab18640068b5d192603e411187cf1b5e205c0a14049800a2f4c0ed8c6703a230dc0f9801d000601242898fd900aa2dec0f482d100ee324c2b28c2301f214f408d87891941015630c800d01e6088c3e787d11b8a01547028c8680ab399c2898b5d0d020c3c1638c93192214cc44d4049800a2f4c0ed8c6703a230dc0f9801d0c32003464f80fb04461f3c6e2807f193e012464d8527000a2f4c0ed8c67003a186400680fb0c5e019c611819716dd01260028bd303b60164048801d0006124c0248b7b0c5e0214777814f027e1f847304049800a2f4c0ed805f18cd00f627e850f0676154a002c01d0c32012464c800516f60154633803d193e0326075800d1db203243c58ca10fa20b3201ec03d186e0154633800516f6007404980eb0c3200340018ed90f0e1e2c3c987d104464a140fb8ca1192e14f42398ca901bf32446fe8c92807b0154633800516f600f40758099003a)))) (q (q (q (ReplayFast.packedGroup 6 0x2464e80051826000c10c803d0a7a33dc6488047193201342c0848d01062dec0d6806501e600743c287871b8a20943ea84a90a062f4c0488cc1194a054c87d81f303ea16dc61b8c23039204940ae8ee0810700146098047193216046508009193a00340018083194a347c6608bd30126140c6128119186d020e002804719420864001803d0a7a33dc10d80831952024c04881e48107002464e8c911932000c64980830596321c7d687ed108638e426840839926328c37a803a808f328410c8003007a14f467b8c91001232740238b7b1e22326c247808319464ca46608ca9194a32543398c931f561bd48ad40838432000c29e8cf719220b2c1688c87192609340028c130006378c6d08bd2808f03cc0028c13007e328410c8003007a14f467b8c9123921e1c3c9804717a6026c6fe83031926018c04f40478f0e35ec3c28dcb1b8a03cc0028c13007e019410c80030a7a33dc648842f001a02447338cc1034a32a417d8ca5063a324c23a815305ce3eb400a81f3027100f66508009193a0014609800d0006327c00b80fb0c422f4c0488cc1194a020c5bd803f008e47246998c990f0a1e3c37b805d1b96213c649803d01663f9c0a282fb1922321c12684748107002464e8ca1193e03ec310801717a6020c64d848f00ea000c0488cc1194a0254168811319464b543798daf1092227a04ac01717a6328464f800301223304652829b1925020e00180911982329410c8009193a151c073831d066e324c24286f7109a0ddc4358c9905321b8a03fcc991e22326a021d32900061bf43798c93129a3292020c6930c190026002809917a601fc028808300123264287813e8013020c24d8541001230dc0208ca103fe0014609811901322f4c00684a70b023a3c8c387a90f621efc42d81b50b6e13ec2858c9f0c3610242d88c670bf6010c5994083808232840418c9a80ff0104650809917a6138403f92d7193d01060028c1301322f4c04a850f19321604026850b193e13f40048c370232003474787b10f5e20bc3c584af26162dec02082cb0caa328a020c00501322f4c04a850f1932304c0048c37023213f40068e8f009a16043d8882f008212ba04ac543000a304c0048c37023202645e9800d0006027464c8095016649240118b7b1d1e0f5427d87a9016e16dc7554095813a32640028c13001230dc08c809917a6003474787a9012a319c0f08096812b00146098009186e04640068e8f0f5a07cc2048c9f0186085c04a4097885a17242a18c37012e00140018b5d07361d6c19a820d0c520bac6488ed5192e33042e983b4813b150c004809917a600140018b5d1ff21434216839b0eb6083431486148013027464f809917a6002465085430b9a413464c80051826160402680a11846073463386211b4d02860048ca1042617342a1809917a6025c0028003024a07240e680a11e26481c0ae918c814302645e980091942073463381d70b9a07240928543209a32641098003012e039c04e8c9f00a2028427e80a705ea09446608b50814f00146098581009a122424d84a9193620ac4248a9c814302645e98051001232842e681c9024a084c04b9249068631aa004c09d193e02645e984e1000a304c006861b00fe073463381f9017603ec11187cf0f961f4c3db8857109e20d4611820f024a029c64c850f1b0603242a080090141032604b80030192039a053c0fb0c3600340fc82230fa6213c3e788570f5a1f2c04b84e1000a304c00184e91b06002c00780a1021a058a03fcb7b01ee01fa04ec0a70b9e2d74001809917a6027490080031b2e029c5ae800301322f4c04e8ca10a16025c27081cd2102319c0fc80bb01922dec079807e81930c74028924900720bec175824916d232441728521021102ee30e80051826003424484950936326464d85810b2602ea053cb5d000602645e9809d1942142c29c800518260034826862d09f6073464c8c9b0912319c2c08466813b142c2e68213035200d4011864b03ae20240598f470c4a374204cc0051826000c04c8045014e319c076809d002e32840648c370b9a084c6808d97193216040668c230302186485c40cd8b9a046c0e484211e42159a064c0a718ce027465080051826005c08c81f3012a085c06187ad09d203bc64c87cd1a021f0474140c38f9e0442053c097000a304c00680c316f603ac76c80a7186e0f5406f8017019a3262053c0c309c2029c65080170c4e42e2061c0c3093633fc00b40c3800a030c64c8107002d030e64d80c91846001460980c3002e03a668a8ca08193000c104819901d1030e41a8d2b102d027627080a7000a304c022800d000603b40fc861d1d7e005c11184fd020e1f3c64c8daf102e027464d40a796f603ac03f409d8a82159203fcc9d000a304c5bd803f00ca003403f8c9f0c3614a403c8d330f0a1e2c41888290142027464c88170216326a050c863106214a430d8c9d001a15042a28c9b194a164c37984d30cea1b6c03785b30dba1d043008491169e352204ec07f193e186c5bd8529001a0014609803f00f21e3c427855309fa1e143d9883518461e2c414809700ca000c82585b71ef60274073831d169e30dc09284bf233234846c98c9b0146164c2d9409d800a304c104820f05f2319a03fc00518262dec01f800d00f21e14418809d1932205c03f409d80060b4a03dcc87060a) (ReplayFast.packedGroup 6 0x36bc4248833107e073461b8119193e0824296808f1856155465080430206328a00ac01516f6002c63380011936164c6508031003e4e3411c800b18ce0004104802d243e2f4c64f805d003a3262018cc9b0b26328400a8b7b0016319c0008209000a2d74018823902f608043a490c50b4100c60058c6700020824018800102520014609803f0016319c1048009193a326c247806b011e00340168bd30122073490f8c37193e046407b801d00f232643c284970eda092401c40318016319c0018d130c1a005c11681cd17a500b60058c670002082490f8016802b002c63380010412326c0028b5d033205ec0bb8fa5005a01a441e8593194218a432080171e1e2f4a000cc9b1846166464d8009193a123c2968001002a4d143da40158012327464d8c23000200c4247852d09aa00540028c13022e01ac047800d000605ac85287ab261e0e7c6508c37192e024c660867319460b2c643804b09ce21043ba824d1bae3242018c009193a123c2969345106500566118c9b001232740028c13001a2dec01f8031002a4a22018cc230b32326a00ec009193a00349858785003720944434015906e20ec694878f12fe4842000cc230002327c27e8c9b0016319c001801b1942080c00a401b8c4e47b200ac599000a304c0048c9d001a361c908400189fa001460981170012327464d848f00d6002c633808f001a000c28084ff17a632647fc81cd186e07ec00a80fd19260c2c1888c91190e1664000824d003500560fd80051826045c64d800b18ce002464e80150f6a1edc3e08357036a0c742dc8ca1041a33742a58ca5064a0cac649830b192100560fd80051826326c00685992421002e00a800b193e187c2f7821b003a18bc4a7401d8016005464f861f01f6002464e852f03f2023c0068d85003a326401e804513da329419280311925011664d8009193a123c6d78015193e011c037403d802a002c64f861f01f607e400687cf044500c618e8015002e2f4c00e8c9900ba000c5ae83310656325c6488fe70616145c2348366803b00540058c9f0c3e002464e852f03f2003427f80fb0aa636fc42540158062002464e803d1932002c29781f9011e0014609801d16f6011461b8015053a083c2f7800916ba164c7d38c9b0a7633fc26e849d1f5e45041714045823216e42749095250d00c601e8c99001617bc0048c9d000a304c001831d053a01145bd8047193614ec67f84dd00621274073801520a245b42c0820f186e17642dc8adf165d011e2c9800a808b00f403a8c990016086c0028c13001a06b430e858113b61fbc4ea403d801607e410d80051826003430e803d16f6015c72c81a7008a088c07680f917a6324c289878d1cce0b4496880470ac204945c74045801607e40048c9d000a304c3e687c100ee1f343c980450a260014609800b03f2187401e8b7b1cce4b4417d80570f1a1f2c10d8e59034e002464e852f001a049402382d119260ee42b080f9044e14ec64b80551935011e04882d703423f9c5a8404584360014609800b03f2187401e8b7b1cb2069c5e981e50126083c02282cb00c6328a022c005182639c4643807b213a0684649403d807e01b2005c009193a3284005852d193600f47888c98807b32840048c9d001614c46528005182600f45bd803f23921e2c3e887870faa031429180030b021234254850309c62f4c26f8091186e084c08480e6807b32840048c9d001614b464d8525193e14c4652800518263c4464c8581002a085c75b8cff0562346401a905119462b9c1d6817c802b001460985810436002464e800d1846069c08b9053008e2f4a005c015194a00f464b81f71942002464e808f000a304c001800b16f600fc07991c900ca1e1c3c5832306521e4c3e88c9316a60114024821317a6188461b830b193e0f547338c9880170054652803d192e328410d8009193a001460980030106002c02f83230652324c5a982c30426085c6438c37034e046402882d11cb2328c64c8657091a13a4256882f0f6101460028c13194200546528003007a325c041800b00be0ca45a98213186e046410b8c2303ee003464f86210812019c03f400b9942002464e80051826002c0358c9b012a327c7888c990b0213fc028409580d6326c0028c131e2233fc64c90510b02251a041cca10436001407d80ed01f2327c5e98c930122068410b860a80bf0054652803d192e07dc0048c9d011e21bc3e5800d1b0a017c74f861919261a5464f404583ee0014609800d002e39c402f822105f6324c22e8868802b00f464b81f71942002464e808f000a304c00686d90662005464c808317a6011407680651e22326c035848f17263ce408987cb00be324a032c06519e64722041c015193200f464b83311942000c5ae8f11193601ac0418c9f0a7a399c289842d0c4a158a041c1f700123274047800d1d1900560028c13094e160400a9187128d01460048c9d091a0014609804d001a12a441687af0275011e2818c24802b002464e808f007a325c0fb8331003a2dec0028c130b02129c650801501f603b407c8c9f17a6324c1688ca305861454643866b0b1e468200ac009193a023c0fb8331003a2dec246800518261604026800d1b661e7c79c87ad105636d43e584a909fa140c5e9805124920bec02f8e8f192600547f384751921007603280f319e6007201ecca10436)) (q (ReplayFast.packedGroup 6 0x302433b8bf880e7027c0138073013502ce4e888e880e701cc2af40a791be1b444d54073884201cc8dd8f950bde029c36886d501861a62053c08b011a232c46c88c9118e1cd48f588e680e7108405984210eca029c0628073123d0316045808f11b2232487480a1102204c44308f7b11b63ddc473407381160234050825d026209a403986d101871adc4d540b38166026e04d88c4816702cc09b80a10177232405bc6d1125502ce45686d11181029e045808d126622e44c088d7124643a412e880f04d2201c4c3870717122422050cf6921d1027e03e809d813a26b436689b0813b26c404e82b50d9e25ea04ec8e50da226c204dc6d111fd026621685e1057a2bb425240978162052470f408382b2051c0e88083012b37e418d4093806e021632682ef010902460a38038810b1b144ef86c88107337c01c407f976216645fc407d87e61d9c68b86b7005f00bc006406b8aee15d413b806a80eb009c193406f804e0fe2036c06f00da01d44e3407b8e0201e61d6874080ef1ca46a0889322960aec3a04075856a26d436889c880df271436789c880db1b344e4406b8d5e028a034c43d232d019e2a5804080cb193414140638702396a02fc1c5085500fe99c803e80af4ce435140198dd6006202ac4b701a9014632281aa803713f401d85610aa2334a004c00d009e1dcc0288055001200ec0158c1e801300ec01483ad00ae028c13f828504e60a7415580091db61acc00d40098052028c13283ad11c20a74393874111221ff41c6837106de0e4444c8823111e33c444b8875007610d41ba874b0da223344688a23146226dc3af86db1fca04d410e82050bfe002421c4057853a00a401583ad00761b2c00d84b706e9006e3938741111e33c4708803b11c218fc8c58669050a0aac368801b0db628c202ac8e10c7e1dcc882829d00aa0eb43938741005a2244132828504e61ff4639839102623a8431f802d04fe00ec2d183fe80ab015401d40518ee6014202ac6d10d9e28d45148ad880a300ec0408055075a005402b805104ca444c144888f19e21b4451b8a2321d628c202bc6d11431015601d8053983e00ec15a8c6e80a3402c155404f801a012e01d835d152a0ad43688a1080930eb46ef400d80962b0c0278a9900a2013c54c800d00922aa2006cb0f0e4600ec0278a99075a1d04448880d00962b0c0968a75201600346b540519ac62c32027c04b1586013c1cf8025161a1d9c38d805116020374347405180962b0c34e804f873e012c561812d14ea2c3c01d804f1552247445287fd101a2a448a5800d826209945d3800d15a9013e0258ac3073e009458687670e3600ec8218ad48097013c580804b004a2c3454c805108222b8a028c02714ea0dac5878437053a25442fa840102c23af44ee821b029e3752027c04b004a2c34027803b0da228bc20f85e515a9013e5548b0f086600ec5d38ad5052e009c53a404b804e29d4587803b174e2b54027804b1551013e4ac8172809710cc14b404980760df40248b0f075a1c8c3a0888f19e210bc22a8fe50db22c24368926d145d01267a18ba6808b011454240478e4a438a022c04b150e01142128a810c7e011c13f802d14e50116024804501022a02024c0491506011c022819d150101260248171009a2a1c4e08046809b1aac54240498cda29ac02382fb11f62a24395804d150e2a2c448888f1132203467888031046012452d911f21ee1b64370804f007a480c6f58ceb24d207e407c824e809f011c589842515010126542866d009a2a1c545888f19e20122026ca850097011c36689c1150101265448fe5008e10bc2dd8a60808f28243688a84808b1b3454240438eae1d542b7403d807a2ae436786d115660ad450e403f8bd2190a01ecab70d9a2ae2018c6ab007500b67b580a2803b409c2b980db03a23cd200dca23146e11544e79175086617bc5168a191376050200bc6ed24d9005615a82fc801b17b421680b105522e8a005c72510e619ea004c4cb0c7619e2002c4330eed000e21b90768003002c6338017193e03a40028c13002a2dec01f800d00fa0a740048c9d0a5e00040018c99091a002c633800d0f0a209427285b70bf61a1411c89e48003005c64f815f0001005e0048c9d0036000e0028c13002a2dec01f80010016319c0048c9d001a000c24990c323a2135c8b98c9f01b203942918547194a03dc650804f0c3601e469989db0f1e1bdc3798237109e005c6498ca30aa62f4c1b386b3058a014c02e839d0542354a00ac0010016319c001801500ae124c04281991846032c14e4015802a327c0048c9d003700146098c99009a123427f85810952006c41340158002430c00480010a76002c633800316ba005411c8e9d0bda147c0ef83ce802b00148c38c131932160400689d48003002c6338005182600340008015003a00b40cc8e591932461c2c089ea805b2dec0028c13007e00540048c9d19360034989401d802a326c0048c9d000a304c0068c9f251220ec3c7801d16f600fc6f2401d8016319c00e8239002e414c5e9401d8016319c00b8bd303c2327c0008b5d003a03dc07e8b7b192611dc41e401d8012327400a8c9b251220ec3c7800b18ce327c0008005182600340018ef716f6066400e84ff130a326200ec00b18ce000400680051826002464e801519364a2441d878f1dee2dec0cc801717a6) (ReplayFast.packedGroup 6 0x2240468087154a2f640528ba320420d640dc8094814b023404487f303922eac5ef862d1636025e2cd8036812b13c41a8407f802e1fcc028842d00fe37bc18b407f8112005c0468be301062f7c0288023010a2f62030c08300a2008c00b80890d7e018439c873708a625747c18ce900ce030c0e4809480c3014401186bf0e3601847ad80671f6642ec1964067810601440118017011602245e18bc5010a2ef2030c08300a21afc00b842d010e022c0448b6900fe17b485b923700c22f0c5e281ed177a1d7409882c100cd01862f6842d216e2da40678017010e081c0dc90b30072018404b40958142026203fc08300a2008c00b871b011218b427d8233006a02540e49213013200dc03f80a1806e02240428bfb0b362eca04cc08917ea2fc45d6859b132226642f9898c812b020c0288023002e022c0448bc3178a02145de83ab177502163ae8037135217c44d140838046183203ac3e117d1014600b8051010e0bc45bb85890fe501460438b5b05e21fcc0dd83588047070c2f08017085a021c01182b500a213bc2b980851e963d5c0e08039012a0d1c122813102b6019c03a892b0d9a24a203ac0a1008a23b41e388f680cf24b4050890080a3009c011801700a206f42168087011e022404684f3204e0adc8088bdd067e07546bc862308f1014627983be8083014449f40238bc2005c216808b011202340208023177248dc5de80510d9e037a028c9b3086624aa020c0c5127d008e01189fb01a603442f081c10082005c0438051228213e4033807505de020c0e583610131020e27c80870bc21c6c67e8351054501d62168319062e020c1224067a28213e42f0842d0e3608ac0a584a5012a0bbc5b48d0b014a0c62028c42d002e06f43a985e1010e023c044808d0b9e2f745f98bff05de2e3401b80510c12052c1154051811e02242ca8bae806f24dc4cc84331249008e00b81bd010e023c044808d00461c4c2e585cf17ba2ffc3ec86c305d62fdc13881d517fa00dc90b8247175e2f1c2cd8e00806f022404783f717d1008e04380170bc200dc01181bd085a019c0a5805100ea1b1436182eb09ee08aa03ac42d01120234322895d00ea0c6418b815716362f8c156867717a101d6322895d0e36178467e842d011e022417586c104561744601854717ee19bc600874717d101460478089011a09c40288bdd0d7a0592028c4f70d7e342c18b4037838206f42168051006e00e404a82ef16d2487413880b8806f070402881bd006e0a1c3244067838206f402085e1002e10b4043823b048e07bc03a80c71f822bb4041827501ea0a4c27c8066818f021c04780890522039c4e084f7175e2f1c5b581871379020e7e0839304f101062f08017085a021c2b98f4b010a06f40e08041228213e427b80c7048e46e404140c78ae63d2c02091410e36178467e842d010a070406880c70b16091415180951b25031e2b9914109f21784216871b02b203d402882ef063202e4052c7370f75020e216824701ce07bc0ac808300a24872020c42d010a07040de85730bc227ec85c80410a96091c5b481ef02b20a4a042c5e103d6431c10685ae802f005c05880850196031c05280dd0116023c04686cf019224c2052c42d002e021406580a5015602c406c80dd8d9e25ca06cc087011602347b3830705e21c541c2883916a230fc20a8175198230b430f8c408197022c04789a7127e26cc4d080cb0b7e17cc43088a921ee245c1be8f66810b005c04280b10bc2036406e89b3127e022c04681c312563dcc40988ab0b8e265206ec0b1011602340e180c501ba038461f8c57061e0c2c19e923b05790386045808d0aa225f44908f73102622ac2e3896e81bb02c406e855101bf25f4219892081bb10b438d808b011e023462d8c3f06161afc8358c4518c61bd4626874718c1036641c91ab2441033601388ec818b1b3c49840858162031200bc017010a06f40e080a50156014436186c905de2d4c25240858162022c047808d010a031406586cf126225f4064c921019225c2065c08b011e023449f89b312562684064ca211ee503164b986cf134d021600b80ab037e01441204017810a42e4055826f019202141878acd039a07440ec80ab0162005c06280c793661b3c4be40c58116031449e8929133e264c2198fc6818b0724049830f0e36021c062895d0e6e191425883c3172a032a062c72b0116023406286d30bea24c48f58920802f02c404981d103b202940558087037606fc00b8c6b018e4c745ca85bb019a24f43698930819b03344d986cd135d033606680d58da61b344bc40cd8116244c4c385bd133d0326042830f159a02c459040858162021c06680c9010a2c82064c0a5015602c40e181bb037e0bc47ac8017012601443284085819202ac0588085006a192c27c84f50942126c40480d906161afc0a880dd0e861ce406a40dd804e13e401a8087094242e438d88cf264e0f8400dc9450d0a006a06cc0e10e362d4405c873704b61ad47584085810e0324066879d217207340e881d9015603646778085094a07240b680ca810b0294058808516d206f427b82711a1503660e681d9015610b438d82ef06161b0401c8cf502561c643a187390e6e03563a29296819b02ac0588acd06020bbc24a8d530981032e6ea868c8193076438d8cfc80e7497c03940c593261b344ca40c397aa))) (q (q (ReplayFast.packedGroup 6 0x1ce4251801b004600f401ac6c10afa458200fc041002600f417a837d0e72008c00b84210e36021c045808f0112007c01a81bf04a2183422780450e26016c1f18c4b1776313c35f809518a631344ab83150dee310a02dc60d037e021c045808f23121d542f6805b0466039c60683bf18ba03fc08089f316ea0634617405b837e007c06991df208a0792022c01f010e108401a8251037e0df439c871b0116023c8b0812f00c61b0460d8c4a8037004c01e82f706fa1ce438d80870036354c01a84988037006c020805d230d006e00985eb0082008c306803d05ea1084047808903de07b420683e117d22fac5f386bf1ae22fbc8b2875d00362c1a020c04107c2022c0478089189607445f44041802600f417b837d0e72008c38d808709461b048b091e100e215f201ec013002e008c01383e106fa108420b81bf0e721c6c0478089011a32b45eb84a30c260734658803d19120104056805d08320c0405289a511ba09a40224041811a1c6c1be8739011e32b4251808700ca00e201ec08d011e32b40448bd700b6025405289a9133a17ec4c840238026005c02f80198032234c36788e280331b4436b89788027008400c8013002e008c1f0808b011e02346258cad225e331c21980408047006439c8013002e023c044808d007a008c217806707c22fa465681cd19f231d41e4845f04be486c65d40678116023c028c3e11895008e045808f011a014461e8c5518963d6c10583e3004630ba028c08f011a014489783e119590146047808917e6331c0e683e318f6008e10f806c8033004c00b808f011202342298019004623244968903086e32d45f9892b069a32fc199894a8047005c041801700260064229808f011a10cc0118cb4806f1b4448b4023811602347b988131156008c48885c71219008e045808d1ee6204c455911f0db2008c46e916b11b1008e36886d504c20acc4d540198116246c4a0893b120a35bc40988ab126a24da009c08b002617bc03f80190046246c4828d6f1bd22472011c0130bde01fc00c84532172022c011803d120610dc75e8c49043e0fdc4584023802e022c04691eb0e5e025c4884019802617bc00b80210032019a010c01700a1006600b806100fe005c00c8cf9002642e42f7808b0042207c04b892b069a1184232842f11620f8c1768c4304be486a010c08b011a20343688f731255006600990b90116023400c8941125a00dc2298919086230ea00cc0132172022c04680190046246c045808d08a6241421e8c3a8033004c85c808b011a006401b8453120610dc61d40198bde022c04691eb08661cac397872d1876114c10c8457068230e461a83b3172e3072009c01700c202340108019002602245ef81cd18da005c04c89410082087c65b88c30142114a04cc08d00420064009808917be073463680991236087c45880a108a6240c21b8cb681430f8c658409980320234010808b01321cb48f580a107c232c2050c08d0141026604c89368143114c482843d196d026600b8019012f023404591eb08661cac04b895c80cf022c04688cb1192239c8f5872d11b1006600b8083003223742f988db11c61b3c27988d2803302dc00b8061002e019c4ae8019010617cc00b8097127224fc27980c4812f022c0468403101a207c9018461043e188c04c40198042004c00b808d00fe02840308019012e073441c83e1014b283c65740198142006404b40a1886e10f448d4097920a10cc48140198112023400c407f802e020a033c01700ce018403f808391ce1b444d9407f811602342fa872b124a440449b404191ce1b440204067802e018403380828043004c89780170d7e1b0403f809700c200840e68957014231f4020832f0d16188467340a183ae1c6c0ec875b039a1d1c63b862119a5008600b86bf00fe025c0308013225e02245fa8c09180a01042a886f30dee301c5f2921b0666294c01086b5217644a40ee8944812f1b0435f80130a72005c5a58561012e15a2033c6db00cd026645688b5069a230204bc0d1199a44a203fc01700c2020c03385f50da22362033c6d111cd004e03386bf00ce005c0458089011a1b040098bc318ca20e462f8957188e1bdc4d9893f125647ac3968994802701fc00940958a163e02042ceb90ce221da03fc08b011201fc41c8bb50c3a021203fc5392235004e03386c1002e022c044807f1782318c042808312ae311437a8c610c3a30c408081db0026303c8c38c590b0216a41a68932810b005c030407f80ce1b0400b806100fe020e4d985f5132901fe2a886d111a6239c66685f311b5019e045808d18821fcc00b8839187e186c030c8dd0da2269a028c8cb0da224fa01bc08d0116008e1f08c3880330f845eb40178032005c03083bf0112023c0468bdd00a2008c5f98e9b08e5008e04780610112005c01b8c0300460144041808517fd00de00b8089011e018402883bf154a2fcc01181c9175e020c5ff8595006d00660118051002e01841df81c90106023c0448bff01ca44b40338bf30bda006428e81d50a760282033c089011e03941df81c9175e2ffc8968bf300ce152404b8bf680cf023c0448bff18063d943ae89af0da625f2030c08300a2008c00b871b0112018407280e30a8a150422b807f00ce07247d990bb0d821c6439c87370132257467480a10185018604180510046005c030807f0fe6) (ReplayFast.packedGroup 6 0xe0c326823108b20a3c4ae86d90015011601a801f0ffa021c1c78131212601146398065002610940534045803e1ff41c781311d4500f604382f7181500d600b889910461ff404382f1006a0e8420e801704ca0e441c6813106d23d0c217912308c500d600b845d0386005c00f889910461ff401a8265079a1c5c1b48715071e0ef41f840358ffa00ac42f838d0e0a0354010c08b011e17044cf401f901a00f400f802112da00d4491835b008a00ac4c34035a1d200d2022c021007a007c44c8823130600d442f87fd0116023c03f8265224e0e32010c03d003e2264411885f0026022c0478089011a3cf401080450106016c4cf802700a20bc421283ad016240845f082cf17ad016e1328097004e016a04bc35b09e620343fe887100260e241c68067084a1c0c8b883ad04c5020e047808b10be3cf4406801708ba020a04ad0e903862482022c08f0116217c79e880d002e1174022808392e2070c49090e9004e23c2022c08f0116217c79e8071133e01fc013804480ff004c00b838900a20f4c2124071901a004c047808909e60d6c0138067084a02c426383ad18020b3c5f4405b91fa1b3453c4021803e203415a80270c9e23c48748020803f00dc00f805f00b61b444bc8273050a023c045885f1e7a18fc04389a109e62e348eb8b3680bf235c3688988806f029c01b80a70daa016e46980430083023c045885f1e7a236c40690e900be232200fc85f101a004c045808f0146009c02d86d113121b444d9808f0116217c79e80130146203400b845d1342017c00f403d9132208c00984fd0da600f40208071014601d636b88de80e3023c045885f1e7a20343fe801704ca1b5c46d8027118a452c8748391118e272c4644063802e117400980a3133e070c013806680830104013880d002e022c04688fd005601764758f731201010601e808f0116217c79e880d002e11741c490e90d9e01044cf81c300cd0106015892a807b20344c386d711ae009c47a90e90056248a01bc6d511ad006e00b845d05e202a40e18036802f005c0098041003626ac21280491365006e00b80130082006c4d0803d1bbe26ca01ec02711fe004c045808f075a09f4592891704ca09fc471914b0dae1fec4bc885d096e00f2014c02711f9005e0098017008200a403c842500ba018c36888df048626942d1899280c7004c45f85a713250176009804100521d04355895d033a1b44468402980261c8c0148022808f009c474402980261c8c3948919008e005c0098723005224b2023c08b011a097413280470d9a004c39189ae808f004c392805c804b022c04785c1121d006e009801700e2109400d841b004a26ac38e8281134e168c4ca402580260104012804712b900960098071004a005c00d841b004e1c741409113050a09cc31e86b3033a021c03185dd0836198c9238d7d1b16071c223839880c7444c1398087050a2e3431e86b30836198c03185df09660ae48a38d8b25ee092a031cf7d23ad006e0098071084a009c00d88fd11d223ac4808a7900c6204c4558a6d00d2257436c819d0d2e0fb200dc01300e210940138041003501ce36888c68037004c00d895d154600c43a0401b8026006c6ef86a500e6019c4948913101e204c1b9843d100e22ac12c899280e7022c046819d22260b7c132825d01ad006e045808d135e24b400d911280e3009c02080170026022c04683ad009224044d987410e4a25741a7892d04ba099488986cd0026010402489ae8083010401d406d9226452c47e4067a1e623f2028c85f101a022c047804500ce43a4028406790be203449190e900890176889895c80a33cf449340458116023c0224041802e01044488051002610944478cf1101a021c02e8913135e1ca4031892905e2018421781b701621b3c4ba40618ec23f9403040638116023420340618db24c044ae405d80260054028403f924200fc49140518116004c212889110be203404786d111be231c31f8051004e028c016805b918a235c8748f3d1192017c46d40519122217c3fe808b011e099402888db1e7a235c36788d300b61da447385bf11b9016e2f48f6d22962312028c0510d9e234a028c63f0d2e07c419f805f1fa9011647a8f3d11f1010600b86cd11220204406802711fa43a40148928802f24fc0288041127e004c02d888f19e2250402285bb085e1ddc7f28016808b016c448880d0089016e009804100922502020c0cd127e0104028c6d1119501061c48905002624fc0438051127a01dc407804105aa0312028c013120a1ca449f808b011e1ab43a08891101a217c02081c3127217042b88936808b009c0204043804e2312020c8ed21d2246a01ecf3d131100de0aa83b4806b009c47a4023804e2402010c921005625d200fc08b011a24ac7b9893e8037099412e40138026027200bc3a712b9004e04f8073002e004c01380230042007c4ce890f11f2268c00d836b07ee22f4200898c802f004c0118021002e00d446d890f134645b44ae89a1069a0b8201ac0130042007e00b8061006a007c0414035806e231a00fc4370116023c2df8ddd24a9006e48784371345004e01180130e361ce41be803d0036007c02084a300690106047808900ea00f40098045081a010417a8021002e108438d808f03b207343ad804307c2331c63a845f19750116045808f00a2007c38d801306fa)) (q (ReplayFast.packedGroup 6 0x99400580271409002e1d486f122b900260178003000f000401d86d1138228c2001c003000b000401d86cd13820032001c03b0da22e9c01d8003146e1b6c51b80010c9e009c35b8a05001223bc1d44003800201f40078a22800300bc0078001073e193c004803b0002009c502802b14fa000c0408a688007297c0088003111e33c400290eb0db21a6c53b400180761b440088027000e012c394803b001609f43a08891111e22644068cf10026005451b90870001005600880270076001c025800b04fa1ca43a08891101a223c678801320de04c444c88231b36028a005c26504fe281451b8db907521bd48ae400780761b44008864f009e1ca401d863f000e1d0435280312212288c518800b0d9e289a005c63f22122df40b38a46800f193c013804f11221ff4003826504fe0f7a003c88f19e218fc00880070c9e013c01d88e122260c0405184b3002a28dc5188fe5253e10bc0058a18802b00540084013940a29f40158a5f055e01a2008c03b0d9a014c0064007850a001a007c6d10075000688f90f70a6e10dc1b5882310021e042308463229634f407c81f90001002e2108250800f127c0514003875a377c5748079075a377c3938b430006293c18480790e4a0eb46ef87271682266c02a806b1f1609ea001c3ad1bbe01e439386d116850006655801300062244005896b0026005c007800311221ca43a0801904fa09940088001000e229421b911f0db21bd4589890b0085006600880010026005c007800311221ca43a086ab12ba1ab400388a511be49b48a789ae801f0004003800f122600ac03940118da20002007c00100062244009902f1231000648b8003114a224440f88050026005c22e873f001e030405e87290e8226cc21b911f21ee1b642f780110cda19c400c90ff07462c947b292830b2a33a4000806f02fe05a43de886d203e086c30e8603003616dc680862e8037004c013804c8023000c00b881f100a004400780c1017a02fc371887f0f6e372414a83a30b2a0fac0b440198026000c44887290e8220148a2867121fe00a2003c007125a008c0468017123233ac4078d4100261e0c00188910e521d044029269016a004405f8019228a1ab48a68d38803302340098017123233ac4078077135d001e00188910026001c6ef80190116023400b80130e464404001881f1bd61bd448b40198116023400b80130e4644040018891100a004406080bf24d21e0c0428dde800f000c4488013002e240c6ef88a5223e207c8e586f51255000e01380070026000c005c04900f21c9c4cc40038016099400f8019075e3d64010801708ba00740e180ab004a005c22e81c301260d1c20f82f100361b6419c83970e2a090439889090006262a00ec01708ba02ba00cc80d002e022c00c801d016623aa00ec01900160994003880d002643a448187290e8209f421280668033001c4068013009201e439388f721d224b2005c019003a007c3fe802b0015009642f80130dfe1ca4012401d800e1ff4009804900f233b44804019800e004c00c880d0ffa005c045801c8033006403c4021811e022c42f8f3d0afe007c003801708ba004c010802d00e201444d18049015d00b6047808b10be3cf400f880d002e117403186d311e202544b84021800e00b200fc0130042009c019801f0da2181c02f40338042017c1328027002600cc05180350082231201ac0130da2181a019c021006e1b4c03a402d84fa25ac6ef80128043009c0108007002600b401988e311be1ab43a0872711b100ce36888ff04d226aa016c021003e1b4436a89aa8043004c31f802d04ca009c00f86d10dae015c4bc401f800e1ff400988c522960e3403d88c6803b00744e890e9008d0076475914b1205006640687fd011602343808405071a23aa005c013084a01b2003c0270016001c04d400b8016001c4478cf1004e0bc400b801311ee29e4480872700c210bc21b85bb11d1002e0138007101a005c045808d00b9001e40690e9000e02ec00580070712007c406801904ca00743578066803b001c40690e90d9a24aa00cc4fd101a43a400983890afe217c3fe88710116023c1c8838d229604c43818705120600fc1d680670cb6129c00e85c1124d002e003880d21d2004c1c489210dae232436982fd00cd001e00380350031001e01a80130712007c3fe8089011a001c132914b001612e425b84bd051a016c3ce83ad17c20b245eb400b803e1ff40038265072204c40f3838d0e0a021c2f480350b1a036c2bb8ac50015001e00f85e9006a1ff400384b90602359401084f30017217c045808f001500862f487fd0972359442f808b011e383c02c80db0017008436a85c111b5001e00f82d9010e007c00985e9006a2034874885f10e2022c0478089008a1c0c382836b00160bdc639803321262e5402d84a7075a08f401c80070716196c5e68bb711be267c35f840d0da2170c5e781a3179500e62f4808700160bdc5ca808b011e00f42878c0d071630ca019c08700160bdc048400b86d61c0c0098087006601fc03287f3023e22dc01c802d0016016a03fc0870116023c0468c3d0d92047c45b4065810e143c180805b0016024202dc065002500ce1b587030bd2004c04390930066016c2878b9500160196212891280b7023c0468c8b07163052019c089011a2f241c580068017004c1d680870066) (q (ReplayFast.packedGroup 1 0x2480e802f000a00ec36886cf14460ad455d40058076001436686cf0e42003415a8ada800b001401d86cd009d00160048001000a00ec5d386d10d62) (ReplayFast.packedGroup 0 0x5e000c003869f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31513 : (runProg 6 (evenMask 217) (s31513,get4 s31513 0) p31513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h64 h78 h84 h100 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31513 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z722 7),(R Z4888 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7025,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2422⟩,⟨⟨(R u84 Z181 84),Z3823,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z904 84),Z5397,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1655,Z7481,Z1655,Z1655⟩,Z2644⟩,⟨⟨(R u71 Z362 71),(R Z4311 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u54 Z1080 54),(R (R Z5687 u36 36) u100 100),(R u54 Z1080 54),(R u54 Z1080 54)⟩,Z1928,(R u57 Z2941 57)⟩,⟨⟨Z547,(R Z4555 u107 107),Z547,Z547⟩,⟨(R u121 Z1277 121),(R Z6845 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u44 Z2151 44),Z3339⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z779 u14 14),(R Z5234 u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z7199,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,(R u44 Z2472 44)⟩,⟨⟨(R Z272 u14 14),Z3880,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u84 Z947 84),(R Z5461 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1703 65),(R Z7594 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2664⟩,⟨⟨(R u65 Z421 65),Z4379,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),Z5732,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z1976 u118 118),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z589,(R Z4639 u120 120),Z589,Z589⟩,⟨Z1358,Z6895,Z1358,Z1358⟩,(R u44 Z2246 44),Z3385⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z802,Z5263,Z802,Z802⟩,⟨Z1579,Z7340,Z1579,Z1579⟩,(R u121 Z2541 121)⟩,⟨⟨(R u7 Z310 7),(R Z4039 u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1007 84),(R (R Z5591 u36 36) u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1760 u100 100),Z7724,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u117 Z2764 117)⟩,⟨⟨Z469,(R Z4467 u127 127),Z469,Z469⟩,⟨(R u71 Z1172 71),(R (R Z5810 u107 107) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u71 Z2016 71),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u78 Z632 78),(R Z4812 u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1384,Z6927,Z1384,Z1384⟩,(R (R Z2320 u46 46) u61 61),Z3443⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z856 65),Z5333,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7390,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2602⟩,⟨⟨(R u71 Z330 71),Z4232,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1023,(R (R Z5665 u36 36) u100 100),Z1023,Z1023⟩,⟨Z1871,Z7796,Z1871,Z1871⟩,Z2842⟩,⟨⟨Z493,(R (R (R Z4502 u36 36) u100 100) u120 120),Z493,Z493⟩,⟨(R u84 Z1220 84),(R Z6550 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z2077 u100 100) u120 120),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u78 Z693 78),(R (R (R Z4846 u36 36) u100 100) u120 120),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u84 Z1429 84),Z6980,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u126 (R u78 Z2384 78) 126),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3579,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z736 71),Z5201,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1475,Z7035,Z1475,Z1475⟩,Z2429⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3835,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z909,(R Z5402 u127 127),Z909,Z909⟩,⟨Z1659,(R Z7502 u28 28),Z1659,Z1659⟩,Z2649⟩,⟨⟨(R u71 Z366 71),Z4331,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1103,(R (R Z5693 u36 36) u100 100),Z1103,Z1103⟩,Z1951,(R u121 Z2951 121)⟩,⟨⟨(R u44 Z553 44),(R Z4579 u120 120),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1288,Z6866,Z1288,Z1288⟩,(R Z2185 u108 108),Z3353⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z784 u14 14),(R (R Z5248 u36 36) u100 100),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u126 Z1544 126),(R Z7255 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2490⟩,⟨⟨Z289,Z3885,Z289,Z289⟩,⟨Z958,(R (R Z5526 u36 36) u100 100),Z958,Z958⟩,⟨(R Z1734 u36 36),Z7604,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2668⟩,⟨⟨(R u65 Z428 65),Z4399,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),(R Z5755 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u7 Z1986 7),(R u57 Z3022 57)⟩,⟨⟨(R Z596 u108 108),(R Z4671 u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1366 u28 28),Z6900,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u44 Z2254 44),Z3412⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z811,Z5270,Z811,Z811⟩,⟨Z1584,(R Z7353 u28 28),Z1584,Z1584⟩,(R u121 Z2548 121)⟩,⟨⟨(R u7 Z317 7),Z4199,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1011 84),(R (R Z5596 u36 36) u100 100),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1765,(R Z7738 u28 28),Z1765,Z1765⟩,(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨Z476,(R (R Z4474 u36 36) u100 100),Z476,Z476⟩,⟨Z1191,Z5821,Z1191,Z1191⟩,(R u71 Z2022 71),(R Z3118 u108 108)⟩,⟨⟨Z651,(R Z4823 u120 120),Z651,Z651⟩,⟨Z1389,Z6947,Z1389,Z1389⟩,Z2332,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,(R (R Z5340 u36 36) u100 100),Z882,Z882⟩,⟨Z1634,Z7418,Z1634,Z1634⟩,(R Z2611 u118 118)⟩,⟨⟨Z334,Z4255,Z334,Z334⟩,⟨(R Z1049 u53 53),(R (R (R Z5671 u36 36) u100 100) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R Z1895 u53 53),(R Z2851 u53 53)⟩,⟨⟨Z515,(R (R (R Z4510 u36 36) u100 100) u127 127),Z515,Z515⟩,⟨Z1235,Z6713,Z1235,Z1235⟩,(R (R Z2081 u100 100) u120 120),(R u126 Z3306 126)⟩,⟨⟨(R u78 Z701 78),(R Z4856 u120 120),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1433,(R Z6995 u28 28),Z1433,Z1433⟩,(R u126 Z2391 126),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z745 71),(R (R Z5210 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1495 u125 125),(R Z7072 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R Z2450 u107 107) u127 127)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z935,Z5425,Z935,Z935⟩,⟨(R u1 Z1674 1),(R Z7568 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2656⟩,⟨⟨(R u71 Z370 71),Z4343,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1114,(R (R (R Z5699 u36 36) u100 100) u120 120),Z1114,Z1114⟩,Z1961,(R u121 Z2957 121)⟩,⟨⟨(R u44 Z561 44),(R Z4595 u107 107),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6887,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u44 Z2191 44),Z3372⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z790,(R (R Z5253 u36 36) u100 100),Z790,Z790⟩,⟨Z1554,Z7302,Z1554,Z1554⟩,(R Z2503 u108 108)⟩,⟨⟨(R u78 Z293 78),Z3995,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z999 84),Z5532,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1743,(R Z7649 u28 28),Z1743,Z1743⟩,Z2694⟩,⟨⟨Z440,Z4427,Z440,Z440⟩,⟨(R u7 Z1149 7),(R Z5771 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u7 Z1993 7),(R u57 Z3032 57)⟩,⟨⟨Z615,(R Z4723 u120 120),Z615,Z615⟩,⟨Z1372,Z6914,Z1372,Z1372⟩,(R u44 (R Z2264 u36 36) 44),Z3420⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z840 65),(R Z5300 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1600,(R Z7360 u28 28),Z1600,Z1600⟩,Z2564⟩,⟨⟨(R u71 Z321 71),(R (R Z4207 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1015 84),(R (R (R Z5654 u36 36) u100 100) u107 107),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1789 u36 36),(R Z7753 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨Z480,(R (R Z4486 u36 36) u100 100),Z480,Z480⟩,⟨(R Z1203 u20 20),(R (R Z5851 u120 120) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2044,(R Z3123 u108 108)⟩,⟨⟨(R u78 Z683 78),(R Z4837 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1421,Z6959,Z1421,Z1421⟩,(R Z2342 u125 125),Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z892 84),(R (R Z5355 u36 36) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1640,Z7442,Z1640,Z1640⟩,Z2620⟩,⟨⟨(R u7 Z338 7),Z4271,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u117 Z1058 117),(R (R (R Z5675 u36 36) u100 100) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u117 Z1903 117),(R u54 Z2882 54)⟩,⟨⟨Z522,Z4523,Z522,Z522⟩,⟨(R u57 Z1245 57),(R Z6754 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u57 Z2095 57),Z3319⟩,⟨⟨Z705,(R Z4867 u127 127),Z705,Z705⟩,⟨(R u84 Z1437 84),Z7002,(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2402,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3612,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z751 71),(R (R Z5223 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1499 u125 125),(R Z7135 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2454⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨(R Z942 u20 20),(R (R Z5448 u36 36) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1695 65),(R Z7589 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2660⟩,⟨⟨(R u1 Z392 1),(R Z4367 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1127 u118 118),(R (R (R (R Z5706 u36 36) u100 100) u120 120) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R Z1971 u118 118),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z577,(R (R Z4619 u107 107) u127 127),Z577,Z577⟩,⟨Z1338,(R Z6891 u28 28),Z1338,Z1338⟩,(R u44 Z2198 44),Z3378⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u78 Z797 78),Z5258,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1562,(R Z7333 u28 28),Z1562,Z1562⟩,(R u57 Z2509 57)⟩,⟨⟨(R u7 Z305 7),Z4011,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1003 84),(R Z5569 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1756,(R Z7688 u28 28),Z1756,Z1756⟩,(R (R Z2713 u100 100) u120 120)⟩,⟨⟨(R Z461 u14 14),Z4439,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u71 Z1165 71),(R Z5794 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u71 Z2007 71),(R u121 Z3048 121)⟩,⟨⟨(R u78 Z626 78),Z4778,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1376,Z6920,Z1376,Z1376⟩,Z2310,Z3427⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),(R (R Z5315 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1604 u127 127),Z7372,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u54 Z2579 54)⟩,⟨⟨(R u71 Z326 71),(R Z4219 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1019 84),(R (R Z5661 u36 36) u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1814 u100 100),(R Z7768 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2825⟩,⟨⟨(R u78 Z484 78),(R (R Z4492 u36 36) u100 100),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u84 Z1209 84),(R Z5868 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2055 u36 36),(R u126 Z3209 126)⟩,⟨⟨(R u78 Z687 78),(R (R Z4841 u36 36) u100 100),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u84 Z1425 84),Z6973,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R Z2347 u125 125),Z3498⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3799,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z899,(R (R (R Z5360 u36 36) u100 100) u120 120),Z899,Z899⟩,⟨Z1651,(R Z7451 u28 28),Z1651,Z1651⟩,Z2634⟩,⟨⟨(R u7 Z342 7),Z4283,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1070,(R (R Z5680 u36 36) u100 100),Z1070,Z1070⟩,(R u117 Z1914 117),(R u54 Z2890 54)⟩,⟨⟨(R Z543 u107 107),(R Z4543 u120 120),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u121 Z1270 121),Z6790,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2126 121),Z3323⟩,⟨⟨(R u7 Z714 7),(R (R Z4873 u107 107) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1443,Z7019,Z1443,Z1443⟩,Z2412,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),(R Z4891 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z7026,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2423⟩,⟨⟨(R u84 Z184 84),Z3824,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z905 84),Z5398,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1656,Z7482,Z1656,Z1656⟩,Z2645⟩,⟨⟨(R u71 Z363 71),Z4315,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1082,(R (R (R Z5690 u36 36) u100 100) u120 120),Z1082,Z1082⟩,Z1931,(R u57 Z2946 57)⟩,⟨⟨Z548,Z4559,Z548,Z548⟩,⟨(R u121 Z1279 121),(R Z6846 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2161 u46 46) u58 58),Z3341⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3619,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z780 u14 14),(R (R Z5235 u36 36) u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u126 Z1539 126),(R Z7217 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2482⟩,⟨⟨(R u78 Z284 78),Z3881,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u84 Z948 84),(R Z5502 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1704 65),(R Z7595 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2665⟩,⟨⟨(R u65 Z422 65),Z4383,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),(R Z5735 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z1977,(R u57 Z3019 57)⟩,⟨⟨Z593,(R Z4647 u127 127),Z593,Z593⟩,⟨(R Z1362 u28 28),Z6896,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u44 Z2248 44),Z3386⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z803,(R Z5265 u120 120),Z803,Z803⟩,⟨Z1580,(R Z7343 u28 28),Z1580,Z1580⟩,(R u121 Z2542 121)⟩,⟨⟨(R u7 Z314 7),(R Z4047 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1008 84),(R (R Z5592 u36 36) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1761 u100 100),Z7730,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨⟨Z470,(R (R Z4470 u36 36) u100 100),Z470,Z470⟩,⟨(R u71 Z1174 71),(R (R (R Z5815 u107 107) u120 120) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u71 Z2018 71),Z3102⟩,⟨⟨(R u78 Z635 78),Z4813,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1385,Z6929,Z1385,Z1385⟩,(R Z2321 u61 61),Z3445⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3750,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z859,Z5335,Z859,Z859⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7391,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2607 u118 118)⟩,⟨⟨(R u71 Z331 71),(R Z4243 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1044,(R (R Z5666 u36 36) u100 100),Z1044,Z1044⟩,⟨Z1873,Z7836,Z1873,Z1873⟩,(R Z2848 u53 53)⟩,⟨⟨Z499,(R (R (R Z4503 u36 36) u100 100) u120 120),Z499,Z499⟩,⟨Z1222,(R Z6558 u28 28),Z1222,Z1222⟩,(R Z2078 u100 100),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u78 Z695 78),(R (R Z4847 u36 36) u100 100),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1430,Z6981,Z1430,Z1430⟩,(R u126 Z2386 126),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z739 71),(R Z5205 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1484,(R Z7043 u28 28),Z1484,Z1484⟩,Z2431⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3837,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z910,(R Z5411 u127 127),Z910,Z910⟩,⟨(R u1 Z1663 1),Z7506,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2651⟩,⟨⟨(R u71 Z367 71),(R Z4334 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1105,(R (R (R Z5695 u36 36) u100 100) u120 120),Z1105,Z1105⟩,Z1954,(R u121 Z2952 121)⟩,⟨⟨(R u44 Z555 44),(R Z4587 u127 127),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1296,Z6884,Z1296,Z1296⟩,(R Z2186 u108 108),Z3355⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u78 Z785 78),(R (R (R Z5249 u36 36) u100 100) u107 107),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z7262,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,Z2495⟩,⟨⟨(R u78 Z290 78),Z3886,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z969,(R (R (R Z5529 u36 36) u100 100) u120 120),Z969,Z969⟩,⟨(R Z1735 u36 36),Z7615,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2671⟩,⟨⟨(R u65 Z430 65),(R Z4411 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),(R (R Z5758 u107 107) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u7 Z1987 7),(R u57 Z3029 57)⟩,⟨⟨(R Z597 u108 108),(R Z4683 u120 120),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1368,Z6905,Z1368,Z1368⟩,(R u44 Z2255 44),Z3413⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3692,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z814 1),(R Z5274 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1585,(R Z7356 u28 28),Z1585,Z1585⟩,(R u121 (R u117 Z2550 117) 121)⟩,⟨⟨(R u71 Z318 71),Z4203,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1012 84),(R (R (R Z5597 u36 36) u100 100) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1779,(R Z7739 u28 28),Z1779,Z1779⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u78 Z477 78),(R (R (R Z4478 u36 36) u100 100) u107 107),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1196,(R (R Z5836 u120 120) u127 127),Z1196,Z1196⟩,(R u71 Z2023 71),Z3119⟩,⟨⟨(R u78 Z679 78),(R Z4825 u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1390,Z6950,Z1390,Z1390⟩,Z2334,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z885 u20 20),Z5345,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1635,(R Z7424 u28 28),Z1635,Z1635⟩,(R Z2612 u118 118)⟩,⟨⟨(R u7 Z335 7),Z4259,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u117 Z1053 117),(R (R (R Z5672 u36 36) u100 100) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z1897 u53 53),(R u117 Z2863 117)⟩,⟨⟨Z517,(R (R (R Z4511 u36 36) u100 100) u127 127),Z517,Z517⟩,⟨(R u57 Z1239 57),Z6725,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2082 u100 100) u120 120),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u78 Z702 78),(R Z4859 u107 107),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u84 Z1434 84),(R Z6998 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u126 (R u78 Z2393 78) 126),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z746 71),Z5211,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1496 u125 125),(R Z7097 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2451 u127 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z938 u20 20),(R (R Z5431 u36 36) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1689 65),(R Z7578 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2657⟩,⟨⟨Z386,Z4347,Z386,Z386⟩,⟨(R Z1124 u118 118),(R (R Z5700 u36 36) u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z1963,(R u121 Z2961 121)⟩,⟨⟨(R u44 Z564 44),(R Z4599 u107 107),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1328,Z6888,Z1328,Z1328⟩,(R u44 Z2194 44),Z3373⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z794,(R (R (R Z5255 u36 36) u100 100) u120 120),Z794,Z794⟩,⟨Z1557,Z7314,Z1557,Z1557⟩,Z2504⟩,⟨⟨Z296,Z3996,Z296,Z296⟩,⟨(R u84 Z1000 84),Z5535,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1744,(R Z7650 u28 28),Z1744,Z1744⟩,(R u84 Z2696 84)⟩,⟨⟨Z450,Z4431,Z450,Z450⟩,⟨(R u71 Z1158 71),(R Z5773 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u7 Z1995 7),(R u57 Z3033 57)⟩,⟨⟨(R Z620 u14 14),(R (R Z4727 u120 120) u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1373,Z6916,Z1373,Z1373⟩,(R u44 (R Z2267 u36 36) 44),Z3422⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z843 65),Z5301,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1601 u127 127),(R Z7361 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u54 Z2567 54)⟩,⟨⟨(R u71 Z322 71),Z4211,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1016 84),(R (R Z5656 u36 36) u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1790 u36 36),(R Z7760 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨Z481,(R (R Z4487 u36 36) u100 100),Z481,Z481⟩,⟨(R Z1205 u20 20),(R Z5852 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2052 u36 36),(R u126 Z3200 126)⟩,⟨⟨(R u78 Z684 78),(R (R Z4838 u36 36) u100 100),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u84 Z1422 84),(R Z6961 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2344 u125 125),Z3475⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z894 84),(R (R Z5356 u36 36) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1641,Z7443,Z1641,Z1641⟩,Z2623⟩,⟨⟨(R u7 Z339 7),Z4272,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u117 Z1062 117),(R (R (R (R Z5677 u36 36) u100 100) u107 107) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u117 Z1905 117),Z2884⟩,⟨⟨Z525,Z4527,Z525,Z525⟩,⟨(R u57 Z1248 57),Z6761,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2115 121),Z3320⟩,⟨⟨(R u7 Z707 7),(R Z4868 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1438 84),Z7003,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2404,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,Z5224,Z758,Z758⟩,⟨(R u126 Z1530 126),Z7158,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u44 Z2459 44)⟩,⟨⟨(R Z268 u14 14),Z3866,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z943,(R (R (R Z5451 u36 36) u100 100) u120 120),Z943,Z943⟩,⟨(R u65 Z1698 65),(R Z7590 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2661⟩,⟨⟨(R u1 Z398 1),Z4371,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1128 u118 118),(R (R (R Z5707 u36 36) u100 100) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R Z1973 u118 118),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z578,(R (R Z4620 u107 107) u127 127),Z578,Z578⟩,⟨Z1339,Z6892,Z1339,Z1339⟩,Z2207,Z3380⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨(R u78 Z798 78),Z5260,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1564,Z7334,Z1564,Z1564⟩,(R u57 Z2521 57)⟩,⟨⟨(R u7 Z306 7),(R Z4014 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1004 84),(R (R Z5587 u36 36) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1757,(R Z7691 u28 28),Z1757,Z1757⟩,(R u117 Z2757 117)⟩,⟨⟨(R Z462 u14 14),Z4443,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u71 Z1167 71),(R (R Z5799 u107 107) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u71 Z2010 71),(R u121 Z3059 121)⟩,⟨⟨(R u78 Z628 78),(R Z4781 u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1377,(R Z6922 u28 28),Z1377,Z1377⟩,(R (R Z2316 u46 46) u61 61),Z3428⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z851 65),Z5320,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1605 u127 127),Z7383,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R Z2584 u58 58)⟩,⟨⟨(R u71 Z327 71),Z4223,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1020 84),(R (R (R Z5662 u36 36) u100 100) u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z7779,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2830⟩,⟨⟨(R u78 Z485 78),(R (R Z4494 u36 36) u100 100),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1210,Z6030,Z1210,Z1210⟩,(R Z2056 u36 36),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u78 Z689 78),(R (R Z4842 u36 36) u100 100),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1426,Z6975,Z1426,Z1426⟩,(R u126 Z2377 126),Z3500⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3800,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z901 84),(R (R Z5361 u36 36) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1652,Z7455,Z1652,Z1652⟩,Z2635⟩,⟨⟨(R u7 Z343 7),Z4285,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1076,(R (R Z5681 u36 36) u100 100),Z1076,Z1076⟩,Z1919,(R u54 Z2891 54)⟩,⟨⟨(R Z544 u107 107),Z4547,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u121 Z1271 121),(R Z6808 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2128 121),Z3326⟩,⟨⟨(R u7 Z716 7),(R (R Z4875 u107 107) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1447,Z7021,Z1447,Z1447⟩,Z2413,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),(R (R Z5196 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7028,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2425⟩,⟨⟨(R Z189 u100 100),Z3825,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z906 84),(R Z5400 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1657,Z7488,Z1657,Z1657⟩,Z2646⟩,⟨⟨(R u71 Z364 71),Z4319,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1088,(R (R Z5691 u36 36) u100 100),Z1088,Z1088⟩,Z1937,(R u57 Z2947 57)⟩,⟨⟨(R u44 Z550 44),Z4562,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u121 Z1280 121),(R Z6847 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2171,Z3351⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z782 u14 14),Z5236,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u126 Z1541 126),Z7224,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2488⟩,⟨⟨(R u78 Z287 78),Z3882,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z950 84),(R (R Z5509 u36 36) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1706,(R Z7596 u28 28),Z1706,Z1706⟩,Z2666⟩,⟨⟨(R u65 Z424 65),(R Z4387 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),(R Z5740 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u7 Z1981 7),(R u57 Z3020 57)⟩,⟨⟨(R Z594 u108 108),Z4651,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1363 u28 28),Z6898,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u44 Z2249 44),Z3388⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z804,(R Z5267 u127 127),Z804,Z804⟩,⟨Z1581,Z7348,Z1581,Z1581⟩,(R u121 (R u117 Z2544 117) 121)⟩,⟨⟨(R u7 Z315 7),Z4191,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1009 84),(R (R Z5593 u36 36) u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1762 u100 100),(R Z7734 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨⟨(R u78 Z472 78),(R (R Z4471 u36 36) u100 100),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u71 Z1175 71),(R (R Z5816 u107 107) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u71 Z2019 71),Z3104⟩,⟨⟨Z641,Z4815,Z641,Z641⟩,⟨Z1386,Z6931,Z1386,Z1386⟩,Z2323,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3752,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z864,(R Z5337 u120 120),Z864,Z864⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7396,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2608 u118 118)⟩,⟨⟨(R u71 Z332 71),Z4247,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1046 u53 53),(R (R (R Z5669 u36 36) u100 100) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1893,Z7846,Z1893,Z1893⟩,(R Z2849 u53 53)⟩,⟨⟨Z503,(R (R (R Z4504 u36 36) u100 100) u120 120),Z503,Z503⟩,⟨(R u84 Z1225 84),(R Z6562 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2079 u100 100) u120 120),(R u126 Z3302 126)⟩,⟨⟨(R u78 Z699 78),(R (R (R Z4848 u36 36) u100 100) u127 127),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u84 Z1431 84),Z6989,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u126 Z2388 126),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z740 71),(R Z5207 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1487,Z7062,Z1487,Z1487⟩,(R (R Z2448 u107 107) u127 127)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z915,(R (R Z5416 u120 120) u127 127),Z915,Z915⟩,⟨(R u1 Z1666 1),(R Z7528 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2652⟩,⟨⟨(R u71 Z368 71),(R Z4335 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1107,(R (R Z5696 u36 36) u100 100),Z1107,Z1107⟩,Z1955,(R u121 Z2955 121)⟩,⟨⟨Z557,(R Z4591 u107 107),Z557,Z557⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6885,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2187,Z3357⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u78 Z787 78),(R (R Z5250 u36 36) u100 100),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z7295,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,Z2500⟩,⟨⟨(R u78 Z291 78),Z3983,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z997 84),(R (R Z5530 u36 36) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1736 u36 36),(R Z7646 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2677⟩,⟨⟨(R u65 Z431 65),(R Z4419 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),(R (R Z5760 u107 107) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u7 Z1990 7),(R u57 Z3030 57)⟩,⟨⟨(R Z598 u108 108),Z4687,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1369,Z6908,Z1369,Z1369⟩,(R u44 Z2258 44),Z3415⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z817 1),(R Z5278 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1590,(R Z7357 u28 28),Z1590,Z1590⟩,(R u121 (R u117 Z2551 117) 121)⟩,⟨⟨(R u71 Z319 71),(R (R Z4205 u36 36) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1013 84),(R Z5608 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1787 u36 36),(R Z7751 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u62 (R u54 Z2783 54) 62)⟩,⟨⟨(R u78 Z478 78),(R (R Z4483 u36 36) u100 100),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1197,(R Z5837 u127 127),Z1197,Z1197⟩,Z2030,(R Z3120 u108 108)⟩,⟨⟨(R u78 Z680 78),Z4828,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1391,Z6953,Z1391,Z1391⟩,Z2336,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z887 u20 20),(R (R Z5353 u36 36) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1637,Z7431,Z1637,Z1637⟩,Z2613⟩,⟨⟨(R u7 Z336 7),Z4263,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1054,(R (R (R Z5673 u36 36) u100 100) u107 107),Z1054,Z1054⟩,(R u117 Z1900 117),(R u117 Z2864 117)⟩,⟨⟨Z518,Z4515,Z518,Z518⟩,⟨(R u57 Z1242 57),(R Z6738 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2083,Z3317⟩,⟨⟨(R u78 Z703 78),Z4862,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u84 Z1435 84),(R Z6999 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u126 (R u78 Z2394 78) 126),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3609,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z748 71),(R Z5219 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1497 u125 125),Z7112,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R Z2452 u107 107) u127 127)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z940 u20 20),(R (R Z5443 u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1692 65),Z7587,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2658⟩,⟨⟨Z387,Z4350,Z387,Z387⟩,⟨(R Z1125 u118 118),(R (R (R Z5701 u36 36) u100 100) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z1965,(R u121 Z2962 121)⟩,⟨⟨Z573,(R (R Z4611 u107 107) u120 120),Z573,Z573⟩,⟨Z1336,Z6889,Z1336,Z1336⟩,(R u44 Z2196 44),Z3375⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u78 Z795 78),(R (R Z5256 u36 36) u100 100),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1558,Z7320,Z1558,Z1558⟩,(R Z2505 u108 108)⟩,⟨⟨(R u7 Z302 7),Z3999,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1001 84),(R Z5539 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1746,Z7654,Z1746,Z1746⟩,(R u84 Z2701 84)⟩,⟨⟨Z454,(R Z4434 u107 107),Z454,Z454⟩,⟨(R u71 Z1161 71),(R Z5791 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u7 Z1996 7),(R u57 Z3034 57)⟩,⟨⟨(R Z621 u14 14),Z4770,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1374,Z6917,Z1374,Z1374⟩,(R u44 (R Z2268 u36 36) 44),Z3424⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3725,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z845 65),(R Z5310 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1602 u127 127),Z7364,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u54 Z2572 54)⟩,⟨⟨(R u71 Z324 71),Z4212,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1017 84),(R (R Z5657 u36 36) u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1791,(R Z7766 u28 28),Z1791,Z1791⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨Z482,(R (R Z4488 u36 36) u100 100),Z482,Z482⟩,⟨Z1206,(R Z5854 u120 120),Z1206,Z1206⟩,(R Z2053 u36 36),(R u126 Z3202 126)⟩,⟨⟨(R u78 Z685 78),(R (R Z4839 u36 36) u100 100),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1423,Z6968,Z1423,Z1423⟩,(R Z2345 u125 125),Z3489⟩⟩,⟨⟨⟨Z141,Z3789,Z141,Z141⟩,⟨Z895,(R (R Z5357 u36 36) u100 100),Z895,Z895⟩,⟨Z1642,(R Z7447 u28 28),Z1642,Z1642⟩,Z2630⟩,⟨⟨(R u7 Z340 7),Z4275,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u117 Z1064 117),(R (R (R Z5678 u36 36) u100 100) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u117 Z1909 117),Z2885⟩,⟨⟨Z540,Z4531,Z540,Z540⟩,⟨(R u121 Z1265 121),Z6773,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 Z2117 121),Z3321⟩,⟨⟨(R u7 Z710 7),(R Z4869 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1439,Z7006,Z1439,Z1439⟩,Z2407,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z775,Z5228,Z775,Z775⟩,⟨(R u126 Z1533 126),Z7176,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u44 Z2461 44)⟩,⟨⟨(R Z269 u14 14),Z3868,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z944 84),(R (R Z5452 u36 36) u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1700 65),(R Z7591 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2662⟩,⟨⟨(R u65 Z415 65),Z4372,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1129,Z5709,Z1129,Z1129⟩,(R Z1974 u118 118),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z580,Z4623,Z580,Z580⟩,⟨Z1340,Z6893,Z1340,Z1340⟩,(R u44 Z2243 44),Z3382⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u78 Z799 78),Z5261,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1566,Z7337,Z1566,Z1566⟩,(R u121 Z2535 121)⟩,⟨⟨(R u7 Z308 7),Z4019,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1005 84),(R (R Z5588 u36 36) u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1758,(R Z7695 u28 28),Z1758,Z1758⟩,(R u117 Z2758 117)⟩,⟨⟨(R Z465 u14 14),Z4447,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u71 Z1169 71),(R Z5800 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u71 Z2012 71),(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u78 Z629 78),Z4799,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1378,Z6923,Z1378,Z1378⟩,(R (R Z2318 u46 46) u61 61),Z3430⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z853 65),Z5327,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1606,Z7385,Z1606,Z1606⟩,Z2589⟩,⟨⟨(R u71 Z328 71),Z4227,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1021 84),(R (R (R Z5663 u36 36) u100 100) u107 107),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z7781,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z2832⟩,⟨⟨Z486,(R (R Z4495 u36 36) u100 100),Z486,Z486⟩,⟨(R u84 Z1213 84),(R Z6410 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2058,Z3231⟩,⟨⟨(R u78 Z691 78),(R (R Z4843 u36 36) u100 100),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1427,Z6976,Z1427,Z1427⟩,(R u126 Z2380 126),Z3501⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3818,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z902 84),(R (R (R Z5362 u36 36) u100 100) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1653,Z7456,Z1653,Z1653⟩,Z2640⟩,⟨⟨(R u7 Z344 7),Z4291,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1077,(R (R (R Z5684 u36 36) u100 100) u120 120),Z1077,Z1077⟩,Z1924,Z2897⟩,⟨⟨(R Z545 u107 107),(R Z4551 u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1274 121),Z6815,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2131 u107 107),Z3328⟩,⟨⟨(R u7 Z719 7),Z4876,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1461,Z7022,Z1461,Z1461⟩,Z2417,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z733 71),Z5197,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1473 u61 61),Z7034,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2427⟩,⟨⟨Z194,Z3830,Z194,Z194⟩,⟨Z907,Z5401,Z907,Z907⟩,⟨Z1658,(R Z7491 u28 28),Z1658,Z1658⟩,Z2647⟩,⟨⟨(R u71 Z365 71),(R (R Z4322 u36 36) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u54 Z1089 54),(R (R (R Z5692 u36 36) u100 100) u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,(R u54 Z1940 54),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z551,Z4567,Z551,Z551⟩,⟨Z1282,Z6853,Z1282,Z1282⟩,(R Z2183 u108 108),Z3352⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z783,(R (R Z5247 u36 36) u100 100),Z783,Z783⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z7254 u28 28),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,Z2489⟩,⟨⟨(R u78 Z288 78),Z3883,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z952 84),(R (R (R Z5523 u36 36) u100 100) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1712,Z7602,Z1712,Z1712⟩,Z2667⟩,⟨⟨(R u65 Z427 65),Z4391,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),(R (R Z5751 u120 120) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u7 Z1984 7),(R u57 Z3021 57)⟩,⟨⟨(R Z595 u108 108),(R Z4663 u120 120),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1364 u28 28),Z6899,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u44 Z2252 44),Z3390⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z809,(R Z5268 u107 107),Z809,Z809⟩,⟨Z1582,Z7350,Z1582,Z1582⟩,(R u121 Z2547 121)⟩,⟨⟨(R u7 Z316 7),Z4195,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1010 84),(R (R (R Z5595 u36 36) u100 100) u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1764 u100 100),(R Z7735 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨(R u78 Z473 78),(R (R Z4473 u36 36) u100 100),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1182,(R Z5820 u120 120),Z1182,Z1182⟩,(R u71 Z2021 71),Z3115⟩,⟨⟨Z644,Z4820,Z644,Z644⟩,⟨Z1388,Z6940,Z1388,Z1388⟩,Z2330,Z3447⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3753,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,(R Z5339 u127 127),Z873,Z873⟩,⟨Z1633,(R Z7413 u28 28),Z1633,Z1633⟩,Z2610⟩,⟨⟨(R u71 Z333 71),(R Z4251 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1047 u53 53),(R (R Z5670 u36 36) u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1894 u53 53),Z7847,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2850⟩,⟨⟨Z514,(R (R Z4506 u36 36) u100 100),Z514,Z514⟩,⟨(R Z1232 u120 120),(R Z6566 u28 28),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R Z2080 u120 120),(R u126 Z3303 126)⟩,⟨⟨(R u78 Z700 78),Z4853,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1432,(R Z6992 u28 28),Z1432,Z1432⟩,(R u126 (R u78 Z2390 78) 126),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),Z5208,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1490,Z7063,Z1490,Z1490⟩,(R Z2449 u107 107)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,(R (R Z5419 u36 36) u100 100),Z917,Z917⟩,⟨(R u1 Z1672 1),(R Z7529 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2655⟩,⟨⟨(R u71 Z369 71),Z4339,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1108,(R (R (R Z5697 u36 36) u100 100) u127 127),Z1108,Z1108⟩,Z1957,(R u121 Z2956 121)⟩,⟨⟨(R u44 Z559 44),(R Z4594 u107 107),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6886,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R Z2188 u108 108),Z3359⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u78 Z788 78),(R (R Z5252 u36 36) u100 100),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1553,Z7301,Z1553,Z1553⟩,(R Z2502 u108 108)⟩,⟨⟨Z292,Z3990,Z292,Z292⟩,⟨(R u84 Z998 84),(R (R (R Z5531 u36 36) u100 100) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1738 u36 36),(R Z7647 u28 28),(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨Z436,(R (R Z4422 u36 36) u100 100),Z436,Z436⟩,⟨(R u7 Z1148 7),Z5766,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u7 Z1992 7),(R u57 Z3031 57)⟩,⟨⟨Z599,(R Z4691 u127 127),Z599,Z599⟩,⟨Z1370,Z6911,Z1370,Z1370⟩,(R u44 Z2261 44),Z3417⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z823 1),(R (R Z5284 u107 107) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1591,(R Z7359 u28 28),Z1591,Z1591⟩,Z2560⟩,⟨⟨(R u71 Z320 71),(R (R Z4206 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1014 84),(R (R Z5651 u120 120) u127 127),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1788 u36 36),(R Z7752 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨(R u78 Z479 78),(R (R Z4485 u36 36) u100 100),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1202,(R Z5840 u120 120),Z1202,Z1202⟩,Z2038,(R Z3121 u108 108)⟩,⟨⟨(R u78 Z682 78),(R Z4829 u107 107),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1392,Z6958,Z1392,Z1392⟩,Z2339,Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z891 84),(R (R (R Z5354 u36 36) u100 100) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1638,Z7439,Z1638,Z1638⟩,Z2619⟩,⟨⟨(R u7 Z337 7),(R (R Z4266 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u117 Z1056 117),(R (R (R Z5674 u36 36) u100 100) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z1902,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z519,(R Z4519 u107 107),Z519,Z519⟩,⟨(R u57 Z1244 57),Z6753,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u57 Z2089 57),Z3318⟩,⟨⟨(R u78 Z704 78),(R Z4865 u120 120),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1436,(R Z7000 u28 28),Z1436,Z1436⟩,Z2401,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z749 71),(R Z5221 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1498 u125 125),(R Z7128 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R Z2453 u107 107) u127 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3862,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z941 u20 20),(R (R (R Z5445 u36 36) u100 100) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1694 65),(R Z7588 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2659⟩,⟨⟨(R u1 Z389 1),(R Z4359 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1126 u118 118),(R (R (R Z5705 u36 36) u100 100) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z1968,(R u121 Z2963 121)⟩,⟨⟨Z574,(R (R Z4618 u107 107) u127 127),Z574,Z574⟩,⟨Z1337,Z6890,Z1337,Z1337⟩,(R u44 Z2197 44),Z3376⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u78 Z796 78),(R (R (R Z5257 u36 36) u100 100) u127 127),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1560,(R Z7322 u28 28),Z1560,Z1560⟩,(R Z2506 u108 108)⟩,⟨⟨(R u7 Z304 7),(R (R Z4002 u36 36) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1002 84),Z5566,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1755,Z7657,Z1755,Z1755⟩,(R u84 Z2707 84)⟩,⟨⟨Z456,(R Z4435 u107 107),Z456,Z456⟩,⟨(R u71 Z1163 71),(R (R Z5793 u107 107) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u7 Z1997 7),(R u121 Z3046 121)⟩,⟨⟨Z625,(R (R Z4772 u36 36) u100 100),Z625,Z625⟩,⟨Z1375,Z6918,Z1375,Z1375⟩,Z2295,Z3425⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3727,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z847 65),(R (R Z5311 u120 120) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1603 u127 127),Z7365,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2576⟩,⟨⟨(R u71 Z325 71),Z4215,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1018 84),(R (R (R Z5660 u36 36) u100 100) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7767 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u78 Z483 78),(R (R Z4490 u36 36) u100 100),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R Z1207 u20 20),(R Z5860 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2054,(R u126 Z3203 126)⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4840 u36 36) u100 100) u107 107),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1424,(R Z6972 u28 28),Z1424,Z1424⟩,(R Z2346 u125 125),Z3491⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3795,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z897,(R (R Z5358 u36 36) u100 100),Z897,Z897⟩,⟨Z1646,(R Z7450 u28 28),Z1646,Z1646⟩,Z2632⟩,⟨⟨(R u7 Z341 7),(R Z4279 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u117 Z1067 117),(R (R (R (R Z5679 u36 36) u100 100) u107 107) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u117 Z1911 117),Z2888⟩,⟨⟨(R Z541 u107 107),Z4532,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u121 Z1268 121),(R Z6783 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2119 121),Z3322⟩,⟨⟨(R u7 Z713 7),(R Z4870 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1440 84),Z7016,(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2411,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z777,(R Z5232 u120 120),Z777,Z777⟩,⟨(R u126 Z1535 126),(R Z7192 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2463⟩,⟨⟨Z270,Z3875,Z270,Z270⟩,⟨(R u84 Z945 84),(R (R (R Z5453 u36 36) u100 100) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1701 65),(R Z7592 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2663⟩,⟨⟨(R u65 Z418 65),(R (R Z4375 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),(R Z5714 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z1975 u118 118),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z583,Z4627,Z583,Z583⟩,⟨Z1341,Z6894,Z1341,Z1341⟩,(R u44 Z2245 44),Z3384⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u78 Z800 78),Z5262,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1574,Z7338,Z1574,Z1574⟩,(R u121 (R u117 Z2538 117) 121)⟩,⟨⟨(R u7 Z309 7),Z4027,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1006 84),(R (R (R Z5589 u36 36) u100 100) u107 107),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1759 u100 100),Z7699,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u117 Z2761 117)⟩,⟨⟨(R u78 Z467 78),(R Z4459 u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u71 Z1171 71),(R (R Z5806 u107 107) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u71 Z2013 71),Z3071⟩,⟨⟨(R u78 Z631 78),Z4800,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1379,Z6926,Z1379,Z1379⟩,(R (R Z2319 u46 46) u61 61),Z3441⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z854 65),(R (R Z5328 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1614,Z7389,Z1614,Z1614⟩,Z2596⟩,⟨⟨(R u71 Z329 71),Z4231,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1022 84),(R (R Z5664 u36 36) u100 100),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1817 u107 107),Z7788,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2834⟩,⟨⟨Z490,(R (R (R Z4501 u36 36) u100 100) u120 120),Z490,Z490⟩,⟨(R u84 Z1219 84),(R Z6534 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2071,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u78 Z692 78),(R (R Z4844 u36 36) u100 100),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u84 Z1428 84),Z6979,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u126 Z2382 126),Z3503⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3821,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z903 84),(R Z5370 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1654,Z7458,Z1654,Z1654⟩,Z2642⟩,⟨⟨(R u71 Z361 71),(R Z4303 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1079,(R (R (R Z5686 u36 36) u100 100) u127 127),Z1079,Z1079⟩,Z1925,(R u57 Z2940 57)⟩,⟨⟨Z546,(R Z4554 u107 107),Z546,Z546⟩,⟨(R u121 Z1276 121),(R Z6839 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2136,Z3333⟩,⟨⟨(R u7 Z720 7),(R Z4882 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7024,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2418,Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31513 ok31513)
