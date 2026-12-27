import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s29545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060565092) (lf 57349) (lf 57349)) (node (lf 87046201075363972919820304) (lf 116556286296122) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 954875284410613892) (lf 1130514568150859812) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 25233924214) (lf 828752502127362080) (lf 25233924214) (lf 25233924214))) (node (node (lf 221195) (lf 8265096193911231774748) (lf 221195) (lf 221195)) (node (lf 12416589961) (lf 116554944118856) (lf 12416589961) (lf 12416589961)) (node (lf 5302214727) (lf 138001997496390) (lf 5302214727) (lf 5302214727)) (node (lf 3293467) (lf 1071978769453793374) (lf 3293467) (lf 3293467))) (node (node (lf 1204243) (lf 94566053871660) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 117655798054998) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1843415) (lf 747672310303211528) (lf 1843415) (lf 1843415)) (lf 3244369)) (node (node (lf 50029725442067) (lf 98964100382772) (lf 50029725442067) (lf 50029725442067)) (node (lf 1515703) (lf 134699570298892) (lf 1515703) (lf 1515703)) (node (lf 1603336999258325028) (lf 8191246158425383026700) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 85770967531548))) (node (node (node (lf 1597573) (lf 774704904525938716) (lf 1597573) (lf 1597573)) (node (lf 6644080675) (lf 6845923386) (lf 6644080675) (lf 6644080675)) (node (lf 963883583311200390) (lf 1130525563401519142) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2105569) (lf 8191246169420499304480) (lf 2105569) (lf 2105569))) (node (node (lf 112710479093893) (lf 85769021325340) (lf 112710479093893) (lf 112710479093893)) (node (lf 95669055742090) (lf 7114375240) (lf 95669055742090) (lf 95669055742090)) (node (lf 101553310987325458780586000) (lf 6493884492663606050824) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3309863)) (node (node (lf 46732801187861) (lf 98960878813236) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460881) (lf 123152416669792) (lf 12953460881) (lf 12953460881)) (node (lf 9224371956382669815962) (lf 999900281473581064) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3318163)) (node (node (lf 18143888236565) (lf 1008906378532159542) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372719) (lf 1130500273559961622) (lf 106115691372719) (lf 106115691372719)) (node (lf 630829) (lf 891813891221798932) (lf 630829) (lf 630829)) (lf 94567060553772))) (node (node (node (lf 1409392645) (lf 7822239228152575868956) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 7822338327135587500096) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385855918090) (lf 1103492971191943216) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3383707) (lf 101166210482214) (lf 3383707) (lf 3383707))) (node (node (lf 1187975) (lf 94565114003500) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 1008918474770874444) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569923) (lf 5903633718300100444168) (lf 14698569923) (lf 14698569923)) (lf 3359031)) (node (node (lf 117108525670533) (lf 981883680853655604) (lf 117108525670533) (lf 117108525670533)) (node (lf 169328347856916) (lf 1130488177992351752) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825498701903) (lf 5682263784414951669772) (lf 69825498701903) (lf 69825498701903)) (lf 3424627)) (node (node (lf 121506840682637) (lf 1008906380142968886) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389089) (lf 1130496975293464602) (lf 106115691389089) (lf 106115691389089)) (node (lf 974899) (lf 720658409120333846) (lf 974899) (lf 974899)) (lf 6711361547))) (node (node (node (lf 188423) (lf 864776895194464284) (lf 188423) (lf 188423)) (node (lf 11879637157) (lf 981890279936835648) (lf 11879637157) (lf 11879637157)) (node (lf 5436448837) (lf 138004682702958) (lf 5436448837) (lf 5436448837)) (node (lf 3293455) (lf 999900284157935664) (lf 3293455) (lf 3293455))) (node (node (lf 2214731789) (lf 954857685714108460) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 1008922873220038740) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672326) (lf 6272613635771236352008) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162439)) (node (node (lf 1237141) (lf 954862084163272756) (lf 1237141) (lf 1237141)) (node (lf 105015642841255) (lf 137997836746760) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332689952801) (lf 7305604284502109274124) (lf 53332689952801) (lf 53332689952801)) (lf 3408255)) (node (node (lf 14966595743) (lf 123151745351738) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 138001058627616) (lf 13624713411) (lf 13624713411)) (node (lf 2007253) (lf 828750302701420570) (lf 2007253) (lf 2007253)) (lf 112157300195335)))) (node (node (node (node (lf 548869) (lf 8053882891) (lf 548869) (lf 548869)) (node (lf 12953329823) (lf 117654455763002) (lf 12953329823) (lf 12953329823)) (node (lf 116561924366468) (lf 1130496976098770982) (lf 116561924366468) (lf 116561924366468)) (node (lf 2056413) (lf 747685504442744864) (lf 2056413) (lf 2056413))) (node (node (lf 1269899) (lf 954848891365916700) (lf 1269899) (lf 1269899)) (node (lf 828759099600830600) (lf 117654589980744) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449731143) (lf 138002265931850) (lf 7449731143) (lf 7449731143)) (lf 3490077)) (node (node (lf 5570207763) (lf 94566456573996) (lf 5570207763) (lf 5570207763)) (node (lf 11879702701) (lf 117655798104150) (lf 11879702701) (lf 11879702701)) (node (lf 52232909905947) (lf 765686708812726280) (lf 52232909905947) (lf 52232909905947)) (lf 3375445)) (node (node (lf 50031738707987) (lf 98964503085108) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581241) (lf 1130485979774369812) (lf 1581241) (lf 1581241)) (node (lf 13208400238163494748198) (lf 828747003763834900) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 94567060160556))) (node (node (node (lf 1204363) (lf 810733698726395932) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 7114375226) (lf 12013838499) (lf 12013838499)) (node (lf 963883583311200390) (lf 138001461362730) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 3187075) (lf 828759099465662500) (lf 3187075) (lf 3187075))) (node (node (lf 7526974222789667537028) (lf 85770363551772) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131685) (lf 954875277900152908) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 5534689829625983565832) (lf 1728595) (lf 1728595)) (lf 3309867)) (node (node (lf 10182981059645553156114) (lf 98962757861428) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 3557187619) (lf 123153758896224) (lf 3557187619) (lf 3557187619)) (node (lf 14832853149) (lf 104462732099592) (lf 14832853149) (lf 14832853149)) (lf 3490145)) (node (node (lf 1279039888305635348) (lf 918834386253217846) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105565935550622) (lf 1103489670912180246) (lf 105565935550622) (lf 105565935550622)) (node (lf 69826438324271) (lf 104463537405972) (lf 69826438324271) (lf 69826438324271)) (lf 94567329103916))) (node (node (node (lf 4630683653) (lf 819740902141902876) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 918839883945574464) (lf 11611185285) (lf 11611185285)) (node (lf 120410282221763) (lf 1130525564072607792) (lf 120410282221763) (lf 120410282221763)) (node (lf 3260681) (lf 891803991053746214) (lf 3260681) (lf 3260681))) (node (node (lf 1302667) (lf 8265006130714777223212) (lf 1302667) (lf 1302667)) (node (lf 846773498580123812) (lf 112158642569292) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 186922681647172) (lf 7231799291609604079624) (lf 186922681647172) (lf 186922681647172)) (lf 3391803)) (node (node (lf 1237015) (lf 98964502806580) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 1130496974085505032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364418591) (lf 6272559594774731063308) (lf 69825364418591) (lf 69825364418591)) (lf 3375481)) (node (node (lf 8117414155484147122316) (lf 100063612059702) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557171361) (lf 1130511268944838682) (lf 106115557171361) (lf 106115557171361)) (node (lf 1666396739890462770) (lf 7305703369191469744150) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 9060679738))) (node (node (node (lf 1237127) (lf 864776897476165660) (lf 1237127) (lf 1237127)) (node (lf 12416589991) (lf 105560230625344) (lf 12416589991) (lf 12416589991)) (node (lf 112713566560397) (lf 138002266832970) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227925) (lf 909823887121399856) (lf 3227925) (lf 3227925))) (node (node (lf 3288473609) (lf 8265105209906579554348) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 116556286476372) (lf 11745452199) (lf 11745452199)) (node (lf 14430134471) (lf 7305631303900850290696) (lf 14430134471) (lf 14430134471)) (lf 3293511)) (node (node (lf 1515671) (lf 963869283418030132) (lf 1515671) (lf 1515671)) (node (lf 135802505322647) (lf 1103463281961631756) (lf 135802505322647) (lf 135802505322647)) (node (lf 17248821471) (lf 828752500785184780) (lf 17248821471) (lf 17248821471)) (lf 9060286475)) (node (node (lf 12819095703) (lf 954875276826345530) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 1130514567882424352) (lf 14161600707) (lf 14161600707)) (node (lf 8121147495) (lf 7305658335394219212826) (lf 8121147495) (lf 8121147495)) (lf 981902375571374166)))) (node (node (node (node (lf 286739) (lf 9060679786) (lf 286739) (lf 286739)) (node (lf 106113677893777) (lf 119853479051322) (lf 106113677893777) (lf 106113677893777)) (node (lf 47834058006599) (lf 138001461329958) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105533) (lf 882806692772347936) (lf 2105533) (lf 2105533))) (node (node (lf 80999653353768227677749252) (lf 981870487385358364) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 119853479051336) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 134705073340496) (lf 16040714443) (lf 16040714443)) (lf 3277089)) (node (node (lf 14161191059) (lf 7822239241346715402292) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 1008926171352268890) (lf 11879686289) (lf 11879686289)) (node (lf 1558295504352788506) (lf 7305703361494888349704) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3539285)) (node (node (lf 120407194837147) (lf 100062672142390) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414162721943142426) (lf 138001058529300) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181459499) (lf 720657309608706068) (lf 7181459499) (lf 7181459499)) (lf 954857688331354156))) (node (node (node (lf 1597587) (lf 8264952078723155656732) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 8456699962) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 138000118448170) (lf 44535120437257) (lf 44535120437257)) (node (lf 3252619) (lf 882795692287361060) (lf 3252619) (lf 3252619))) (node (node (lf 647185) (lf 810742498040643628) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 963882477154910284) (lf 3020251173) (lf 3020251173)) (node (lf 5839151171) (lf 6493920521460625080328) (lf 5839151171) (lf 5839151171)) (lf 3244337)) (node (node (lf 117108525670547) (lf 7527136372163099492404) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840787) (lf 8053932132) (lf 3959840787) (lf 3959840787)) (node (lf 14832804045) (lf 8191237149027105013768) (lf 14832804045) (lf 14832804045)) (lf 3457383)) (node (node (lf 88521223397525) (lf 954863183674900534) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 1130514567211335702) (lf 1581121) (lf 1581121)) (node (lf 13503584176538181550126) (lf 891794095449096212) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 98962757812235))) (node (node (node (lf 11074117765) (lf 918820090991296540) (lf 11074117765) (lf 11074117765)) (node (lf 30239724199971) (lf 954868680830386240) (lf 30239724199971) (lf 30239724199971)) (node (lf 981897982156300426) (lf 134703329247300) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3195149) (lf 828759099868315690) (lf 3195149) (lf 3195149))) (node (node (lf 1433735) (lf 981879282807144492) (lf 1433735) (lf 1433735)) (node (lf 846773498580074636) (lf 963886875604074580) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916741) (lf 5903651732698609958920) (lf 14295916741) (lf 14295916741)) (lf 3375425)) (node (node (lf 10256777044238822162438) (lf 8265060178308352278580) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9002857885867424645268) (lf 138001058430984) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245099679) (lf 7231790286609372577804) (lf 122610245099679) (lf 122610245099679)) (lf 3473785)) (node (node (lf 2214846487) (lf 954868679756480570) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595480224) (lf 137999044706330) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2056439) (lf 101165136740374) (lf 2056439) (lf 2056439)) (lf 105562445267008))) (node (node (node (lf 1188959098322862084) (lf 1008892084880998428) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1515687) (lf 105561170198592) (lf 1515687) (lf 1515687)) (node (lf 120960038027404) (lf 138004682752110) (lf 120960038027404) (lf 120960038027404)) (node (lf 3227927) (lf 909834889216999492) (lf 3227927) (lf 3227927))) (node (node (lf 5436219409) (lf 981879283478380588) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 981902373625217110) (lf 16040452263) (lf 16040452263)) (node (lf 16577650887) (lf 6272631650169745866760) (lf 16577650887) (lf 16577650887)) (lf 3490121)) (node (node (lf 1515669) (lf 981883682867068980) (lf 1515669) (lf 1515669)) (node (lf 9076626847213796245654) (lf 1130491476795719692) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181475939) (lf 747674509326467084) (lf 7181475939) (lf 7181475939)) (lf 774704906874748956)) (node (node (lf 1318945) (lf 112156897542202) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 1130534359092019232) (lf 55530505183301) (lf 55530505183301)) (node (lf 8523800663) (lf 891813891624452122) (lf 8523800663) (lf 8523800663)) (lf 1008926172627337306)))) (node (node (node (node (lf 1106053) (lf 774704902646890524) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773776) (lf 123152013983802) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217785703672605851654) (lf 1130512369261789222) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153058959936684220) (lf 104464342712352) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 95118293082253) (lf 1008892085149630492) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267570048622602) (lf 123153758814280) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1071978770998051014) (lf 5460866824533992112136) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 819754095341912116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 119855223980122) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956933029675210) (lf 882806691161735176) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391835)) (node (node (lf 981871590655615114) (lf 864791190724673590) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12685058221) (lf 1130491477466808342) (lf 12685058221) (lf 12685058221)) (node (lf 876621) (lf 7305658332095684329492) (lf 876621) (lf 876621)) (lf 1008900883859898412))) (node (node (node (lf 872488965) (lf 810733703289798684) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 981890277923422272) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 138001461411888) (lf 50032947060803) (lf 50032947060803)) (node (lf 3350935) (lf 104465954029606) (lf 3350935) (lf 3350935))) (node (node (lf 647199) (lf 94562832302124) (lf 647199) (lf 647199)) (node (lf 3020201997) (lf 981896875664425036) (lf 3020201997) (lf 3020201997)) (node (lf 14295916691) (lf 7305577260705321746440) (lf 14295916691) (lf 14295916691)) (lf 3391797)) (node (node (lf 14295474325) (lf 864790091615698996) (lf 14295474325) (lf 14295474325)) (node (lf 12282388643) (lf 8456700010) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034775) (lf 8191264170624869285896) (lf 53332690034775) (lf 53332690034775)) (lf 3342703)) (node (node (lf 86322065875085) (lf 981884781036519478) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926222913568) (lf 1130534358420930582) (lf 175926222913568) (lf 175926222913568)) (node (lf 2105521) (lf 1071938082557263892) (lf 2105521) (lf 2105521)) (lf 98965375500340))) (node (node (node (lf 13221798021) (lf 85768618328092) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 963875880085143616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 16443179088) (lf 44535388921925) (lf 44535388921925)) (node (lf 3162383) (lf 999900283755282474) (lf 3162383) (lf 3162383))) (node (node (lf 1695919) (lf 918828888695078956) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 981901275455766612) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 7305604282303086018568) (lf 1761367) (lf 1761367)) (lf 3522881)) (node (node (lf 14429905047) (lf 918833288486420532) (lf 14429905047) (lf 14429905047)) (node (lf 1396180759362289686) (lf 1130512367248523272) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1008928926708908190) (lf 8191020978444014092300) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3219847)) (node (node (lf 6375596055) (lf 112155286896698) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 1130494776672829472) (lf 4765294659) (lf 4765294659)) (node (lf 2056371) (lf 891795194960723990) (lf 2056371) (lf 2056371)) (lf 9060515912))) (node (node (node (lf 1188989885118226438) (lf 918820092602056732) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1450149) (lf 112157300195400) (lf 1450149) (lf 1450149)) (node (lf 5436465227) (lf 1130525565414785092) (lf 5436465227) (lf 5436465227)) (node (lf 3162395) (lf 108863999836230) (lf 3162395) (lf 3162395))) (node (node (lf 10805715081) (lf 1008900881242652716) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 1008923971389489238) (lf 35737416605713) (lf 35737416605713)) (node (lf 122609976533143) (lf 828753600028393480) (lf 122609976533143) (lf 122609976533143)) (lf 3293515)) (node (node (lf 828750302433935496) (lf 1008905280631341108) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12416639157) (lf 1130500272888872972) (lf 12416639157) (lf 12416639157)) (node (lf 15235301538) (lf 891813890684928012) (lf 15235301538) (lf 15235301538)) (lf 981870486713761799)) (node (node (lf 53330676293661) (lf 981901273039798330) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681079912863791333380) (lf 134702523777060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986667575) (lf 882790194729222170) (lf 7986667575) (lf 7986667575)) (lf 123154362843232))))) (node (node (node (node (node (lf 90117) (lf 9329000548) (lf 90117) (lf 90117)) (node (lf 10625756967207516225552) (lf 116556688949306) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 112163408068740) (lf 134701180911652) (lf 112163408068740) (lf 112163408068740)) (node (lf 3080313) (lf 738678305187987488) (lf 3080313) (lf 3080313))) (node (node (lf 352267) (lf 954848889621086236) (lf 352267) (lf 352267)) (node (lf 1515697) (lf 116555346772040) (lf 1515697) (lf 1515697)) (node (lf 6375989323) (lf 1130525565549002822) (lf 6375989323) (lf 6375989323)) (node (lf 3375389) (lf 8191246189211708604484) (lf 3375389) (lf 3375389))) (node (node (lf 1543675923) (lf 94566456524844) (lf 1543675923) (lf 1543675923)) (node (lf 1369129474381430800) (lf 117656200708182) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1843413) (lf 8191102041038283653128) (lf 1843413) (lf 1843413)) (lf 3260753)) (node (node (lf 50031738724379) (lf 98964503035956) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 137998105182220) (lf 12953526453) (lf 12953526453)) (node (lf 61029808365639) (lf 999876089399083020) (lf 61029808365639) (lf 61029808365639)) (lf 85771235967004))) (node (node (node (lf 1204359) (lf 774704904928591900) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 7114358842) (lf 2886000675) (lf 2886000675)) (node (lf 113263053914246) (lf 1130534359494672422) (lf 113263053914246) (lf 113263053914246)) (node (lf 2105537) (lf 909815091028377632) (lf 2105537) (lf 2105537))) (node (node (lf 112711552835717) (lf 85769960849436) (lf 112711552835717) (lf 112711552835717)) (node (lf 94569476931722) (lf 8053932104) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396576851988690042896) (lf 828739306377019400) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3162411)) (node (node (lf 46732801122309) (lf 954862082686664756) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466419) (lf 123153356193888) (lf 1466419) (lf 1466419)) (node (lf 15101305051) (lf 1071957875511640072) (lf 15101305051) (lf 15101305051)) (lf 3342687)) (node (node (lf 18143888236557) (lf 100062269603894) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372703) (lf 134702523662358) (lf 106115691372703) (lf 106115691372703)) (node (lf 1957999) (lf 101165002522644) (lf 1957999) (lf 1957999)) (lf 94565113888779))) (node (node (node (lf 2483134469) (lf 8264961085922410414108) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 7896125303430559924288) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385788735498) (lf 1130514568956166192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3178761) (lf 999900283486847014) (lf 3178761) (lf 3178761))) (node (node (lf 1302673) (lf 94566456180780) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 1008918475173527628) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 6124994647185017716744) (lf 14698569875) (lf 14698569875)) (lf 3424567)) (node (node (lf 117110136348821) (lf 1008905279020531764) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387137825643986964) (lf 1130491476527284232) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701855) (lf 5903624713299868942348) (lf 69825498701855) (lf 69825498701855)) (lf 3506547)) (node (node (lf 103914386137229) (lf 100062672486454) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691323553) (lf 1130500273828397082) (lf 106115691323553) (lf 106115691323553)) (node (lf 811091) (lf 828753600967917590) (lf 811091) (lf 811091)) (lf 7114014727))) (node (node (node (lf 319495) (lf 7527136358968959959068) (lf 319495) (lf 319495)) (node (lf 12416508069) (lf 1008911876358930496) (lf 12416508069) (lf 12416508069)) (node (lf 44535388872717) (lf 138001864179780) (lf 44535388872717) (lf 44535388872717)) (node (lf 3326223) (lf 882802289357127728) (lf 3326223) (lf 3326223))) (node (node (lf 3288473613) (lf 954857686116761644) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 116555346903124) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248672278) (lf 6493974564656153624584) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211591)) (node (node (lf 10805764233) (lf 954862085102796852) (lf 10805764233) (lf 10805764233)) (node (lf 105015642841239) (lf 1103503963624030216) (lf 105015642841239) (lf 105015642841239)) (node (lf 193520556818512) (lf 828750301761896460) (lf 193520556818512) (lf 193520556818512)) (lf 3441023)) (node (node (lf 10671579287) (lf 6711476282) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 138001461280800) (lf 14161584323) (lf 14161584323)) (node (lf 2007221) (lf 7305631313796454940698) (lf 2007221) (lf 2007221)) (lf 112158642372615)))) (node (node (node (node (lf 155659) (lf 8456536075) (lf 155659) (lf 155659)) (node (lf 10805813393) (lf 117654858416186) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 1130500274633703462) (lf 1630279) (lf 1630279)) (node (lf 2056381) (lf 828759099197227040) (lf 2056381) (lf 2056381))) (node (node (lf 1400971) (lf 963856088875843612) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 117655797940296) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 1103503968053215306) (lf 7449862223) (lf 7449862223)) (lf 3178785)) (node (node (lf 1812127763) (lf 94566456688684) (lf 1812127763) (lf 1812127763)) (node (lf 1450159) (lf 117656200757334) (lf 1450159) (lf 1450159)) (node (lf 52232909840411) (lf 8191120055436793167880) (lf 52232909840411) (lf 52232909840411)) (lf 3391829)) (node (node (lf 85231410240267290920763402) (lf 98964503199796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 172627285393450) (lf 1130491477332590612) (lf 172627285393450) (lf 172627285393450)) (node (lf 7449960547) (lf 7305604288900155785236) (lf 7449960547) (lf 7449960547)) (lf 94567328596012))) (node (node (node (lf 1335435) (lf 7084360458003596869660) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 8456552506) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 1130512369530224682) (lf 44535120453701) (lf 44535120453701)) (node (lf 3195139) (lf 792723699739787300) (lf 3195139) (lf 3195139))) (node (node (lf 7527046280383705464964) (lf 85770363666460) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 954875278302806092) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 5682263782215928414216) (lf 5839167571) (lf 5839167571)) (lf 3326251)) (node (node (lf 10182981059645083369476) (lf 98963160514612) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959873587) (lf 123153759010912) (lf 3959873587) (lf 3959873587)) (node (lf 15101305045) (lf 999903580008464392) (lf 15101305045) (lf 15101305045)) (lf 3514795)) (node (node (lf 1279039888305635340) (lf 918834386655871030) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105565935485086) (lf 1130511268676403222) (lf 105565935485086) (lf 105565935485086)) (node (lf 69826438291535) (lf 7305793440084505690132) (lf 69826438291535) (lf 69826438291535)) (lf 94566456066055))) (node (node (node (lf 9463472261) (lf 819740902544556060) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 918839884214009920) (lf 12148056197) (lf 12148056197)) (node (lf 981897982156300482) (lf 1130534360165761072) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 3293449) (lf 8191246172719034187814) (lf 3293449) (lf 3293449))) (node (node (lf 1433739) (lf 864785693166534700) (lf 1433739) (lf 1433739)) (node (lf 792728653582860428) (lf 112158642585676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 186922681647124) (lf 7305586267904576503816) (lf 186922681647124) (lf 186922681647124)) (lf 3440955)) (node (node (lf 47832447049751) (lf 7822338320538517733428) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 1103478674856214536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 105784551419033653416149022) (lf 6493920523659648335884) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408249)) (node (node (lf 8117414157133615890572) (lf 100064014712886) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197695665) (lf 1103490770692259866) (lf 141300197695665) (lf 141300197695665)) (node (lf 2023669) (lf 792716003158392854) (lf 2023669) (lf 2023669)) (lf 1008911878707740736))) (node (node (node (lf 1368199) (lf 864776898415689756) (lf 1368199) (lf 1368199)) (node (lf 11879637129) (lf 105561170149440) (lf 11879637129) (lf 11879637129)) (node (lf 121509793849485) (lf 16443228240) (lf 121509793849485) (lf 121509793849485)) (node (lf 3277077) (lf 108864403341382) (lf 3277077) (lf 3277077))) (node (node (lf 5435957257) (lf 963864884968865836) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 116556689129556) (lf 12819226795) (lf 12819226795)) (node (lf 14967038151) (lf 7453205256490795139080) (lf 14967038151) (lf 14967038151)) (lf 3342663)) (node (node (lf 12416458901) (lf 8265123228703135580212) (lf 12416458901) (lf 12416458901)) (node (lf 7010591510958326464662) (lf 1130484879725854732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321377) (lf 738667310071709708) (lf 15101321377) (lf 15101321377)) (lf 112159246352395)) (node (node (lf 14966579351) (lf 963882476215304250) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 134700912476192) (lf 15235342531) (lf 15235342531)) (node (lf 8121147479) (lf 747682205907861530) (lf 8121147479) (lf 8121147479)) (lf 1008923973335646294)))) (node (node (node (node (lf 548883) (lf 8053932043) (lf 548883) (lf 548883)) (node (lf 123708011454621) (lf 119853881704506) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630151028807) (lf 1103489671985922086) (lf 56630151028807) (lf 56630151028807)) (node (lf 2007261) (lf 891813892027105312) (lf 2007261) (lf 2007261))) (node (node (lf 81000833945388945089052676) (lf 981870487788011548) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831894059) (lf 119855223881800) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972615) (lf 138003608223824) (lf 14966972615) (lf 14966972615)) (lf 3293473)) (node (node (lf 10403111059) (lf 8043600170231632674868) (lf 10403111059) (lf 10403111059)) (node (lf 1450157) (lf 119853881786458) (lf 1450157) (lf 1450157)) (node (lf 122610379350171) (lf 792708306576998408) (lf 122610379350171) (lf 122610379350171)) (lf 3359063)) (node (node (lf 120407060603027) (lf 100063611666486) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559221) (lf 138001461182484) (lf 12953559221) (lf 12953559221)) (node (lf 61030076801067) (lf 7305649324896429572116) (lf 61030076801067) (lf 61030076801067)) (lf 963864887586111532))) (node (node (node (lf 1597603) (lf 810733701544968220) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 918839882200711232) (lf 12013887651) (lf 12013887651)) (node (lf 1477224663142154308) (lf 1130525563669954602) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 3260675) (lf 8191246171619522560036) (lf 3260675) (lf 3260675))) (node (node (lf 253963) (lf 810742499382820908) (lf 253963) (lf 253963)) (node (lf 26941055082509) (lf 963882477557563468) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151123) (lf 828743704423596040) (lf 5839151123) (lf 5839151123)) (lf 3260721)) (node (node (lf 117110136283283) (lf 7822284277342989189172) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 8456585316) (lf 12282405043) (lf 12282405043)) (node (lf 14832803997) (lf 7453376393276635529224) (lf 14832803997) (lf 14832803997)) (lf 3244399)) (node (node (lf 88521223397517) (lf 963870382527004726) (lf 88521223397517) (lf 88521223397517)) (node (lf 21475369008) (lf 134700241387542) (lf 21475369008) (lf 21475369008)) (node (lf 16040706222) (lf 8191246162823429537812) (lf 16040706222) (lf 16040706222)) (lf 98965375451188))) (node (node (node (lf 13221601413) (lf 954848888547131420) (lf 13221601413) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 954868681233039424) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981896882577490058) (lf 134703463465030) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3244301) (lf 891813892698193962) (lf 3244301) (lf 3244301))) (node (node (lf 1695879) (lf 94564711465004) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 8265123246295321624660) (lf 1433647) (lf 1433647)) (node (lf 14832804037) (lf 6125012661583527231496) (lf 14832804037) (lf 14832804037)) (lf 3408193)) (node (node (lf 10256777044239291965446) (lf 918833286741590068) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1499191) (lf 134702926200840) (lf 1499191) (lf 1499191)) (node (lf 1008928926708973774) (lf 7305577262904345001996) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3506553)) (node (node (lf 6375612447) (lf 105559827677242) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933327044768) (lf 1130525562596212762) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2023635) (lf 999900282413105174) (lf 2023635) (lf 2023635)) (lf 105562176946240))) (node (node (node (lf 9740205138888510980100) (lf 85768618442780) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368201) (lf 105561572851776) (lf 1368201) (lf 1368201)) (node (lf 990904631520952460) (lf 1103490773510832196) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3277079) (lf 107764488208452) (lf 3277079) (lf 3277079))) (node (node (lf 9731940489) (lf 981879283881033772) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 981902374564741206) (lf 16040583343) (lf 16040583343)) (node (lf 14430036119) (lf 6493992579054663139336) (lf 14430036119) (lf 14430036119)) (lf 3162443)) (node (node (lf 1319049) (lf 981883683269722164) (lf 1319049) (lf 1319049)) (node (lf 9076653869361651826838) (lf 1130493675819008012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181492323) (lf 828755799320117260) (lf 7181492323) (lf 7181492323)) (lf 774704907143184412)) (node (node (lf 53328528793629) (lf 112157031759930) (lf 53328528793629) (lf 53328528793629)) (node (lf 55531042054213) (lf 1130494776941264932) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523800631) (lf 101165405175834) (lf 8523800631) (lf 8523800631)) (lf 119856096591962)))) (node (node (node (node (lf 1138821) (lf 7895981168451274506268) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 123152416636986) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 1130514568285077542) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1720444884563640414) (lf 7305793446681575456800) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 112710479126669) (lf 1008892085552283676) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 7114358856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750412361) (lf 5682227753418909384712) (lf 53331750412361) (lf 53331750412361)) (lf 3211559)) (node (node (lf 1220629) (lf 819754096281436212) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 119854821359706) (lf 12953460881) (lf 12953460881)) (node (lf 9224371956933029675162) (lf 891813890416492552) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440987)) (node (node (lf 981870491076804746) (lf 864791191127326774) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12685058205) (lf 1130493676490096662) (lf 12685058205) (lf 12685058205)) (node (lf 876589) (lf 747678907372978196) (lf 876589) (lf 876589)) (lf 94567060504620))) (node (node (node (lf 1409359877) (lf 819740897981153308) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275619) (lf 1008911876090298432) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979623499) (lf 1103489672657010736) (lf 58829979623499) (lf 58829979623499)) (node (lf 3449251) (lf 882806693175001126) (lf 3449251) (lf 3449251))) (node (node (lf 647215) (lf 954857684640153644) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 981896876067078220) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 7453151213295266594824) (lf 14698602707) (lf 14698602707)) (lf 3424565)) (node (node (lf 12147925125) (lf 864790092555223092) (lf 12147925125) (lf 12147925125)) (node (lf 12282388627) (lf 1130480481410842632) (lf 12282388627) (lf 12282388627)) (node (lf 53332690034767) (lf 999873890375827464) (lf 53332690034767) (lf 53332690034767)) (lf 3482023)) (node (node (lf 103914386186381) (lf 981884781439172662) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421881) (lf 1130491477735243802) (lf 106115691421881) (lf 106115691421881)) (node (lf 17181819056) (lf 828747003898052630) (lf 17181819056) (lf 17181819056)) (lf 98965107179572))) (node (node (node (lf 7231862348606289805445) (lf 85769020981276) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282290339) (lf 963875880487796800) (lf 12282290339) (lf 12282290339)) (node (lf 5436448843) (lf 16845832272) (lf 5436448843) (lf 5436448843)) (node (lf 3211535) (lf 882806693846089776) (lf 3211535) (lf 3211535))) (node (node (lf 7600842271574581133446) (lf 918828889097732140) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 1008922871475208276) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470487) (lf 8191047997842755108872) (lf 52232641470487) (lf 52232641470487)) (lf 3547567)) (node (node (lf 118209782145171) (lf 8043735278220454035508) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512780695877238806) (lf 1103492968507588616) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926440472734) (lf 8781316788803793485836) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3416479)) (node (node (lf 10805829787) (lf 116553870278714) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 1130496975696117792) (lf 5033730115) (lf 5033730115)) (node (lf 1859795) (lf 8191246163922941165590) (lf 1859795) (lf 1859795)) (lf 7114129415))) (node (node (node (lf 1122437) (lf 918820093004709916) (lf 1122437) (lf 1122437)) (node (lf 12416491657) (lf 112158239719496) (lf 12416491657) (lf 12416491657)) (node (lf 5436465223) (lf 1103492972668338246) (lf 5436465223) (lf 5436465223)) (node (lf 3195163) (lf 999907981276201030) (lf 3195163) (lf 3195163))) (node (node (lf 11879456905) (lf 1008900881645305900) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 1008923972329013334) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9076798001593970114710) (lf 855775197792616456) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3342667)) (node (node (lf 1269787) (lf 1008905281033994292) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 138001058463756) (lf 12416639157) (lf 12416639157)) (node (lf 6778806341) (lf 909828289194442764) (lf 6778806341) (lf 6778806341)) (lf 85770967482396)) (node (node (lf 53330676293649) (lf 1008922871206674490) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111747289283) (lf 138001058660388) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577650871) (lf 7453376403172240179226) (lf 16577650871) (lf 16577650871)) (lf 123154362990688))))) (node (node (node (node (node (lf 155653) (lf 8053882887) (lf 155653) (lf 155653)) (node (lf 10805829789) (lf 981902372551442490) (lf 10805829789) (lf 10805829789)) (node (lf 116561454579844) (lf 1130525563267301412) (lf 116561454579844) (lf 116561454579844)) (node (lf 2056411) (lf 828753601639006240) (lf 2056411) (lf 2056411))) (node (node (lf 614411) (lf 954848890023739420) (lf 614411) (lf 614411)) (node (lf 1450121) (lf 116556688949320) (lf 1450121) (lf 1450121)) (node (lf 7449731147) (lf 1130534361642156102) (lf 7449731147) (lf 7449731147)) (node (lf 3391773) (lf 909834882237677636) (lf 3391773) (lf 3391773))) (node (node (lf 1812111379) (lf 94565114363948) (lf 1812111379) (lf 1812111379)) (node (lf 1369129474381414416) (lf 117654858547286) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 15034138836) (lf 6494019600652427411464) (lf 15034138836) (lf 15034138836)) (lf 3293521)) (node (node (lf 50029859659795) (lf 98963160875060) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953526453) (lf 1130525561656688652) (lf 12953526453) (lf 12953526453)) (node (lf 61029808136231) (lf 7305586274501646270484) (lf 61029808136231) (lf 61029808136231)) (lf 810742499986800684))) (node (node (node (lf 1335431) (lf 774704906270769180) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 8053882938) (lf 11208532131) (lf 11208532131)) (node (lf 117661100425350) (lf 1130500274902138922) (lf 117661100425350) (lf 117661100425350)) (node (lf 17248821441) (lf 828753601907441700) (lf 17248821441) (lf 17248821441))) (node (node (lf 112711552966797) (lf 85770363502620) (lf 112711552966797) (lf 112711552966797)) (node (lf 95668988559498) (lf 8456585288) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396644407632502292496) (lf 630578719991365640) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3195179)) (node (node (lf 10182836931262867980292) (lf 981883680853540916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691421747) (lf 123153758847072) (lf 3691421747) (lf 3691421747)) (node (lf 14832853205) (lf 882809989696618504) (lf 14832853205) (lf 14832853205)) (lf 3408225)) (node (node (lf 15944730714125) (lf 100062672257078) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144030826654) (lf 138001058545686) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69826438324327) (lf 999900282278887444) (lf 69826438324327) (lf 69826438324327)) (lf 94567328989228))) (node (node (node (lf 4630618117) (lf 819740900799725596) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499043) (lf 8265060184905422045248) (lf 99517413499043) (lf 99517413499043)) (node (lf 113813212455107) (lf 134701986218032) (lf 113813212455107) (lf 113813212455107)) (node (lf 3211529) (lf 1071957877524906022) (lf 3211529) (lf 3211529))) (node (node (lf 1433745) (lf 7822284272944942678060) (lf 1433745) (lf 1433745)) (node (lf 103915728511117) (lf 112157300392012) (lf 103915728511117) (lf 103915728511117)) (node (lf 1744981) (lf 6493929528659879837704) (lf 1744981) (lf 1744981)) (lf 3522871)) (node (node (lf 117110136283269) (lf 98962757976116) (lf 117110136283269) (lf 117110136283269)) (node (lf 169328347742228) (lf 1103473177297993736) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825364451415) (lf 6051198665889813790732) (lf 69825364451415) (lf 69825364451415)) (lf 3539315)) (node (node (lf 8117414157133615939732) (lf 100063612010550) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197744801) (lf 138001058578458) (lf 141300197744801) (lf 141300197744801)) (node (lf 811059) (lf 7305658333195195957270) (lf 811059) (lf 811059)) (lf 7114014731))) (node (node (node (lf 581639) (lf 8043645193033766928412) (lf 581639) (lf 581639)) (node (lf 11208532105) (lf 1008911876761583680) (lf 11208532105) (lf 11208532105)) (node (lf 5436448781) (lf 134703463514182) (lf 5436448781) (lf 5436448781)) (node (lf 3178773) (lf 891809488611885104) (lf 3178773) (lf 3178773))) (node (node (lf 5435957261) (lf 954857687458938924) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 116556286427220) (lf 12819243183) (lf 12819243183)) (node (lf 12618104419007622332438) (lf 828750301493461000) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227975)) (node (node (lf 1319063) (lf 954862085505450036) (lf 1319063) (lf 1319063)) (node (lf 105015642742935) (lf 1130525561388253192) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556818464) (lf 7305631306099873546252) (lf 193520556818464) (lf 193520556818464)) (lf 3506559)) (node (node (lf 12819095707) (lf 7114129466) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 1103490771094913056) (lf 15235326147) (lf 15235326147)) (node (lf 2023543) (lf 828752501724708890) (lf 2023543) (lf 2023543)) (lf 1008922873824018516)))) (node (node (node (node (lf 286731) (lf 9329164388) (lf 286731) (lf 286731)) (node (lf 12953329821) (lf 117656200593466) (lf 12953329821) (lf 12953329821)) (node (lf 47833655337027) (lf 134702523793446) (lf 47833655337027) (lf 47833655337027)) (node (lf 2105589) (lf 7305703374689027883040) (lf 2105589) (lf 2105589))) (node (node (lf 1663115) (lf 963856089278496796) (lf 1663115) (lf 1663115)) (node (lf 32438747504683) (lf 117656200593480) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893198023) (lf 1130525565817438282) (lf 13893198023) (lf 13893198023)) (lf 3211553)) (node (node (lf 10403094675) (lf 819754092120686644) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 1008926170010091610) (lf 12953460911) (lf 12953460911)) (node (lf 1558297154224275530) (lf 828759097586614280) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3424597)) (node (node (lf 85232590831888008332066826) (lf 954863182198292534) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 172627285393434) (lf 1130500273425743892) (lf 172627285393434) (lf 172627285393434)) (node (lf 7449960491) (lf 828750302298767380) (lf 7449960491) (lf 7449960491)) (lf 918828891312324652))) (node (node (node (lf 1597579) (lf 7527082315773431414812) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 8053932090) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 1130514568553513002) (lf 40136939708425) (lf 40136939708425)) (node (lf 3219847) (lf 101166076264484) (lf 3219847) (lf 3219847))) (node (node (lf 7527046286980775231620) (lf 7822230229749414133804) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288703019) (lf 954875279242330188) (lf 3288703019) (lf 3288703019)) (node (lf 6107603027) (lf 5903624711100845686792) (lf 6107603027) (lf 6107603027)) (lf 3178801)) (node (node (lf 12147925139) (lf 98964100038708) (lf 12147925139) (lf 12147925139)) (node (lf 3691405347) (lf 7114375268) (lf 3691405347) (lf 3691405347)) (node (lf 15101305037) (lf 7453367386077380771848) (lf 15101305037) (lf 15101305037)) (lf 3391845)) (node (node (lf 1279038238836817932) (lf 8265096208204882935862) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864796144030826654) (lf 1103490770423824406) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69826438291503) (lf 882786896194338836) (lf 69826438291503) (lf 69826438291503)) (lf 864790093561856052))) (node (node (node (lf 13221568645) (lf 864776894657544220) (lf 13221568645) (lf 13221568645)) (node (lf 810742502000967812) (lf 918839885153534016) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8043708269824413548682) (lf 16443228344) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3326217) (lf 909818389563260966) (lf 3326217) (lf 3326217))) (node (node (lf 1695883) (lf 864785693569187884) (lf 1695883) (lf 1695883)) (node (lf 846773498580123788) (lf 112158239965260) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1531270608053633044) (lf 675614716265152520) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3522875)) (node (node (lf 10256632915856606773254) (lf 7896125296833490157620) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002839869819446395028) (lf 1130500272620437512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123710025195735) (lf 828743704692031500) (lf 123710025195735) (lf 123710025195735)) (lf 3424633)) (node (node (lf 1302559) (lf 105557948629050) (lf 1302559) (lf 1302559)) (node (lf 7121298999747529801888) (lf 1130512368456482842) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2007251) (lf 882806692101259286) (lf 2007251) (lf 2007251)) (lf 105559827677195))) (node (node (node (lf 1630343) (lf 864776898818342940) (lf 1630343) (lf 1630343)) (node (lf 1450151) (lf 105561572802624) (lf 1450151) (lf 1450151)) (node (lf 121509793800333) (lf 16845881424) (lf 121509793800333) (lf 121509793800333)) (node (lf 3162391) (lf 12752191568) (lf 3162391) (lf 3162391))) (node (node (lf 3288604689) (lf 963864885371519020) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 8265123247394833252438) (lf 16040452267) (lf 16040452267)) (node (lf 16577716439) (lf 720650712538939400) (lf 16577716439) (lf 16577716439)) (lf 3424585)) (node (node (lf 1319061) (lf 981883681524891700) (lf 1319061) (lf 1319061)) (node (lf 9076653869361651925158) (lf 1130485979237498892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564941984) (lf 828753600296828940) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 117656804573195)) (node (node (lf 14966841503) (lf 981896874993221690) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 137999447359520) (lf 1613893) (lf 1613893)) (node (lf 8121147447) (lf 828755800259641370) (lf 8121147447) (lf 8121147447)) (lf 1008923970718318603)))) (node (node (node (node (lf 548899) (lf 9329115242) (lf 548899) (lf 548899)) (node (lf 12953329809) (lf 119854821228602) (lf 12953329809) (lf 12953329809)) (node (lf 56630687899719) (lf 1130511269750145062) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007229) (lf 101165807829024) (lf 2007229) (lf 2007229))) (node (node (lf 81000834017446539126980612) (lf 981870488727535644) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 123152013983816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 138004682096720) (lf 16040714439) (lf 16040714439)) (lf 3326241)) (node (node (lf 12013723795) (lf 8264961099116549947444) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 119854821310554) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510733373595) (lf 8191147077034557440008) (lf 121510733373595) (lf 121510733373595)) (lf 3490135)) (node (node (lf 711654513434574986) (lf 864791188845625398) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953559213) (lf 1130534358286712852) (lf 12953559213) (lf 12953559213)) (node (lf 61030076604459) (lf 738671708118220820) (lf 61030076604459) (lf 61030076604459)) (lf 981879282806915079))) (node (node (node (lf 7158066364012550996100) (lf 810733701947621404) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 954868679756546112) (lf 15235113123) (lf 15235113123)) (node (lf 1477220814650114056) (lf 1130534359763107882) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 3285391) (lf 828755801064947750) (lf 3285391) (lf 3285391))) (node (node (lf 385035) (lf 819749696892747820) (lf 385035) (lf 385035)) (node (lf 3288703013) (lf 963882478899740748) (lf 3288703013) (lf 3288703013)) (node (lf 14698586323) (lf 855765302187819016) (lf 14698586323) (lf 14698586323)) (lf 3309873)) (node (node (lf 10537312389) (lf 8043645206227906461748) (lf 10537312389) (lf 10537312389)) (node (lf 12148170915) (lf 8456700004) (lf 12148170915) (lf 12148170915)) (node (lf 14832738461) (lf 8191246156226359771144) (lf 14832738461) (lf 14832738461)) (lf 3285391)) (node (node (lf 103914654638235) (lf 963870382929657910) (lf 103914654638235) (lf 103914654638235)) (node (lf 21475368992) (lf 137998776270870) (lf 21475368992) (lf 21475368992)) (node (lf 2105583) (lf 8781541973183208931348) (lf 2105583) (lf 2105583)) (lf 98963160465415))) (node (node (node (lf 11074183301) (lf 981870486714007580) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 954868682172563520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982089117834) (lf 138001998348358) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3260685) (lf 909828291207708714) (lf 3260685) (lf 3260685))) (node (node (lf 1433759) (lf 94565114118188) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 981901273710936148) (lf 3288719403) (lf 3288719403)) (node (lf 14295802005) (lf 828747002958528520) (lf 14295802005) (lf 14295802005)) (lf 3440961)) (node (node (lf 84023517546408279781031942) (lf 918833287144243252) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 138001461084168) (lf 30239992635415) (lf 30239992635415)) (node (lf 8265145767599913156766) (lf 7453151215494289850380) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3539321)) (node (node (lf 2080595991) (lf 105560230330426) (lf 2080595991) (lf 2080595991)) (node (lf 9445602263833815416992) (lf 1130534358689366042) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2023603) (lf 7305793441184017317910) (lf 2023603) (lf 2023603)) (lf 117653516124167))) (node (node (node (lf 9740205138888510980100) (lf 85769021095964) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589989) (lf 105561572966464) (lf 12416589989) (lf 12416589989)) (node (lf 120960037978252) (lf 134703328395332) (lf 120960037978252) (lf 120960037978252)) (node (lf 3293463) (lf 1071964475802632260) (lf 3293463) (lf 3293463))) (node (node (lf 10805715085) (lf 981879284820557868) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 981902374967394390) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 828752500516749320) (lf 122609976631495) (lf 122609976631495)) (lf 3195211)) (node (node (lf 1515681) (lf 1008905279289163828) (lf 1515681) (lf 1515681)) (node (lf 9076653868811560468630) (lf 1130494775330652172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913024035) (lf 828759097855049740) (lf 6913024035) (lf 6913024035)) (lf 85765799510023)) (node (node (lf 53330676293663) (lf 112157300195386) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042086981) (lf 1130496975964553252) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798679) (lf 999900282681540634) (lf 7986798679) (lf 7986798679)) (lf 123154362826848)))) (node (node (node (node (lf 1204357) (lf 8043555121041219354652) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 123153356161082) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 134701315129382) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 210015244697710) (lf 882793493264105504) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 112711552868493) (lf 1008892086894460956) (lf 112711552868493) (lf 112711552868493)) (node (lf 783720904639398026) (lf 8053882952) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750395977) (lf 5903588682303826657288) (lf 53331750395977) (lf 53331750395977)) (lf 3227943)) (node (node (lf 29139004465171) (lf 819754096684089396) (lf 29139004465171) (lf 29139004465171)) (node (lf 1581233) (lf 119855224012890) (lf 1581233) (lf 1581233)) (node (lf 9224371956933029609626) (lf 909828288926007304) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162463)) (node (node (lf 981871590588432522) (lf 864791192066850870) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12684992669) (lf 1130494776001740822) (lf 12684992669) (lf 12684992669)) (node (lf 827469) (lf 7305703368091958116372) (lf 827469) (lf 827469)) (lf 94567328956460))) (node (node (node (lf 2483101701) (lf 7084369465202851627036) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 105559827742784) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979639883) (lf 1103490772168654896) (lf 58829979639883) (lf 58829979639883)) (node (lf 3514795) (lf 891813892429758502) (lf 3514795) (lf 3514795))) (node (node (lf 81605370723245044590002182) (lf 981879282807029804) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 1008918473428697164) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 666607517010395144) (lf 14430134467) (lf 14430134467)) (lf 3506485)) (node (node (lf 14295408773) (lf 864790092957876276) (lf 14295408773) (lf 14295408773)) (node (lf 1482805) (lf 1103464381204840456) (lf 1482805) (lf 1482805)) (node (lf 69825498701915) (lf 8781650052977196253192) (lf 69825498701915) (lf 69825498701915)) (lf 3359091)) (node (node (lf 88521223348365) (lf 1008906378800791606) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691421857) (lf 1130493676758532122) (lf 106115691421857) (lf 106115691421857)) (node (lf 974947) (lf 7305604289999667413014) (lf 974947) (lf 974947)) (lf 105562176487482))) (node (node (node (lf 1105927) (lf 85769960505372) (lf 1105927) (lf 1105927)) (node (lf 12282355879) (lf 981890278594658368) (lf 12282355879) (lf 12282355879)) (node (lf 44535388921869) (lf 134705074077790) (lf 44535388921869) (lf 44535388921869)) (node (lf 3244303) (lf 891813893100847152) (lf 3244303) (lf 3244303))) (node (node (lf 1187857) (lf 918828890037256236) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 1008922871877861460) (lf 7449468971) (lf 7449468971)) (node (lf 47834326425623) (lf 6051252706886319079432) (lf 47834326425623) (lf 47834326425623)) (lf 3195205)) (node (node (lf 7896026205551422750854) (lf 8265096207105371308084) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 1130514566271811592) (lf 105015777091751) (lf 105015777091751)) (node (lf 1004422578034032798) (lf 675616915288408076) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3359103)) (node (node (lf 10805829783) (lf 117653516124218) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 1130500274231050272) (lf 5033746499) (lf 5033746499)) (node (lf 1728691) (lf 909809593470238742) (lf 1728691) (lf 1728691)) (lf 9060565064))) (node (node (node (lf 1187977) (lf 918820093944234012) (lf 1187977) (lf 1187977)) (node (lf 1515685) (lf 112158642372680) (lf 1515685) (lf 1515685)) (node (lf 6376005711) (lf 1130514570432561222) (lf 6376005711) (lf 6376005711)) (node (lf 3244315) (lf 111063023091786) (lf 3244315) (lf 3244315))) (node (node (lf 11879587985) (lf 1008900882987483180) (lf 11879587985) (lf 11879587985)) (node (lf 1369129474381430828) (lf 117654590095446) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101255893) (lf 7231871349203642138632) (lf 15101255893) (lf 15101255893)) (lf 3178833)) (node (node (lf 32437673631771) (lf 98962892423220) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526455) (lf 138001461116940) (lf 12953526455) (lf 12953526455)) (node (lf 6778806309) (lf 101164465651724) (lf 6778806309) (lf 6778806309)) (lf 85771235917852)) (node (node (lf 10625612834976808796176) (lf 116554944118842) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747289221) (lf 138001461313572) (lf 117111747289221) (lf 117111747289221)) (node (lf 25233924214) (lf 891797393983979546) (lf 25233924214) (lf 25233924214)) (lf 123154363039840))))) (node (node (node (node (node (lf 286725) (lf 9060679780) (lf 286725) (lf 286725)) (node (lf 123705863954589) (lf 1008923970718318650) (lf 123705863954589) (lf 123705863954589)) (node (lf 954875284410613892) (lf 1130534359360454692) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2105595) (lf 7305658338692754096160) (lf 2105595) (lf 2105595))) (node (node (lf 1155211) (lf 954848890963263516) (lf 1155211) (lf 1155211)) (node (lf 1515657) (lf 117654455763016) (lf 1515657) (lf 1515657)) (node (lf 6375989319) (lf 134703731048522) (lf 6375989319) (lf 6375989319)) (node (lf 3440925) (lf 999906875724660804) (lf 3440925) (lf 3440925))) (node (node (lf 3422724115) (lf 94566053920812) (lf 3422724115) (lf 3422724115)) (node (lf 11879702701) (lf 117656200724566) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 7231889363602151653384) (lf 1794139) (lf 1794139)) (lf 3342673)) (node (node (lf 50031738740763) (lf 98964100431924) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515701) (lf 1130534357749841932) (lf 1515701) (lf 1515701)) (node (lf 13208400242012121219142) (lf 675621313334919188) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 819749699509993516))) (node (node (node (lf 1597575) (lf 6715425576528734748700) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 8456536122) (lf 11476967587) (lf 11476967587)) (node (lf 117661570228358) (lf 138001058709546) (lf 117661570228358) (lf 117661570228358)) (node (lf 3162371) (lf 828755800930730020) (lf 3162371) (lf 3162371))) (node (node (lf 6346382602072256233604) (lf 85769960898588) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 8265096220299510841420) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502259728) (lf 8190984947447971807240) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3244331)) (node (node (lf 10182981046450943836164) (lf 1008905279020417076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959857203) (lf 123153356243040) (lf 3959857203) (lf 3959857203)) (node (lf 14832853197) (lf 891817188951375880) (lf 14832853197) (lf 14832853197)) (lf 3440993)) (node (node (lf 18143888187405) (lf 100064014434358) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935550638) (lf 138001461198870) (lf 105565935550638) (lf 105565935550638)) (node (lf 69826438324303) (lf 891817189756682260) (lf 69826438324303) (lf 69826438324303)) (lf 94567060668460))) (node (node (node (lf 2483200005) (lf 819740901202378780) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 918839883811356736) (lf 12148121765) (lf 12148121765)) (node (lf 120410416455883) (lf 138000521101360) (lf 120410416455883) (lf 120410416455883)) (node (lf 3227913) (lf 882796791798988838) (lf 3227913) (lf 3227913))) (node (node (lf 1695889) (lf 8043645201829859950636) (lf 1695889) (lf 1695889)) (node (lf 103915460010125) (lf 112158239916108) (lf 103915460010125) (lf 103915460010125)) (node (lf 46734814781461) (lf 828744803935240200) (lf 46734814781461) (lf 46734814781461)) (lf 3359035)) (node (node (lf 7822230220957683957892) (lf 98963160629300) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 1130494775062216712) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364418639) (lf 6124985642184786214924) (lf 69825364418639) (lf 69825364418639)) (lf 3252619)) (node (node (lf 8117414157133615939724) (lf 100064014663734) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171377) (lf 138001461231642) (lf 106115557171377) (lf 106115557171377)) (node (lf 679987) (lf 747680006884605974) (lf 679987) (lf 679987)) (lf 9329000506))) (node (node (node (lf 1122439) (lf 864776897073512476) (lf 1122439) (lf 1122439)) (node (lf 1368229) (lf 105559962189888) (lf 1368229) (lf 1368229)) (node (lf 121509793849541) (lf 138001998397510) (lf 121509793849541) (lf 121509793849541)) (node (lf 3195157) (lf 8191246178216592326704) (lf 3195157) (lf 3195157))) (node (node (lf 2214731785) (lf 8043744281021662281772) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 116556689080404) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248573974) (lf 7231844327605877866504) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3260743)) (node (node (lf 1237129) (lf 963869283015376948) (lf 1237129) (lf 1237129)) (node (lf 135802505322663) (lf 1130534357481406472) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101321437) (lf 720652911562194956) (lf 15101321437) (lf 15101321437)) (lf 3539327)) (node (node (lf 14966579355) (lf 8456306746) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 1130512368859136032) (lf 13624729795) (lf 13624729795)) (node (lf 8523817079) (lf 828753601236353050) (lf 8523817079) (lf 8523817079)) (lf 116554944118791)))) (node (node (node (node (lf 548875) (lf 9329000550) (lf 548875) (lf 548875)) (node (lf 15100813469) (lf 1008926169741606970) (lf 15100813469) (lf 15100813469)) (node (lf 56629748359235) (lf 138001058676774) (lf 56629748359235) (lf 56629748359235)) (node (lf 2105565) (lf 792721500716531744) (lf 2105565) (lf 2105565))) (node (node (lf 1155085) (lf 8265123215508996046876) (lf 1155085) (lf 1155085)) (node (lf 58827026571307) (lf 1008926169741606984) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966972619) (lf 1130534361910591562) (lf 14966972619) (lf 14966972619)) (lf 3244321)) (node (node (lf 12013707411) (lf 7084369478396991160372) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 1008926170412744794) (lf 12953460909) (lf 12953460909)) (node (lf 1558297154224275482) (lf 7231916385199915925512) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490133)) (node (node (lf 85232590957989897477251082) (lf 100062269489206) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 172627285327898) (lf 134702523645972) (lf 172627285327898) (lf 172627285327898)) (node (lf 7181459531) (lf 7305631310497920057364) (lf 7181459531) (lf 7181459531)) (lf 954857684640038919))) (node (node (node (lf 1335443) (lf 8043591149838238384156) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 8456585274) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 134701583564842) (lf 44535120453641) (lf 44535120453641)) (node (lf 3227907) (lf 104464611147812) (lf 3227907) (lf 3227907))) (node (node (lf 253969) (lf 810742497637990444) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 954875279644983372) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 6124985639985762959368) (lf 6107619411) (lf 6107619411)) (lf 3211569)) (node (node (lf 14295408787) (lf 98964502691892) (lf 14295408787) (lf 14295408787)) (node (lf 3959840803) (lf 8456552548) (lf 3959840803) (lf 3959840803)) (node (lf 15101304989) (lf 882780299124572168) (lf 15101304989) (lf 15101304989)) (lf 3359079)) (node (node (lf 1279039888305586188) (lf 954863183272247350) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015575691422) (lf 1130512368188047382) (lf 105015575691422) (lf 105015575691422)) (node (lf 13503516619794991923246) (lf 7453376399873705295892) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 98962757812231))) (node (node (node (lf 10000375941) (lf 85766739279900) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 918839885556187200) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 16845881528) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3178765) (lf 999890383050244134) (lf 3178765) (lf 3178765))) (node (node (lf 1302663) (lf 963864884029227052) (lf 1302663) (lf 1302663)) (node (lf 846771849111306380) (lf 112158642618444) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 186922681532436) (lf 8191029983444245594120) (lf 186922681532436) (lf 186922681532436)) (lf 3350935)) (node (node (lf 10256777031044682629126) (lf 8043699249423435006004) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857884217955877012) (lf 134702523547656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245099727) (lf 855765302456254476) (lf 122610245099727) (lf 122610245099727)) (lf 3449251)) (node (node (lf 2214846491) (lf 918839882200645690) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545776) (lf 1130514567479771162) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2007219) (lf 891813891356016662) (lf 2007219) (lf 2007219)) (lf 105560230330375))) (node (node (node (lf 1122313) (lf 981870486714122268) (lf 1122313) (lf 1122313)) (node (lf 12416508041) (lf 105560230641728) (lf 12416508041) (lf 12416508041)) (node (lf 120960038027460) (lf 138003609010270) (lf 120960038027460) (lf 120960038027460)) (node (lf 3211543) (lf 891820490707484740) (lf 3211543) (lf 3211543))) (node (node (lf 5436088337) (lf 963864886713696300) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 981902373222563926) (lf 12819226791) (lf 12819226791)) (node (lf 14967038103) (lf 8191075019440519381000) (lf 14967038103) (lf 14967038103)) (lf 3457353)) (node (node (lf 1220745) (lf 981883681927544884) (lf 1220745) (lf 1220745)) (node (lf 9076653869361651925142) (lf 1130488178260787212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913040483) (lf 7453232280287582666764) (lf 6913040483) (lf 6913040483)) (lf 123154362793995)) (node (node (lf 8191210140627843104918) (lf 1008918473160097850) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 1130525562998865952) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523800679) (lf 7305703371390492999706) (lf 8523800679) (lf 8523800679)) (lf 117654858416135)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8456585227) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 119855223881786) (lf 15101075617) (lf 15101075617)) (node (lf 98530627489893313900199942) (lf 1103490771497566246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1810621) (lf 999900283084193824) (lf 1810621) (lf 1810621))) (node (node (lf 81000834017453136398098442) (lf 981870489130188828) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90068884478223274941366282) (lf 123152416637000) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 1130534363252768862) (lf 16040845519) (lf 16040845519)) (lf 3309861)) (node (node (lf 12013756563) (lf 819754094939258932) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 119855223963738) (lf 12953460909) (lf 12953460909)) (node (lf 122610245001371) (lf 104465953783816) (lf 122610245001371) (lf 122610245001371)) (lf 3359067)) (node (node (lf 8043492070650799079562) (lf 7822284278442500816950) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559197) (lf 1130488178931875862) (lf 12953559197) (lf 12953559197)) (node (lf 876645) (lf 828753600833699860) (lf 876645) (lf 876645)) (lf 981879286095626284))) (node (node (node (lf 1089541) (lf 810733702887145500) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 963875879145504832) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 138001058758704) (lf 1663051) (lf 1663051)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163))) (node (node (lf 385055) (lf 819749697295401004) (lf 385055) (lf 385055)) (node (lf 3288702989) (lf 8265123241897275113548) (lf 3288702989) (lf 3288702989)) (node (lf 14295916739) (lf 7231790284410349322248) (lf 14295916739) (lf 14295916739)) (lf 3375413)) (node (node (lf 12147990677) (lf 864790091213045812) (lf 12147990677) (lf 12147990677)) (node (lf 12148170899) (lf 8456700006) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 909801896888844296) (lf 1826911) (lf 1826911)) (lf 3309935)) (node (node (lf 121506840682651) (lf 963870384271835190) (lf 121506840682651) (lf 121506840682651)) (node (lf 175926222913568) (lf 1130525562327777302) (lf 175926222913568) (lf 175926222913568)) (node (lf 1958065) (lf 909808493958610964) (lf 1958065) (lf 1958065)) (lf 98965107064884))) (node (node (node (lf 13221666949) (lf 1008892084880883740) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912193109417990) (lf 954868682575216704) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1679437) (lf 138002266783818) (lf 1679437) (lf 1679437)) (node (lf 3326221) (lf 101166478917674) (lf 3326221) (lf 3326221))) (node (node (lf 1695903) (lf 94566456295468) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 981901275053113428) (lf 3288719399) (lf 3288719399)) (node (lf 9003002017000365523092) (lf 7231817306008113594376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3506497)) (node (node (lf 12282159251) (lf 918833288083767348) (lf 12282159251) (lf 12282159251)) (node (lf 1396180759362289702) (lf 1103489669972656136) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1008928926708973726) (lf 666609716033650700) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3187075)) (node (node (lf 6375596059) (lf 105561169854522) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 1130493677161185312) (lf 1597507) (lf 1597507)) (node (lf 2056403) (lf 882787995705966614) (lf 2056403) (lf 2056403)) (lf 117653516124171))) (node (node (node (lf 1188989884648439812) (lf 85770363273244) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11879620745) (lf 112156897542216) (lf 11879620745) (lf 11879620745)) (node (lf 1695823) (lf 1103503967650562116) (lf 1695823) (lf 1695823)) (node (lf 3326231) (lf 909835988728627270) (lf 3326231) (lf 3326231))) (node (node (lf 11879456909) (lf 981879285223211052) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 1008923970986836054) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804653068487) (lf 738665111048454152) (lf 135804653068487) (lf 135804653068487)) (lf 3244363)) (node (node (lf 1515657) (lf 1008905279691817012) (lf 1515657) (lf 1515657)) (node (lf 106115288719541) (lf 1130496974353940492) (lf 106115288719541) (lf 106115288719541)) (node (lf 7181459523) (lf 882806691430170636) (lf 7181459523) (lf 7181459523)) (lf 85765799510027)) (node (node (lf 35736342732817) (lf 112158642372666) (lf 35736342732817) (lf 35736342732817)) (node (lf 97926090784102505085681668) (lf 1130500274499485732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798647) (lf 7305793443383040573466) (lf 7986798647) (lf 7986798647)) (lf 123154631262304)))) (node (node (node (node (lf 1335429) (lf 8264916049926136627228) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 123153758814266) (lf 2885984291) (lf 2885984291)) (node (lf 118211393151171) (lf 137999850012710) (lf 118211393151171) (lf 118211393151171)) (node (lf 210015244697694) (lf 891800692518862880) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 95118293049477) (lf 85768752889884) (lf 95118293049477) (lf 95118293049477)) (node (lf 783720904639398026) (lf 8456536136) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750363153) (lf 6124949611188743929864) (lf 53331750363153) (lf 53331750363153)) (lf 3260711)) (node (node (lf 46732801122323) (lf 864790088797077556) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450129) (lf 123152148234336) (lf 1450129) (lf 1450129)) (node (lf 9224362949183415074970) (lf 101164197216264) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277151)) (node (node (lf 1286173) (lf 918834384642572342) (lf 1286173) (lf 1286173)) (node (lf 864795044384964764) (lf 1130496975025029142) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 827437) (lf 792714903646765076) (lf 827437) (lf 827437)) (lf 94565113888775))) (node (node (node (lf 4630585349) (lf 819740898920677404) (lf 4630585349) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 105561572573248) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99739700883462732043010058) (lf 1130512369932877872) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3547567) (lf 909828290939273254) (lf 3547567) (lf 3547567))) (node (node (lf 1187979) (lf 94564711350316) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 1008918473831350348) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 8191020976244990836744) (lf 14430134419) (lf 14430134419)) (lf 3522869)) (node (node (lf 14295670933) (lf 963869282075738164) (lf 14295670933) (lf 14295670933)) (node (lf 169328347856932) (lf 1130485978969063432) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825498701911) (lf 5534689831825006821388) (lf 69825498701911) (lf 69825498701911)) (lf 3391859)) (node (node (lf 103914654638221) (lf 1008906379203444790) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691389105) (lf 1130494776270176282) (lf 106115691389105) (lf 106115691389105)) (node (lf 974931) (lf 7305631311597431685142) (lf 974931) (lf 974931)) (lf 119856096297018))) (node (node (node (lf 73735) (lf 85770363158556) (lf 73735) (lf 73735)) (node (lf 819750800901554310) (lf 981890278997311552) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5167996941) (lf 138003608961118) (lf 5167996941) (lf 5167996941)) (node (lf 3260687) (lf 101166881570864) (lf 3260687) (lf 3260687))) (node (node (lf 1140957193) (lf 918828890439909420) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1008922872817385556) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 6125039683181291503624) (lf 52232641372183) (lf 52232641372183)) (lf 3227973)) (node (node (lf 10805764245) (lf 954862083760619572) (lf 10805764245) (lf 10805764245)) (node (lf 105015777091735) (lf 134699301863432) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843297) (lf 828747003226963980) (lf 1843297) (lf 1843297)) (lf 3383707)) (node (node (lf 12819112095) (lf 119852807815226) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 134702523744288) (lf 13356277955) (lf 13356277955)) (node (lf 9224480056518695862450) (lf 999881586957221910) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 981896878281670732))) (node (node (node (lf 106507) (lf 8043735265026314502172) (lf 106507) (lf 106507)) (node (lf 1351817) (lf 1008922871206674504) (lf 1351817) (lf 1351817)) (node (lf 7449747535) (lf 134703462613062) (lf 7449747535) (lf 7449747535)) (node (lf 3277083) (lf 122058139484240) (lf 3277083) (lf 3277083))) (node (node (lf 792721505079361672) (lf 94565114347564) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1369121227842879504) (lf 117654858530902) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1761493) (lf 7305658325498614562824) (lf 1761493) (lf 1761493)) (lf 3211601)) (node (node (lf 32437539397651) (lf 98963160858676) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953526455) (lf 1130512367516958732) (lf 12953526455) (lf 12953526455)) (node (lf 6778560549) (lf 999900281742016524) (lf 6778560549) (lf 6778560549)) (lf 85769020735495)) (node (node (lf 10625756950164884652048) (lf 116555346772026) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 116561924366530) (lf 1130512369127571492) (lf 116561924366530) (lf 116561924366530)) (node (lf 25233924214) (lf 8191246166121964421146) (lf 25233924214) (lf 25233924214)) (lf 123154631475296))))))
set_option maxRecDepth 524288 in
private def p29545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18d60768f5903fa1a4431a86b3060506f606280cb11d230d40b182e518960aa460382ab170e014405382ef1846088c169835306be2ee413d8b6712162fc40d981bd11cd242e03182530d3218a432180e91eb223dc002807091ef018c0a6825311df19cc39a869e91cf2f5408581d500c62e5413d8b67007603a445ec14d00e21eae33683a98eae190a14ac7590ccd058e0b187ab117a0e9c1d4860502c623dc3d588bd052a23a461a8bb91eca17c447a861d1d2e3a4a3d5c6050f2e1e5414a88e9186a175c2e880c303da07a40f281df192e2ee45ea810b1e8a323c76287aa917b0ec44748c350c0a058c45e88f305261e5414a80831ece0b947a048c3863a0f523d5cc8509f6137c47341638f56058a2b8c3c118c1058e1d383a911d230d40b188ef07560bbc1d3890911860a5478f85d90ba22ee41b88f6506f212bc48588b30bd63a4c19385710e921d7c39e48ef8c0a175c2e881ed03d2079464b8bb917aa142c6478ec511de32123d5c8e9186a058c3d58f43877e31823d5c3b111d230d4461890905261eac04182951e833d3462548ef89f6137c47748e981163d6a0b1cf5d07623d04474829501063d8404183b100d20ebc1a9835f06ca308c031822305b6094c34c869d0c5218c4356865d1e86312c0b182fa9e870a5418d83c317e23da406d84771e853da65f8860b0c12021c0448b87038e2f540d1877282c7182c3038c4b07aa03a40b18b669ec30b4c17782e51846312c0318f4c9ebb3d747a0c8e9052a18145dc8f41192e3d841d580d905d6157461a84d91ecb3d9479ac10102163cd27b0cbb900c20a541d88f6105a60b941758c4b186a020c7a64f6191d23d9a759c08d1d653d065dc806111d20a543028f3f0a8a3d84042850b17aa02240ce8f5b020230d47b283b11e823d9e1d7837d18c13d06044860503320a5406280d905a60b946258f411e962fc407181b3170d3d9603083a707560d4c16982ef02aa308c33a822304a63d8e31b86a09ec3151429b8f1f0c0a175c2e88c8f1d8a13ec2cb88ec91d3182430386050bae17440f681e903ca077c64b8bd50a8a14f42858c8f1d8a13ec2b688e89ebf1a8405e86370cc13d761d483a69ea318147a84f5b85d60a8214acf5917e20a545ea81d5177231841af83c1074d0a567ac8bf1039a02cc0578605011206640d8819f03662e545c380410122194431686af1eb22fc40e680b7015e0a541d583b107860bec6254f59839a18140e781d117aa2ee47abc0891ea13d4e1118252852b073430280cb01b20bbc17282eb1ea6308c6258c35192e088c2ac8295074e3d5c5ea819d02262ee40e8856b17e13d5e0ea8f5587522ee214ac1cd016e02cc057860507623d5417d8bd50d5a073c3148bf10d46084c14a818702fa20727aac60503320674109811317e207445dc4f538c0a07640eb8bb917aa3d46089819c9e9f0ec47a6cf4719293d2e17d80bd0d5a3d263ab86589e8f181407882fb0d5a18a432c80bd08f211ec79e4f418c0a03b417d86ad0d6618a431a86590d2202f479f8c970ab2157c100819f1e8206645ea4f4597aa2fc47a08f3f0102181428588f3117a0a4c0c6867b0c5a196c7a1c0bd01de32527a0c19f0342068c5ca8b87009e029a79fc605090e120c79ecc851d8a323a79dc0cf01a20eba79cc0c3018a0eba79bc3d507553cd65ea8f338c0a3cc6044819c9d33179c74c4f1f920624042f3861d0eba19043a48f1e9e5f0d7463043a986be31821d3c3a901aa0e9a362c2f30b66035c1d5463f8c7e1b12796c3411dc33b843634f2b845e08c42ef4f2989963c9e38786010c7b18f43a94f259e163bc2791c5e71e263c2e785875c9e430e342e3850e9e3f3be44814f1d82b20dc278dc3ed08e93c662f485fc9e2f060c0d44f158e1e0c9c31e86bd06813c4e2f3861e9db73b6c3634f1186823c3e3a586b98eb61ae2786c74b0c013c0e2f18f028c771d3431d86d507653c2e32087490c013c2631486fd09453c1e25584ca9e0b17d420a84e09e070ccc1a54f0183da0eac06c855a9dff046c1a04efd8eba190435b83409df7171c1a04ef98bce180277bc1f90ac91b4632086d09deb1c342654ef3895a143a778c5f30c3d3bbe1da83590da21b063af86c09ddb158c775c70b0eb61c92774c1f907693b9e09c81c49dcb12bc28746bb8d760ed431d86d49dc71d74770c75f0d6d3b7e19283408e831d042e4470d8e9e1c3276ec7090e2f1d7c38b4edb8ebe1d2276cc63b0d860d6276bc5c90e361d3c3a047138ebe1c4a76ac74f0d750c36190830d01b53b4e01780310af13b461cb8618853b0bac14e4ecf85d20a7a766c5631d971d343a787269d9317cc1ab4ec78956132274fc3e71d3d3b16046848d07ce1152761c2ff1d831a643ab86ac9d7f0e5430c4ebd8dce3aee39a86729d7301b424684229d6f03340698034845708a411585de9d6b01b424684209d67123c22a4eb1892e036a757c52d08e13ab60f085549d5711e4252471d8eae1c72754c52d08e93a9e06a82189d4b1b84751c7570df93a86096824500693a7e046848d0899155e5ae850b16c9154e2ab80d70aa53a7629a839d0c311cb63ad872c9d3714b430c45718ae2172274cc5ff0c3a3a5e3a48e958ebe1d72749c5eb0c013a462f68600897312dc25c80349d1f18042e0833e9d1b0cac1c54e8b895e1432744c4150865) (q (ReplayFast.packedGroup 6 0x18c6318864700e11cce34e86310e6616ba7e6c0d7075d2d0e3028ec51901242e07680e9168518b61118063052e1a8c35286290c5a1ab434d890b05f53efe1c48fbe9f970cfc7e4cf0f0bfd3f1e0e881d517753f1614b8f7d8d4a3df417f4fc385522dca7e0c03b00e13efe1c083a69e233c442ff4fbd81da3e1a7ddc5d90ba2077c1e08371075d3ee660d858518f93ede3ac86509f6b0d4c7a9475d8c0a2efc5e785851d8a2f32320c6410eba187a7d9c051014d3ec63ac86a49ee73dcc34e4faf84260f527cbc0631f2d3eb632c87570c9d3eae02980aa9f5310bc6184fa781c60acc17f4f4d810e012c05346398dd602f431c86628c6f1a6435086290c6e190c3748f4c9f4b18c47d1c65d01793e8605e86590cba18a431886430dca3d367a680749f3f1d1c3724f9d9eda0bfa7cdc06300ca30627ccc21b05493e5e11182549edf042c7b7869e9f2b182c30385d90ba20dc41ea83a69f27161420c4f91805e0a927c7c06304a63d4c10d8c2505d60a927c6cf5517b93e2e27c855c9ea302247a84f898c0e16ea7c3c0bd0cb218a435682fe9f0b3b146414f838202042c3598bc09f0301c4002814c9eff19447bec7590d5d3dee7ba80bc9ee33dc405e4f798e8e19c27bbc4df17493dd63388f738e8e19727b8c65f1edf3aec0a64f6d8c6e1ad27accf4f17a607645cb4f4f83aa075c5db4f4d801210627a4c08101062f025b0c0f101d22d827a1c7570cd93c7e0308f1e9e6f018401e80e71e6b01c4630c0bd18473d243214b8789be055233fc7350cfd15c63058607018603d479b41638c16058c5c380870ae20c541778c230592312e11682a498470c546308b95877e0d741d343158ae2301c611821d00c6058c153860b062a02bc05b81cd1eb22fc47ad8c4b05920bac1d783ab16cf0d4c1d88f6a862b15c46038c23043a018c5c38087062a058c5ca8c4b05ca0af461a808305b62d9c79a83af07560d4c1df82530d3a1d1c0de865d01b611dc05e4f3582c62e1c15e8c3505b6020c03181ed192e3cfc05e865d0c621a747a983531e852d9e0b18b9518963d6c5f880e716ce3cd40f48f4d1e873d0c1d34f4d8bb2174414083709e6b0b94797c30f07552e562b88c07184608745c3808702c60a9c30582f505920bac152802f0d662f540408b950c6a03b45f883c118c12e561758b87010e0a94012831508ee3cfc06d81ed192d18d616b8063017a3d2c32e83b10c620e9c34e835304a515c65c38163054e0afc1618c351896020c16a8571039a07b40f481df192e2ee45f88f3f00c203b405e865d0c621a7431a8c231e96242e7a983b106a60e9a31ac571039a2e1c0b182bf186a020c1618c4b05aa07b464b8f3f03d22ee403081df17e203b405e86590c521ab415382fb07623cbc1d34571970e058c1618c4b057e30d416a8083054e15c40cf8f3b17aa18d417783af07560d941d88bb900c207547a6463598c218d40ba8bf08c6b2e1c0b182c318963db45b382bf186a308c03182d501060a9c7ac890b1e9e0e9a1d4c3a90d3115c65c3863517e23d545ea857106a63db45b3805f02c60b0c62582bf186a0b545ca86290cda1a647a98c2306ca2ee479a8f4783aa05325cac571170e058c1618c4b1eda2d9c074805f0c6a2fc415f8c3505aa0a9c2ec85d10c861ab40388f4705f600ec1d88b95075605ac17783709eab06cc79d45718c6a2fc42b883a69e8f017c0af807100762e5231ac6351eda2d9a31acb8702c60afc61a8f4705de308c1618c4b05aa242c31a83a692172e1c0b182c318960afc61a822305aa0d4c4858f549edb09ec6304f6b85f63b041294f698eae1a627a3c1f1170e058c161860b0c0e0ebc1d5837d07a92e1e5c380c91ed12e1e5c38163192a3d6c5f880e100fe182c7a38c35059e3da40f681e903ca325c5dc8bd50346018479f8f59190a02f416d826118453da60b18c9505ca3d0c1d54f678eb219ea7a3cb8702c632547ad8bf101c23d64172807f054e181415d82a5180e00bc01980430d662f540d180910c9e18a433c8f470756035c0f681e908aa325c5dc8c8f0216142c0c64f4782c63d0c64ac60b059a0b4404582eb1e710c560b1860b017e030c06283ab062a325416682d11e73089c1524c9582c6030c06283ab062a312c1d88f39018e02fc153860b0c0e181404e80f501e6114464a8bf107aa2d9c6478f5906ba017c0428c2305ae3d1a7b2c7570dc13d8623d806503ae02f432c865d0c5218c437e86e5094214e420b4f5d8eb2196a7adc1df05ca0f0c1d5416382c631827a2c68b03fd3216085806119093d061d580db076211dc0fe80bd1e921a2a79dc60511ef02240cc41bd8bb21744034806b06e23cea0b1c8e9186a06f41e08bf102c6312c1df83a706a60d7c1ae8bb91846018411182db04ea0a041298c0716ce1a6401e80e711cf18a432180708783077c1e083aa82c723a461a81630552301c1558b8700a2021c16a81bd0c0a2fc47ac827b16ce239c0cf80a701863ce40cc835306be0d745ea8bb91846042c11188f691cf017c0768f5905aa020c47381ed03d2079464b8bb917aa3cfc78fc10b017a321632c865b0cba18a431686310d1619ec33881ff031a14e40a748e785aa0eac31ac3b10c691ace0f28f32837b058c4748c35018a032c16982e518960aa41558c07170e0144053819f037a0e9c1d883c117e2) (ReplayFast.packedGroup 6 0x88c7e246af987230a416a808301da1abc63846b39ea22e9c0e880ed00c2181434c82a5014a036416982ed08a231c463480850d5f12147c346a38c5a30e430281db033a06647aa802f021a067c5be8b9300fe038c02080910ca2193c3ac87570d5e1a8c35982a505a60bfa359cb7d00fe30e461482d5052e088c10f8c1117fa098c627469f854a30a2333c2fd178d18b6305808b010e0b343d2437587020db217ec26b1f121b14135828d06ea2f0c17e8bbf05ae018c0588c95010e3e247fb860b0c0e0ec433381bd0ae20f540ef83af01b60d4c2488bcf17a20214078862d05f62f0435882a50e8e086c34e82528ccf3fdc7e880d70b650bf60588c95010e3fdc3058c4b05fa098c16443759fee17642e880891ea240140f286b31fa200bc1b882a505fa30da135c6671fee0dd4333826b074e0d561df8bc484d70c743338ff70bb217441d581e904d63efc1b8426b9fee0eac0f68bd303d22e5c0e680c91eb62eec130826b0d8a312c5de8b4102c62f047a4848b05ba3cda14dc3b30da21b1a146c29b051a3fdc1aa837583ca403a1aacfff051b0a6c1468bc7189e3d4417a85d90ba209a41ba899106aa0c744ea4355854e1a647a883b3174e30a460886d305b60d5435c8ffa85370a3434f8f9b1872313c15386990c16181c14d89d506fa0e0c1e88991145a24ac0ed83251eaa3f0c11c8fa88c633c3c19f429b989e0be417b82a70d321f143e18c29200e0aa46088bfd044609ec14d8b550d4e3fe43184f9b978e1a7e7ff8ff7054e23a40f28f831fa230da146c2a70bb2174414688e91fee1a7c8008f51200a07947c18371075640447cd8c25055e099c5fb501183ca3fdc807c31d0755402e2f8853f0c3d1a7e7df828d851a30e4333c283189d0a368058bc71ea22e9c153869918520a3434f86c70ebe1adc15482ab16fa06e45c981030cce4036193833ea0171a7c363875f0d6e0a9c1a9832b2002401434c8c29051a3fec6088c4f200f098c1348bfd055230e27fdc353200a0a9c34c8c2901063d445d38c4f1ff60aa41578c3916fa0a045aa9007039a079c0ed8c6f17c63cdc804c483090e11f45a18c68a00f03dc7a88ba7011218140ce8f55004600c45f181d11e6e11dc06d845505ce31a42428c708d33022434c4ffb989e02241538bfd067e09ec13a8b5518723fec5be82ab1852089c1514ffb81d23fe47a88ba703722e4c0818fc116c23fea802cff7200707941d75001978e3ffe7df8bc48d330a8c150802f01aa3cca314cf530c521a627fec03f00e93ea619f8f4d8d7e1b6c3aa8e9092330c741e7469f871a0e3c198832b064e0a34333c28b0cce1a7c7d48b41178a0a0413d8bc305522ef234fc2a7178e2d5448c8b7d1ea22e9c0798f4d03662f8c0e881b9172601840a6866d0ce61d5c39a86650d3e3fec7a98047182209945fe4919855e0aac5fe82771871199e48c8bc71ffa2f8c0ed8f5516fa037c3334ffd81ce199a7a8c1e31ea1199e7fc805f054e01c432186450eae1d6434c86671ea630447fd8b7d055e0aac5fe826118713fee044860503722e4c092819f0332066c061801d014d06e6044860503713fe60448605007200ec5be8b93037304340dc819a9233017c14580831fee3ea448c83ab039a07a40f681df172e2f4c5dd80e7029a19cc39a865f017a121c241847d16862f3a48ccbc506fa0e0c48c4fa99fee182c3048605011207947f881991f063f441d58fa9011e072c7ad8c369fef0bcc7fac2e51f113ea618e8f9b83ca182c3038f8916f20bcc7aa8fd107a93e0e0f28f510c1617642e8860705ea3e241798fd1075e0eac1b883d51eaa099c7e14bf586560e325b0c6670eb2191237ccbc10b2a2f3a2abc55716811ad60858fd681633efc17a860b0c0e3e2417980b1074e0ebc0ef83d4816323a47df82fd05ea3e2417985d90ba20d4c1b881e907560ec405884950b6502c67a88f4917363e6c35a80dd0162038c0788c310b660334248849716c2307c5c18bd1192632246408f53009602ac1ee850b0d42115c39086f9087d2e6e16a82d718111ad67cd8f5105f61ac43a3869d0d6a2e6c7a98c0e97373e6c6048253043a09fc5fa46b585f61ac43a3869d0c8e3e6c7a486b51ea6094c5a48c2b000e3ea403a46b585f61ad439087051f362efc60c8b47183e181423d842f1f0e129c0eb855f1842125c2ac42fd85ea3e24179860b0c0e1b141d883d503be0ebc1a983650b66125424b826704e62d8417e83050d621d1c3178671170e0b545cd4b8780c230cc6158f8303b22e1a5cdc06105e616cc24b84950922020c7f78f5903b21acc6418b65180a3234080821f007a0f7400b42fd96c22e7c16a82fd176a2ebc3588b9b167e10bc0328747007a191c03a4fd9890e120c7ec435f83d20d7c1d74ff381e63d327f8c10d0d653fbe2d984771e953fb65f481d117613b861938ee09f8f3f1c5cb81cf17313fae0e68bdb039e07445e08f51173d3fa6031865f0d3e02f42d582589fbf0a5c05e8f5d0d493f0e7ef8fc316ed3f9e01c80709fcb18146168ec5185518d604582eb05420a94153821b0c693f8e05e8f739ee63d4a7f0c7470d393f7e15982ab17e93f763478fdb8e8e191a7e0c0631f813f6660d8ec518313f5e03080bd1eea05527eac0bd0cb218a631486ad06053b8619f8ee107193f4e3af86c69fa30eac7e7c37d075d))) (q (q (ReplayFast.packedGroup 6 0x1cfe3ad873f0b9119ce0758c6c8ccf0aec0f7814901aa3eec1d383530cce0b5c16d8bdd17b60c4c474466780be07347b788bc884331bc7dd8bee857707bc0a480d517b23eec60841ef8ce607bc15d84210cce0d4c38c8c0e884307bc0f881491f7e3e5215dc607180e0d4c1d3860b03e20aec7df83d48577301c1a981ed01ce073438c8c5f05762fec16186470e8e1a3c101856118b50aee0dc8bc50102039c0e6805f05460aec6138c8505b602f423e8483090e2d0c62b42c380be3f9a0f7c67301ce06e40e6805f0842304479f8bc71872042c7fd8f370cda067c0d1875703de2df43218073058600f45fe44218ce61084608501d9fb61ac2210c1f10372039c0e680d701aa033c02f860b0c12181c5e38c4f0d3e02040859021033e071c80e81fd07a21a3c34890110e8e1cd4614862f0c8e19c432f82db029e02f426c902d00e6005c20883d7084140b601e827517f940860dc8bc701021a7c07381cd0186032402f81ef18da408401b8039007a00fc5be8bfd18c6029c05482c3054e11a461c8c6905ae11e47a5467381ce06e40e680c30192017c1d8866706a60e9c3398bc7010240740f7869f18da408401b8039007a00fc5be8bfd18c602a41618469187231a416b847900f3318403c502183722f1c085808101ce073406b80cf0192017c30280730c861d5c313866d002e053c1eb84d908aa31a41ee84218842319a34fc0d50192086c111869e83df07c40a481b903de31b42179021205713ac633501d83720d4c1d38bc70216039c0e6805f033e40740ff868f0e8e191c3388ffd029e1364636902181ae033c217843118ce318c1ef8420a03b07c40dc8353074e2f1c085814903de073402f86050abe154c26c814f0cda1d5c3218ffd09d6319c2178c6c9ffb039c7ecc05f00f11fb626c855f0aa519ce1d8866706a60e9c608466781ce06e40e6805f0fda301c5df80811ff619b433987570e6a190c32f8667017a3f645f98fe7807a01c27ecc0e70186032402f8071006e00e45ba82c3014e302c15f8b9a982b00e47fe46679fb2199a603cc0701ce06e40e680d701aa1a8416f85b317a9301e0e68f3f182a039c02f8ffb0cda1d5c3218c071fce2de279fc0e705ae1a82603c05f039a3fec33687570c86039c06b80d51e7e1a8403882df007a16cc6034ffd83460242603cc350546301a79fc1cd01ce0b6c35047ed8fda182c30481f10372071c60ac05f039a30547fd866d0eae190c07381cd01ae035402f86a100e20b5c16d82df007a2fdc80885b31869305607381b9039a035435082d705b62f0c8088bc08fdb182c30481f10372071c0cf80e7039a035c064805f0c0a2efc040810b1ff619b433887570e8e190c33e818d0fda306c762845108d2306460f8c15085e3ff23f6c50b0ccf30840f68c10837307940dc8c110cce076c0f38f5101ae0354802901d0fda3cfc81047ed8c1218142e886070bae020c0428bdb185a3f9476284df09f615b461885610fd9408680281e5185207947fc9020a053017c79a502785aa30e2810c1e5039a035c06a805f2042408c05e86b385ba1aca812c56109be281a811c05f11cd40860ed901f81ce03ac5f6501d83ce07946374fd98c0a3f6279fc48b0b663cfa80dc42d08313e662b084a69f03035c06a85b2917b03540648f5304a63e645ed46a180be3e0439086a104a6004400388bc9f03017c32586751f0140662458f3e97af2f6c1518bd6837306e4333c1e50ccd239e4738658a02f40445b650098c0a120c2438bb11d8a2eba0dcc1db03ca0354064805f0c0a3fe45f180e700e2190c32287570eb219643368651037202d416b82db187230a434c9011054a0a9c5be802f0122067c0cd41b983ca076c5f180e703ce31bc0e6805f0c0a06e45c98103029e137c6338ec518d2021424180bc837307940ed8be301ce079c63781cd00be06e45be807f201202f280ac2e520053d767bc867c9e73005c05e8f5d0c551aa639086a897ef2fdc612808b1e710a8e11382a28dbf1d1c36f5013844e0b32375c6cf0dd5404604382bd05413eb67d680bca00f196c05e4ea3817a129c7518658824b00ec02f80e7034201cc5b08124a00b022c1744b7b977a0ee215dc19f03460b0c5bd42a381160aec151500180be037c04880731fff3f6c3294ffb821605327e2c4af0a72143a7e1c53916493ece0f282e507553ea617082a49f373d442ec85d102f23fc41b746c98eb61b2279bc05f01ce07440fe814d1ef21a3a625c7070d9e195a161c08701ee0b0c7d94c239eb62f0a5dec6c50da90ba611682e905492be605e87c3984601ca31ec63d0e1d1d3676585648e330efc1d3470b8ec21b463ad87188d8f3de435346c58e9e1d32357c66101791a8e5e386679ea22e9a316cba505fb3d445e2428d8eb61c2a135c32706810666302828d04d60bf431686671ea230e45d380610d462f8c07681d10332035406b81e718de1abc61482a5189600cc608845505ae31a404284831f0d1abe35786b38b6631c2357c48b0d8d06667a88ba70d462f8c0e88061187218b430586090c0a06740cc802f006204340e586b318521abc3628c710d8e11dc242845518d11b1e16a80831f791b165f18ba70c12174430385d70b66125c24a8c6d18de15b463384fb0ac2137c57c46af987230a416a808301da18b430280d908aa31a435782f11822) (ReplayFast.packedGroup 6 0xa9c762901903ae020402f8607017a19643ab864f0b6130d60b18c70980b18141908ec5030a40640eb808100be30d46048c2905be30145c18fa518f130160c28c3518120b7c5f88321011a181406c845108aa115c1eb8c0498f319c406a83af06a62e1c5cf835f184d30167b78c30970703a406f80eb1862311c8088b828b6316ec80885b10ebb00e404a45b197062dd45bf842f0b0a1d722b8c5850b61126605e86610e421cdc2d843218a160c847fb8c688643142c64480eb030a323c80c81d70102035402f8321093230b416e80bd0cba1d1c338869d180a31a41d783530ae1287e2b08a1e980b0b7406a8c1b18d20ebc1a988e68933017c04582e9054a306c012803304360b7c45e84231f710c862858c8901d60614647901903ae020406a805f0932102c1908c2d05ba02f432e87470d3a2fec1d7835311ce306c1ae8c5691cf017c7a94321819a06142858c8f2032075c040805f05d20a9460d822705be300405e803d11cd0616190818509223e542d9418586423e540c285b2831311e402f83dd03110a6602f8189885e10620c2c321191a324c06680c7092a320c1ee842f18de061461981891f423d3a0c4c0d5075610bc1908c8d01d60624040805f05320b546248b85877e317a14cc479053115c61b28ffb1909061606a83af06a60eac64980eb0102017c17482a51842086c1138c05007a01d432187570c4e005c0c28570853302f432c865b0eae1d6437e86a50946115c21d845908ba0a6463c8b8517af0a9c7d54a0781d2037c5bc432186420bcc16980d90196142c3028bfb18d231b4228845508ae0f5c7b743c1885a1d72190c3210b6506f618683bf03790c860c483210a16075c04080d50c12174430385d708ee12542488c7d18d23e4c64483af09f632145eb80eb06a6042c26f853d1fae281c16a856d1eb6310a190c50b03ae16cc04080d5019a11dc2488c69191230b41d580eb05d20a8460d8635061e310a0c4c18303120c847b083c11f2b0bcc63743c1976e035463783af07560d4c1d88f3717de0f0462f4f61810218147f1808d0922114422a845707ae3e5416982f318da3d845fd4f959f2a3f8e28583210312060c06a8c8518d20bcc1d783ab06a60ec479b8be90782315a190c32118de0bcc7d0c35f18bd15c6649808108f215c461982db1fc515c664984790102022c1508635061e3122190c0691f422fec17980d507560d7c28586090c0a3e4c046849108a2115406d83e1064215c423a4fa18a1618147c9808d0922114422a845707ae3e8416982f31ede31b27d0c50b1f263e5624885b29f2731a4179835f18ad3e1604582ed054a00cc302849108a93dbe0408f6181d610bc7b047c3817a00f43e14f5f801201ca79ecb95184d3a8e8028c268cc7198c05e4c85976e142c5d846b38d6630568028c28980f181479e4bfb8c0a319c6378ec50a1631a25f8cfe50a1630ca333cc2905ba31c206ac0d504da199a5eec05f029d00de02f803700e92f5e2eb85370ba2102c27d8605142e28342858bd589be2ec237cc1990df22f525dcc59508852eae2b08ea2973b2e5462f4b899fb61c023aec05f1f411ab626f8fd68ccf3e047c441b98cb202f20b5d0271851035606b80d50b6605ac0f481b9084331c416f8c10837305ac0f48c7102d607a421081b918dd07be7c28c8c837307bc0b5875d0cce06e424581cd00be020405e86590eae1ab40f480d5019230a461c82a116df0a9c17f41b982d607a40dc8bc68ccf05ac0f481b90cce2f1a3aec48b03de06e40e680d70192017c3028b8903322efc5b78f4917821be405e85951d8a115432e875d179a0f5c1f0874717921b9480d4b6f8372073406b80d5019e032402f82a5202200cc10d8b6f00fe22f42c2842317992e2624581ef02d607740e6805f010202f432c87570c86199c5c482c317ad2e2624581ef039a017c04080bd0cce19643ab864f02d607a404080d5019230a41509011054e30545be466783de199a34fc5852035199e06480d70c0a05ac0f481dd0916073402f8081017a196c3ac86a50dea199c22a83d71d8a19743a386e50d3e2f645f68be7085e3e4a34fc16b0192181406b81e90916073402f8081017a196c3ac86a50dea199c22884571d8a19643ab86fd0d3d2d0e2c28c1e8d3f31b46338561085e1282333c0810916304434f8c690a160aee2ca866683df05ac0ee901e82d710840f781b9039a0354064805f172e2e745db8081057640240b58b9f054a00cc7c08bb905be2d0c45e80e901be405c5d04b4381ae033c2c28423175d22f67af825482d707bc06b80d502d616cc5dc416b83de2e7416d8421176e402415d81b9172e02040e680d500be05ac5d8850b0b2a2e9c7dd8b9901ce02f432d87590d4a1bd4333c2970b4211020b5c2bb03722e5c04081cd01ae032402f86051d8a11545d783d707c216145d5803f085a106437186e50eb21d1c315865d002e02f408280e717122e640b58ba4884307bc0f581ed174d0aee06a80c90436088c1528b9e83df199c0f782bb029203545a18421117a2f747c08c7097bb313c0dc8bc7010207342458bdd050630e25eec2df00be03a47ea466781aa05240f781b91f762eec33380d701aa2f841df8bdd0b662fc25eec5a31f1122f60f781490372035445e8bc71f762eea5a1c1e103da2f8a45ec1ef0762199c5f18175189d)) (q (ReplayFast.packedGroup 6 0x17c3028259001207bc6378c6703ae01b47628c691456108461a80bd0cb61d6437a8a0d07ae108a0f7c60508fa11e40f742bb8632036a004c2590122020402f8605019a036423b8c6f18ce075c762849518d2108461a80bd0cb2196c3ab87590c9e1a9437a8a0d0012005419082bb18510c8619082a116fa0a9c22e8094941b2ee421f8c2908ba0c845be49f388ae128a35ac40b082e106c1eb83dd14523ee46474259885e11ec048808100be18146378c1103ae16dc61a84210b0a02f458c86590cba1d5c3a386fd0dca129c29f841a830b017c50640918b621ad412c8605030a03540488b728d6b02445b883c11f1202440c2860501aa157412c8b71078230d423f900509b2020417189f3075e3d6c1a983650cc213ac6158baf05ba1ad25b8c18501aa02445b889f31f1218142ae85d90ba20b941d583af077e13bc1b84b75817a3dd40a74b7181222d0c4f9c259030a181406a80912056157212cc2591f1227cc0488c6d16870bcc2d94a1f817a196432e87570e8e190c3728a0d9ebe105a4f9c2590c0a061406a80910ab2157c2ae84d91f12112e217847b00be16cc1798187082e0f5c1ee8a2918d109662258259141919860bd81cf1f8e2f8c2b8c365075d096622582e301aa18140c280910ab22dfc802855d09b2020423d85b3186a09646348c2d1eb60ebc16e8be906a60d940e786b51761096602f8091030a181406a855d09b215642af842f08f60962225c091030a020402f8a2b186a122422589f30cc21b943a3865d017a073c50f857117c5287e7ad8c6c8cc31224205860501aa157426c805f0cc20f5c1ee8a291f72287c20d4a298c0a27de046845493e70b7c60f46618912181406a855d09b2017c5a1841c889702445158c35091218140c280d50ab2157c2ae84d90102017c2178661089627cc2c289f718220b747ad80bd039e2f624f9c05f0122061430280d50aba13642ac855f145630d421789f293ef102c3028fb90b0a023422a8c0900663ea24f9c489030e106a225c4890816181432c865d0eae1d1c37e86e50942105c20d845707ae112c7dc4661885e02445158c35091218140c280d50ab2157c2ae84d900be09661ee8417030f1b843ab86fd094d02460c284971f12035406c818509262e0c0c284971f12035406c809118da0eac1df8c5a8123061424b86070b7609b40c28091091e036406a818704b231a41d583bf18ad09660c28497186a036406a8595145216143304187830a125c61a809105ba123c23b80d90102035402f8187017a19743a386e50d3a30141118585031209645f88c688123061424b8607012216ea31cc2d905be302a048c091200a3cf46144091830a125c61a848f08ee0364066808101aa017c5ba89f713e602441908c2918123d6c16f8b9d1fd618e2048cb7d01223d6c0e78b7093e71824047845d08e227ca4fbcc2d18d23cbc15049f393ea27dc2d289f296eb061423b80d9010203540c3818317f60604048832118520eac1df8c268123061424b8c35091e11dc5bb809116e92fee0c28497186a123c23b8c2d1836024616f8090830300e41ee845d0126194c32887470eb21b9437f818097db0f046034be7886212825bfc08d0c0a11541f0802708a20b8c06d80f71d512dce2ae84eb1901287e2178c888fdb157c25343c185e216ca0c0c05f0c0a10bc20b87ed09410246045808100be02f40c280d505c20a8c19082a1054a0a9c10d80910782060463e43c18c0a124c275855c8303196c3ac862b0cb21d5c327808100be2ffc5bf803d07810246040805f017a196c3ac862b0cb21d5c3278181007a287c60d8b7507ba024250fc05f143d060632d87590c5619643ab864f0102017c6008b7307ba00e4048c18101212e762c2818918612e1617685b294570b9c2d94439992e10e416e84890102017c1118a1f8b0a22f2190c2e120210616190818518dd10e66108b9d1f1106160c283211f1203541728b8507550f063ae8091087206060c08016864306141e08320941b31b434fcb9518b50f061368f8886430f0419080e901d631b41728c468643061419083c1011a181406c845507c20f5c169901903ae020402f80bd0cba1d1c3728ff5030a30d402f8bfb18221a7c63143c1878216c607380e901d631b462385719eb62fb21e0c1851f12061480c808103ae0f0461a82dd00be02f432e87470d3a1b9432c87570dfa18141908ec50c12181c50685b10ae228ac6388c671eb62f9c2b68a1e98e310bc2c28f9918223d6c5ec45718102075c16e805f017a060c2b88c048b63181476280d50b622e0e63383ab077e3152506cb83190115c632c87570d1603542b88c67141a3d6c2b08be6980b0354330cc1118e20eaa2b8c6610e421cdc16e857097e30d4c1d74b8385ba035402f8c1f18da088c2c283af06a60962506cc6707563d6c1d8820117cd16c602f842f011a18142a2853d082e12841eb845708a50f0630283211d8a061480c81d7010203542e885d7186a0f048028bf118520bbc1d783ab1f122e0c1a9836507623d6c5cf84fb17b6042c26f8f371fae060c50585a914190f060c28c350642023480c81d70102181460285b101b20b4c17582e108aa2fec6088c3907c2161407483c118c516c66028185186a0c8406a8b830b62108416c82df0756302c638c3bf181d16c6302808d054a00cc22984570542) (ReplayFast.packedGroup 6 0x3e2401b82e308ee2d0a01bc009006e3e22048c05f03dd00de1718091006e035417983af05d20b5420d83530102307c1b283c1176a05f40c0810b03aa1ab220dc09105d20b5406a82e3062b0bcc1d7835307560ec402f862885d30b8c1798091006e03541d7835307560ec402f8c3101160ba447482a5183e0a9c10d82d71ed50c16002807180be01c2171c03718d9024601b8009188d00de302803708ee11ec23f8479180e2d0c0488ec518d1024623d8c66806f002430385bb006e035404882f3075e0b8c1e0835d08350b8e004818f1686035417983af06a6020402f8497092a306464182d703ae18d405e8f731855063e61f84951685024601b8091060a0f02048c03701aa1814182809103aa1a946338f8b174d024601b82e3060a0244040805f0c0a319c6088ec5170a0b5c6348c29017a196c3ac85b30cf61bd406580c51f0e0a9c15582a916fa2ff402880ab014e115c0cf84410522063a182c49518cd00de00486070b7600dc5a1803701aa181418286a50aba156426c855f08950c1621780090102017c182902700f10c1601b8b8518510b8e0048c38806f002430385bb006e036406a849705c61a942b88f4e85c7124424b8037200a0364217840b0012024406a805f0c0a17442eb82e307560ebc1d8835306ba0d9427d8315060a0b542108af105262812182c42f0012020402f80bd0cba1d1c3728671142e108462f830517a9108662484df17410c562058c33185a2e7c1ee8b8709be19dc375841685c7124424b842f0012020402f8315204e02f432c87570dfa129c637865d0e8e1b94217809100be181463483dd05c6105a18acc15006d0b8e29f8a92806f002430380370b7509a62108639062900de06c800901aa017c24b8037016e075c3528c2118920eac1d783b106a607bc3148c3283df036406682a50542086c1538f6a806f125c06c80090102035402f8037075e0d4c0f78c2118920b5c05e8f7304d107be00481ef05160b8c1afcb9b05b6302a171c1ef01aa036401b83af06a60eac1d88491085e0024040805f017a19743a386e50d3a0b8c18288e718350c16040805f017a19743a386e50cb61d6437a86590eae1bf4217809107ba110c20b84d91fde0a44253855f141d0b8e06c805f18860f7420b8c3709be0d7c5d041ef81b2035401b83ab07621244066842f0012020402f81ef054a0a8410d8227054e09a417182d717e600f403a86470e8e1ac418242e381b20024040805f18862fdc1ee803d00ea190c3ab86e10c4e105c00b84df020a2e840b08b8c84d3036406680d507560ec40f782a1054e017c05e865d0e8e1a747a580d501b20ebc1a980cd1f1e302a0f7c05f184a302416b8fd4806f0364066842f0012020402f803718520a941138c1118722ff416b87c2806f124406380cd085e0024040805f204e02f432c87570dfa128c22b8c691872117422c8f8716fa2f5c631400981aa0024171803708ee07bc2d99019186a12143028c9319122dfc2ac41ef88ee11ec23f847917d905f624a8c80806f00dc004869f02f9060624b8c9282fb31b401bc00905c601ac048808101aa181401b81ef03aa19847ad80fd0d4a2e9c06d855d09f2021c04687bf18ce2df4634817d030107be0f7800901aa0b8c1d7836506a62e5401b900508720f0461a41ef8102017c01b800905c607bc35980bd0cb61d6437a90050122181435a803704d107be01b8009200a024404080d500be18140f782690cce02f432d87590dea30a461a8c6f15da15645bf8c6884d30f0400441ef885e00dc00482e3200a01ac048808101aa017c304860503de2f8c07e80db010e02345be847118d211743ef41ef8a6e07bc5d5403780120b8c80280d504d23d6c1d78b950cc20d4c1b280370836058c21cc08100be309c16e80bd0cba1d1c3388ffb1749106e24a8c54806f09a400480d505c60ebc1b2835307560ec47ad8661172a4014048808100be1814217803702c6106c21c848f141a0b7405e86590cb619743ab87590e8e1a2c37a86e50ce2285c26c85530abe2bb41018be895db0f745dc4a17882e004c1ee8155176128360048b951d4510e621c8c32883710bc20580910102017c2e885d70a6e283427d82dd017a19743a386e51eee181420d403784d200245ca849718be175c134800901aa0b8c1d783650ba2102c24b84fb1eb6181c304856d0cc24014048808100be18145068037017a283c1498b1d161e14fc5784a0f8c0a285c507853f140900de24882690012035417183af06ca3d6c330805f0cba1d1c33880371762042c515c4df029d00de32e87470dca196c3ac86f50cb21d5c321842f04d2002406a82e3075e0d941d580c7019a0244040805f07ba105c21f84df08ae117401b8b6d062e02aa506c5d70ba2102c27d86070c1215b43028bdb173e158426f8aec8d6b30a46338c351d8a31a42ca845b0881106e578841b0b4a2bd2352c1d718dd07be304860703e215842b681ee84d3313c134800883df18145078b0f052630a2004c00905ca0354807418981aa0b941d583bf1eb62f820c3c2db1ea50026636800908ee11ec23f84791456301a004cc110012035430281890aba156451584d90abe40ac217818703dd062604880810926125c2478c67186a31a42c283dd03122834228c6e306431d6437a4259811a11420f7c05f085e1ad2004c0910102)))) (q (q (q (ReplayFast.packedGroup 6 0x6560448194833702240cd44298c0a1482212c06d0849109e036842688430f9c75a441b80122d92203c00916b90f4e0048b58879b00245a643c180122d221afc009168d0d560048b3e862b002459d42fd80122d020c5c081020a06840c542e98c8e1d1c358830285cf03a47e040af815e11f42b086590eae0b8e37e84a4851f01b421442698ab2156c25d851e84ab0f4c30883cc833b02f40ce831d074d077636786fa833b02f417285d10bb206741b881e9201d06767df80bc831f1d5c33c4189820605320c0c00916a105ae0ee80da82c700cc20340d582ae046205ecc4f00120a1c5aa40b580c60952057c0f108fa02f2048c65f017901d67d68094801303540b5807500120bbc1d583af07620d4c1b28091015e3d6c7e38189091e106a057c09108420022048c16b0012035417783af06ba0eac802860b0c0e024405783d51eaa32540c7800902d602bc7c480d501220224177806b1e760eac303860b075e0d741ea821101b6125c1b280751742076462440af812205ac00480d505de0ebc1b2835307560ec48028f5b08360a3c0c4849702c502460b5800901aa0bbc1d78365200a01d47ac83c105d100260b580d50c0a02d404680091ea20674018845501b2123c1d583af1f760ec41a98188801302d4046818100ea02bc05b816b001203543028bbf178609a45e082eb07560ebc15283b106a600cc048845484d306040048bc3177e3e2403a80af016e05ac06a8314816b02d40c082691f110b8639a866a851f01d400481991fd616547f6426982d603547a882f307560ebc7dd83b106a606240dec49716850626302808901aa06740808f3b033e3d4403a81891e6e07645f741899732074c5db40b5830201d405780b702d6002406a805f177e2f0c05a808b11d20bac15282a707560ebc10d8b66816b002403a80af016e05ac06a82e9062a2f0203ac0b50b6201d4210816b016a16c403a80d505de0ebc1b2835307560ec4802808d0c0a3d6c0c48f3b033a0d7c20d819f0202124417382dd02c5062606a816b0b620b8c03ac0b5011a0354302818100ea0674018845501b211dc248826905f901d605a818100122efc5e182d700ea3e2205ac5b102d60b8406a82ef075e0d941ae83ab200a182c3038189037a3cec7f8819f06aa3e241ea8f55192a02d40c7cf83016102d605a816b001206645c68c2516f2063c623803b051e10bc8004355837a03540b583af00de3d6c7cd41bd82d603541d5800903320ba45e082d505260a3c5e18f5b06aa06f418b878a86ab2f445dd8b970c12174430385d7092e12545e984fb0ada40945e6418982d60b8406a82ef075e0d741d5806b00be182c302860706aa022479d819d02020d7c1ea821101b611dc21c80bd010602140c4443982d6035417783af06a6017c32e87470ce205340b580d505de0ebc1ae80090c590d7e302808901aa06740808f3b033e05ac7f882ef075e0d941a983ab07624014035805f1eb6106c17380c708ee020c7a080bd171600ec811435582d60b8406a82e385de0ebc1ae800917890b860b585d90ba20b841aa8f5105c63ecc80a83bf06e10d5607480e702d600246118bba85c305ac06a86050bb2174417082d307560ebc1d8835306aa02247a88f3b033a3eec1b8819f005e04041df82a506be0b9a1aac16b01aa0b4c1d58009177e0b5c1aa8bc285c306047c482e108ee2d0c0b542e182d60b847fb82fd8c0a022406a819d020200bc79d819f1ea205ac02f83ab075e3eec15283b106a60b9c04180bd0cb219743ab87470d1619c40fe814d17310b860c0800917862f3c5df82e108f22f42170c009179e02140b580d500be02f431a865d05d22f043a382f30d3a3ed41d7418182d6002406a85d90ba20b941d583af077e0bf41b8416b8012035402f860505c22f1c35180891ea20674171802f006204040b58c691d8a11542298c6701b211dc248848f08ae0604152866718de020c0ec8439017905ae00486a3178e0b841718ff9033202142208c11200a30a40b58595186a110c81481d918de0f0624b83c0888711dc1e04441810a00243518bc70c0a022406a819d021a2e4c79d819f05c20b8c7fc8fc10c8a1d64328844103a22f8c6368f5516fa1174049444185c230e400486a3178e181404480d5033a04345c982e31f82190c3ab866d0cb20b5c042810100be02f40a78477090613642ae8c6e884310847c4443980be196432e87570e8e1bf43388439176a28ac6494439885e128a210c491078101d63028ec50012035402f84911f0a28a401883e11e662f245e18bcd1e9200fc21680e900ea190c3ab8659017a11ec5e842e381aa039c0748f8d140d0b86004819901aa017c30282e3178e1a8c61a8089033a3fe401882e101060b742ca8c691d8a11546338477091e16c46368c6f085e076457c42e183020b84614441b8c161824302841a85d3002437c42e7973e3cdc5ed42e38012035430586090c0a0b9c2d88bc718da022479d819d0046043417480090d462f1c7fc805f08ee124424b849518d231bc63383dd05c5106e0448f3b033a008c08682e981b603dc07e81ca85c710bc26f8073082e07be7b286428303002406a8605178e30a404481808313002406a8605179e30b40c0cf91033900de05e8f090cb1002600480e901d6311c01b800901ce06220bec30b01b500de33980098012) (ReplayFast.packedGroup 6 0x163e1c487870ee61e4419585ed0b1d1e366c68d89034635322c7c08d011618043a58c310f1a1e5c39f87a50b1e164472a4797811a022425484ad140e1e5a3b9c7730f0d1e4e3a586b904d51dce619808701121e4c3b98397027207223c9c80f0f2e060c748874b0da2140c27f87991f8a1e4a619c5310f1a30c62cc87a498530e5c043808918511f1e2cd87c689333d341a04485890a1262616c74b0d724032615c08d010e11c2614c52f0426071a612c4ad0995203e04680890a4a203a611c6bd0cb23c1a610c4cb0682307e32f8710901f12d4221479d901e166c3ce4c198bda306260dced90ec518fe31f835898330d64300863f8c7e1d525b2c5e316c9305629e850e982312ec2214c0b807201cc7ff867a8cf319e43b14c09872a2e722dec05301550ae62de85c309c108d635c82b9068908ce11982350bbd301e36887250ac9301604182d50d5d30062b5855a97ff018c10e851897fb0f7c2114bfb82162dd25fbc44f13ee2fce2938b9297df021424181b897db03dc15e80aa97d307940ca4be783be036a5f1c0fd17c3078406d4bdd892a109a5edce131cba39ac0ef82e507860e925ecc3b50da61b5435c86c51d1d2f5e5878e9083df07bc20b470b8e16143a5eac0f51aad2f4e01c845d01251aae285843e8c5f18bc35546558cfe19540494bd180e62f3e5c484a2979b022c17580da9793040c0858d40978f146c3224bc3807601c25bac06116e92f0602c8034977f13cc5ddc1e3022605725dcc4eb176f124c2134bb583a23dec0a94bb186660e6c1a54baf83ca0bac1d244fd89fa10025d3ced50da92e9629a80a503952e7e2558b9e974314fc80585650cba1d925cfd00b09961c343b14b9d861e0f525cdc13706952e661238348972f04fc1c2834a972b14ac30c4b938976114a5c6c10d0329102605282d087ff0ffc01084089717014c5c3c46907c210025c1c53d0ac92dfe2e184c896fb12d421c4b79870a0d425bbc15916e717ec27d4b718bf60dba5b6c53f0ac92d9e192835896cb0e4c30c4b5d86660d325acc6cb1daa09aa5aac5fb02b20dba5a8c53708a52d363108618969312b438dcef50e35230e31188c2968f0bac1d543f987f216c437f4b418e4a1c9c14686c5099616fc3004b3f967e0d020a0c14108712cfe2e0860096773c6c26442bb86120aea58cc601161f2ef41da46839fa61a0a57ac32707212bc6113829e95db0c3c1e74a938d9628ae36286008a2312b42884a1785d6400a374c0630dd23e7c7b1800d9f46003405a4a0f810a12140dc4a0d810e03d406d4a078a4e110a502c0530151239e12c89f707c23aa245ecf430c9d1f7e01f842d0f8710640f7c1ef00e51efe02580a88ebf153c25d84408ebb078c08981948eb7045c0ca475981ca011423180948eaf3e7433a474f877e0eaa3a3c5790bbd1d16299861887d30fac1f485de8c4f14b4237423f847e189c33a43a9843a0b0c1d482528e870ccc1a4474188fa06e239ec06903d2036a1e3c3c70c311cee01c843108c601cc39ccfff01251cde326862b094d1cce3998f968ddf0b6c111808300c63e8c7f086ee82d701a40b5473581be00e4038473185ba3e8a397c5310c311cae0f687228e530f6420b468d83fe024c7db868c8e470bcc75847218cd2194a38fcfdd03fd1c56193838a8e1f118c0494017829e3aec00b470787be100237dc0330805055626f81548df306e47a246f5829e3d740c646f387be0a3a378c3531fad1bbe12986ed86a60e92372cfdb00e51b860dc82e28dbb06fc05346db85e60eb2290c65b0a411b661d883a48d9f3f6c7ec46cd9fb601c2361c3df08091afe3d5807086e70b541b943e587ca0f8c2ef46b585aa0aa41b9c21f1efa0a5a1b5c36b0baa0dca057c0f1015d1ace0eb8f1e80eb01fc03a46ad80c622f2352c2df1fd118de03286368d470f9c75c469f82763a8234ec0eb17cd1a5e23e8f98824b0414092469180fe40020c4c1d103111a260e88bdc8d0b074479f429988f60a6233dc07f0eb9155e004855680ef017c03b407380be01ca129c06304a5025603f8094852f020c14b418d8102063220cc0650831105e0328416883b019420e425780c6095a0aac06102a9053e030814e82a301840a8415380c2054a0a6c061029910fe042843e812701fc049409780fe025a33cc74f0e8119ce3a786ec8ce31d3c361466d8eb61a1228ec7470a3919a63a3866883731d5c0dc45198eae1462335c7570de5199e36d86d88cc31b6c366465f8db61afa32ec72b0e51196e39587148cb31cac38746518e561bc2323c72b0d1118e639d87308c6b1cec377451f8ebe147a319c75f0e5d18be36787388c5b1b3c391462b8d9e1c1a314c7210e6d189e39086968c131cd438f45c98e6a1a4228dc7590a3516c63ac86dc8ae31d142e445218e86172228fc73d0b91005e31980168a3b18bc00b451b8c56005a28cc627002d13e617582a4830f018c0c344d7821601847a3418b839e062a22ac08b1d9d0a76045829c889b023422640ad810e02b2055c08701550d362f1834c869f178c1a7444f811a113a12fc06b04bd0a9604582a4853f022c14f42a181160a82229c6050a35112e302851c8887181428f44418c0a1462211c06d08450576034815c8153021c05440a7810e029a21cc5e109ad0d2e2f1834a86a3178c1a843498bc60d220cbc089032d)) (q (ReplayFast.packedGroup 6 0x140c65e840518cd1c9e0338c6f197d0b86033855f03fa0b843938cbc98e31b9c7cf8ebb1f46002c0a747278abe1c9a507c1711a35201e13e8cf68e4f07f4170867380ce19ca328c6510ea519ce0b88d1e85c319cc0b882e08d631ae41a2467385c207f43588a0f18e2201c2b187270ce615fc2194a0f80da283a358c2e103fa1ac43c0c27d1b291ac65e1806b1b3600f416b86db0d6231c41c187808d630ec407482a705f61b3435846db80d6366c16b80e9043a01a46c380cf02ea364434282c306a6190c6d48f690db602d42c28db897870a0c6cf42e183fa368c1708bc298e33b343014bc38a0a135403681fd102339e43ffc42d1ce50b860fe8027003213fc170842d080a39ca170c06d1cf107f60368067004e00641e481fd1a36318c1708da10937135420242e183fa01b41e480671a36318c73d80691b9e126c24e849f019e046c01d810305c2190c322864b1e863edc14a8f6d1cd620446bc8bc302f21ffc0d9819f1be2049c0ea84c5029e13642824bc380d201b46e78067023601ac71e80c100ba006472e82d705fe0a9c05580a708d239dc04281b903aa05e40d98df09023019c0368d1b0076033c01280930cf6067c0d382a71c260a743ff8e5305563972170c06700da2f0c68d41fd879201b403481fd18e2376a0fec811093e12741e4874f02e214140ba849b01a6033c03682e118ce36cc6c784d10aaa141c63e81fd002600140858d8b0a2e36bc21f86cd0ded07f60368d8f03fa0b0c507c27d1b2507f628381d100d601b46cc80cf00ba190c3248f43031e17240a6818d03fa369c1a98d8b07621b6c28b8db51b5e0b7c5074c7d819e01b4011819f18fa354c0d181951b1531f606780c1004600640548469032a281a170c811093e12741e4874f0a0a13140ba8431019e03040368023003200ec0818c711c423a0c26884d30e423604170819f034202a46ff84690882065a170c06b00da392c01d812705c2192416182e71c6609d47334721834e1c82638c81118dd31560ca8c439886378c0d28d649887069c0d08d6097f7009c00c8402902313643a784310792127c0368069004e00640b884ff080a319c6ea81750076040c70d86bf0d111eb62f3861a8e9f0f24033806d1a6a1eb424d849f01a6033c0b88175197233a43a787d389b2156a3a7c06700da01a466581d1020601ac67f80d1019e2dd416b8d270e9e34423d6c06700da02140408d3319b21e2628b87888ed7029423a4595843a310a1e4c42b085e126c24e849f01a6033c034806700ba0f2430786230b6a16e42ca87ad0ab634846988ccf1a2a1414268817102ea110465f8cef020607443b587d31a7a0b647b847d381a2033c1a987d28ed7019c03f876b08d2329a3d6c7bd0f591f4e1d68c548f931d3430147ad885610bc24d849d00ce346469884ff0f591ef627f87848b2b034c06880cf00d6019c01380250ab2340c69e82df0b0a27dc69c8595054a342a1e4c42b085e126c24e80d3019e019c1e48d191a621eb42ac84b50a4a05c421c43bb8c320eec1d547ad80ce10ac034842f199214140ba817109b2339c63381d10206053c33783210f5a141c37a8cd70a2e34b43ddc3dd087d1eb606980cf0ab11e9e0ea8bfa8f13033c0118f308f0b009c00c84048ef706ec0ca43c9804e006420283c901a6033c03386050ab2106a1e4c4d318e210bc2f0849b093e034403380250c320f241ce829f050609f43bd8785056a0ac468247858f36165c3d047818f4e1eec11e88068ef7019c6798067004a0e74068829f19e21dec3a586030f921e9c14888108ef7019c012839d01a20a7c678839b0d720ab43c2900d0f111dc635c833e8793135426983c90bc218643b8877b0b2e1e023b8c0cf0182086426884d500d601a4033805d004600643b882a7073206543d68c7901520b141608469140e1ef466f8cc119c23344671808305b607547c347bd81a6033c03381a119b613fc2aa47ad80ce32b40fc87d30f5a1ef43c9c7930c051dc606780c100ce008c00c80a7032a31f21e4c5e10c32033c0608067004600641e48395072e029c0ca877118fb31e46568c99034632aa63ccc79193a06946684c79834e068464d47718ee2167c3bd4c71885e019c69084ff18df034c067855a8e43024c390812698db019c03f80850ed6328c2348d1c8edb2dd427f876c98d3318c68d47c3802a001c3e14b658a4e2d92633c06d18ce10bc2188daa98cf01b40338cb9085632da631c42f086239ba62dc6431eca105a62bc42f1cf51f7e1ec87de98ab019c6954c4f9de20ecc624c6670ecd2e961ce8ba496c3049c5b08070988f14a430c41858c921b9c21781848f571eac0a94c4385ae1ab231bc6370169176e0ea8eee846f176c2ee8236987f087461cc2df016930de25086e58dca1c0261ac495084530ce703842f1c1130c606380c50b653086234880387c211323ffc0fd078615ac10c475f8a2e3a7a399c527088e1d7a37ac1d50216068437a45958b2a1cca3f9cb0f0c051f1e3128ebe8b8305642fd87c68b7f16fc2e08c208fe30dec5d847c78976110435184fa8f530e7405282cc8b1f163c043808b061e091c165478b848e0d422c7c58f0f8e1e2a2c7c58f0f52166c40a47a5856635ca3cbc7970fe214fc3f947978a7215143ff4791842e0f523c3c59f0fed1dce29a84708b1f163c2cd859f1005) (ReplayFast.packedGroup 6 0x39f404283dd17fe32b47168e570f0a13142698403024e067c65884708607019c057811b00d205e2095c1d909be053a05cc011085a10bc739401180da194405c801118c639e2008c0af00da02e4328803b1cf203ac63e80b90ca202bc034806d1b9e040c0088e7901d604ac2b58e7b03b211f418181f11e8605341a98bdb00da01ac71e806700ba009417a82d70f9504ae32880b900da02bc0348dcf1cf203ac0358e3d00ce0174012812b1cf6076423e8303076e397416b82e70c861f2e0dc808300fe394c6bc8289057e0a721dbc0b90ca202bc034806d1b9e040c01d80111cf203ac18180cf01820f0c10c819f0f0a13145b0430380da39aa095c0b900da004473c853703fa1fec095806d1cba07c473583c30f960edc5de860282571944057806900da02e46e7803b002239e429b81fd0ff603ac081806b1c7a07c403382f505ae0b9c322864b05120a547b682390f0a13140958bd906052dbe0608027003202a4200819f19951c9e0ec814c817305d4008c06d0022384c05c82831c1902e6057806d0022194406780230172067c62a80af0ca2004403680b9033e01ac70382e70c963db416b80e9018200645b780a6817301b40348dbf020601ac70382e70c8a0a5401d8127098a387c0368027003210c420287e4802302bc328803b00da01ac03480e7188632e465e80b7017207446e28dd91b9210c465982e71baa190c322864d1ed20a543158727098a049c008810704a6306428187fa8e4f009c00c8727080132f632880af01ce00ec036806b00d2333c7248dd91cca040c65e82e6999f194405780e7007632cc38f4ccb898a049a65ccc430ca2039c057803b00da01a46658cb3050632e46e74cb38abe32ca665cc430ca202bc034806d1bb2074408180e7007632f40384cc99e860a54344812709b232fe2628504997b190c32286491e860a542e48689024e07fc26c8cbb898a157c2824c43815e033c0368023033e068462181951bf9310e011819f019e02bc3288431032a310a630c4d30801310e0d0819f01ce01b4060806b00d2017400c8c431bd237c46de8df7015207442348dfb0506021423c8def05ce0b5c6304cb983a21c7a65bc0d1019e0e923bdc0cf00461dea65acfff05cd32ce2b081fc9953069c6544cb18182006415f80a6995b020c111851a99570104654c0e10125283e02081a5024d1e060678023036a0652295c027003214ac507468d834e1a32390c04101c21c82328c06d00ce346c06880cf07020e241d68d268baf17f43288434815f1e04057806d00ce175c68d8d190856347a2ebc0af0f02175a641c06d00ce339c676842b19d1319e2158d009787343c2158d1294530a0c67145d782e2175a3f4c06900ce33242158ccc8baf019c6338cbc8aaf14dc06980cf00da01a403380270046175c2e8860506aa28a479984fb09be155c3f44781978610c43c0806d1cf205c46d8471f8e3e01c263ec64300e13086159809497df18842b64bc380da02bc3c08e6f02e236aa3c0c42f015e01b440880af085a10bc0b88dac8e3b0a0c73144138a9618b433b40af804e00642018cab02e202ba1e5c06900ce074c0ec8cc085c301ac0338d0101de337a057c71d015e0b8403483cb09be361a1e5c71d05c202bc2438cab00d601a45f78d871b3607641e58d5708d236dc1418d9f010a017418243cb88ae104c5e143c787960f1a209c0df007201ac6cd805d08261e025f7c06719791c76057842f1956019c17080691952137c22b848718fa019c641806919520764069805d02ea32b407784a50dfa1c745f781b90a9632ec03f85071842326263eccab015e019c21782e10ac231f2057ccab05c201b46588db1015e15840ba8d8e815f01b40338cb9196e01a46c281d908fa03ac02e8027003202bc65986630c56100c393c457094902be03681751b1e1c9c036853708ae149c0578d5308d2110425a8784815f01b40348d85196e076402e807f015e32d265bc06b00da366416b8cb585063672659c0d300da01fc0428d53184236ba658c171195532be1488e8c8c7b18f43014cab80da019c3c284d5193732cc6d0842f1b45325e2698784860b03a416b81b916ea190c1824c9384461ab2647c2db1f2d283e296840088270b5c10e82b300ea025420986531fc202d20cec067033a0f323fac5ed0db73f2476f4673804e00642f0840485c31b6c17087f5141e19cc0b885030856019c3c28d18833b01ac0ce46738db61fd43394c8d8572161a5f8cfc904d51fe670a842f1c251f9670d842f1c390b8617087fb141e1fe420a85e90fd617f43a5828d17e210b427f87e497e31b6c0b882e10ff61fe42f485fd0e960a3450786db00ce347c2158d1909aa1f9626787e4941f283c3fac6db0fea01b40b88c631021283e36d806d00ce283a3fac6db09aa1e1236dc2e10db601b40338cb91b6232343fd876f086203ac0358d9900ba323c27f87eb17e21fd2647c78518cd323636d806d1b62319c644c02700323216281840497e317ac2fe874b0e921cb438982b909c2160425884b3007a08745e382c28e4f2fec63346db8e4e10bc6d1878107120a0c36d8d9e8e4f0b8403387270a021dbc26c8069195232cc06880cf00ba320c65e847b02ea32b40778bb517e232d2641c06700d632bc16b8283196132062fe851f0e9131f60ba8cac8e4f019c01380190e4e))) (q (q (ReplayFast.packedGroup 6 0x72a1ddc067001a01a40358cc3076e02e40088301199a11ec65982830ff6331416b8bfb08ae1dbc07781f100ba1b843fe83cb1e450ede008800d19120c0603487e9085a10bc6eb42e18a6210e20fec5cd0b9613ea0d9c1b3015102ee25684c8816f3c2c30d407580821a32006c301192e02bc00880b902ea00341e48301016e07f4072808f00fe11ec033828305c210342958ce30176076403a42e1804e00642388400817702bc00880b9001a0c041e480b70a0613fc3a780ba83fb004405780b9001a0c041e480b7078605d4035806703fa0b8466f8c9f1966019c035817519be07440818023076e053c7bc868f19f607fc0cf81a117d2334a1dbc3b700ce01ac33980d301a2033c26c84df1a0633ec2ad8569077507f61808c8906021ef400880af0172003418083c9016e11ec0ba810300ce0f1c6758085017607f424f81d909be2dd416b8a28817702e40ba800d0022019c06980cf0fd6137c05d440d804e006422b8402878f02bc00880b9001a0c041e480b719661fac26f8011015e02e40068301079202dc659865084a307fc0c4c6950c56129205dc55b19dd02de0ba810300d6019c02e802700320f1c03f80411a6e3404676848107ba07440d380e10176115c20084c50a06049c05b86651e86146412881888177010403f810303a2038405d8ca8878f05d40338ced194a103468983c3076e019c33980d1019e0f1c1c083a51a5110360e880671a6e1204042806b1a02040c02e80ed05ae134c2088f7109b2137c1a98d3b1a5231bc2af8203076232da1e4c0d3004e113c1e4851a8177194c7db8f79081e053c05d840d08d9146e1808469001a02e40ba8067004e006428d807f194a32746598c850edd146e180846908ae003405c8175002202bc033869319da338c64e847b01e201d40ec81d519de1e2466840758082019c0358cdf05ae017403a82b30a351a4e180846908ae003405c8175015e040c00880cf00d6019c02e802303a214ac6528c9f194211ec0778cb305ae134c20884df03fe329c0cf8c790d0b145c0cb452b83a200340578103002201ac033805d0082069c0708cab0d1a3edc659840f1a020b5c689451b84fa3372269c1d101da2dd21e1c0d1019e3f4405e43018022003403383c9178602e40ba8c83015e0c041e182d701da0344033802509a6020c1528d0889a7019c697804907b207441e1810300ba103c28d821d100d103e337840f200d0c06008800d0786019c1e48bc305ae02e40ba8c8301da07440578103004610ac65983010762349426981ff033e06845f48cd686030b5c07681d100ce017401282030d2610447b680830602341c69282a70539134e0e8810300ce017434784111ef2020c04081891a0e335c1a98bae816f040c5ba81b909b2199405b44118d1e1a2c7bc81b9081f10440a743c9850602e21e1c06b00ce319c67e430380fe02146b740b7997e049a006c011015e00ec05c8175060602dc07383c3001a01c4217842d00d6391c01d810301a6033c32186451e8619ac14a812b0d122dbc72784d9081a104422b84690aaa3934283843e801b039c216842f00760174006827d00e21c7402e800d085e00ec08186430c8a3d0c14a868916de103423482831cd238ac0428bfe801b0744073810305ce0b5c3218fdb1e863da43448415082200321e1c27d02060f0c073842f01a6033c6b582c30c863d0c09586890fa6360a1e1c0e70076040c0d380710c86332432240b7885a10bc01d810300da01ac02e87e51c120f0c6b3807f01be09f4701821d016e0b0c2068bc687870f0c13e8e02878701ac704803b00ba08745fd84690506388c707808507ba2f1c17340b7843a01fc06f82c30c863d0c7b48bff029e103c05b80b4860710bc216817501a6033c01380230606148c296852b0a5e159c0cb844d1c3a3a1c6fc8e8509be142c37a43038a0610b421783030506009c00c84051cc50c0e1c4850302ea09f4074803b00e2190c7b48f43020601ac181867307850c0e217842d1c8e387471882d706050f0e08180e9007601c43218f43025619147db8f690abe10bc004806d00d6009c00c840108ae0f0c6198e4f03a21c7c6548569034235c430c877b1bd50f0e074842f05ae0f0c65b83530d0a0ea470143c3885e386471783038d12087420a80b481730044057806900ce02e466381031a3e10ac23d8d190792076426f876d1a1a134c03380b9015e01a466381031a3e004423d842b1a320f240ec84df0eda343436e866f052a0c0c3c2806700d2331c08180cf01821314093819f0a0608641e18d168edb019c0348cc700d633e4013801905ae03c45ba876d18da115c20043c9860602e403380110792347a36ec3030172019c0088d1f015e01a4663810302560f26690856b079219463fd8f230ff9134e023827919e911b6020807f0206074465480e10ca6193c7bc851d037209440a642c59ef2053a05cc0b901d200442178e5f0172039c06f8011085e019c0c080c100da00644088c591afa1fe41db85b90c320b1436e43b7804e00642368c60817302bc01d80710c8a02e41db80af002210bc0348dd102060a547db803b019e009c01180190ca210045b784c51afa049c507819f09a51946067802308ae11a46be8093033e0694269c1951be50ede0578011085e01a46e8810300d6390432282950c8600ec02e80270032) (ReplayFast.packedGroup 6 0x644229463f8bce18fc77c4d83807601ca6c0c0c501860eaa3f8c5fb0fe135ce19a8337006934f619c8d7281a301ac0688d3c9ae70cec01a430580c60c126b8c53f15e535be2fd84bf0676177a5a6c52f169935ae2fd8f1c8ee702943b94d6782b20daa1a8c13706a1081610582049acb077c1d54d618a521102616cc2d1df1357620a8e7a9a7b01a406783ab06d52c1e261845291cf17a458344459d5e239c2228eb29a77096c1b84d3988b21b7269bc3df084934d62f38f0c9a67312c2524d31818e1572562c5371589190629b86409a5f16744a748df8b3a237a696c623061a0f52695c3fb087128ae07780369233188c48c4763a01628ac3b14d298486092c01a4d278b2e32f2692c389118533ee2fd8cfa9a3b166c5344d1b9202166c5984d1598961282483c59f0b2e241a640c5ed19011fee2cf87fa8c130244304854a8e1717c425785450e16187a689c0a107853446457859b12fd32e665c8b329a1f05ec0e24d0d87e62aba685cef11dc63222684c3f301752e9e5d383408aab123c2aa4d078a7215921f4c3e9051d3416063855a88370e1c20d4d03891e0962680c4bd0bbd2a2656683ef093a3bb405d45ef8bde2a2267fc48f089d33f61f78ec699f70e0478e4cf78bda3c9c05d4cf59d9a180260ac4ad182923d647a8b1a99e7123c2ad4cf1827210e2677c0c70aa933b60448087039132161f0844e91bb23746424ce78952171c6734ceb892a0a3a674c53f016d339e77f843899c708e47e54ce18bce17b44e548cd8b3e2332577c53d15dd2bee2a2853d15f5337e24e856299bb151457b4cdb8bce17a45654cd98ae632d266bc4ff1601334e2cc89a899a316645584ccf8c7617fa666c5a305ea16ea1dcc2f50771332e2ce894a99931c3c4334cc791e6167c5894abb8b3a2aea662c3f30991330e02c8404998316942f7861a99030c9464048f58b3623d265fc5970b3623c255cc59915711aee0fc86ba997b167c4844cb98b36240a65bc0f5014d32d620a86010ea218e42c345f7864a17dc28f4cb38b3e22c2658ccb11966167c5714cb38b3632c647087fb8b2e238a32dc65d0cb619642f884ab0a7e1fea265c4ab09963b7a654cca9195b165c6564ca99952228211ec23d17b72f6c7484cad8b3e208a655c5971953166c4104301863a0c02653c70f194b327c650c8b10b3e25fa1dcc1f1077105f618f817c993f165c2cd88ae993b168c2dd405180a202b264bc23d19130c9419f48dd8b32166c46e4ac583e22fba46cc8d9158a167c2ce88da958b23fc2d08ac4990b241c2d08acc91b316642cb859b11b1320e02880a898df16646374c7989163e1a637c597155131b617a82c88e1f04842dfc5bf0e1d319e2cc85971579307e60f88a0986730cc5344c618b32165c5634c558b32165c52347fd824216fc3fe4c4392a616644bf4c399df6133261bc59d155530ce2ce8a4a984316745664c1f8b3a21ea604c3f51d8d30061f3848d089d2fee2cb859910f12f6e192863097b30bcc2dd4bc7830621ca3fec7fd0c010eb606b83ac9787159476585fc95df14fc57741418a620ff40a04a2b8bce28aa3eec00d0fb906660c18198977b0bac5dac1e507552bd60bd8af4973702945cbca810c052dee25e803496df2dec3004b618b2e2c5259dc31305a12cde2f9861c840b081406d4a93823605ec0e44a818a6a1d2c1468b3a945315cc2f48c80941f3be476d8714921709ac7878ef89023078c08981968e1f18043a586b9051a1c3a265cc1f0995201e31886028d771aec76f47fd8d621d2a3fdc4c909c210ac2b147f1897e177a3f5c53d1e451fa6593853d16351f9607880368f8312ac3e047d38b2e298a2e5c5cb0c311f2e0908f068f870fcc76347c1824217ac79447bf8f7a229224cc325024212623dec1f917ad1e260ed80da8f0b0c5c180477b8bce2a4a3b7c06117691db66d18d8d0ac236923b5c1f903511d3e2cb8a528e77076c10c472386220b4238fcadb0b2e2b7238ec9750b2e25da387cefb09951bc62cb89368dbb03ac61b46978be63c9203ac0e100e906160758184878f021c1e3469380863082348c0e50e1d1a360f08c008cf7039439d467381de1a5a328c0390d210b9e23c82e68aaf079c342441b87362e6a02ec0f700b90f4e0208ca886bf14d43b543558c463022178c393172d0676178825e81a7037c33d40678c0a23dc0f280bc804f009406882a50046033c7998f4900d2019c1aa82fd021601b41e980270c0a034c4fb840709020674035835f05ae155c20d855d09b2075405e8fbb12161bc41d74637826e1fc22e6c52b0f8110462c284108a5702040418af48a37125c17680da88db124c27586f288ab17741b844118f8618da207c49703da1562206c5f50bd617c459b43cb8bf610921e4c9451502048443943c780ce03cc39143bb81e61efa1dbc4b508a502de2f380b68603188c2dd42e787b6116421f40b9845a1152057c52f073a2d3202ec2bd0033014c05340118b0a30e2006c06900ce003405c8011003201740ba8cc080bb10bc03481751b8100661db8069001a02e400880af00d60eec01d842f0032115c02e8dc71aba0a0c6548cb51b95017600c845701ce10bc03480d3019e01ac02e83011b8e11a41418ddd1b96021424083dd05ae0b9c321866b037210fc0e985070ab2377a00cc0270032100c18043c38a6a)) (q (ReplayFast.packedGroup 6 0x7946a08081039a035c64c80e70fda339616c84f698fb135c6a047ed99ca354c04087a72052136401f87ab8de635420a9c1b9000e31f2012c22d1a9208946a284d9006600ac0128ceb1aa6137c6ac84970e56054c34680fe82bb07a40ae4719829a07440ba8d4282d703f40b544f784da352a27ac26f1a990fa61418d4c875313ac34642ef81e20b4c17782eb1a8e35247508d45191e3b0417f436589d63562147c3651a9d08be16a82fe82a703ec64c803d01fa350c6ab80dd018a07441d48d4702a611e423d84f51aaa354c12f842106a613643d5807082a7037407d8c9901fa350c1d48d4703a200f406380c516d62da41478d53045e097c1a980710c863d0c6a7815306c20d9c26c83e8851f03f46a180fb1932355c06e80c7018610bc0f784df1bfa13646ac864d0c561fb42ad422f81ba03ec64c83a91a8e08bc1188033018e2dac5b484f7051d13d65b58b6908f211ec23e8d551aa6356427a842087530b6c1d483531a9a1b6638c8d4e85f70b5415486d905f53ade26c84df1d6d0d7601782ef06ba097a5d5c47d1755098e6a682631a8909ee13d8d449d9711e46a984211aa92f061f28bc09d7f3ac46a580f1007a01cc3218f651cee356c24b84911ab235541e284df1d73059469f4eb782ba34fa75ac0eb00e50a061408d4c9d6703c42534eb1885e3ab60b98c9885ff0aa417f462f85ba0a5c31785ae86bb0d746a64c938106324a751cd49175e3502750ce851d1f03c416f842f08213a1e23d8d569d0b326413dc27b1a993a0e6a781cd16d62da41de83aa9cfb098c6a64e779a960b64078842f082239be6a38e6984e23532733c1691a9939961438d4c96b32d646e24e63873a0a7272bc39d0132072a5c6c1391719237e2cf88de9c570c4c715478d9abe1e3227bc4f109d2177a27ac4f509ee3caa72aca5510d6048449d4b719a7a2dc26c2c5291b091b9607586e51bc5394e07686b49ca3040c6d74c0b81be302a727c04f028d2e1e02985e1170d378e22c8de284d309a41674e4d9896128a709c0531c25392e1f084049c932dd46388e478026105a38dc4ad0e3614322acc559019a036a2f7c5f10bdd38ce0fc8f168287050c1cd853319d9163e7488edb1d190dde1bb858e84d3006c01582689c07380c778426986260932066c605019a0324046808904d138c6043808b0c220b3a5d3c327174d37be0d181fe86a3091c1a84a07806213045038def088138be1fd844908e538b616780f7015138ae1cc82470591372e6e583b49c4f3ffc0694e23820607640a747718e5a1dc42e285809c43145c7564e1f81d603a46224e1d8b02171419f4e1b81d61a2270cc45d0db9385610b8d249c271784361487181e221c2636ce8d07660a2c63647458bc20e743a24e0f89d6108237dc01f0df537fe07482c2815b013c05647f18fe200d255bc5350a5e14a455b42018ac208026dcc2d501210bee17d82c29b2b17843028db88f5b14f43d6404b809636526afce0f1bfe357a3a1c10d0222114a1bcc3790e85383e0d38d5e882312242084e0d81be01ca703c2ed0549380e62483b49abf358c0d08d5e9bff06946f04dfd807a01ca6fdc10b029d37e6085818c9bef0e5c0e3423384660a7a6f9c48f0a2e200a17dd01d05f50bf603382fc9be30f7424084189bdf079c0ca487185b23f52437c87710e214f44374015801e00543564c7985aa31e21adc3e119fd018e030806306b537ae1ca830f059124661ca83891231058e02c8163049937a610683971a49378e23c84a29bbf01641264bb182862ec230dc5e90b4a186a33cc6790c3d3776247844c84ab08241d182549bb30e4c6ec4ddb8b3e207a1bbc3771e0537661bb87429baf0e5418b862307a12d963028b64983717cc60d8ef09bab03c42514af980be2be21e2c48107ba105a1dec3c5077a18620aac1d902a9372e6e586d2876f14941db4c23984609aa3a6c74d1d2537463a48e952015373e36486d30769138e1c0836a8967040c25984e29b971b246e24dc983063f126e3c1211dbd3716193838c89c312ac27040cf82f62fd2013c027019e008c30c8397032937063a68f189b7f04842674dbd864e147a6dcc5250c3136de19583569b6b02a41684db384660a926d8c39906660d2e1bd834a830b11ec0c2435187360d421e3c1ed078d1a4e0718692862b148c18a43c18a520f02242c085090936be0308f708bb7073c2ed46b381021aca638c06118e136b60e88d8a8d1310c401f807283df06142178ebb0d12004c00281ee8f4f02043d34b9987322e626d5c4af0306143a6d4c12104d5369e02b84009b47140c4d84da185ca2f625d3cba70769367e29e8ef09b3b021c04684729b37022404684428fe334f43f84d9982ae0dc26cac0f30155230e1cb821311850dbe1b8836f04ba0eaa6b8c1ed07553406299813919d9076e0ed8f3095f72bec6b88b1091cf17ec680440d881a239a6c9cc310b750f3616782d106120a9218ac54d172502c61e680b10629364615483b29b1f0aa438a4d8d8c22072a3d2ce510f4a389a583c08d1b190f060c98b0684d309a422540b191d202c415583c08d2301143484d8d87c200d26c5c103029d34c60618d308a131b2439f8509071933ce679844296cf17cc5b34ce589be1e9a3fcc7f919c9361e29484c30326361c6c4ccff0885361e2948d6108a6113c0c98eb69b0b) (ReplayFast.packedGroup 6 0x3f8400384d91fb202d420a84271aa506de6a78e671a7e01a406e8e65193203f46a181d10d4235341a983bf02aa020c0408ea282ab399c69f806901fa350c0e88d5701ba031c7328c9900be06e479a8643000a00fc7ec8b751aa210bc6fe414b844a01a4062825e80f315ac13d406d844a2f02034c0691aa601e4036849302963562036c0691aa609d47348d471a9e00940368bcd1a920b5c0e681550c963db417f8d4d04fa35120aac1551aae01a46a98e651932386c3d5415580f201a46a981551a7e07641b2415580d213cc6a940799aae01e40348d5304ea39a46a382d71cca32640e681551aa200fc2188af9010a1a8c6aa415580d2354c1ef81551a9201a46a9806d004a06dc5e68d4e836f01a46a9842504ea39a46a382d7039a399464c805f00f201a46a9848d1aaa02147c382a701b205546a48b6b16d213a4278823282ab355c03c80691aa609d47348d4705ae399464c81cd00be00940418fa31fb6386c6a883df186a108c6ad80d910e20ec43778d4e820307446a1407980f2356423e8d5680f301a46a984eb1aae3b2c034cd57081609d47348d4705ae399464c81cd004a3a3c080842f08f6356c0aa8d4901160bb406d80691a7e06dc3b48078836f06dc6a741559cd2351c7328c9904ea3a3c6ad840b0202353c179828f036e34fc39e808902a906de1798011004a2dac5b481d503b207446a08d591a86022406d85b50f0218640db8513032d0a3e7348d47010611ec7328c99085e09d416b81cd00f3017c03c4187807e061a13ac3e91a9506762178eb4830f10c4372415385b23e8a080cd531a8e054c6a281011ab63a3c27a415385ae01940ce8477002200947508d5b0922125c6aa8d59010a0f7473e814b0d5e06e47d18f630c863e7c20b8eb706a61254742414b83a6076475c8d4282030b5c17a84911aaa125c6ac8e7d010a067423b8e65193200f475f8af903a6350a011c3df186900565f4829d1cc60b42008c0310b2a354c0088d41002a11dc24384810d1a356200acd5702a61074147814b1cce34fc0118101002a350c0e88b74802b0a3c2ca8d5302e63ac464c80150dd619347ec40158b2a354c75880151ab609d46ac81731932399c69f802300c2052c0a9828f083a287c24b80111a8200c41e284171aaa0f6428b844d1aa2119c74140159aae16546a9835d1a8e1614147814b1cce34fc011801503a2350c0b9841082a70d746a385951aa6054c6ad85851a9e0b946a582ef1aad052e14785951aa6399c69f84d906ba351c13a8d5900223504080818703a2052c6a181730ad613dc64c827b1ab635542c283dd1aae0a643738ebb0e3235320c3c6d91cce34fc0c383531a9e16546a9806100463e8c7ed86e906ba351c0088d411cce34fc0308023005e324c3568d49043a0a745d78d4505460a9c1d88f4b1a951ba620a8fd909e9061e7338d3f004604040c3841d1b5d1b6613a8d590022350401880851aaa095e2478256830f09d46ac80111a8200c406c8187010a1a366aa82578a2e27da0c3c35d1a8e399c69f806100463e8c7f082571ab60bb40c38d4884af16546a980230b0a095a1aec35d1a9d13de24b868c84f7123c710427584f6351c13a81cd09ed09d60088d411a9e1b641a98a171a92020c13a46d984f6351c7338d3f03b216546a984df004604041478fd7010640146a4427b851e09ea20ec02f01060a946a4427b9cce34fc0ec85951aa6137c011802f002a16146ad82750106381c6a442759cce34fc01181d90b2a354c26f810116e900563748015083900460088e671a7e075404085951aa6008c080828f1aae11ec6a68daf06a61b62008c2751a9e0d4c0088c7084eb352c0e68ce50b2a3a1c6a940118022356c0a9c2f31a9d004614785951aa612247348d471cce34fc0ea808100c2008c3578f6304ea352c13d801102a6326213ace671a7e39a46a38d4d0b2a354c24481d50046020403086af1ec6161413a8c3f1a8933967338d3f0102075408080231b5d31c601283ae80ef3aec32480768b2b00c42118e671a7e008c0808477092612346ac8d551aae0764042819d16ea00c426c8424892b01cc003825284f707342c2859504f505566a081cf02a91046758841119310a3e0ce8d5682ab05946a1402398e2008c6728d5a804731c41698101005e008c24a84970922355c6a98d591aaa097c1a98e7d051e34fc26f81551d7a0f12147c02f18e20b4c147825e9cfb10bc27a402385a6008c014802f004a036c1528d4905aa0c7c6a54dfd89b21bcc6a94c719a8e0b6c6a482d3005e0a925d5cb891d651fb60e98baa8587190c161426f98e2105a012c4f504de355c0128d5301ae10c45fe8d5084df13d43f68d431aae06741378d5918fb3f645e4c64d0f4f18ac33941e98c5612820cec0eb01de0672012c0251a7e07a46a7428188561ca2012c02509be09bc6ac40259aae1fb46a180ef08f6353c0f28d410f4e00946a382d71a96355c3f68d4308f603bc0f782808fdb077c6a742818502326227ace65193109be0f68d4e839b03b4074819d9d5a350a012cd4d04de353c63e8f4309ea07340f481e51a7e2f243f6814f1ab600940ce4c7d8c8637f413682671a9637fc6a244f59cfa351427b84f5193200f41a980e900e2190c7a18d4f03d2079463e8d3e8fdb353c0ef87ed1a8537f627a8c988fdb13d40f68d590916))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c4cb44f58bda18045f8874b0e9213d43648e9517ea21b477847758eea274448f884d024216fc4eb47758a021dd44148927121a07e45eb892c8eeb136442b885d02421dd242ec5bf143a2174518485790ae26323bac85310761dd44bb485d930a0c942f986bb1e2221724c2c98d0b7e264a4bfc85f14061c3c51848579402214c3bbc7bd13f51dd6192812110be1ddc42b885d0eea306474c8f2317ae07646d685a70b5207ec7bd4171865605c4778497790b604844ff496f9dfa3bc24b4c9fd1b8e21622accb47200a0daa188c26d200a0b2a183c307062215624b0c2391dc125560d083b4928f07943ad48b189fe16742cc839d073222c249cc86702422942495ceeb1b7d2356277875d17252336573870f114922c6450802516621c3c571486d82f62d4241ac92913fa21643878a2482bb17542e785d90bba36ca08ac11502b91e5e407879687a30f4422147bb822e066a3dccb6116351ede2f685e7136d1ed627f8424825f04bc09e803481c3073c07047ab8a4a38ba224c449140d1e0623f8dd48e3300bc38c449389021eea17dc62305f50a0623d82808753124c1d447698a6234aa058cc9501610d461c383508e8300e4706425586fe09520f1c1e31ead1cf62f58cb48e3300746c3440d8bce1032209c4131b151bbe21084708ddb03d450241b381ea06ca0a5c517029503860708dee8dd313fc5c546ad83aa37ea344c05307c211a420144558ba611522aacc691cf100960128939130e2624307898713123c8c4c489870d123be43a586c90d5a15544bb897f004a24e40fc883503ea07ec3da85410a7a25bc25d852908a6167c495817b071a0e3c74c832f05ba13a2344c969128e15544bb89890a7e009449c81f90d1220d2373c15702f11b962558a808d571d2c3648bf4804b25fc2aa8977130e00944b489890a7e1aaa012c389004a07c41aa8cb2804b0e244c389890aaa25dc3db87b9130a16742cf8dc112aa22c429e891906aa25bc10a8733004a1e1236cc2271c0d1ab629b86ac8d1315544bb89871d261d4c32e898912fe196c4b081390aaa25dc66f89550aca07c42cf86888d5f07e470146ad930e1aae79189888d4317c41d98c490c3d1a3608d8d0e8d132e94458466983ca23da319cbf503422f5a2aac555130d183e5878ef88aab183c2aa89548c1f18cc334894719fa183a334c989051a34d22cac2170b6d0a762f0829c8aab26242ca85b703e2179c3348ca105ea0c5c2aa46698c4219562dd85a31d3118ce28189608c1f14044b445b78c4214b42b645958c4216542dd8313194116564c385370b4602dc4c4455596de24e228ac3950c462bb20d4c1210351144e1ff840500a63aba287c597119913de0e98f2289eb295c090886c89e315446c244e981063f7a24dc0570935133e3028c4686870c9c1a144778b2e2352233c1a11849116e257845b08c2143476e8ec680d70854035431b86561cfa186c5270b8105c660d87610ece1ae4364866704d60ed437a838c80230c343118010804f125c179846703da11dc2678397004e02247e78d2c80d70c6c1ea402785e607b42338477099e125c0b8855b075e01ac311802680d701ac2e7837f1ad505c623384cf072e072c31285b702e20f52267c2f31ae107be23d81ee892b07440ff44779bee0eaa233c5290a5e103a20ec5e91f9510462fa87130c66323215cc5f505721622205cf1307d31d8436486d11e410f460ca819b03ce11021dfc08f05561e921c2c4830d550d9e0ce847b18b50d9605f80c904310d8612d8d6a822304445bd435d870209741d08d66869f18841cc8385042e2e721a6c59d0b322cca17dc3951b290bbe086819685db013c05442e98a7a301c28742e5808a03840d1865503190a8e3108e9a853b18845ca429984922cea147c3991ae60d3a13ec3fd05c109ee1c98b7884eb0ccc1bd813b0699098e199837b16a9097e1c08d66845b0a2c1c54225873a07120e6c33306f635aa0dbc399048e0de20aac08d091e2f820a9c1210e35052e0f3855482030b6c64940c182423c5426740b58cd2049a059c7491d2a151478940718b2e286a036c53319e101a60f6855a804b0bcc5f3401581da054a008c39707a1002e3078d8c800f03bc3a040059cde353400282d70506352a002c0051aae3a1c6a9847d00e100167338d3f000a040400280b50c963db43218f651cce34fc0ec8d5903aa35046a780071a8e002c0aa8d4b002200941b083670166354c0368d4500d23524116801480d301a406e822e80db01a45ea80c1017e399464c801116d62da40368d5108620f6420b84d91cee13dc6ad40b39cce34fc0ec807197723562012c069000a399c69f81d51a82353c0038d47001605546a580dd018a399464c8011004a01c46a482fb04c501c65f48211175d00166a780071a8e002c7338d3f00d203747328c9900be3cd4002803d1b5e35141a9814a8017399c69f806901ba03147328c99002200945b58b690106021404080b30006002c6a48d551a8201c41168be90c860a747988f430a2a053472b83bd0dd9001e03480dd036e352c0e683b105d201a406e8e65193201c405a8003000d07366a78069018a00941d540b580d2399c69f81d11a862f540ec8d5901ba399464c86891fb23544758846d1aa5001e0db8d4b1cce34fc03480dd018e399464c805f03723e8c79a83050c86) (ReplayFast.packedGroup 6 0x4a408f8395064505460fc836e8253047c28080d107320e5431e8129124e247c492815109fe248a0a8c1f9168210f2094c50101a20e6408f812912d613fc4ae81510e1230920a8c61707320344280811f0c7a04a427f81ab12d625740c187170a2210dc0a8874b0cda06b4047845f08e625420d5c96b12ba12b41f684cd0cb21d4c0a8cef912f504a631e80d107320e54094893503f21502094c63d0a0203441cc8395023e060c09481f902a213fc4998c251dba3bca0a8c1f90a7a24f2094cf170d0e1c3461284ff0815047e17481590732047c068839d05fe04a426c83950702079411f81f102e61abc301874b0cda1b146dd8cd50356040c0a8803b01be1afa11fc39d01a20ba41c081e502b2047c1cc85010252136436a8559054e357c0d082c1058e36ec6f68de502060544023821f047d1b561748381073a03440f28399023e0e5417f8de10d5e1b160c187f312691abe08f863d87321404068839d0ab320c441787eb107107963dd88f703ca2d522a0c60f12e5102e4b2855908150ba60948399023e034448983950a020e74413890f122a07e417f818309fe244425682e9123914ee0c18dc4823f047c068839d072a14ec262812112722194256863d10c114ee27f8395023e14363a78a50823f0bfc19380d1073a143429d8121023e1abc3078f231df2150435587eb03ea07ec3a58755010206343bc86c90cce19fc1c58db907651abe43b8897095a229431ec63d198919d64488597112514ee28684ff01a20e7429d887f0fd6222229dc50d01a213fc0fc860f15b20bfc28681f90aa1143627f82ff0a0203441ce850d0a762b4c0c188808a7714041ce80d105fe0c9c090888f0c061d2c14680bb100e15fc44c450d8a020e7417f86ab0a1a048444e450d85fe140427f86ab15c10bfe27f82fe887b2e0c49742ff87320e7441a839905fe248c0688925095a248466286590ea63be449742ff85fe03441ce812110aa12b4427843d0cb21d4c77c885e887b0e741cc8cc510690bfe1ce8853072a0e6417f850113f60e460fc87f282530e441ca8399073a04a417f8501087a04843de8926887b1314068839d073221544148cf717b615fc41a4391873a04a41c884ff10a50e461ca8399073a04a417f850109fe1dda17fc84d123e048427f89d0825303441ca839d02520e6417f839110ca20ac2568bdb190215f44334391824224d40c184ad065617b4300874b0d920c6c1c8859100490bfe0688395073a04a417f84ff14a50bfe2f686010e961b242cb886717ea060c52e4129865617b426c82a70a763a445eb8c190e961d243aa81031b5a1b2436886c10cce19bc33a8e8d17ea0d5c1d98fb1052a3db404181a10dea0b6c11180ed09a60a5c21e850d095a0bfc5ed81288a7713641958e9117ae30643a5875503a6040c6d686c90cce3de47468bf507661a3c04182d503421bd407684d30a7607fa2acc95d0a7a256a2a8c1831b95056e6d083aa8233056c08c44f589ea0d122a7c5970049102e0c1840a8a9b243441d8121131913d6497885f0242280a209c241049200d21b7c3b50da61b5435c86c5167d0c8e2df89d0860f1b241c842cb8b1a0a5a068c39d0c2e235416584f50aa2153c2a684130bf612ec30b8d9b072a0e04068836f060e1d72165c2cb09ea0e742a6853709fe22c41cc8395158e2b0443e8aad149a255c53d83f312563bda165c617073a235427a85510a9e153429b84130bf622c425d8d9b07320e541c080d106de0c1c191875b18221d7466d86af0c021d2c35c833f04720e741ca86110ab233fc16580211b2602a23aec39501a20e7430b84491a7a1564051824905951d5e2cb8ace8daf165c4fa46af92b23c8c4ab46ab8ef63712338c975106607e449b44f5882612ec1ce861717261d745b986a30881104e28086d709ea0e541cc839d09fe1dd420986710d5626b442b8ade8d570e7427f84f50dae104c338839507321dd40fc884110ae221a338cae103f22222209c6d70d5e13d41ca8399073a13fc3ba850709b2104c338812103f216fc5954671864e22ac42585bf18323a4437a86aa88271b5c35784f5072a0e641ce84ff0eea12ec28384d90c2e104c0fc81fb03ea19c46e2817b08a614dc0b88f23109119c6153839507320e7427f87750d5e0c9c27a84d90d961b143388ef9109119c636486d30cc21d9c36586711daa2d9c7648b3706820ecc6c582df0ead104e193850709b2210c0b8853703a62e4c0bd8dc50d96198476a86710ece0d045b38b370916104a421c843024216fc4e046d7872a0e641ce84ff0eea1abc19384f50976141c26c8617076a1b4c36b86b90d9219741a08dc502f60c5422985370aca246c090889d02e2210a48dcae102e226b2357c4f507320e74357891d104e140448a81f90c1e246a42ec4bb0e7608642a884528d5f13d41ca8399073a13fc3ba86af17ae215c41c81f90a0225ea357c399131613d41ca8399073a13fc3ba832b0c2e14044bc883703f21abc29b8b9302f6373c1c644f5872a0e6427a893b07320e5427a890f127a0e7427f877510af17cc30b8f230c0214dc3a58b930d92033a41ec59714e51f4e3e98a6489eb0e541cc839d09fe1dd419384f514ea267472a883d0a6e25ba41ec39509fe0e741cc8e55133a0c9c30b8b9302f63cb45fa44f5872a0e641ce84ff0eea185c25d84f5107a)) (q (ReplayFast.packedGroup 6 0x7dc16585031df23c8c365874b0e921d5436488570cce2fd4437818314723ba454742cb8a061aa20fbc9a7107e265430781f90a062682031c0cf0d5617b40fb86010e961d243aa86c9051a1b0433386a91e463a6424586cb06562fd4746863f00c60d5c04081d50216088c16d87bb05962f5c35983b31dd206842698f0714fd0b2e51a859f0af60b2c392c6c70d591b2e4e6884f0f7a2782354c877147e1ef454c41f78d5617b43928ef91e463a643a587490eaa14dc24586c90d82199c365832b17ea3a3431f806306ae075411182db0f761f945eb86b3076607dc602859f0d520b2a3f2c17b10c228d40c18a390af60c5451b47bb9df21d543338f231d32122c4398a3d17ae0ecc2c682ad03ee13a2365c9e30d962732392c9e7153e2a142bd850115191aae4d389a3107e2654791860f0a6e07c40fc859d0d56268211ecef90e961b244a08c2d047a1c5411c872511a11dee4358a9e8e4b0a2c6f540cf9bd2033a355c5b7133d033e42f80cf0d561dec3dd872514763be434b87490a7a215c51c47bb8a06033a3bdc85f019e1aac4f1877b13c21d8c27f89dc8ef7273479185370d972f5c0f885b70f751aae4f38a9f147e14cc7488bd70e9607c43648bf5027205ec0e282250736235c11e8948819f217c2f6887f0d961aac3928a3b0d2e18043b185370a7a1d2c51b8a390d9214a40678b928d571b2c42f887f0d561c9451a820f0bda1a5c30085370e9616dc14685010fc91c960cf86b386563a4434b836f0c1e30643a5875509161b243338e8d071a0ecc16a86b28d5728f43bd89450bda3a443558bdb17e21d2c3aa817b02361b24333851b0e4a234a3bdc52f0736083c09b81c502f61dec5fa46cb90be278c4ed89cd0d960d444908bd70b7e07c42ce811b10a921fe4f38a9f147e3a445eb874b03e21b242cf859d17ea235c53e817b10fb0e74438c0a50a6a071a435c5971549217e4d185971349215e74a8fd31de214dc5fa817b076d1ace07686b290ab2e944ec485382423c423c8c6250f21040619585e706de3a445eb874b0e921d5434b81d30d921b04333848b1d1a0d5c1d980ed020121365e38a90909710141f08eae8f131e2454e427b827e09ea424c0c51d4d210e421845d08b235da421ce7108c635ea1dcc239077121066448edf047220ee08d83b9974a0ee41bb42cf873a0b3a41bc2390a830c4c1bb400d801a1502239c00d08e51b1600686c4898700342614511801a1442209c00d082504be006812e82fb00340be428f801a0a3a0aac00d02a904460068110802300340084835801a2f02418c00d16e108160068204905700345834829801a35ca413c00d1a7920660068d28900300345f142bb801a0aea3f9c00d14191cae006872a8d3f003434f40db801a036a01ac00d006912e600684b884f309e42dd47f18242308a3f2c7e514651e2e2ce878a8fcb302451b457b8bd612ac2fe874b051a0c6c2bd8ec68fbb0ecc14582f50f511f6609b8ba48f7716744ec47b78b3e2062386c70d08ef167c23b47a193c6165c4f2479b863615ec05d42cf814a0b3a184c30914ee1e2e2cb8a788f13165c55143098b3a166454d41db801a02941bb8309063214d45d281c90d8a1dcc22383cd005e076a3bbc3d907ed10e622a84388eeb18941cb8fae8ebb14945be472f82161cba3a7c47b082d1cbe283818c8e4b36447464409873a0b22006c00d0fb2165c3ee4377873a102219bc1f107690bc60e981fe84f70e24178827b06ee0db419b87251a521cbc3cd859b10011cbe2cb859f0f411c961c4836d05e217743b488d880d70e2403547178a7e2f0a1bbc393027e0dda386ca9b0b36234a384c2eb02b91bd62ce89e28dab16744f646cb8b3e22e2069c45d01a5189e31383ba8d8b02243c446af88fe21c2071c0e31afa03c46ba40e381c6039472f4687855235a2137c0d105a1003e724800f04dd19665918b0115ca2e7c59a43ab83061c2a064c0c9075518f62f587b68ab311e422e84a1189602522a0c4b90871144647387f08987130c288451b841e14bc1124511898200d212bc3e104ad133623f84a6852f088c16d829686db0e643c540b9817223a41b644918922113a239c08b0a35117e66e8b24887b14f429c8a8c88171784397436f9d223a5c59b432388fe1f92174c08305aa3e8a160c49308a20f1200cc471003211ba0d4c9071a3504a61ce812882a305ec6e5411f86760352068c39d023e04a4280811f01a20b040d48a1d02a22c440c181ad9b521adc7e98dc4835306a408f80d10f7106a60d482c105d213140d681f9073a060c191828d0e4a2e0c4bf432385d20b0417fc121184906a616082e9024206b40fc811f01a206a43438ed50e1a30946d48a1485d306b40fc811f01a213fc56b8a010306047c0d68a011b960b020d6c0d1072a047c530811f072a06b427f8a54835b0b0408f839d07320e540d689d7030621aa0d6c4c513ae39540d68dc4858f0a2c1c742c181a20e641ce811f106e25c4496818305820b1c3688ef309fe258a163c11f07320e541ce8501058224ec41b89790e4a3bda160c3990a02047c068897112f214f44c5423f83ce23da0d6c6cb0e1a30920a8c4ff15bd04a64518597114d047e0948151023e1e4a0d5c6931efe3e9a0a8c4ff0a02047c09481510b7e27ea0a8c129023e13fc0d5839d0b7e054442941ab89fe) (ReplayFast.packedGroup 6 0x1ef44414101819e0d442f685ff0e961b242cb81011111050e2c78591063504ee63387bd17f504ce28180cf023a04cc183813a8267033c09f8143051e1da4099841a820317b42ff87491d2a08141b78100851f23641a880ce82bb3bdc436876a819f033c2f6811d0bfe1d5433387491d2a057414782c30b2e188416d42c38bda17fc3aa86670e923a542cb8621069e2332147c0cf0bda17fc3a5828d051e165c4b382c3193d0b6e1a789828587257c4a28cfd12a60c4c16d428f8b3605742f6811d0bfe1d2c35c85970eaa199c3a48e950c420a3c420834f12050a3e2cc85ed023a17fc3a58bdb0472165c3aa86670d9223641ce828e82bb0474161839b0b2e05721cdc2c3019e17b408e85ff0eaa199c3a48e950b2e0e6c38788991116402c452439b95b63ba4441435f98de1c3c5fd42c38b2e033c161896712be12ac2cc8c9f1736254a161c597019e17b408e85ff0eaa199c3a586c90d720c945ed82390b360b0c65888f911d612ac45f8a2910990b0e2cc839d10820a3e63689f0819f140c067413b8b2e166c65587bd11f1033e067811d0b2e04ec0e2c88b0f7a2bda09dc597027605763388bd6827717b42ff87491d2a1d2c36486b91dbe165c09d88990c66286209dc59720161efa067c11d0a0617b409d85ff0e961b240ae80ce8203402c080415d8b2e166c44488f9117e163c426858d0b221cf209dc13902ba04ec0ed888682bb0a9c0ae823917b6165c3d887af0b52260a0aec503027217b42ff87491d2a076c2cb85991156319a09dc23917b6136a054c5e307320db4123831317320a8c09d82d102ba02a208ec59714b2047452885ed0bfa1d2c1468f0702360714161837a848b091414741c5823a07142f685ff0e961ae42cb893710ce371c528411d8a06220408e85ed0bfa1d24389874b051a165c3e98a3d14a23b1c1af84e1085633d208ec11d06f60c1e09f82c3870e0db208ec1c5060e1bc42f68c550bfa1d2c35c8edf0a62165c3e98a5910ce28f408e82c286bf14fc53642c38f9a17b42fe874b0d72322476f80470ea218e431a874914ce21fc2b984150bee0fb42c484b10866175c5ff849f05850c1e37885971992294205ec39b0bc62d341d380bc838b07141af820f060e17b42fe874b051a1b6c5d286c90b2e20fa36dc4c50b2e2352183c11b026e17b42ff874b0d7222ba0e2c35f0a5e083c2f686db11260e6c0e2817b11a2140c2fe89d1113a1d2c195830691270d7c2f686db11a217f43a586b90a06224a468c20f174a140c4688a508db717b408d8139026e1b6c49948d594a2296451e8cfd148d23462ce8a40917312d46c483b686bf1f4c2cb835e9163165c66948af8b2e3b7c49b4319986e2b8a0aec0c50632057416448aba0162b221b3c3d906cd22764e882911189225e2cc89f0912729444628c97126521fe49b887f14cd22264758caf141121fe2b9887e910f165c66848818b2e296243fc74b0d721d2467385f68267177409941db873a076a43bc6210b75133607884cc840303bc10041ef81ce07ba224c52708911c660188718822b0d8c08a4769896e1da2191c2d906450d9e2178366877f0bd41df400783a6001a100c1d304011c8e4e1859f116d0a66051829884fb027439140cb87e60fc44f440c981960322099c335026609f44144873827214cc112436f8b4a0dba437c4ab19010b2e1ca830f059521ae4d789170e1e211222fcaef08bd21863338c6c813f0e7404f8298803f007c1208db48f6f0e543db8dea90bf2b8c38788a0842332a46538cb080e301c450c4011818a030c0638211075e004231dc63b1d21215642a88b50b2e22da42ac59b0b3e270a427c0550069213674887550cce1d2436085ed0b1e2f5c6db83b30526323c0fd8ec28203298c0808a18907f232c5348caf13a51f962f3861c8b530dbc2d48f228d67216435988668b5316a43ddce910eaa199c1b7848b17ae0ecc0e98fbc840b271c5998903144e0a442c741cb840a072a261c52f0c4a3b42220c4c308811dd61be830f0ee90d2e199813f06951ede64182cc8f4314fc77b4219818e035c10c479b9df21d54333874b0d9230b46c783b28ef7240c2d08ac88e9b3b4c6b746f58b3e165c48246cb917e166c51146ab82f62fca354c5230c311a7e04782cc8c7f22bc38788e088bf117c58644f1897613c2318c0c31a09177e2f08605096a177a0a2c34d159104ce0a281328c5f179c29e8cf489b7165c4b3446794b2165c52d43e9864e08e4318437b8a1e0dea099c13300690e8e19d8d98826304c4006437b9a3a232a1afca6d0ec6296213ac3a301b5092e125827486af14fc3a6434987320ccc6d8837b0d3e0d221a7cb37199a0eca16dc3770ee601661af80591c950b2e1c48790847b3b7c01242239b3e14f40c183e880c71e24067806310be1dec1118ef90e961d2436482cb0f422fd442b8183109a09ec11e42cb9df21d2442786970a06215c43742238ef6217c2f68063019e3be43a587490d921b0416582db06561a5c74c8c1906ae2fd4746817f069e088c24581d90bda167c2cb82970c5e1a9c2b78f790636136c0a7434f8d923a342c68a9a85b7033c031885f0ef60b2c77c87530cba1d2c368828d0d72188c4f189db1b8e24842cf88b9069e278437a89d916ca277c60a846717050b2e4398e990b461e143db41f7895a1e6a031c0cf00c6))) (q (q (ReplayFast.packedGroup 6 0x90c0ef85e304c607340ac825d04c209946b280b102f21d34064c5fb0666077c2f1824b04c605640648d710a22044401a83eb09f50e4646f877a87072ed46b8845286df17ac2f48afc86b30d641a84247870e091a1b6cc3110ed0d666308c2086a33184598434f892e157219bcea91c960062195c88b082a227a148ca250522240218cc0d907590c1e2cb8b1a859b38b41644247859a0db412383131c5640140b7828885b70b6c1838ae4859b077c166430787de0fcc56342db87e20fcc55642cd815206a2162c1df01510b0e30286a8819b112429380cd00690aee7e18b16855b33cc2294297841a0f52147cadb07de2af211ec3f107e62a9a0efc31d047a077c6ec82670399077e1c9862307060f541e781df17b20eba13dc031080909a6299853507fd08f613d823c84af33e471e842f1c8108f61c98e150a09001601d8039000908165808b150a8a2cd20fbc55503ee1ffc68f41f798c610ac68c41c581b23f320bfc59711f1050e62b8e7e826f12d445c83e10885033e2f58cd8817b37144aa826a815302f40678143026e02a442a40cf817a033c0a18137108e00943878da2828702f406789bf133604dc1c88846826f050c09b852f041e02f40678723073a02942db8ea9038e095c3b94143826e140406780bd135604dc4e589b50a0626c477c874b051a33f44d24137817a033c0a1817f1356269406780bd09fe26c44e181c507e604dc4e58ef90e961cb4146859f198a22dc2e181db047216020e2c0bd019e13fc4d880250e4616fc5cd811b19c2171c67181da82ff02f4067859d1385050e06780bd136a17ac4df85fd0ea626940a189b10cb6272a0a1c0cf017a26d44d289bf0272050c4d587230bd62e944e581f10e2d050e2f585fd0ea6197466f853f1395033e0bf8143017a22c442a80cf015105fe05e817f038a165c43541c5817a050c0bf88b1041e165c48b89af0b7e046c5d2885482ff140c0a1c0bd10aa05fc0a180bd0c061d542cb8667133226f40e289990eaa199c09b8337174905fe0bf8143017a180c3a587550d72199c2cb88551332245c43589af173616fc2e3811b07720cfa0bfc143017a165c42a8999137a05fc27f89b282ff180c3aa86670ea619740bf81c59dd221120bfc0a502720e741e189c703e22db20a1c0bd11610476411812111c504064118121028502f62f6811d0bfe1d54333874b0d92040405e817f144623fc74682ad076505fe05e8101023a17b42ff874b0d92167c3d1879f11823a34484863b1e460b543dd41438a06238a08ec37b020304040e280a9038a040415380bd023a0c1c0a185ed0bfe1d5433387490d821d2c14686c90f7a2b7450d832b17ea3a346db8359076a176c0bf829703421a9c78382c4828717b42ff87490d821d2c36488a1110a216c1958bf51d1a36dc2bd83590bb6042c14b86c7029d047605e811d0bda29a44ea814314a615ec2fe8a5b0e961d243648e9503ee297c29384bb14e62fd40bd8b510c3d07de14681f6838b02f40128325020217b40e285ff1e221d243aa8e950cce08f41028269024218841a78aea84d308f44508885004a2f6c2be886f0a022232102c025064a17b40e285ff0eaa199c788820502423ba456e42058bda07142ff87550cce1d2c3648205004908f6012823d0a06009419285ed0bfe1d2c3648f110c661ef450d423d8a0617b42ff874b0eaa199c364820597b6226c42d8e8d17ae0ecc0fd86b4838b009419285ed10d207144298a52838b140c0a1c5ed14ca17fc3a48e9509fe296c8058a72823b02f4080811d0286307c0e287bd01522afa0e2c0bd020204740a18c1f0b3a1ef40548b20828702f408081430bda17fc3a586b9004a307c6e383188287140c0a14101817a17b408085ff0e961ae40e28205174a07c45eb4205817a08140a185ed0bfe1d2c35c81c50a361b240bd8bf513e908162f685ff0e961b240a180bd0d72071428d817b17ea167451141438286136405e85ed0bfe1d2c3a486c10d920a9c11e820513e908f60a184d90bda17fc3a486c10e961b2415380bd0b3a288c102c32b17ea3a346db8c190e4a0a5a0e2c11b026e08f20a1c5ed0bfe1d2474a80bd02862afc567900b1565050e2ce834d02772bfc8058b20823b02f46194101817a040427f8a530fa217b42fe874b0d92047452580a51502171c2568a5f09e21ccc15d89d5045a1ea208ec0bd0b3a29a2080c0bd14b604041078a690b3a292c0528ea9174a1dcc1f0849a820302f45328a730bda37442fe40bd817a17b42ff87491d2a1d2c36485970b3622fc09d8902817b02f42808101023a050c2f685ff0e923a543a586c90b2e2f5c0e281f914322c9409dc13b1d19071635988a4828717b42ff87550cce1d2c35c88410b2e0d442f685ff0e923a5449489830b1e04ee2c68b3682673a642c6838a823b17b42ff874b0d92165c53689d31d32163474641018202140405e408b8116021c13482cc82032364080813b18a904061a880bd01a2315474887550cce1d2c36485990b2e254c5ed823918da050a067c20f0fb102f606780bd026617b408e85ff0e960a3436485970b3632c465588eb117e18cc78340cf819e02f408080a9870e02a42ec8b98817b040405e80ce8287165c44b41018266047408085ed0bfe1d2474a874b0b2e08140e284ab028628648058a26828717b40a142058e3e) (ReplayFast.packedGroup 6 0x390423f857301ba11b47078e3b1c7e10c4042845919f205cc07d80f302ce381471b8d6d1b86157416c806103a23eb22b9ce4101ba095c71e80fb01e603e4032847b085638dc6b68e051c7601fc2b98fb71862391416c90070b1f07442c2c1671b8515ee72080c708ae11746428e3e8ae701342ae845d1c7e0f8424d455d8d2609fc712410d833e068c6f3810d0d0915663a08cf88937100c24d845707a6365a2aaccf91c82095c218854f97fa38ea0e4c1c905162bd2163c39d1df2183c3a5875503e21b24333887107660bd40bd82c70f51149619386030f26201c3aa82390cce20ea0a8c151023609ac35b86b91fa61b4c3ee871482a314d4052839d174a07240f881508a37029428d86d30d721b241358a931b89146e1da83b303e20bd4438837702f62582288c0e70df113ee05380248913145c6ee444d834a0104082808100ca122416c8091200e19fc7db818d0126141c22b844c89a31344202408381061cc2013c3c7004d13c61428d230b0a09b467c44e18a0e154a26dc035104e34ea25fcd8f199d127e14686b906d908b624f8a870fae1f5454685ef13ba08b454584ab8c1e283c2cf8e991e46333c07681d318f108b64ee8327151a17bc51b8a8b0bfe30b42cf874b0472233c364822d1bd5127e053893e817b199c32f86610179121e0818726800b001403943f988b2378c1ed83f888bf019404284811f45116e47c81f9119509ee13d845f1605114611380a70499112e2108d3708dd111623c84590d3900de0788f87006e0a9c22b804a88873d0c7b284df090e391c09542bb807e01cc70d80e71c1109ee22f82ba803b007413d44419af2328c2178d7c8867122c2448e7a8287050c6904429805e0074126441b8dce00d219dc827006a1444033811986760462206c81d1036151441242c582422d2416243f5914a260c0908ae6826b0e74281820f014a04d44258ea887d71d9c80543d5914e04845744343813a03fa0d7c3d5068608e416882c9011e0a2c0d786830e290f5635b86bd1fa6191c38a81af05161a7a1e7c3f312950b0e1618d0c855b149425a82ac879b06847e243618a8a36aa19cc09b08890c7e21b801882f30ce41b0405180a2007a08cc4bf0231016e03d805a82af0d5410a831e805b006c01684051b3904f60ab811f0e7605e202dc0a3027a0ff402d43c38592401414443b9859a02a21d7cb891fb10eb635c86c906bd0e6e2288df082630904124813108250e4e0b7817317490a5e1878296870f17442e54135826a344a14bc39707120a5a1afc26b0d1a371218dc59f11750b366f4817e858b060c60a417f82fe02a20ccc56f0e7905fe053859702fe066416280251396338451785ff17b61d2c2be84ff06362c2c17d84af16390b16012817f15d61c3c4544199997a05fe2cb80a706be00941c382cd02fe3be43a48e950e961b2435c8623062e06646e38bdb047237ac1458e8d13fe0bec50d82c51425066631183950e1e26c417d840b132206644dd4387908e05fc0128ef90e961b245ed82391bd60a2c746885a82ff029c1af83870b3e165c0bf87eb11e50e1e6568ef90e961ae43a48387194a21546e388570ff50e1e2cf859711810d7e1af83798b460c021afc2cd016e14dc2ca435783421592166c0a70a9e167400f82390b2e2f6c4d5401f86be0324564801f06be03245238879059a2af40fc860e859b029c1af80c912a603241af88790a061c3c55440c9814e007c1af82cd070e1664534834d1df21d2474a839306f20dcc0648a1906ae28221c9c8992016222a1c3c35f0b320b346218aff11421f042818ae286f3259c3b1897486e71d2c3aa86b90d92199c05e42cd814e13fc1af82cd1885090e12183cc86bf029c2ce8597159e167c2cb838706e6167400f8ef906be1d5433383791df21d2c35c87550cce1b241c980bd148a13fc3b18a428727273c4f781f909fe0d5c4f5437986f224c21c3c50306e7029c2ce83730a9e165c3878aaa86f33ba44a843738b2e21ea1b6c121068a15fc61c435f9df21d54333874b0d72218c428882d07660ed4507900d01da0dca11ac235035d01ae27f88ea803f0c7431188d91bd60e5448c806b003d0cde053854e803f007c27c41378a4a04da0e5cced039508ce34c8232866703bc3f6431f862e1eda188c26706210b960e782e4859b0d7c42f42c5993a1eb2161c3f507e22a12147c2d90dc108f611e828e85230224046844a84f320ac220426581ca1562121c04f0485098e2578dbc84c3156c24b85ba84970dfc3c84247861e3e220cace270e69035e06b8195085109167358e6d085e345a121c2cd05da0314152422b8c420b0a0e6c625058506de45a85a113510676291845282ff05fc47d413f818633ba09dc22b0e8d04b612280348223116c2b140d59646228c0fc8a6a814f091c0db80a7035103264e98a1903f22162058c2911661029e05381b7058900f601e819c814f0b1431b80d5058a0e1c0ef824b04c6073412d825d1b02029c0588b5d06f204b430580c881ab098428182c5070e098446c840d0bfa1d2474a80d5101e04443ce813b101a117c66040d5827e2d741218f030c221da41258bb10666077c25c881902ae035413c8c310e7609fc0bc426191b20b1431b824b0a0a14b41308337063e0db2130c0a701ee0db209dc13b166504462cb859f11f6242480588ec8163)) (q (ReplayFast.packedGroup 6 0x38dc06187f31ada03e467c8e410452115c22e835b1c7d08a618187410c8a3edc00180c518161a4c153822882d7030c06280c70fe635b407c8cf9017e200471b800302d60aae15382b304530aac7128e3504520a7a0b5ce4108c605aa0f1c50703c5082e00185d50bba031460682a705560bba0f1c2e71c7d0116199804509d638f2022c20b1c7603cc6b680451c82118c26c82810dc60c847db81e2866713641058e3b1c8233e42758e3d007e0d9a105ce41041611ec2368e3c85df08cc71a42e599f20b561818ffc841713640018e411c7213ac2778e3d1b860b5467c82c1030a381475d86ad1bce082c4a342d59c7a0c0c06e80fb01f238dc70281d1001e0b641994147833e029c0a342c189d6113c71e426588ca3902086c10d1b2d078e0798d6d01f238141e98d9701ba030c0498491033e068c283806385de379a001c00303c638f40348d6d05aa018c71d8e4108c603ec71b830304ca39143c086ff1f6e1572132ce4108f6118c71c830301ba09942078d310abe13642508ea50501099672084630606141c1328de70a2e38fc16084d909990996720846301f23814172810506e1018e16a80f91c0a03ec71b80691ada39040f18e3d00060374063804d00c6115c22e8e3f07c212242008de709aa073c6cb844d04ca3912031c2d500d235b40f18e3d00060c0c03184cd81f23814720847b06060374318855f09421bfc7db83d306e305bc6cb406389da13bc1b8806285ab01a46b68e4103c638f423d8cf905aa115c00180691ada390422e8e3f08c60d6c71d44519ada33e401c8e4108f60c0c06e8227089e194c34786f70e02114471d84cd0942038422b845d0a73379c6f98e3e899b39042af813f0a0e1194248c0dd01860f4c04984930aa9114623d8463094501a618180f301ea33e47028ffd1c82000c0f18e3d01e633e407a8e05089e11ec18180dd018e193431584a70abe01a471c444f89b213bc0f78dc2870b03cc67c8e3d0606037401f80730c8619347ed862b1c823d9414084d901ea381407b8e3708f6019418180dd1bc6129c71f855f0296379c04081cf002a0cce6188e4483c72ee4001ce41018e030c0628e4308fa000c2b08e0501f21fcc67c8d6d03c60b561818e4101ba2f3c3a041e3800600f471e80c3018a031c7208e430ac238143f98d6d08ae11746008e3e807b030c06280c71c82390c2b08e050fe635b401e8e3f03c6030c06280c71c82158470287f31ada03f471b8595018603140638e410ac238143f98d6d01f233e40b5c303181500f672085611c0a03f471b80c3018a031c3f98d6d01f233e423e830307ba117401e80d30ca6193c7cf866b078a14e421f403d818a1652001ce4302d638f40018d6d007a381407c82bf857e153c71f42bf81f233e401c8e4108fa0c0c36e81e39c82031c22b8463190a38ea01ec07f00ca39041818333007a390423e83030b9633e407d8e3705aa38d42b987010dfe3e7c1908fb7057e38fc1ee845d078a0e1421f84df1bce141c0f18dc2857f390413286930db23892132c45708c612441f08e3a807b391401e8e3701f633e407e8e05060639043398701044f0c0c2e1403d80fe0194720830305b2133419987011c0a3f6c07c8558800705ac71e8e43000638fc0798cf91c82390c1818227007a38ea113c47d007e34e201ece3f010a03d470280f71c6e01947208303007a38d416a8332807b014c0798e41044e00f415f8450807b33e401e8e248007000c113c64d0c56089a001ce4108fa0c0c06e8003094d089e1818e4108fa0992001c0f51c0a03cc67c8e410606037400180f71c6e031c16c82d51c8a38d4113844f0066381a113c0f319f216a4720416b9c82390c23e816b0b4238fc1f382271ada03cc07b8cf91c6e0b642b98e450e0212447ed85a988d216a2113ce431c8211f411386570c5615ca113ce4302d6168471f83e7017e172c67c80fb01f238dc70282d905aa391471a849108ae3b1434983d30a4e38946cb8743044e213a2e5ce4108fa0c0c2b987010b873f6c3a045a19c8211f418185a10e021bfc7ed83211f6e170c71b80f701f615646b645c39c820b6471c85c31ada17442e58e3a8ba30b9c34885070a16067c3348de68b97031c5fe45c381e633e47228e41004616a670d8e3a8b430c0c72080dd094211746b680f71d6638da0b5ce411c8611f40b58d6d01e603d42b98cf91c0a390418180dd0007017c38086fd1fb6001c00180728ae70c0c720826581ba129a0b5ce411c8611f418180dd018e01fc0b58dc300c207640dc86630dfa18b4250845708c6117471d8e3f1d3e141c2a584d90de505ae7208e4308fa0c0c06e80c7018a02fc1328e0501f205ac67c8e3700722eac039454f99f200e4720847d06063862132c07f1c82390c23e8303018a153c26c8573000e017c0008cf901f638dc2108e3f04ca165615382b3055638945788e348ae70c0c72080dd018e1bf425084630de638ea2a7ce4303a601fc720847d060603742b981b90c121bf428384a108ae11742a74573860613cc3ea45559b2e043471f454f9d3e38fa181c5731c82031c2a7802317ba13cc27585550d46370c72180fb01e603e4421830300c238dc6b68e050aba193c00382d5170a38d22a7c573018e39142a785951c86390423f80dd086233e407d80f301f238dc6b68e0508c615742b08d328b2b) (ReplayFast.packedGroup 6 0xf8471e847b09b2013420084570072365c0b981671c0a370c1e981d1012a193a04dc3e109b200e46cb8257009a1ba40b984ff080235b4702816708ae0f4c6e186531ef236b203fce0f1c86026c600842109b2123422b84691c8235b4072847d00fe13cc6e1407f80fe00e46cb8001020607645ba8d8b05a619bc3628fb707a6381204dc3e1091a2fdc210408f85e638e2034cdc3020604aa022ce41050a09fc0228e3d045a015c72188770abe11ec7128e3701e2000425387050e063db42e4822f009e11cc71a405789be1612022c04507be015c026840480af390402283df084238fc02b8cf901d600e46cb803b0abe3aac366870080af115c22e840100a635b2027c0391b2e07ac0f081e71b8638146f381a10929011671d855f1c8201142b58e4308fa013c02ac17319f1013e2188e1b01d61cda022ce3b0abe3904702804519f200fc03440458842161471d8e411c7e116423c80ef0abe00e46cb81d100ea35b4313819f0312125201fce1b1712111201cc039007e38ec02b84d50d8500fe720803902de33e4022847d08f2390c7078e3e807300fc0b78cf90abe38f4720825708f603ac0228e3b09aa00e422b84a100aa1c0201cc0451c7603ac01c803f0abe00045028da71ada0f843a08e3f0c9a11740f44045807200fc2af80451c362e2434e4039981e303401f80391ada0004027808f007235b401f81c3181a303c151408f815e02aa01cc03f0a5e067c2af808f013638ec0b78cf900723814720807d04ae0f7c26a8da70a021bba03ec0df0e8201f43248e430b920bc201cc16f013638ec02b819f007e06c410382131bce00e40af8dc28073042c0ea8cf901be017c03f8e4100723d0c056814f08f611e426c80691c7900e67208cf90072037c327864317a6024c3a08e3f08ae095c1f084fd084102b60ea8f430372135c1698353074a38e204dc16f033e33e433d8e4081331d0406f8738812f125c06d40959eca3d0c20b8013029d01f607780390e8219143248fb70b92024c5e980e108ae14e2031c0ef075d005600080151c8a1cac71c40558d9e33e2022c00108ae118c1768d6c807f01540b78cf902da381428280451c7600fc0318e40807f00fc07380730c9a18ac72082c10ce6390a022c0550a0a05bc67c8e4109b201f471e816d1c0a07bc022407d80ae1b0c02ace4100aa390426a8e3b00c6131427f816f19f200fc70d86450b621ddc1fb8e3d07b601a62108e3e80c710c40b78cf880ab13542308e3a808b05846e140438566065201ecc0d181e0ef471c402781ca3934049400782ca370a000c00100d235b2001cbc91ff900060138e4300063814720856108fa0c0c06e807f04ca128437f86fd0e063edc2e4803d0402024c00080430072001c7128cf904ee38dc17b8096807b01146cb80031c0a00f4061819f0346018a022ce41004e390c0018e050ac211f418180dd0082069c04c8e3b0af6345404940038006031c06180c50fe603f46b68e370556011432980c3018a031c3f98d6d01f233e401c803d1c8203743ac80d3012a38ec71f84571005011606180c5018e1fcc6b680f9044e33e201ec507007a01146f3807d1ada068c0d28e051b2e03e407e809b00aa0a2204dc0030a0e00f40228de700fa35b40d28d97021e009c1db814680fb009c00185dd0a0e011422985270c2e0edc6f3803d033e03d470281a11b2e043c0568e4f068e0cd41214045807a067c00180c30eb500f618180451ada01f470280f919f2026c01e81651b8603dc6fc80f31bcd03de2e1867c81e703f471b80f919f20c0c1058650807b009c01e8e3d1c86000c0eb81d91bce370c71c8363177d026e03e8e0501f201146b68027057e390a04cc4631a2a1a4203ec0271c86074c720856101ba07fc0138e431c820c0c3d38694808b39040138e4308fa000c06e80f51c0a15840228e3903a6045426c854b0c5a1a540ff40459c82009c72180f51c0a158407980dd1b8612543478fdb05c9009e001830301ba01140b58e0505aa01f471d809919f20aec3218649031e172407d8de70136011469880f71ada05ac70280fb1bce06846cb804f0006043c03e8e3b01320e141818cf90576190c33580271c8202fc28382e71c7e0f9c41487b51c9d03ee03e8e3b060605ac04c8cf90576190c3358027000639040618117032e155c0f140f780fa38ec181816b013233e415d86430cd6009c70280031c82030c0d1810d1bce38fc08b81970a0e0b9a04cc02702d6381400180c301e635b4177807d1c7639040798d6d004e000c022816b1c0a0b54348864f031e38e408a89471a62370c3978de6804f01f471d816b060639040cf80270132379c0cf807d1c76000c022816b1c0a0b5418180dd19f20aec3218649031e172404dc1ff0abe04fc71c8507022a06340858dc28133067c03e8e3b000601140b58e0505aa17542ee83031c8203740628c0d01f633e402f82bb0cf63f6c6b680f7070a026404d8e3704661d7c71a8e3f08f20ba207dc19f00fa38ec0b583031c82009e07d80f31c6e35b423186910cae18ac3c08e45004e38e203ec22900fa33e2177c1a30eb6379a16ac1d11c7204546e1410d834e0432114c00300de05ac702846d1c7a114407b8e3700be08a46e181d11c8211ec06e82d51fb60ba471a87091c7108a60228003022a38e20b5c16b1c7602fc06380c51002)))) (q (q (q (ReplayFast.packedGroup 6 0x534095820309b20d4c71e83b10de60c6471c4027800a35b40038e410ac203bc0018e3f0906074c04280391b2e0f6c22c803f19f2009c2158e3d02ce0a146e18e3700c20a3c7228bdd00fa19dc3158eaa804f029c02483ed01de128438087030dbe17241fb81ff0242067c3138942802b015c003ce43000638fc04280391b2e2ee471e806509020f740038e41000a095c0778d6d0b1e0a1413f81671c6e38946e18047020638e41e38e4505b236bc2698f390bf2105426e832d044219e424240078072365c721803719f200ec07380730c9a18ac3218fdb004e2ee471e8e41000a35b402980071b86074404c8014800f390c01380051ada014c0438e41000e08b45dc8e3d000638fc24083dd0072365c01b8cf90076039c03986431eca10642fa864d0c563f6c03280850002303460781eb002a073c16a8de71c72044c5dd872b06d239141f28583006a086c28c8107021214842594015810e000c71f848100ca021400081b905a6005406d8e37092e39140418e3500fe128a01bc027000e2ee471e80391b2e0004037858f1c8200146b68045006e067c0d08a051bce115c0f380031c7e154c2ad8507092e124c025839a808b140c0224037800a35b472080270b1e001c0018e3f177238f4240806503e202140278de703ce017c24b8e45006e0a1471b403785b200da02fc08701de01bc0018e3f07ba120403280850002036c16986630dd6106404784f1006e38da027c00102ce013401c817b009e281405582690449013e72080391b2e370c081806f000638fc22b805f009e012a02fcdf10dc63d9c270818c809f0f1c71c404b800638fc03280851c8a13c41918e36800b00e40028d96804f000c71f80071c76012c01386ff1c8203bc6f1404b9c76000c71f8bb91c7a120401c8d970abe39040778459007e128467c86ff0e063edc2e483d31ada189c0cf8167092a370a013c0031c7e3904009c32109c20b9a003cbb91c7a000c71f80391b2e136427783c5009e370a001c0391b2e001c70280031ada00160d380268007000c72080071c0a012c721856108fa03bc22b800500260b8a002c00500f1012e0028e0f1c79003e030805f1b86059c67c4005800e38140078de7039e0204031804b0006390422b80051c760234000807505a6036c04cc1ed1c7101d6215847b00ca28aa007c0630096000c72080051c7610ac23d80071c0a03bc235808d0002303460781e701b60b4c03a81bb0c3215a40a584d909de370c0e8800e80eb018c28b823e80c7000c72080051c7610ac23d80071c0a03bc22b8e430ac2128438080631f3e026467c404b800639040028e3b085611ec0038e0501de115c01c8d97091e111c721809b03a615840ff84a1033e068437e8de7088620446e14003800e38140028e3b1c8203bc025848d091e38f4721809b0856074c2b081ff033e0eec0018cf8809739040038e05000a38ec01c8d97016a012c26c84eb09de38f46e1847b08561ca4027cebd1b59012e03c80b5000e00e40278cf90776012c03a8567044a145c6814075809e33e402583bb016a001c01c814b044a14a412c404f9c8211ec0028e3b07b2019403a80b50a6e001c70280ef0072365c02484371c361f7c3218f65031e0a042fa804f0abe052c6f38081020a073c0d08125031a062c28c8e8b095e0c9c2ba8ed6809f39040028e3b1c3619242e4847b00ca02d40038e0501de023401c8d970002013c06d82d3018a379c28b8258818b02040e781a10a2102d60038e051c8203bc0028e3b1c86074c2b0809b03fe067c1dd8cf9086231f204dc68b002601e40028e3b0d1e3f6c70d8cf91f3e390c04cc057050101d60028e3b085601e2003ce4100ea001c03cc4211c79001e03c800680ff115c5f6407988f601d403c80051c7605cc67c8e1b0c863d0c7ed80eb00be00040958e430ad6052c0aa8de705a602040ea8fa280f300e46cb8103000d01d60028e3b0026190c70d8054802713640028e3b1eca3d0c1408e3d09d601f472140058072365c3448d6d0026108471e8e41004e03940d381a51c0a379c0b98cf904ae001432181651b86110c03c8e42804f390407280391b2e010403f807509b2026471e80271c7605cc0098e0502ce38fc6e1845d1b5a22f4049402788f6009a04cc0e50072365c02084eb09e6390c6e1807d020619bc7db82950d22024c0938e3b08ae1314026870680eb01fc72080e50072365c02080751c7a108471f845d08f2024c32786570cd618ac252809902e611b470285611c8502662af84211c7e390471d82e70a0e154c7218561012b05cc70240759c8200e46cb804108f601d471d802788c610ac01340759c8201fc01c8d9702e638140b38dc30206074404a8e3f08ba01d465d8720812b00e46cb807f02ce370c08181731c0a013402083e10936101432984c5016901fe72080391b2e010467c807f08ca026203fce4119f219ec71d80e504ae01fc2368e3f1c862f4c3298f791a6e01f601c8d9709b213cc7118dc2802701fc720801319f213fc04a401381ca026c71e847b0072365c02083e109b201cc321864d1eca18ac20b8013018a370c2778e4300fa031c702407d8072365c0d3856100f9031e26c83e11c7a026c07280391b2e0104039864d0c5611ec3218f65082e004c00380c5830a3aec23d86ad0256379c72189f3091102565c58d6d0136) (ReplayFast.packedGroup 6 0xcc02580610bc6377c1a180c6824b012c6228e1f00c237fc3258c6b1eda1cac179822f06860a7c617410f809601845c380ff018f1cac63540438bc200dc217845700c2012c28284ef188a2ecc0638c8707c22e1c6618b810086300a063c037085e012c30685bb0bc2184c01680610902012c62284d90b9e04d460e8cfb019231ac0e883a70e5608545f54061818e2d3c063806102d22cf2063c04b0c1a16ec03080c7021e13cc0b4812a821f2ecc0fe8037004610c45d440c780c2012c30685bb0c2617845ee80c7167a14140b2856c818f00dc309860d0bc214142b68165176610bc5d64061809618342dd803700c22f74092810f0c2618342f080c6824b0184309860d0bc22d3c063c50502ea15b205acc7318ea10bc5ab4061829207f43518147016a01840ec8c9116c6061c64540b5809631145a5818718810186309804b029207f4351860d0b76008c2378147186a0f5c26c803700c2052c5af8b6316b604fc22c80b505ae04945a240b588fa026c05a80c703ba10fc2cf853d1591052e2188c91190e120c09a80c91839051e025860d0b7605240fe802309b231d45ab8c3b18ee11f40ec80c9182609c4628413f8096387c0788b4a80af015c4d7413584e23162095c10f006d04961388b4e80970a140258283169d012e0958613009604d409286ee826b0c4c46c412b8506314c1418037085e3162092c4211c2611ba025c31d00960c4c0d440d781ae00da025c04b0151043e62c80d7885e314a025c26d0b9e33ea024c6a3084a130406b40458a7a12b433c401783a2005a01bc789008a00dc02486030e96167c1848597021e21d424f85031505012605380490049011601b8789014e180c3a5878b08ee165c54b8aa5004a011443a849f150613fc3b1822c808b029c01284570c061d2c14686b90e5a02940228a830b7e012c5cb4045954a1f6c27f822d008a2a8208bc60f03e20d7a06fc5e701bd04562df8b9b0097131c02541138272072a087c20f0c061d2474a85010b6e04d4116853711ae17ac30f410d862e092a085c85f0049041e38e8021113103f64b4854c81f71c7438a807081f32f6c0db408b8f4a022c3438d7481ef1db402a40f3803e08e45ed88b1138503be65288551952126465840eb8b4a3a6206bc425176e109c01880d680a7014c38e40e78c061d54333874b0d72039c38e893d1dd220e2073d00d09e9017602e8afc81cb0c6c4fe407d8f0e1e62022c07d0089005e03e801681c301f472840df80fa12aa06ec07d0df1034e03e86ae819301f418240c780fa1b82062c07d0edd02fe03e8518816b01f4331409180fa0242056c07d0a3902ae03e86a4813701f47c340998b6e1cac2dd409787fa12e204acb3511462c8c1118a24811f0fc41e7407f80fe1c52046cb170b2e2c72045c7a5077e0abc71440858236003a041c1f30a86159203ec08500fa020c2cb8ef9102d021603e80831df2202a041c74b0d92029c04286c90b2e020a042c5cd0f61020e012852b0f89020629481c7076e0784156407f8cc20faa03ec8130b2e202203cc3a104e9015602a871c80ef404c16840759686091a039c0d1014e022a034c6230e89018e5c78b910c31017e0f0809680bb165c5824057922e0484422405584d601c2029d00d00e1013e1e68d06809730e408d81db04723872024c597006d01162f585fd0ea619745b68ce90a7e13dc2d685ab1456158a01fc3e309a100f61c0817880730a4413c4011817e004201bc9e3006e0cf454f8a9d121600e41e484ff0a0608b43b18a9480732a7c54e85e70bfe1d2c3648c2d047200e451e870d1bd600ee145871480732a7c54e85e70bfe1d54333874b0d9230b411c8a0f076612fc14582f50812234a01bc0a71289009e0c1807080431c3c38f401588ae0322009c34f0b75003e29a839d014a0724167400780660084126400583062fd2001c52d0a5e007a000c00719f2001471d800108623902000c00f1c86000c01c8d97000e33e401d800100ee01f2007c00309d60002001ce41000638fc0028e3b000e33e42188e1b007e190c322855f0cd6004c173843d1c85001601c8d97000e33e401d80011c8203ac002846d1c861afc03e40059a6e00060028e0502ca001c67c800104ae00e46cb803b000638fc71e84811c8203ac5e840019b8600047204007800a0252000c457000638fc0028e050002117422c8d6d1c76014c37685bd0366067c0e08de7000e03ac02a400783aa00e46cb81031c7a001470280031c7e001c3378f791ece117c0c682d30a16390c0f087f3092e391416c82dd1c6e0af471a40078072365c08180031c7e38f42408065000a3814042812b1c8607840b98cf904ae00ec039803d015a190a002c0391b2e000400381d31c82001407785611ada009c71d800f08ae28140cf81ff0d1e3de401b8e3d002a01a201bc0051ada009c71d800f08ae014c1ef8402801f003c0038e410ac203bc0018e3f0906074c04286e1000a35b40138e3b000e39042b080ef000638fc24181d3006e370c02280150092391416c82dd1c6e38d402e819f04a1005671e801502ce095a00ac0031c7e0f747ed8f9f1c8203bc01c8d970e9e00546c18cf880930f7c2798cea808b001c720856101de000c71f87011d5500de01c8d970206009c71d80071c82158407780031c7e120c0e984a50e021c0c7bc85c91b5a)) (q (ReplayFast.packedGroup 6 0x1c2c745817b011a14cc773408d96462c0480587650cba1d84146853f15ca196432d812309920fe42b14085930205ec5128a6b010a054477082b51201021614d8dc480ff289435c826b0a52046c0bd8225035101d6053898080b3029406882d10a6a13fc02c847080cf403413582390109004e009833a80cb004c11540618026073202bc0130275013e00984ce8097004c0574033802620d2016c0131d39009e009861880330b0c01b4005800a02a2008c013098500160138503059a001465c8011004e00b431e80190c021d2442b804b006601c2025c2cd141100ce1bc8ce880330b344e389bd136614fc00c402d89fe009e0ef80051bd203ba00cc2cd1e46271a008c2cd005a009c6f48011119a012c007853d06f202da008c5010022085c6f482cd004e003c0ef8005005a18f400c83f500ae2f6c300874b0e921ae43648e9501fa2fd47468ef103060ac420640198a5a003c16685b70a6e34c400c84370e361fd44d740278a0613fc1668de9000a00b431e885504f6003c3fa86010e961d4c368865d00663b94654804f004d00ce34b8b02802337a400f8239059a001407c802c800b00b401b80051bd200cc00f8239059a004400f8239059a3be43a586b900c21ff464489bd135226bc24e82fb0c5e003a030c01f04722f6c42240339bd200b4166830f00662334311865480970b344de889909321c7a019c389072a188c28a840b038a01d2008cbdb138d001600280111df21d2c2978213072a00b41668e99075a288c2d28a208023001416680131666084c6148625072a0c5c11580af06aa375c0078011038a026412c8ac908760a1c2034005805a0b340ef8005138e0c942f68f110a060fd2002c013072a00b416681df00660734007804b1df21fd43a586b90d92001428180fc8097004c0168033072a012c0e6800f0a5a1f1c03382cd131e060c17e82871789012e16680f280670b3442288a1064a3be43a587491d2a004c36485e7072a073442c800f1d323bc474685930a1100b60ef82cd1a22077c31182cd13060c5c32a400f811a00cc3dc80a9005a166c0308a1100c2012c0078061014e25b2030c5970059012e01988c70f72183c30187550cce0ecc07687950e923a5478981d31d320b6401685a7013500b602587b90c061d5433387491d2a1d4431c874b0d921ae41a985e7006600b40cf8a5f142623cc30783b31d323c4c0e982f705f2122c0538061004a0aa48064063a01a0c9c026404b962600b4025853300662aec0538a5f005a0e74509851b0049012e02580631422029c3dc86030e960a3435c872d005a249408a89f880c7012c36a8a1080971ee430187550cce1d2474a87510c721d2c36486b906a6179c016819f00c6183c1d98e991e2603b40e982f505b2122c030828b081208e4806804a80c700cc52f404b814e012a030c38b071e1714198832f031a1a0433f8629015602442d780650b11012e3dc8033005a25b449a82c71a5d010e77c87550cce1d2474a874b0d923714507860f1e260ecc74c81d705ba03b424584e8801f1ee40168b131df2242c616874b023608e4364800f157100ce6f4802d805a2c54183802d80c2010c01686030cea0dcc019860300961d2a016c04300c200b4432870f0a19010e053896d014e00b449a808d0086180c3a487550b3a3a54333894f0a5a0ed45628f1280c3140c021404d8eaa199c3a586c9076a0ecc729838a8097127c4fc4043808600b452f859714b9010e05380430e3a223c588860306e601c2021c0431426165c5084043814e010c417897103f2183c04640438f72010c3bc889101be0232021c3730c0500b60168cbf198e00b601686030e923a5404687e50b461e12016c02d11ea0e5408688f5005a029c4b88895142a2c4404683170c460e541bf835503e2010c56b84ff15e6154c57d807f18be0a2c2058156808704840d740338e1e2b52016c02d0f7205fc4dc808d17b63be402182390e9637ac364828b0065010e478808d17b63be43a582b10d9200ce7468a10805b029c4b8817f12d9008e1a687571591005e05389828027004c025860d0b75004e0098016803b0b5c0d5401382ee004a00bc01d0026184c2f0803718b2005c629802317ba314435184eb08de05cc62e823d0ac22f7a00bcc59006e004c2f080650a0a059c26c8ba3002e10ac62840178026184c30a860d0bc2013420283d702de09fc139817300c62fe40008bdf008e08740818016803b004c309860d003a314c5dc81730ad90076009803718b2184c2f0842b18a20ffc0b9804d080a2fbc1f08471078e3132009c013009618342dd8061037a2d4a009c01300c2012c30685bb09d62f72009c037002600b401b85e107fe02d2009c03700260074016c431085a31fa00ec0b5006d004e019804b187a1784309802d00c218342dd8c7f0026141426c84ef175a00742388c7b08f2010c60b80c918ca074439580f517c9010e1388c52803b31fc025860d0b7601845c380d702ea0072009c04b0c1a16ec2f08613005a01842b5801318f62e1c00ec0ff0e563192009c0610abe31fc025860d0b7630f407485e1003a184c0168457086e11e475585130e021bfc1eb8f79064210fc63285070e5607b40098339032e13642778bcb0d5a2eb2019c5e10c2600b401b80610096183421780430ad616ec08785130066031c0928c02818f) (ReplayFast.packedGroup 6 0x1ce2cb86030e9600dc14687c3006201cc41e86030eaa199c57585031dd22ca2039c5270c0a02640154031866e180c3a586b90e92003c039900d00f215f401840798c061d2c35c833700e61b240158067051a00dc0078d0900f2180c3a586c9066e01cc29d800e80f3165c44284ff111901ce301807309fe003c2cb8a0b016628ba039c6030e960a3401b800f1a120212006c5311b3a003202fc6030eaa199c1d98ccd1d3100ae01582cd0c061d2c2cb8d270b3e017c03940759bd2007a039c0a706fa0c7431186b9004a230447d826b1bd209542ce811d11b614c401b86f509fe112c47682610a7e357202fc0a706fa180c3a586b911860094460810104d500c62f58262805700ac35c86030b3e029c2878597194a018c460402b8e96180a014c2d90135008623a8ff303ed001e2808006803709f400f400780c2006c05384ff0c061d4c32e874b0d7207c4010800f000e08e40298b8301cd001e0028381000e05cc18980d107850086030801b0042001c0688267003e09f4293885c8043006c03088491aca097c002401b800a00f4003806100360924187801f014609ba00dc215000a0dfc00d81590bf601840108031074620c403c816d023207943998267003d0086002801b000e00d425e8209042a0d7406d841f16ee017c3c2401b80e6001e05384ff00c2001c015801b005201f4126801f00420334007807f0a7a0232003c4ff000a180c3a5866d00c207c400380210a6e0c34007807f00ea023429e871d0e3e22640908234811b23344c1407f8c061d2c146859f00fe14f441288b305fe239203fc59f0c061d2c14686b90e3a1c7c1b6881e804307c403084ff004101d631f882080431f2438e80211bb6041a003c4ff000a05642fd8061003e058c1c08429000e136c03d807500fe099c22a407f800a01845bb8423186a0c0410c4075806e0ea40fb4061800a01d4030405980b22aaa030c637041e1c7403884ff0e3e01fc301874b051a1b2435c820d03e201842cf859d012a023405d8067156e291408b8ac2812b1ae42bf805280c3083c03a81f1041a018203ac1f109fe083403a86030eaa199c04a80a9076a29b2054c1f10c061d4c32e87c90a6e2e0c054800e812b07c43e48537012a02a629485c0812b180c3a5828d001e342401b40858b2e27fa03ac6030eaa199c03a407f8c6e083410784ff03e2185c06881bf036a02142cf8597011a01fc46288ad01ca1e3c4728c2d0476010a046c8fd0c1e232203fc6030e960a3403f40858c061d5433380750c061d2c146806100ff1f2429b8b93001e14f405d8f1b072101d61da850c80c3298c3078b24808b181c14b4011808a0184297808514d6084c5128b350022271403a8397075a1d847788045010a018453580ab0a020812030c0610a060112030c045010a29ac03a821711462b9403082cb01190186022808514d602b40304045835201fc0078b23166a0114580853f010a29ac05489c50e16402c04a817b0eca0834439887d0cba2b940888ac6815302145358395008a01fc2a9800f16462cd4580853f06fe317c0548ae50c46102c1a840a9810a29ac1bf8a2500ea2cd416288a3041a0d5203fc045160201d4512808514d601fc45180a905f61fc457240a991ba02145358605015102b61ca81a8808b02b44e28045012a003c25d88a3166a17cc27f803700ea289459a8ae502420304048852705b502b60428a6b006e289403a835d015a01fc45184ff15ca030416d87330b660c02056c4ff166a003c5918075144a02145358ae5058a37a445140a98a4e06a404cc395015101165128b35138a17cc5918075064e021453580ab09fe003c57280451b3e1d8436487150b222cc2042c08500e9023600788dd0b6e14b429b850102a634c418f4085811a2cd45128327010a2c0410285f10d42187c17a87610ece1ae436480bd201a0e2c451823905160aa42048900810b2894046800f0762140404288a301aa1542042c501166a021468d408d87622cd403f8a25011a2c0404c8b2301aa2e8204cc5f100fe228c0538981017a1d9c30f8537015a06740bd8098815b01fc4518981017a1d9c30e8327095215c42c58b30813306b42818ae4811b289403a83b100fe02645ac8ba702f60c5406a407f835201fc0558a6b0c0a2cd4025808480ff2cd4580808d144a17c40558a6b014e260419380ad0c3e1d843b386c90cce0e341da81f100fd02b60538981064e17c4294819f0a0e201429b8549015e1ae43648341067e0e2c1c68105008e087c0bd818d08a619f425480ad0e7e15dc59840af8a92151c0558a6b0abe17c40cf88050da61d841da83b30c3a03b416c80dc811b2c040558a6b014e2604591808d201614fc4e28761064a380c36481f1144a01fc1c640ab8c0a14a41cb80a98c46009a04cc8a302422b9404c850316450266451812115ca335c0fc8ba116690046535877514d618941cb852f00220e1c058837d0bb202e4613409196b209ac0bd86b70c82114a042c359144a02140a88637130102164e28a25014e2c8c0cf8981010a14f46cf8c4f1a161d843b38239056a1b24480812910c102164c084d90762003c0b88529097614dc229808506b102365918b0120161d9c33387610d921ae40cf863713020ecc1da81f103f628946e28715201a01fc154800f120204a458084af1646402c3b086d10a7e))) (q (q (ReplayFast.packedGroup 6 0xfec1e582d30616010c020c013000a0d4c01b8019000639840a18e811cf639fc26a80f102e6059c21984151b4a385c6e980e114ce07d458f400b805600e400980050bf600f41fd83cb0ba60ff422b8353006e067c001879704f60f046b08d85006a1a24223821b04b605f42dd8611009a0b4c021800101c604e4129800b0d3605cc7db844119360104049404d802614cc0894049800a17ec001805d165e33a458f4047965e402c58f40438702001201ec03d002601b401c853308ea00e400985331b3a15042ee85d3000a028425c825b06ea23a411b403d8072004c2998d9d007604c425b806c807708e400186030e961ae4053803c807300ec38c8013096a181429980a711b213fc189809f009601b437d8137007206442ad80d9054a102411c80228077003c00986030032029c0018c4309fe051401d859914d20164511403b8c06000c0598ab0803337a401d800f000a0064301874b014e0c7401586c90026000c3658ca504aa13fc156817b1b8900f6365900d194900ee015800506fa006401d8ff300a2141c00980030a6200dc27f827b0aa6112c0a1403b807a0064001803b104100f601586030e961b4400c8013000600ec45f88f91b9201aa01dc00506fa0c74283802b0026000c27f827b0aa6398415b8d7e8057140c0094019872a0c3c05386030e961b24165802b047200ec164828b0e2a006407d403b8596005e00984ff014e000c4b380170ec61c72015c2cb0c061d2c35c801309fe029c0018053003240344b38763002d006600984ff000628243b18a268027006402680490006004c301874b0d721b24027811b005602945d2806700c21b94504402b806e180c3a580030032004c01e82390d920134024802b062600ec204403d8c061d2c14686b90092000c19f900d0b8e13241f789f08027011c00c80a70006042c00980a700060232009c049000600f4021870f0026219a021c6030e961ae402480a70006010c44c403d8092000c387803c808f000c00c804d0092029c1ca82cb011a042c77c874b0d720a346928007008e041c01ec03d10b100660018ae70fce015452885e7009a0a9c74c8f231632333c24581d3003101560268395059614140038d24809b013402a40598e961ae4031404d8c061d2c36486b90006012465c86cb1bd24034193837b0266013202ac0a70421013e2df80498092029c00180251d3216944be40498006005a023c0030f9636a450440438242015201ecbfb1df21d2474a874b0d92000c8058e991e26222c2c687eb071e14dc355800e8063180c3a48e950e961b2435c80a70006019c4c1900b12cd008e0018c43004630b4015c897144500a630187490e261d4431c8353082a3c142c3858909ca0b7c12988ef090d004e310805e800716740148003002600ac018839d09fe00f45278a4314923be43a48e9500860a74522853f0c36292a021c6051496003c2a2861a807b0114034403182fe004c2cb8003005600a401e82fb014e27d400786030e961b4400184ff002600c44ac894d06c220b201ec01f0472293c4e78c2d12620e641a540298052004c36b40298052004c00184ff098a0cdc1938031033e1f8c55a85eb0c062b2c78887490ade1074023851f047612c408480bf0cca049a018c013003e0fa430140299df21d5433387491d2a004c001802b09fe0a9c2cb87e115663c4c1da83b31d3215242a3801981da00a2001c3b9014e000c301874b047216742cb86b90026009480689f48007180c3a5828d002600dc00c800f1a12000c38f859d0fd62aba001c0310c061d2c14680370032003c684850d014e00ac009801f073a1b2435c80030b3a252c557811713d100660158013003e0e74032803d0e3e00dc1ff8313070200642cb85051ce6127402c4019806200f4286802b0026007c1ce80370a52029c301874b0d921ae40478019022e032a01ec02b00260ffc00f839d00ca013c01b83f30c061d2c14687c306a60c4c1c08e5b0b6a141473a8e7302b2001c23f82d901e237340628e10806300dc301874b051a1ae43968013014e01d411c803d0b022dfc018403d811e403406540318ee2332a009c037066e180c3a586c90d7200ac02485970026019c50584ff106e27fc1f987708027010c2cb804900620cdc1dc86030e961ae4015844910b61e0c446826b01a2046c01e82990af2004a021c5970062149c30283370c061d2c3aa802b008613fc24f807280870cdc2cb80490062180c3a586b900560a9c50587ef0e1e4034568823b05f6119c0218b0a8093165c02483370c061d2c35c802b00f21ac4135807080f30124301874b051a00dc3e18031066e1ae4015811b00f2403403e4079823601e4024802b0472076c45440798092180c3a5828d006e1f0c01883370d921ae401582a700f2046c2cb807d00ce4034442877f0476010c17d886880fb27fc038875d07da1dc203cc0490c061d2c19b86b900561ac4135859700e320dc42d40498c061d2c14680370f8600c42938605066e1d4c32e86b90cda1d54015859700e612d4024811b04d60bec4ea815d0a0601c2039c9ff017a02642864049866e01cc30180310b2e1d4c32e8755005601e405e82fb0772180c018875d07da067c01b84d90ea619743a8863500561f3c1c083130a0601245378a65082a0664744808301a6397203cc02b05f6140c4ea87a100e1) (ReplayFast.packedGroup 5 0x96c12e826d185604bc2818097006a00c408f80c311ee0e0c12240158026002400d801f0a62112c004801b003e004c2988005070200dc00b80208003004c004801b003e00141c0853109fe112c00d8e01001200dc00a80170ff23fcc13982851ac6382c00e8000803700ec00bc0170012007c11c80a70045005e01580130a06002400284ff0036090411c86030e961ae401b80a70006014c019802f02f6005c419900d10b1005e001836f014e180c3a586b900a619b401c8017201a0cfc5048a210b8a171c1948028807300640538003068a1dac49b40338026180c3a586b90cda002400c80a70006046c0978345089224dc41989291c66003a017c01b04920904009802b097200143b4811f082500ae0098503000a0e0400d82390c061d2c35c80090032029c0018089010e1df43d9834506ca357a00dc0130a6230ac02d80130a6213fc225801b005e09b4015402f802600141c0803709aa05bc0fb402b8026006c28180130ed2001412d84b904e600c404e8310803700141c0801b00320c4c144816706d6056c7c085ba8037004c01583fd007e13540028e3107f60fb400486110036181c30187510c6a13fc01b800306260a7416882c90d120e04018806f02e6059c21a832b0516184400985310c0e0a7400286030ea619743a586c90d72002427f8019014e000c139836b05d613e401783d1033635c407d827b1bea0d5c07b40318702002400c828904b604f401a402b8026001427f80370a62112c1c081f704e605bc0b384388017096c22a4009805601042cd800300121fdc00588f8801300cc00485370006180c3a48e951e26240c01c801309fe00c2019c013000622fc1ce8d01001700e4052839d002613fc002803d07fa0fec413800900160c4c2a9837700ee181404081930065010600c80030072029c5348025008223fc2928a228083000c0538025003229a4511879b1665002600984ff001200640018039014e29644b38aff0b3623ac2928a088013180c3a48e950006011c26c803d1a6e00dc20a8009000a0e0473d40098026001401c803d07fa0fec29986030ea218d41f6803709b210546158827086a00240378003001609ec25a83c10bbe35846c28057006a08c4223817d07020a22005c0050c061d2401b80030bca17ec01580410086002c2d18049019e10545908b330a7e1042021c6030e923a5400c80030a6e3c0402380050c061d2438987510c7200dc20a82b909ce093c0a484e28083000c02e8b0301d62bfa005c00b005600e40098005007a0fec1e580370006013402181431cf60e4c1428415054201045968a2105263962026c0390026002c0158005007a)) (q (ReplayFast.packedGroup 4 0x22014c0a7004a001400c801f02a20022013c0050032006c01086ba8023000c00480110036001400c801f0047054427d4011802e060c0d684fa80030004008402180020f5200fc00106b100760008acc803700044534019800229c200bc00115d1005600089c880270004593400d80022052005c001161100260008a2c800f000459c4005800228b4002800f03be009400488a70016001a004c0011672001400487e9164e188c01b800f000601143a2802d15122ba2005c001000a003c0ef8025145a2ce40cf83d509fe0eac58440098596000a003c18316b10016000860500060e5431180270a4e0d62001c1a90003004c004801b003e001429880170032029c1c080010302005400980090036007c00183fd07f600040038005070214c412d8c2b025e106a001c0130012006c00f84ff000a0e0401b8531002e112c01040018026002400d801f000a0e0403d816f02ce0004170800b001900060b38013001200141c0816f0a0613fc00b8ff300de001c00086030ea218d401b801900060fb421a832b0f1a116c00b80091fe6006c002801904e60a141b58bbd0115001e0b980130012006c00f8531002e00141c08019014e06040038015851216e41cf8026800f004c004801b003e00141c08531000e005c00a83fd196e1bbc1fd80370032) (ReplayFast.packedGroup 3 0x6165c0004003802a007400180050032002400380230035001e006800f000e002400883ab00150036002801900120044006801b014e009405e87670a06004400380132016002e27f800a801b004425a8605000a00640048003001a0e7405284ff02a2012c0a080810f5600940c88b8d032604b200ac59d00010046001800500320084009802900360054008800f002e0034000801f08923ba4369849f06920092010c011001e1814025800909f6001400c801b0022003c00b8021017a06b4388817b062a3c1c00540158022003c00b8007002a17cc05380250052008401384cb0026002c29184bb0122))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29545 : (runProg 6 (evenMask 217) (s29545,get4 s29545 0) p29545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h54 h64 h76 h84 h93 h104 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s29545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4678 u114 114) u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z782,(R (R Z5549 u93 93) u124 124),Z782,Z782⟩,⟨(R Z1760 u100 100),Z6380,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7401 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5014,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z5666 u100 100) u114 114),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1990 7),(R Z6636 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3447,(R Z7767 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z387,(R (R Z5301 u114 114) u124 124),Z387,Z387⟩,⟨(R Z1206 u56 56),(R (R Z5805 u114 114) u124 124),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6813 u104 104),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3691⟩,⟨⟨Z606,(R (R Z5406 u114 114) u124 124),Z606,Z606⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z6082 u104 104),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7019,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4106 u117 117)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4931 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z821 1),(R (R (R Z5572 u93 93) u114 114) u115 115),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1813 u100 100),Z6440,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7471,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z291,(R (R Z5043 u114 114) u117 117),Z291,Z291⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5698 u100 100) u115 115) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2052,Z6720,Z2052,Z2052⟩,Z3505⟩,⟨⟨Z459,(R (R Z5328 u93 93) u100 100),Z459,Z459⟩,⟨(R u120 Z1228 120),(R (R Z5839 u114 114) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2347,(R Z6845 u28 28),Z2347,Z2347⟩,Z3756⟩,⟨⟨Z653,(R Z5447 u100 100),Z653,Z653⟩,⟨Z1584,Z6192,Z1584,Z1584⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7130 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4238 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4956,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),Z5598,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1895,Z6510,Z1895,Z1895⟩,⟨Z3341,(R (R Z7592 u28 28) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5231 u93 93) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1110,(R Z5736 u124 124),Z1110,Z1110⟩,⟨(R u121 Z2126 121),Z6749,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3572⟩,⟨⟨Z484,(R Z5355 u100 100),Z484,Z484⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5968,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2409,Z6885,Z2409,Z2409⟩,Z3837⟩,⟨⟨Z693,(R Z5492 u124 124),Z693,Z693⟩,⟨Z1638,Z6248,Z1638,Z1638⟩,⟨(R u57 Z2941 57),(R Z7197 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4399 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4979 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z997 84),(R Z5630 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u54 Z1936 54),(R Z6568 u28 28),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z3388,(R Z7694 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z336 7),(R Z5271 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5773 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2210 u44 44),Z6781,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3642⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5378 u117 117),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1378,(R Z6012 u104 104),Z1378,Z1378⟩,⟨Z2463,Z6925,Z2463,Z2463⟩,Z3882⟩,⟨⟨(R u71 Z740 71),(R (R Z5525 u93 93) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),(R Z6312 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7297 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4537 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4687 u114 114) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z790 76),(R (R Z5553 u93 93) u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6404,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u126 Z3198 126),(R Z7418 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5020 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z5675 u100 100) u115 115),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1996 7),(R Z6656 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3456⟩,⟨⟨(R u1 Z396 1),(R (R Z5309 u117 117) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1212 120),(R (R Z5812 u117 117) u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2308,(R Z6824 u104 104),Z2308,Z2308⟩,Z3707⟩,⟨⟨Z618,(R (R Z5414 u117 117) u127 127),Z618,Z618⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6104,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2637 u52 52),(R Z7058 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4198 u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4938 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5577 u93 93) u115 115) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u115 115),(R Z6460 u31 31),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z3318,(R Z7512 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z295,(R (R Z5053 u117 117) u127 127),Z295,Z295⟩,⟨Z1077,(R Z5711 u114 114),Z1077,Z1077⟩,⟨Z2083,Z6731,Z2083,Z2083⟩,Z3524⟩,⟨⟨(R Z463 u12 12),(R (R Z5334 u93 93) u114 114),(R Z463 u12 12),(R Z463 u12 12)⟩,⟨(R u57 Z1244 57),(R (R Z5849 u117 117) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2384 126),(R (R Z6851 u31 31) u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3762⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5458 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6202,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2840,(R (R Z7140 u31 31) u104 104),Z2840,Z2840⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4964 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),(R Z5603 u115 115),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1902,Z6524,Z1902,Z1902⟩,⟨Z3355,(R Z7613 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z324 71),Z5240,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1124 u118 118),(R (R Z5742 u114 114) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6756,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3591⟩,⟨⟨Z493,(R (R Z5362 u100 100) u127 127),Z493,Z493⟩,⟨Z1336,Z5984,Z1336,Z1336⟩,⟨Z2420,Z6889,Z2420,Z2420⟩,Z3858⟩,⟨⟨Z703,(R (R Z5504 u117 117) u124 124),Z703,Z703⟩,⟨Z1644,Z6264,Z1644,Z1644⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7241,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4414 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4987 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1001 84),(R (R Z5639 u114 114) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1957,(R Z6580 u31 31),Z1957,Z1957⟩,⟨Z3415,(R Z7718 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z340 7),Z5278,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R (R Z5784 u117 117) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2217 108),Z6786,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3649⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5386 u117 117),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1386,Z6030,Z1386,Z1386⟩,⟨(R u108 Z2486 108),(R Z6949 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,(R Z3927 u100 100)⟩,⟨⟨(R u71 Z748 71),(R Z5532 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),Z6328,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z3020 57),Z7325,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4590⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4714 u117 117) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z798,(R (R Z5560 u93 93) u114 114),Z798,Z798⟩,⟨Z1770,(R Z6416 u31 31),Z1770,Z1770⟩,⟨(R u126 Z3203 126),(R Z7445 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z268,(R Z5030 u114 114),Z268,Z268⟩,⟨Z1032,(R (R Z5681 u100 100) u114 114),Z1032,Z1032⟩,⟨(R u71 Z2019 71),(R Z6678 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3472⟩,⟨⟨(R u65 Z422 65),Z5317,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),(R Z5821 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6832,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3715⟩,⟨⟨Z629,(R (R Z5427 u93 93) u117 117),Z629,Z629⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6132 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u54 Z2726 54),(R Z7077 u104 104),(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4945,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5586 u93 93) u124 124) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,(R Z6476 u104 104),Z1831,Z1831⟩,⟨Z3322,(R Z7541 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z306 7),(R Z5204 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u54 Z1083 54),(R Z5719 u114 114),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u57 Z2097 57),Z6737,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3547⟩,⟨⟨Z473,Z5341,Z473,Z473⟩,⟨(R u57 Z1254 57),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2391 126),Z6860,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3789⟩,⟨⟨Z679,(R Z5469 u117 117),Z679,Z679⟩,⟨Z1606,Z6212,Z1606,Z1606⟩,⟨(R Z2850 u56 56),(R Z7153 u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4968 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z928,(R Z5611 u114 114),Z928,Z928⟩,⟨(R Z1921 u117 117),(R Z6538 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3373,(R Z7633 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z328 71),(R Z5250 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1128 u118 118),(R Z5757 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 Z2164 108),Z6764,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3614⟩,⟨⟨(R Z517 u12 12),Z5366,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1340,(R Z5992 u28 28),Z1340,Z1340⟩,⟨Z2440,Z6893,Z2440,Z2440⟩,Z3862⟩,⟨⟨(R u7 Z710 7),(R Z5511 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1656,(R Z6276 u104 104),Z1656,Z1656⟩,⟨(R u121 Z2954 121),(R (R Z7252 u28 28) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4995 u100 100),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5648 u117 117) u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6600 u31 31),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3425,(R Z7742 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z344 7),(R Z5286 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R Z5792 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2223 108),Z6794,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3658⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5395 u124 124),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1391,Z6044,Z1391,Z1391⟩,⟨(R u57 Z2512 57),(R Z6966 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4054⟩,⟨⟨Z758,(R (R Z5536 u93 93) u114 114),Z758,Z758⟩,⟨Z1724,Z6348,Z1724,Z1724⟩,⟨(R u57 Z3030 57),(R Z7355 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4925 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z808,(R (R Z5566 u93 93) u114 114),Z808,Z808⟩,⟨Z1788,Z6424,Z1788,Z1788⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z7456 u31 31) u104 104),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z287,(R Z5036 u114 114),Z287,Z287⟩,⟨Z1047,(R (R Z5692 u100 100) u127 127),Z1047,Z1047⟩,⟨(R Z2024 u104 104),Z6713,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3498⟩,⟨⟨Z436,(R Z5323 u117 117),Z436,Z436⟩,⟨(R u120 Z1224 120),(R (R Z5831 u115 115) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2342,(R Z6840 u28 28),Z2342,Z2342⟩,Z3735⟩,⟨⟨(R Z649 u93 93),(R Z5437 u114 114),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u126 Z1544 126),Z6176,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7100,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4228⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4951 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,(R Z5590 u100 100),Z864,Z864⟩,⟨Z1876,(R Z6500 u31 31),Z1876,Z1876⟩,⟨Z3328,(R (R Z7588 u28 28) u31 31),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5223 u93 93) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u54 Z1095 54),(R Z5726 u114 114),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u121 Z2119 121),Z6741,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3564⟩,⟨⟨(R u76 Z479 76),(R Z5348 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1276 121),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2402,Z6871,Z2402,Z2402⟩,Z3825⟩,⟨⟨Z683,(R Z5482 u114 114),Z683,Z683⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6232,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7166 u104 104),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4973 u93 93) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z943,(R Z5619 u114 114),Z943,Z943⟩,⟨Z1925,(R (R Z6550 u28 28) u104 104),Z1925,Z1925⟩,⟨Z3382,(R Z7649 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z332 71),(R Z5262 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R Z5767 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2189,Z6772,Z2189,Z2189⟩,Z3619⟩,⟨⟨(R u76 Z529 76),(R Z5372 u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6004,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2451 u127 127),Z6898,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3868⟩,⟨⟨(R u7 Z723 7),(R (R Z5521 u93 93) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z6300,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2960 121),(R Z7273 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4490 u100 100) u114 114)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5006 u114 114),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5659 u100 100) u117 117),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1981 7),Z6620,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3441,(R (R Z7749 u28 28) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z365 71),(R Z5292 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,(R Z5798 u117 117),Z1196,Z1196⟩,⟨Z2233,(R Z6808 u28 28),Z2233,Z2233⟩,Z3668⟩,⟨⟨(R u76 Z593 76),(R Z5401 u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u84 Z1422 84),Z6060,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),(R Z6994 u28 28),(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,Z4089⟩,⟨⟨Z774,(R Z5543 u93 93),Z774,Z774⟩,⟨Z1735,(R Z6362 u28 28),Z1735,Z1735⟩,⟨(R u57 Z3034 57),(R Z7372 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4654 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4680 u114 114) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z783 u12 12),(R (R Z5550 u93 93) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6382 u104 104),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7406 u104 104),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5015 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5668 u100 100) u117 117),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1992 7),Z6644,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3451,Z7800,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5302 u114 114) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5806 u114 114) u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6815,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3692⟩,⟨⟨Z609,(R (R Z5407 u114 114) u127 127),Z609,Z609⟩,⟨(R u84 Z1431 84),(R Z6084 u104 104),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2625,(R Z7028 u104 104),Z2625,Z2625⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4933 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5573 u93 93) u114 114) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6448,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7474 u104 104),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z292,(R (R Z5045 u114 114) u124 124),Z292,Z292⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5703 u100 100) u117 117) u124 124),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2053 u56 56),(R Z6721 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3517⟩,⟨⟨Z460,(R Z5330 u93 93),Z460,Z460⟩,⟨Z1235,(R (R Z5841 u114 114) u124 124),Z1235,Z1235⟩,⟨(R u126 Z2377 126),(R Z6847 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3757⟩,⟨⟨Z654,(R (R Z5448 u100 100) u114 114),Z654,Z654⟩,⟨Z1585,(R Z6194 u28 28),Z1585,Z1585⟩,⟨Z2825,(R (R Z7132 u28 28) u104 104),Z2825,Z2825⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4959,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z5599,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1897,Z6512,Z1897,Z1897⟩,⟨Z3351,(R Z7594 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5234 u93 93) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,(R Z5737 u127 127),Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z6751,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3575⟩,⟨⟨Z485,(R Z5356 u100 100),Z485,Z485⟩,⟨(R (R Z1312 u28 28) u58 58),Z5972,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2411,Z6886,Z2411,Z2411⟩,Z3840⟩,⟨⟨Z695,(R (R Z5495 u114 114) u117 117),Z695,Z695⟩,⟨Z1640,Z6252,Z1640,Z1640⟩,⟨(R u57 Z2945 57),(R Z7217 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4980,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z998 84),(R Z5632 u114 114),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1937,(R Z6572 u31 31),Z1937,Z1937⟩,⟨Z3390,(R Z7707 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z337 7),(R Z5273 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R (R Z5775 u114 114) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2212 u44 44),Z6782,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3644⟩,⟨⟨(R u76 Z577 76),(R Z5380 u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1379,Z6018,Z1379,Z1379⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6936 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3883⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5526 u93 93) u100 100) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R Z6316 u31 31),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7300,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4549 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4691 u114 114) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z795 76),(R (R Z5555 u93 93) u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1765,Z6408,Z1765,Z1765⟩,⟨(R u126 Z3199 126),(R Z7434 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5023 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R (R Z5678 u100 100) u124 124),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z6662,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3469⟩,⟨⟨(R u1 Z398 1),(R (R Z5312 u124 124) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5813 u117 117) u127 127),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2310,Z6826,Z2310,Z2310⟩,Z3708⟩,⟨⟨Z620,(R (R Z5417 u124 124) u127 127),Z620,Z620⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z6112,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u54 Z2720 54),Z7061,(R u54 Z2720 54),(R u54 Z2720 54)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4939,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5580 u93 93) u115 115) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,Z6468,Z1819,Z1819⟩,⟨Z3319,(R Z7517 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z296,(R (R Z5056 u124 124) u127 127),Z296,Z296⟩,⟨Z1079,(R Z5713 u117 117),Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z6732,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3525⟩,⟨⟨(R Z464 u12 12),(R (R Z5336 u93 93) u117 117),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z5852 u124 124) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2386 126),(R Z6853 u31 31),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3763⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5460 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6204,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2842,Z7145,Z2842,Z2842⟩,(R Z4249 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4965 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),(R Z5604 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1918 u117 117),Z6532,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z3357,Z7615,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z325 71),(R Z5241 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1125 u118 118),(R (R Z5746 u115 115) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6757,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3593⟩,⟨⟨Z512,Z5363,Z512,Z512⟩,⟨Z1337,Z5986,Z1337,Z1337⟩,⟨Z2423,Z6890,Z2423,Z2423⟩,Z3859⟩,⟨⟨Z704,(R (R Z5505 u117 117) u127 127),Z704,Z704⟩,⟨Z1650,Z6266,Z1650,Z1650⟩,⟨(R u121 Z2949 121),(R Z7243 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4442⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4989 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),(R (R Z5641 u114 114) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1959,(R (R Z6582 u31 31) u104 104),Z1959,Z1959⟩,⟨Z3417,(R (R Z7734 u28 28) u31 31),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z341 7),(R Z5279 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R (R Z5785 u117 117) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2220 108),Z6787,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3651⟩,⟨⟨(R u76 Z584 76),Z5390,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1388,Z6032,Z1388,Z1388⟩,⟨(R u108 Z2487 108),(R Z6954 u104 104),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3931⟩,⟨⟨(R u71 Z749 71),(R Z5533 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),(R Z6330 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z3021 57),(R Z7327 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4715 u117 117) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z800,(R (R Z5562 u93 93) u117 117),Z800,Z800⟩,⟨Z1771,Z6418,Z1771,Z1771⟩,⟨(R u126 Z3205 126),(R Z7446 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z269,(R Z5032 u117 117),Z269,Z269⟩,⟨Z1038,(R (R Z5686 u100 100) u127 127),Z1038,Z1038⟩,⟨(R u71 Z2021 71),(R Z6680 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3473⟩,⟨⟨(R u65 Z424 65),Z5319,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5824 u114 114) u117 117),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2325,(R Z6834 u104 104),Z2325,Z2325⟩,Z3716⟩,⟨⟨Z632,(R (R Z5429 u93 93) u124 124),Z632,Z632⟩,⟨(R u126 Z1539 126),(R Z6136 u31 31),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2732,Z7088,Z2732,Z2732⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4946 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z5587 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6484,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3323,Z7549,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z308 7),(R Z5207 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1088,(R Z5721 u117 117),Z1088,Z1088⟩,⟨(R u57 Z2099 57),(R Z6738 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3548⟩,⟨⟨Z476,Z5342,Z476,Z476⟩,⟨(R u121 Z1265 121),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2393 126),Z6863,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3821⟩,⟨⟨Z680,(R Z5475 u114 114),Z680,Z680⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z6214 u104 104),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),Z7155,(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩,(R Z4292 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4969 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R Z5613 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1922 u117 117),(R Z6542 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3375,(R Z7645 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5252 u100 100) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,Z5761,Z1129,Z1129⟩,⟨(R u108 Z2173 108),Z6766,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3615⟩,⟨⟨(R Z518 u12 12),(R Z5367 u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1341,(R Z5994 u31 31),Z1341,Z1341⟩,⟨(R Z2448 u127 127),Z6894,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3863⟩,⟨⟨(R u7 Z714 7),(R (R Z5515 u93 93) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1657,Z6284,Z1657,Z1657⟩,⟨(R u121 Z2956 121),(R Z7254 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4996 u100 100) u114 114),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5649 u117 117) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1975 u118 118),Z6602,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3427,(R (R Z7743 u28 28) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z361 71),(R Z5288 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R Z5794 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2224 108),Z6795,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3661⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5396 u127 127),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1392,Z6048,Z1392,Z1392⟩,⟨(R u57 Z2518 57),(R Z6972 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4056⟩,⟨⟨Z762,(R (R Z5537 u93 93) u115 115),Z762,Z762⟩,⟨Z1726,Z6352,Z1726,Z1726⟩,⟨(R u57 Z3031 57),(R (R Z7357 u28 28) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4648 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4928,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,(R (R Z5568 u93 93) u117 117),Z811,Z811⟩,⟨Z1790,Z6428,Z1790,Z1790⟩,⟨(R (R Z3232 u61 61) u64 64),Z7461,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z288,(R Z5038 u117 117),Z288,Z288⟩,⟨Z1049,(R (R (R Z5694 u100 100) u114 114) u117 117),Z1049,Z1049⟩,⟨Z2035,Z6715,Z2035,Z2035⟩,Z3500⟩,⟨⟨Z440,(R Z5325 u124 124),Z440,Z440⟩,⟨(R u84 Z1225 84),(R (R Z5833 u117 117) u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2344,(R Z6841 u28 28),Z2344,Z2344⟩,Z3737⟩,⟨⟨(R Z650 u93 93),(R Z5439 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1545 126),Z6180,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7102 u104 104),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4952 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z873,(R Z5591 u100 100),Z873,Z873⟩,⟨Z1879,Z6502,Z1879,Z1879⟩,⟨Z3333,(R Z7589 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z316 7),(R Z5225 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,(R Z5728 u117 117),Z1103,Z1103⟩,⟨(R u121 Z2121 121),Z6742,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3566⟩,⟨⟨(R u76 Z480 76),(R Z5350 u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1277 121),Z5956,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2403,(R Z6875 u104 104),Z2403,Z2403⟩,Z3830⟩,⟨⟨Z686,(R Z5484 u117 117),Z686,Z686⟩,⟨Z1633,Z6236,Z1633,Z1633⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z7178 u28 28),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,(R Z4306 u124 124)⟩⟩,⟨⟨⟨Z87,(R (R Z4975 u93 93) u117 117),Z87,Z87⟩,⟨(R u84 Z945 84),(R Z5621 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u54 Z1927 54),(R (R Z6552 u28 28) u104 104),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z3384,(R Z7689 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z333 71),(R Z5264 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R Z5768 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2202,Z6776,Z2202,Z2202⟩,Z3620⟩,⟨⟨Z535,Z5374,Z535,Z535⟩,⟨(R Z1365 u28 28),Z6006,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2452 u127 127),Z6900,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3875⟩,⟨⟨(R u71 Z733 71),(R (R Z5522 u93 93) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),Z6304,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2961 121),Z7275,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4497 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5008 u117 117),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1010 84),(R (R Z5661 u100 100) u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1984 7),Z6630,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3443,(R Z7751 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z366 71),(R Z5294 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u20 20),(R Z5800 u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2241,(R Z6809 u31 31),Z2241,Z2241⟩,Z3670⟩,⟨⟨Z599,(R Z5402 u127 127),Z599,Z599⟩,⟨(R u76 Z1423 76),(R Z6064 u28 28),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u54 Z2566 54),(R Z6995 u28 28),(R u54 Z2566 54),(R u54 Z2566 54)⟩,(R Z4098 u114 114)⟩,⟨⟨Z778,(R Z5544 u93 93),Z778,Z778⟩,⟨Z1743,(R Z6364 u28 28),Z1743,Z1743⟩,⟨(R u121 Z3060 121),Z7377,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4666 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4685 u114 114) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z785 76),(R Z5551 u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6392,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7413 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5017 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5671 u100 100) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1993 7),Z6652,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3452,(R Z7803 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5303 u115 115) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5807 u115 115) u117 117),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z6818,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,Z3694⟩,⟨⟨Z612,(R (R Z5408 u115 115) u117 117),Z612,Z612⟩,⟨(R u76 Z1432 76),Z6092,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2632,Z7046,Z2632,Z2632⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4936 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5575 u93 93) u114 114) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1815 u100 100) u115 115),Z6452,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u126 Z3306 126),(R Z7491 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z293,(R (R Z5046 u114 114) u127 127),Z293,Z293⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5704 u100 100) u117 117) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2054 u56 56),(R Z6726 u104 104),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3519⟩,⟨⟨(R Z461 u12 12),(R Z5332 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1239 57),(R (R Z5842 u114 114) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2380 126),(R Z6848 u31 31),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3759⟩,⟨⟨Z657,(R (R Z5450 u100 100) u117 117),Z657,Z657⟩,⟨(R Z1600 u93 93),(R Z6196 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2836,(R Z7134 u28 28),Z2836,Z2836⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4960 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z895,Z5601,Z895,Z895⟩,⟨Z1898,(R Z6514 u104 104),Z1898,Z1898⟩,⟨Z3352,(R Z7596 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z321 71),Z5237,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1116,(R (R Z5739 u114 114) u117 117),Z1116,Z1116⟩,⟨Z2136,Z6753,Z2136,Z2136⟩,Z3579⟩,⟨⟨Z486,(R (R Z5357 u100 100) u114 114),Z486,Z486⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5978,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2413,Z6887,Z2413,Z2413⟩,Z3841⟩,⟨⟨Z701,(R (R Z5497 u114 114) u124 124),Z701,Z701⟩,⟨Z1642,(R Z6256 u28 28),Z1642,Z1642⟩,⟨(R u57 Z2946 57),Z7220,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4983,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),(R Z5634 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u54 Z1940 54),(R Z6574 u31 31),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3412,(R Z7713 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z338 7),(R Z5276 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R (R Z5777 u114 114) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2213 u44 44),(R Z6783 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3645⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5381 u127 127),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1384,Z6020,Z1384,Z1384⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6939,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3885⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z6322,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z3018,(R Z7310 u28 28),Z3018,Z3018⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4692 u114 114) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z796 76),(R (R Z5558 u93 93) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1767,(R Z6410 u28 28),Z1767,Z1767⟩,⟨(R u126 Z3200 126),Z7437,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5025 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1025,(R (R Z5679 u100 100) u127 127),Z1025,Z1025⟩,⟨(R u71 Z2016 71),Z6664,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3470⟩,⟨⟨(R u65 Z418 65),(R Z5313 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1217 120),(R Z5817 u114 114),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6829 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3710⟩,⟨⟨Z621,(R Z5421 u93 93),Z621,Z621⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z6128,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u54 Z2723 54),(R Z7072 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4941,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5582 u93 93) u117 117) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z6472,Z1822,Z1822⟩,⟨Z3320,(R (R Z7526 u28 28) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z298,Z5198,Z298,Z298⟩,⟨(R u54 Z1080 54),(R Z5715 u124 124),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u57 Z2089 57),Z6733,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3545⟩,⟨⟨(R u76 Z469 76),(R (R Z5338 u93 93) u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1250 57),(R (R (R Z5853 u114 114) u115 115) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2388 126),Z6857,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3776⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5466,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1604 u127 127),Z6206,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2843,(R Z7147 u104 104),Z2843,Z2843⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4966 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z915 u114 114),(R Z5606 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1919,(R (R Z6534 u28 28) u31 31),Z1919,Z1919⟩,⟨Z3359,(R Z7618 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z326 71),(R Z5243 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1126 u118 118),(R (R Z5748 u117 117) u124 124),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6759 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3596⟩,⟨⟨(R Z514 u12 12),Z5364,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1338,Z5988,Z1338,Z1338⟩,⟨Z2428,(R Z6891 u28 28),Z2428,Z2428⟩,Z3860⟩,⟨⟨Z705,(R (R Z5509 u93 93) u100 100),Z705,Z705⟩,⟨Z1653,Z6268,Z1653,Z1653⟩,⟨(R u121 Z2952 121),(R Z7249 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4990 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5642 u114 114) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1968,(R (R Z6584 u31 31) u104 104),Z1968,Z1968⟩,⟨Z3422,(R (R (R Z7736 u28 28) u31 31) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z342 7),(R Z5281 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z5789,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2221 108),(R Z6788 u104 104),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3654⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5391 u114 114),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1389,Z6036,Z1389,Z1389⟩,⟨(R Z2504 u104 104),(R Z6961 u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3939⟩,⟨⟨(R u71 Z751 71),(R Z5534 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R Z6332 u104 104),Z1712,Z1712⟩,⟨(R u57 Z3022 57),(R Z7333 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4716 u117 117) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z801 76),(R (R Z5564 u93 93) u124 124),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1773,Z6420,Z1773,Z1773⟩,⟨(R u126 Z3206 126),(R (R Z7448 u28 28) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z270,(R Z5034 u124 124),Z270,Z270⟩,⟨Z1044,(R (R Z5687 u100 100) u114 114),Z1044,Z1044⟩,⟨(R u71 Z2022 71),(R Z6688 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3475⟩,⟨⟨(R u65 Z427 65),Z5320,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1222,(R (R Z5826 u114 114) u124 124),Z1222,Z1222⟩,⟨Z2330,Z6836,Z2330,Z2330⟩,Z3722⟩,⟨⟨(R Z646 u93 93),(R Z5431 u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u126 Z1541 126),Z6168,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2735,(R Z7090 u104 104),Z2735,Z2735⟩,Z4221⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4948 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R Z5588 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6492,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z3324,(R Z7568 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z309 7),(R Z5216 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u54 Z1089 54),(R Z5724 u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u121 Z2115 121),(R Z6739 u31 31),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3550⟩,⟨⟨(R u76 Z477 76),Z5344,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1270 121),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2394 126),Z6866,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3823⟩,⟨⟨Z681,(R Z5477 u117 117),Z681,Z681⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z6216 u104 104),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7157,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,(R Z4297 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4971 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R Z5615 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1923 u117 117),(R Z6544 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3376,(R Z7646 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5254 u100 100) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z5762 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2177 108),(R Z6769 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3616⟩,⟨⟨Z519,(R Z5369 u117 117),Z519,Z519⟩,⟨Z1355,(R Z5996 u31 31),Z1355,Z1355⟩,⟨Z2449,Z6895,Z2449,Z2449⟩,Z3864⟩,⟨⟨(R u7 Z716 7),(R (R Z5517 u93 93) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1658,Z6292,Z1658,Z1658⟩,⟨(R u121 Z2957 121),Z7265,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4477 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4998 u100 100) u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1007 84),(R (R Z5652 u124 124) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6610 u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3428,(R Z7747 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z362 71),(R Z5290 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5795 u127 127),Z1182,Z1182⟩,⟨Z2226,(R Z6796 u28 28),Z2226,Z2226⟩,Z3663⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5397 u114 114),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1393,Z6052,Z1393,Z1393⟩,⟨(R u57 Z2522 57),(R Z6982 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,(R Z4065 u93 93)⟩,⟨⟨Z768,(R (R Z5538 u93 93) u117 117),Z768,Z768⟩,⟨Z1729,Z6356,Z1729,Z1729⟩,⟨(R u57 Z3032 57),(R Z7359 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4650 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4929,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R (R Z5570 u93 93) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R Z6430 u104 104),Z1791,Z1791⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z7463 u104 104),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z289,(R Z5041 u127 127),Z289,Z289⟩,⟨(R Z1070 u93 93),(R (R (R Z5696 u100 100) u114 114) u124 124),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2041,Z6716,Z2041,Z2041⟩,Z3501⟩,⟨⟨Z446,(R Z5326 u127 127),Z446,Z446⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z5834 u117 117) u127 127),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2345,(R Z6842 u28 28),Z2345,Z2345⟩,Z3750⟩,⟨⟨(R Z651 u93 93),(R Z5441 u124 124),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u126 Z1546 126),Z6184,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7121,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4236 u115 115)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4953,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,(R (R Z5592 u100 100) u114 114),Z882,Z882⟩,⟨Z1885,Z6506,Z1885,Z1885⟩,⟨Z3337,(R Z7590 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z317 7),(R Z5227 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,(R Z5732 u114 114),Z1105,Z1105⟩,⟨(R u121 Z2123 121),(R Z6743 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3569⟩,⟨⟨(R u76 Z481 76),(R Z5351 u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1288,Z5962,Z1288,Z1288⟩,⟨Z2404,Z6882,Z2404,Z2404⟩,Z3833⟩,⟨⟨Z689,(R Z5488 u114 114),Z689,Z689⟩,⟨Z1635,Z6240,Z1635,Z1635⟩,⟨(R u57 Z2939 57),Z7181,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4370 u93 93)⟩⟩,⟨⟨⟨Z88,(R (R Z4977 u93 93) u124 124),Z88,Z88⟩,⟨(R u84 Z948 84),(R Z5626 u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1928,(R Z6558 u28 28),Z1928,Z1928⟩,⟨Z3385,(R Z7690 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z334,(R Z5266 u124 124),Z334,Z334⟩,⟨(R u7 Z1145 7),(R Z5770 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2204,Z6779,Z2204,Z2204⟩,Z3633⟩,⟨⟨Z545,Z5375,Z545,Z545⟩,⟨Z1372,Z6008,Z1372,Z1372⟩,⟨(R Z2453 u127 127),(R Z6912 u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3880⟩,⟨⟨(R u71 Z736 71),(R (R Z5523 u93 93) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),Z6308,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2963 121),(R Z7278 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4498 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5010 u124 124),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5662 u100 100) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1986 7),Z6632,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3445,(R (R Z7754 u28 28) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z368 71),(R Z5297 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5802 u114 114) u115 115),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u108 Z2269 108),Z6810,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3689⟩,⟨⟨Z602,(R (R Z5403 u114 114) u115 115),Z602,Z602⟩,⟨(R u84 Z1425 84),(R Z6068 u31 31),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u54 Z2567 54),(R (R Z6996 u28 28) u104 104),(R u54 Z2567 54),(R u54 Z2567 54)⟩,(R Z4100 u114 114)⟩,⟨⟨(R Z779 u12 12),(R (R Z5545 u93 93) u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1756,(R Z6368 u31 31),Z1756,Z1756⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7378 u104 104),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R Z4670 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4686 u114 114) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z788,(R Z5552 u93 93),Z788,Z788⟩,⟨(R Z1763 u114 114),Z6400,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u126 Z3195 126),Z7416,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5019 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5674 u100 100) u114 114),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1995 7),(R Z6654 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3454,(R Z7809 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z5308 u117 117) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1209 84),(R (R Z5810 u115 115) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2295,Z6821,Z2295,Z2295⟩,Z3696⟩,⟨⟨Z615,(R (R Z5413 u117 117) u124 124),Z615,Z615⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6100,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2634 u52 52),(R Z7048 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4937,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5576 u93 93) u114 114) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z6456 u28 28),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z3317,(R Z7502 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z294,(R (R Z5052 u117 117) u124 124),Z294,Z294⟩,⟨Z1076,Z5710,Z1076,Z1076⟩,⟨(R Z2055 u56 56),Z6728,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3521⟩,⟨⟨(R Z462 u12 12),(R Z5333 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1242 57),(R (R Z5848 u117 117) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2382 126),(R Z6849 u31 31),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3760⟩,⟨⟨Z663,(R (R Z5453 u100 100) u127 127),Z663,Z663⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6200 u31 31),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2839,(R Z7138 u31 31),Z2839,Z2839⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4962 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z901 84),(R Z5602 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1899,(R Z6516 u104 104),Z1899,Z1899⟩,⟨Z3353,(R Z7607 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z322 71),Z5239,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1119,(R (R Z5741 u114 114) u124 124),Z1119,Z1119⟩,⟨Z2145,(R Z6754 u28 28),Z2145,Z2145⟩,Z3589⟩,⟨⟨Z491,(R (R Z5359 u100 100) u117 117),Z491,Z491⟩,⟨Z1322,Z5980,Z1322,Z1322⟩,⟨Z2418,Z6888,Z2418,Z2418⟩,Z3854⟩,⟨⟨Z702,(R (R Z5498 u114 114) u127 127),Z702,Z702⟩,⟨Z1643,(R Z6260 u31 31),Z1643,Z1643⟩,⟨(R u57 Z2947 57),(R Z7222 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4985 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5638 u114 114) u115 115),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1955,(R Z6576 u31 31),Z1955,Z1955⟩,⟨Z3413,Z7715,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z339 7),Z5277,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R (R Z5778 u114 114) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2214 u44 44),Z6785,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3647⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5384 u114 114),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1385,Z6028,Z1385,Z1385⟩,⟨(R u108 Z2481 108),(R Z6941 u104 104),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3886⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z6324,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z3019 57),(R Z7322 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4565 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4696 u115 115) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z797 76),(R Z5559 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1768,(R Z6412 u28 28),Z1768,Z1768⟩,⟨(R u126 Z3202 126),(R Z7439 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z247,Z5029,Z247,Z247⟩,⟨Z1027,(R Z5680 u100 100),Z1027,Z1027⟩,⟨(R u71 Z2018 71),Z6672,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3471⟩,⟨⟨(R u65 Z421 65),Z5314,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),(R Z5819 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6831,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3713⟩,⟨⟨Z623,(R (R Z5425 u93 93) u114 114),Z623,Z623⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z6130 u28 28),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u54 Z2725 54),Z7075,(R u54 Z2725 54),(R u54 Z2725 54)⟩,Z4213⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4944,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,(R Z6474 u104 104),Z1825,Z1825⟩,⟨Z3321,(R (R Z7534 u31 31) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z304 7),(R Z5202 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R Z5716 u127 127),Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z6735,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3546⟩,⟨⟨(R u76 Z470 76),(R (R Z5339 u93 93) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1253 57),(R (R (R Z5856 u114 114) u115 115) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u126 Z2390 126),(R Z6858 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3784⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5467 u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6208,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2848 u56 56),Z7152,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4289 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4967 u93 93) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R Z5607 u127 127),Z917,Z917⟩,⟨(R Z1920 u117 117),(R (R Z6536 u28 28) u31 31),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3372,(R Z7624 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z327 71),(R Z5249 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u118 118),(R (R Z5749 u117 117) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6761,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3613⟩,⟨⟨(R Z515 u12 12),Z5365,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1339,(R Z5990 u28 28),Z1339,Z1339⟩,⟨Z2438,(R Z6892 u31 31),Z2438,Z2438⟩,Z3861⟩,⟨⟨(R u7 Z707 7),(R Z5510 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1654,Z6272,Z1654,Z1654⟩,⟨(R u121 Z2953 121),(R Z7250 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z4994 u100 100),Z141,Z141⟩,⟨(R u84 Z1004 84),(R (R Z5643 u115 115) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6592 u31 31),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z3424,(R Z7741 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z343 7),(R Z5284 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z5790 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2222 108),Z6790,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3656⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5393 u117 117),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1390,Z6040,Z1390,Z1390⟩,⟨(R u57 Z2509 57),Z6965,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3947⟩,⟨⟨Z754,(R Z5535 u93 93),Z754,Z754⟩,⟨Z1723,Z6340,Z1723,Z1723⟩,⟨(R u57 Z3029 57),Z7346,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4605 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4719 u117 117) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z803 76),(R (R Z5565 u93 93) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1787,Z6422,Z1787,Z1787⟩,⟨(R u126 Z3209 126),(R Z7450 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z271,(R Z5035 u127 127),Z271,Z271⟩,⟨Z1046,(R (R Z5689 u100 100) u117 117),Z1046,Z1046⟩,⟨(R u71 Z2023 71),Z6708,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3495⟩,⟨⟨(R u65 Z430 65),(R Z5321 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1223 120),(R (R Z5827 u114 114) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2336,(R (R Z6839 u28 28) u31 31),Z2336,Z2336⟩,Z3733⟩,⟨⟨Z647,Z5433,Z647,Z647⟩,⟨(R u126 Z1542 126),Z6172,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7097 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4224⟩⟩,⟨⟨⟨Z35,(R Z4950 u124 124),Z35,Z35⟩,⟨Z859,(R Z5589 u100 100),Z859,Z859⟩,⟨Z1871,(R Z6496 u28 28),Z1871,Z1871⟩,⟨Z3326,(R Z7578 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z314 7),(R Z5218 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u54 Z1092 54),Z5725,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u121 Z2117 121),Z6740,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3563⟩,⟨⟨(R u76 Z478 76),(R Z5346 u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1271 121),(R (R (R Z5868 u115 115) u124 124) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2401,(R Z6869 u104 104),Z2401,Z2401⟩,Z3824⟩,⟨⟨Z682,(R Z5480 u127 127),Z682,Z682⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z6224,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7158 u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4298 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4972 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z942 u20 20),(R Z5616 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1924,(R Z6548 u28 28),Z1924,Z1924⟩,⟨Z3380,(R (R Z7647 u28 28) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5257 u100 100) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R Z5766 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2187,Z6771,Z2187,Z2187⟩,Z3618⟩,⟨⟨(R u76 Z522 76),(R Z5371 u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5998,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2450 u127 127),(R Z6896 u104 104),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3866⟩,⟨⟨(R u7 Z720 7),(R (R Z5519 u93 93) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z6296,Z1659,Z1659⟩,⟨(R u121 Z2959 121),(R Z7267 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4479 u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5001 u100 100) u127 127),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1008 84),(R (R Z5657 u100 100) u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1977,Z6618,Z1977,Z1977⟩,⟨Z3430,(R Z7748 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z363 71),(R Z5291 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,(R Z5796 u114 114),Z1184,Z1184⟩,⟨Z2232,(R Z6801 u104 104),Z2232,Z2232⟩,Z3665⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5399 u117 117),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1421,Z6056,Z1421,Z1421⟩,⟨(R u57 Z2524 57),(R Z6993 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R Z4067 u93 93)⟩,⟨⟨Z772,(R (R Z5541 u93 93) u127 127),Z772,Z772⟩,⟨Z1734,Z6360,Z1734,Z1734⟩,⟨(R u57 Z3033 57),Z7370,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4652 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4930,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R (R Z5571 u93 93) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1802,(R Z6432 u104 104),Z1802,Z1802⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z7469 u104 104),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z290,(R (R Z5042 u114 114) u115 115),Z290,Z290⟩,⟨(R Z1072 u117 117),(R (R (R Z5697 u100 100) u114 114) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2048,Z6718,Z2048,Z2048⟩,Z3503⟩,⟨⟨Z450,(R Z5327 u93 93),Z450,Z450⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5838 u114 114) u115 115),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2346,(R (R Z6843 u28 28) u104 104),Z2346,Z2346⟩,Z3754⟩,⟨⟨Z652,(R Z5443 u100 100),Z652,Z652⟩,⟨(R Z1547 u93 93),Z6188,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7123 u104 104),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4237 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4954 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),(R (R Z5597 u100 100) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1893,Z6508,Z1893,Z1893⟩,⟨Z3339,(R Z7591 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5229 u93 93) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,(R Z5734 u117 117),Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z6745,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3570⟩,⟨⟨(R u76 Z482 76),(R Z5354 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5964,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2407,Z6884,Z2407,Z2407⟩,Z3835⟩,⟨⟨Z692,(R Z5490 u117 117),Z692,Z692⟩,⟨Z1637,Z6244,Z1637,Z1637⟩,⟨(R u57 Z2940 57),Z7195,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4978 u93 93) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u115 115),(R Z5628 u117 117),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u54 Z1934 54),(R Z6560 u28 28),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3386,(R (R Z7692 u28 28) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z335 7),(R Z5267 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5772 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z6780,Z2207,Z2207⟩,Z3635⟩,⟨⟨(R u76 Z573 76),(R Z5376 u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1373,(R Z6010 u104 104),Z1373,Z1373⟩,⟨Z2454,(R Z6922 u28 28),Z2454,Z2454⟩,Z3881⟩,⟨⟨(R u71 Z739 71),(R (R Z5524 u93 93) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),(R Z6310 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2964 121),(R Z7284 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4524⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5013,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5665 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1987 7),(R Z6634 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3446,(R (R Z7760 u28 28) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z5299 u114 114) u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5803 u114 114) u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6811,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3690⟩,⟨⟨Z605,(R (R Z5404 u114 114) u117 117),Z605,Z605⟩,⟨(R u76 Z1426 76),Z6076,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u54 Z2579 54),(R Z6998 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,(R Z4105 u117 117)⟩,⟨⟨(R Z780 u12 12),(R (R Z5547 u93 93) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6376,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7380,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4672 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29545 ok29545)
