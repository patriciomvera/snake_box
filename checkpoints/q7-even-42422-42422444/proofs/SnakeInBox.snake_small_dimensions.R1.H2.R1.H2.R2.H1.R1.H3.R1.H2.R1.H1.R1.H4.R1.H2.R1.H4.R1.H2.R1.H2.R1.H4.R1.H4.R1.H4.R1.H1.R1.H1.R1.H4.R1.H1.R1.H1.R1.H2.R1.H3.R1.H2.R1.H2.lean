import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s30816 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94561892663307) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 819749694074175532) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 1008911876090413120) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098570) (lf 1130534361910591562) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 95118293082253) (lf 1026932871938015243) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267570048622602) (lf 7822239241346715402292) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 131949851967574) (lf 1695823) (lf 1695823)) (node (lf 2007221) (lf 972878683977744396) (lf 2007221) (lf 2007221))) (node (node (lf 46732801155093) (lf 819738703521300504) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686381) (lf 9150620987438333214772) (lf 16174686381) (lf 16174686381)) (node (lf 12618104422856315822102) (lf 1130517864806744072) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3162391) (lf 855785095410728998) (lf 3162391) (lf 3162391))) (node (node (lf 50031738740763) (lf 8264952078723155656732) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622809) (lf 954868679756480570) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664121374) (lf 1103475378200330276) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3440987))) (node (node (node (lf 1335443) (lf 94567329153068) (lf 1335443) (lf 1335443)) (node (lf 10773348927598900822020) (lf 94566456180780) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5973254153) (lf 1035933474525855808) (lf 5973254153) (lf 5973254153)) (node (lf 69826438324303) (lf 828744803935240200) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647215) (lf 1117015860944044043) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 1080962874132086836) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 9150612004428334268512) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 882806691967041556) (lf 2039929) (lf 2039929))) (node (node (lf 117110136348821) (lf 8043699234030272217112) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 100062672142390) (lf 12282388627) (lf 12282388627)) (node (lf 5973385241) (lf 1103478675124649996) (lf 5973385241) (lf 5973385241)) (node (lf 3227941) (lf 8191210146121038413866) (lf 3227941) (lf 3227941))) (node (node (lf 10537361557) (lf 1026906483658801180) (lf 10537361557) (lf 10537361557)) (node (lf 35738356244535) (lf 1008922871206674490) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321433) (lf 1103496269055787046) (lf 15101321433) (lf 15101321433)) (lf 3391851))) (node (node (node (lf 10000343173) (lf 100064886734902) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 8412634126500250615852) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 1026932873683042380) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192107217) (lf 7969849198544423469064) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5435957261) (lf 6715317487938654404632) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 8486421107193269551156) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670224) (lf 1117019159479009382) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1720444884563640414) (lf 8191120063133374562326) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 819742003801809042) (lf 8486484142194890063896) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 105015777091751) (lf 918834387998048310) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 138001058529300) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 936856486981271620) (lf 3391797) (lf 3391797))) (node (node (lf 1302679) (lf 9150539909450900865052) (lf 1302679) (lf 1302679)) (node (lf 105565935485086) (lf 1080983764853276730) (lf 105565935485086) (lf 105565935485086)) (node (lf 1876069) (lf 1130507971886301232) (lf 1876069) (lf 1876069)) (lf 3506553))) (node (node (node (lf 10268778629) (lf 123154631229498) (lf 10268778629) (lf 10268778629)) (node (lf 11879637129) (lf 8855464070661142249516) (lf 11879637129) (lf 11879637129)) (node (lf 1495239061920055308) (lf 1117009263874359380) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007251) (lf 7231790286609372577804) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 7084360455804573614104) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622125) (lf 1116991671688151092) (lf 35737416622125) (lf 35737416622125)) (node (lf 1531272257522401300) (lf 1103472077786349576) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178761) (lf 936849887898239002) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007063) (lf 7822194192156302082076) (lf 119309428007063) (lf 119309428007063)) (node (lf 136901614297269) (lf 1008906380545622070) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305037) (lf 1130517865746268182) (lf 15101305037) (lf 15101305037)) (node (lf 3440973) (lf 8781587032269226901566) (lf 3440973) (lf 3440973))) (node (node (lf 12953297049) (lf 1080949680932519964) (lf 12953297049) (lf 12953297049)) (node (lf 1663171) (lf 126452293746746) (lf 1663171) (lf 1663171)) (node (lf 135805726941351) (lf 138003608961118) (lf 135805726941351) (lf 135805726941351)) (lf 981868287690473483)))) (node (node (node (node (lf 286731) (lf 954857688331354156) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 819749697295401004) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878448541828) (lf 105561572687936) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175177957) (lf 1130534362313244752) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552966797) (lf 112159515197516) (lf 112711552966797) (lf 112711552966797)) (node (lf 95669055742090) (lf 8855256909476329340980) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989323) (lf 9150593986731289870426) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 7674728317161321299980) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516071190675) (lf 1026904284635545624) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460881) (lf 98964503085108) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882133) (lf 1130525561388253192) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293463) (lf 972878685722574886) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 8855247889082935050268) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 1026926274868150330) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269373598) (lf 138001058660388) (lf 123160269373598) (lf 123160269373598)) (lf 3318163))) (node (node (node (lf 1089541) (lf 864790088797028363) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 8043645201829859950636) (lf 125905692565667) (lf 125905692565667)) (node (lf 729097) (lf 1116998268758081600) (lf 729097) (lf 729097)) (node (lf 132507192058031) (lf 7231817306008113594376) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433745) (lf 1080989262411497483) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 7822284277342989189172) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965261) (lf 1117015861346893920) (lf 7583965261) (lf 7583965261)) (node (lf 136905708437688) (lf 1071957876316946452) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7822230220957885309074) (lf 8412670144302153367576) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973740197) (lf 7822284278442500816950) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769369) (lf 1130514566540247052) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260711) (lf 7453340386469849055280) (lf 3260711) (lf 3260711))) (node (node (lf 10537312397) (lf 7822284264148849655836) (lf 10537312397) (lf 10537312397)) (node (lf 34638576148527) (lf 1080980466318344250) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305041) (lf 1103478677137915946) (lf 15101305041) (lf 15101305041)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 100062672109579) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 918828890439909420) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 981897982156300426) (lf 1080976069211586636) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132507124990160) (lf 8191237149027105013768) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 9731940489) (lf 8855139800492854706200) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 954862082821095476) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1117019159881777254) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 999900282413105174) (lf 3195139) (lf 3195139))) (node (node (lf 100066162565266) (lf 8412724187497681911832) (lf 100066162565266) (lf 100066162565266)) (node (lf 135802102669463) (lf 1008906378532274230) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558297154224209946) (lf 1130517865612050452) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522871) (lf 972888582535184458) (lf 3522871) (lf 3522871))) (node (node (lf 12819095707) (lf 8412724189696705167388) (lf 12819095707) (lf 12819095707)) (node (lf 4362592305) (lf 1035951066443415610) (lf 4362592305) (lf 4362592305)) (node (lf 1099008066820260036) (lf 1130517867491098672) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3416479))) (node (node (node (lf 221195) (lf 126453166161978) (lf 221195) (lf 221195)) (node (lf 12416491657) (lf 8855473077860397006892) (lf 12416491657) (lf 12416491657)) (node (lf 112713566560397) (lf 1026940568519524438) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 8191020978444014092300) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 8043591147639215128600) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446929) (lf 981883683269722164) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510599237781) (lf 1103475376321282056) (lf 121510599237781) (lf 121510599237781)) (node (lf 3178765) (lf 8191210137324945391642) (lf 3178765) (lf 3178765))) (node (node (lf 101715094446217) (lf 8412490002516081475612) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 9150611981338590085174) (lf 12416639129) (lf 12416639129)) (node (lf 14832738461) (lf 1130494776270176282) (lf 14832738461) (lf 14832738461)) (node (lf 3375445) (lf 7969903274725300846660) (lf 3375445) (lf 3375445))) (node (node (lf 15101075613) (lf 7084360466799689891884) (lf 15101075613) (lf 15101075613)) (node (lf 15235375299) (lf 1117024657037197370) (lf 15235375299) (lf 15235375299)) (node (lf 7584145509) (lf 1130517868430622782) (lf 7584145509) (lf 7584145509)) (lf 810733698323546123)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026915279751708683) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 94563771826220) (lf 15235080355) (lf 15235080355)) (node (lf 1687746) (lf 8412724209487914467392) (lf 1687746) (lf 1687746)) (node (lf 15906676909) (lf 1130534362850115672) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980976582794) (lf 126450683002891) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 918833285130829876) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712335) (lf 1035947769519194202) (lf 1712335) (lf 1712335)) (node (lf 8523800631) (lf 5682272796012252938260) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283283) (lf 1116976278525132824) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855301943827497320592) (lf 864791188308705334) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287348761) (lf 1130484879725854732) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195163) (lf 7969876236634862157862) (lf 3195163) (lf 3195163))) (node (node (lf 711654513434574986) (lf 7822239228152575868956) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 483357) (lf 1116998268757737530) (lf 483357) (lf 483357)) (node (lf 1843297) (lf 1130517866685792292) (lf 1843297) (lf 1843297)) (lf 3490145))) (node (node (node (lf 4630585349) (lf 981883680853491723) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 864785693569187884) (lf 15369347237) (lf 15369347237)) (node (lf 58829979623499) (lf 1116998269160849472) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436039342) (lf 882806691161735176) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1695883) (lf 126452293746699) (lf 1695883) (lf 1695883)) (node (lf 1062946280693858444) (lf 8412580087702768582708) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178595533) (lf 1035953267077333092) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056411) (lf 7969876226739257507860) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 954846692342661144) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319124) (lf 8412580088802280210486) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136903762026649) (lf 1130534357749841932) (lf 136903762026649) (lf 136903762026649)) (node (lf 3195179) (lf 7969930285327948841008) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 9150449837458353291292) (lf 1302559) (lf 1302559)) (node (lf 96114251527134608856825886) (lf 123151745466426) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6913040483) (lf 1130507971483648042) (lf 6913040483) (lf 6913040483)) (lf 3359091))) (node (node (node (lf 13221798021) (lf 105557411708939) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 1026915279752052780) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921925) (lf 1117009263874195540) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506990543024) (lf 5534689831825006821388) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1187977) (lf 774702702684110872) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 954862084163272756) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 1117024657439916144) (lf 14295916691) (lf 14295916691)) (node (lf 3285391) (lf 7453367393773962166294) (lf 3285391) (lf 3285391))) (node (node (lf 48929945346057) (lf 9150611964845915668504) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925158) (lf 8265123229802647207990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 1130493676490096662) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277119) (lf 999917876880851032) (lf 3277119) (lf 3277119))) (node (node (lf 14966841503) (lf 8486529180390187106332) (lf 14966841503) (lf 14966841503)) (node (lf 12953526449) (lf 1035953265466703930) (lf 12953526449) (lf 12953526449)) (node (lf 1099008066820014244) (lf 1130534360165761072) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3441023))) (node (node (node (lf 1269899) (lf 131950724382778) (lf 1269899) (lf 1269899)) (node (lf 96768164659336) (lf 1116987273641803820) (lf 96768164659336) (lf 96768164659336)) (node (lf 130306155323533) (lf 1026943867054456918) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056371) (lf 7674521151578461880332) (lf 2056371) (lf 2056371))) (node (node (lf 12013756563) (lf 810731502924365848) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 8855446060660679245876) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9003002018649834406036) (lf 134702523547656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293453) (lf 7010555471708161441828) (lf 3293453) (lf 3293453))) (node (node (lf 14563877001) (lf 9150359765465805717532) (lf 14563877001) (lf 14563877001)) (node (lf 106115288703129) (lf 1035927978309894198) (lf 106115288703129) (lf 106115288703129)) (node (lf 69825498701915) (lf 1130507970409906202) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490133) (lf 8781623070961850581072) (lf 3490133) (lf 3490133))) (node (node (lf 864778000343957648) (lf 8043591158634331406380) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 6778626117) (lf 918839885556187200) (lf 6778626117) (lf 6778626117)) (node (lf 925799) (lf 1130514570298343492) (lf 925799) (lf 925799)) (lf 981870486713761803)))) (node (node (node (node (lf 1597573) (lf 94565113888779) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1035922479140782124) (lf 1351717) (lf 1351717)) (node (lf 15436726466) (lf 8486529200181396406336) (lf 15436726466) (lf 15436726466)) (node (lf 62129856929895) (lf 7231754255613330292744) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385041) (lf 119856096428122) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 1008905279020417076) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1080983765792981082) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 6493992585651732906004) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108257235077) (lf 8412580072309605793816) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282405043) (lf 981884780365168694) (lf 12282405043) (lf 12282405043)) (node (lf 6510288981) (lf 1130493675819008012) (lf 6510288981) (lf 6510288981)) (node (lf 3326235) (lf 972878685991010346) (lf 3326235) (lf 3326235))) (node (node (lf 1286173) (lf 864776894657544220) (lf 1286173) (lf 1286173)) (node (lf 434221) (lf 112157300195386) (lf 434221) (lf 434221)) (node (lf 1585320401457315920) (lf 134702523793446) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457381))) (node (node (node (lf 2483200005) (lf 1080962874132037643) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 7822338316140471222316) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291179273090748661770) (lf 8265123241897275113548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211025) (lf 999900281473581064) (lf 7584211025) (lf 7584211025))) (node (node (lf 927837191354318986) (lf 8456585227) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 4228259887) (lf 9150449850652492824628) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 9150666049822886068324) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007261) (lf 7010456384819777716246) (lf 2007261) (lf 2007261))) (node (node (lf 84023517546408279781031942) (lf 1116976278525362200) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 864791192469504054) (lf 1499191) (lf 1499191)) (node (lf 136354006204568) (lf 1130496974890811412) (lf 136354006204568) (lf 136354006204568)) (node (lf 3178801) (lf 972881985465417790) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 954848888681562140) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372703) (lf 8456421434) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789635) (lf 1130522265135022122) (lf 15369789635) (lf 15369789635)) (lf 3375481))) (node (node (node (lf 1122313) (lf 5771837451) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 981879285223211052) (lf 11879637157) (lf 11879637157)) (node (lf 1495239061920104516) (lf 9150611997831264501844) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1666396739890462770) (lf 6272559594774731063308) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1712273) (lf 9150359763266782461976) (lf 1712273) (lf 1712273)) (node (lf 16040452263) (lf 1026919677798563892) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 1130484879457419272) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 8191327228716233981974) (lf 3449251) (lf 3449251))) (node (node (lf 10268893321) (lf 6641602571436743295004) (lf 10268893321) (lf 10268893321)) (node (lf 9076653868811560468630) (lf 981884782781349942) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 134702523662358) (lf 14832853205) (lf 14832853205)) (node (lf 3195211) (lf 7969876249829001691198) (lf 3195211) (lf 3195211))) (node (node (lf 12953313433) (lf 8855473069064303984668) (lf 12953313433) (lf 12953313433)) (node (lf 1614019) (lf 125352782102586) (lf 1614019) (lf 1614019)) (node (lf 16040911075) (lf 134704134553680) (lf 16040911075) (lf 16040911075)) (lf 774702708119928856))) (node (node (node (lf 42334217805837) (lf 1035933474257109003) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 1116987274044571692) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1117018059967332438) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224480056518695862450) (lf 7010555458514021908492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 29138736029715) (lf 819738698957897752) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953460911) (lf 9150611980239078457396) (lf 12953460911) (lf 12953460911)) (node (lf 52232775720983) (lf 1130511267736879112) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260687) (lf 7674701308757696561188) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 7527082315773431414812) (lf 1269787) (lf 1269787)) (node (lf 136901614280857) (lf 9150666024534118629430) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825364451407) (lf 1130522264061280282) (lf 69825364451407) (lf 69825364451407)) (lf 3424599)) (node (node (lf 1008911880251703440) (lf 810742498040643628) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 125907840311491) (lf 8855392024062220468288) (lf 125907840311491) (lf 125907840311491)) (node (lf 991333) (lf 1130534361507938372) (lf 991333) (lf 991333)) (lf 810742494416699403))))) (node (node (node (node (node (lf 286725) (lf 94567328596012) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 7527091331768779194412) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 1026926274868330560) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098538) (lf 1103500669920936016) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112710479126669) (lf 1035940071326973963) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 819754093999734836) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 136347898544214) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 7231979437793722482700) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 864774695634288664) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766673) (lf 1035926878798266420) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 1103500665089097736) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 882806693175001126) (lf 3211543) (lf 3211543))) (node (node (lf 85231410240267290920763402) (lf 8412526031313100505116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9150449853405433594008) (lf 105558888153146) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 123710025195679) (lf 1130496975964553252) (lf 123710025195679) (lf 123710025195679)) (lf 3473755))) (node (node (node (lf 1597587) (lf 819754091852234763) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 7527136367765052981292) (lf 11611185315) (lf 11611185315)) (node (lf 565257) (lf 8855473088855513284672) (lf 565257) (lf 565257)) (node (lf 110620845065368920025317422) (lf 7010438362724686807048) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81605370723245044590002182) (lf 1117015862219309152) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 1116991671687921716) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 8855473106447699329120) (lf 1712209) (lf 1712209)) (node (lf 206716307161176) (lf 936849887495585812) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117110136283269) (lf 8412634115505134338072) (lf 117110136283269) (lf 117110136283269)) (node (lf 819754100241744018) (lf 1116992771199549494) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526426865689) (lf 1130500272888872972) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162407) (lf 8191327239711350259754) (lf 3162407) (lf 3162407))) (node (node (lf 10537361549) (lf 85769020981276) (lf 10537361549) (lf 10537361549)) (node (lf 35738356244511) (lf 1026937269984591930) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321425) (lf 1130517866820010022) (lf 15101321425) (lf 15101321425)) (lf 3457387))) (node (node (node (lf 11074084997) (lf 918834388870463542) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 8486421102795223040044) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410282221763) (lf 8855473095452583051340) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192107185) (lf 7453367386077380771848) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3288473609) (lf 702645108646051864) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 8855355988668131672116) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898653840) (lf 126452293779558) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1720444884563640382) (lf 855785094336987158) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 86871620378770) (lf 981868288764755992) (lf 86871620378770) (lf 86871620378770)) (node (lf 105015777091735) (lf 8412670160794827784246) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 1130507970007253012) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522869) (lf 972885284000301124) (lf 3522869) (lf 3522869))) (node (node (lf 1564831) (lf 954848891365916700) (lf 1564831) (lf 1564831)) (node (lf 864796144030826654) (lf 1117012562409111610) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778560549) (lf 1130511270421233712) (lf 6778560549) (lf 6778560549)) (lf 3539321))) (node (node (node (lf 10268844169) (lf 125351036928011) (lf 10268844169) (lf 10268844169)) (node (lf 12416508041) (lf 9150611975841031946284) (lf 12416508041) (lf 12416508041)) (node (lf 114912724082885) (lf 9150666041026793046100) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007219) (lf 7453151215494289850380) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 7527082313574408159256) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605713) (lf 98964502921268) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307530437) (lf 1130493675550572552) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211529) (lf 972878684917268506) (lf 3211529) (lf 3211529))) (node (node (lf 10268876937) (lf 774704903586414620) (lf 10268876937) (lf 10268876937)) (node (lf 12953526455) (lf 8486529194683838267446) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 1130525562327777302) (lf 15101304989) (lf 15101304989)) (node (lf 3457357) (lf 8191327250706466537534) (lf 3457357) (lf 3457357))) (node (node (lf 15100780697) (lf 1116978477951549468) (lf 15100780697) (lf 15100780697)) (node (lf 1728707) (lf 131948912394298) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 138004682702958) (lf 16040911015) (lf 16040911015)) (lf 1035911484024225803)))) (node (node (node (node (lf 286739) (lf 94567328825388) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 819749698637578284) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 8412697187890150195264) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175177933) (lf 1103503968992739416) (lf 16175177933) (lf 16175177933))) (node (node (lf 6346382602072256233604) (lf 116554004594699) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 94569476931722) (lf 9150404814656219037748) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731147) (lf 9150612001129799385178) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 7969876222341210996748) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108257235091) (lf 1035911484024504344) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174817457) (lf 9150666023434607001652) (lf 16174817457) (lf 16174817457)) (node (lf 48934106603545) (lf 1103512759717183496) (lf 48934106603545) (lf 48934106603545)) (node (lf 3408153) (lf 999900283486847014) (lf 3408153) (lf 3408153))) (node (node (lf 87421711769747) (lf 9150395794262824747036) (lf 87421711769747) (lf 87421711769747)) (node (lf 532539) (lf 1035933474257109050) (lf 532539) (lf 532539)) (node (lf 1008928926708908190) (lf 1130507971080994852) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375457))) (node (node (node (lf 872488965) (lf 918833285130780683) (lf 872488965) (lf 872488965)) (node (lf 125906229436579) (lf 8265006130714777223212) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 105561572851776) (lf 1663051) (lf 1663051)) (node (lf 131957436235982) (lf 7674539163777948139528) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695889) (lf 126450951569419) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907620) (lf 864790090273521716) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 1035953265735155812) (lf 62128917192781) (lf 62128917192781)) (node (lf 1121531563521802424) (lf 7674701299961603538964) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7822230218758660702340) (lf 8486457120597125791768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 864791189785149494) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901657) (lf 1103496267310956556) (lf 8120901657) (lf 8120901657)) (node (lf 3309863) (lf 7674701315354766327856) (lf 3309863) (lf 3309863))) (node (node (lf 14832345237) (lf 8265006121918684200988) (lf 14832345237) (lf 14832345237)) (node (lf 69823216705591) (lf 1117009263874179130) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272273) (lf 1130500274902138922) (lf 15101272273) (lf 15101272273)) (lf 3309935))) (node (node (node (lf 13221601413) (lf 100064887128118) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 8412670155297269645356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981896882577490058) (lf 1008922871206690900) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507124990128) (lf 7674755336560062316552) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1187981) (lf 9150287705672744402968) (lf 1187981) (lf 1187981)) (node (lf 11879702695) (lf 8265096207105371308084) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 1117024657037197418) (lf 6107619411) (lf 6107619411)) (node (lf 3219847) (lf 1071957876451164182) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 9150593950447406153752) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 1026920777310191670) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558295504352788506) (lf 1130525562193559572) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162431) (lf 972891881070067792) (lf 3162431) (lf 3162431))) (node (node (lf 14966579355) (lf 8486511165991677591580) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 123152416636986) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099008066820260004) (lf 1103500667773452336) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359103))) (node (node (node (lf 352267) (lf 7114014727) (lf 352267) (lf 352267)) (node (lf 12416589961) (lf 9150620983040286703660) (lf 12416589961) (lf 12416589961)) (node (lf 121510062301381) (lf 119853881704534) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023603) (lf 8781316788803793485836) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 8264952076524132401176) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 8412724202890844700724) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307415701) (lf 1130496974085505032) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195149) (lf 7674728324857902694426) (lf 3195149) (lf 3195149))) (node (node (lf 119307280490633) (lf 8486276978811053899804) (lf 119307280490633) (lf 119307280490633)) (node (lf 16711622839) (lf 1026920779055136822) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 1130496975293464602) (lf 1826911) (lf 1826911)) (node (lf 3391829) (lf 7969930296323065118788) (lf 3391829) (lf 3391829))) (node (node (lf 12953264273) (lf 7527082324569524437036) (lf 12953264273) (lf 12953264273)) (node (lf 1613893) (lf 131949851967546) (lf 1613893) (lf 1613893)) (node (lf 8121016421) (lf 1130522266477199422) (lf 8121016421) (lf 8121016421)) (lf 85765799510027)))) (node (node (node (node (lf 1138821) (lf 1026915282369413164) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 981879282807029804) (lf 12013887651) (lf 12013887651)) (node (lf 15436726466) (lf 8486511185782886891584) (lf 15436726466) (lf 15436726466)) (node (lf 15906480301) (lf 1130534363252768862) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980775231620) (lf 8456421387) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288703019) (lf 954862082686664756) (lf 3288703019) (lf 3288703019)) (node (lf 14966989007) (lf 1080983764853407834) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 828744804740546580) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516339658901) (lf 83571339903000) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 918834384642457654) (lf 3691421747) (lf 3691421747)) (node (lf 8120901719) (lf 1130485979237498892) (lf 8120901719) (lf 8120901719)) (node (lf 3244315) (lf 8191327237512327004198) (lf 3244315) (lf 3244315))) (node (node (lf 981871590655615114) (lf 8855256896282189807644) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 532533) (lf 105561572507706) (lf 532533) (lf 532533)) (node (lf 53332690018385) (lf 1130534359360454692) (lf 53332690018385) (lf 53332690018385)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 1026919677798285323) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 8855301941074556616748) (lf 12148056197) (lf 12148056197)) (node (lf 58829979639883) (lf 8855392030659290234956) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317645164718) (lf 909828288926007304) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433759) (lf 131948912394247) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 8486367063997741006900) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 1080989262411546724) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056429) (lf 7674755343157132083220) (lf 2056429) (lf 2056429))) (node (node (lf 47832447000599) (lf 981868287690981400) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 8486367065097252634678) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930329) (lf 1130488178797658132) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244331) (lf 8781623053369664536624) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 864776898818342940) (lf 2080595991) (lf 2080595991)) (node (lf 96114251527134608588390430) (lf 126450683002938) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7181475939) (lf 1130511270018580522) (lf 7181475939) (lf 7181475939)) (lf 3391859))) (node (node (node (lf 73735) (lf 112159514787898) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 1035922479141011500) (lf 15503646887) (lf 15503646887)) (node (lf 44535388921869) (lf 8855446078252865290324) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 5682263784414951669772) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 7527046284777389129752) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 8855392017465150701620) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 1103458883646619656) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 7674728322658879438870) (lf 3293443) (lf 3293443))) (node (node (lf 48929945329673) (lf 1026904286380720152) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925142) (lf 8412697182392592056374) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224362949183415074970) (lf 1130494776001740822) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 1071975470918910040) (lf 3350935) (lf 3350935))) (node (node (lf 10671595673) (lf 8855464061865049227292) (lf 10671595673) (lf 10671595673)) (node (lf 106115624272048) (lf 125351439925306) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892455) (lf 138001461477438) (lf 1892455) (lf 1892455)) (lf 3473791))) (node (node (node (lf 1400971) (lf 136347495383051) (lf 1400971) (lf 1400971)) (node (lf 101166211170440) (lf 94566456573996) (lf 101166211170440) (lf 101166211170440)) (node (lf 121509793800333) (lf 1080987063388209238) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 7010501415318493364236) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 8855247886883911794712) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333661712) (lf 9150593965840568942644) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9002984002601856041108) (lf 138001058430984) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162383) (lf 936849888569327652) (lf 3162383) (lf 3162383))) (node (node (lf 14564139161) (lf 6715425576528734748700) (lf 14564139161) (lf 14564139161)) (node (lf 136902151184565) (lf 1080963973644107830) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825498701911) (lf 1130511268944838682) (lf 69825498701911) (lf 69825498701911)) (lf 3539285)) (node (node (lf 1008893188419813520) (lf 8264952087519248678956) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 6778691653) (lf 954868679890862144) (lf 6778691653) (lf 6778691653)) (node (lf 991335) (lf 1103496271069052996) (lf 991335) (lf 991335)) (lf 1008892087766876188)))) (node (node (node (node (lf 1204363) (lf 94567328989228) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 94565114003500) (lf 55528894341157) (lf 55528894341157)) (node (lf 663621) (lf 1026926275271098432) (lf 663621) (lf 663621)) (node (lf 69826572574827) (lf 7453115184498247565320) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 253963) (lf 1117012563684425818) (lf 253963) (lf 253963)) (node (lf 97318390292645) (lf 1026919677798334516) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 1117012562812010586) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 828753600833699860) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136316053) (lf 9150449835259330035736) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 1008906378532044854) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 1130494775330652172) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522845) (lf 7231979454286396899370) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 954848888547131420) (lf 15944730714125) (lf 15944730714125)) (node (lf 434205) (lf 1080976068271767610) (lf 434205) (lf 434205)) (node (lf 193520556769360) (lf 138001058676774) (lf 193520556769360) (lf 193520556769360)) (lf 3506533))) (node (node (node (lf 4630683653) (lf 1080962875944468532) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 918828887755554860) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385855918090) (lf 981896877409255500) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584210993) (lf 7231979435594699227144) (lf 7584210993) (lf 7584210993))) (node (node (lf 1187857) (lf 9329164394) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 864790092957876276) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670284) (lf 1080989263351119972) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1941725) (lf 8191048005539336503318) (lf 1941725) (lf 1941725))) (node (node (lf 87421443301523) (lf 83571340132376) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638307581975) (lf 8043699250522946633782) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007576) (lf 1103478675661520916) (lf 136354476007576) (lf 136354476007576)) (node (lf 3211569) (lf 999903583229689918) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 8412670146501176623132) (lf 6375596055) (lf 6375596055)) (node (lf 864796144030826654) (lf 1008926169741606970) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789603) (lf 1130525563669954602) (lf 15369789603) (lf 15369789603)) (lf 3408249))) (node (node (node (lf 1677795333) (lf 9328836666) (lf 1677795333) (lf 1677795333)) (node (lf 12416508069) (lf 8412724198492798189612) (lf 12416508069) (lf 12416508069)) (node (lf 12248998395249496195084) (lf 1026937271729553492) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023669) (lf 6493920523659648335884) (lf 2023669) (lf 2023669))) (node (node (lf 14027202705) (lf 774702707247513624) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 1035926877187522612) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522516036) (lf 1103464381204840456) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3514795) (lf 828753601236353050) (lf 3514795) (lf 3514795))) (node (node (lf 12416393367) (lf 774704901707366428) (lf 12416393367) (lf 12416393367)) (node (lf 106115288719541) (lf 8412724203990356328502) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832853197) (lf 138001058545686) (lf 14832853197) (lf 14832853197)) (node (lf 3342667) (lf 7674755366246876266558) (lf 3342667) (lf 3342667))) (node (node (lf 15100797081) (lf 9150620974244193681436) (lf 15100797081) (lf 15100797081)) (node (lf 13624713411) (lf 126450951569466) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 138002669437008) (lf 131407143526567) (lf 131407143526567)) (lf 810731505138958360))) (node (node (node (lf 80999653353768227677749252) (lf 105560230330379) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 819754092120686644) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132620) (lf 125352782102614) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2040053) (lf 882806691430170636) (lf 2040053) (lf 2040053))) (node (node (lf 29139004497941) (lf 7084369463003828371480) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686383) (lf 1026919679543509044) (lf 16174686383) (lf 16174686383)) (node (lf 12618104422856315822162) (lf 1103492968507588616) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3293455) (lf 828755801064947750) (lf 3293455) (lf 3293455))) (node (node (lf 32437673631771) (lf 7822230220953321111580) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526425) (lf 1080963974583681078) (lf 12953526425) (lf 12953526425)) (node (lf 69825364451359) (lf 1130525562596212762) (lf 69825364451359) (lf 69825364451359)) (lf 3490135)) (node (node (lf 1008911880117485712) (lf 8855247897879028072492) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 125908377182403) (lf 9150539929242110165056) (lf 125908377182403) (lf 125908377182403)) (node (lf 991345) (lf 1130517869235929162) (lf 991345) (lf 991345)) (lf 810742500255236140))))) (node (node (node (node (node (lf 548869) (lf 918828887084204043) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 8043600165833586163756) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964839618) (lf 1080969471202082880) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1630363545428901930) (lf 1130525566220091472) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95118293049477) (lf 1080976068271767563) (lf 95118293049477) (lf 95118293049477)) (node (lf 783720904639398026) (lf 8412535051706494795828) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 8412724223781565628506) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 7453340366678639755276) (lf 8523817079) (lf 8523817079))) (node (node (lf 83418980840616371454885892) (lf 954846689523875864) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132504104607917) (lf 1080962874132480052) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348821) (lf 1130522262853320712) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 909828290939273254) (lf 3227927) (lf 3227927))) (node (node (lf 85232590831888008332066826) (lf 8486313007608072929308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341787) (lf 981890277923356730) (lf 4228341787) (lf 4228341787)) (node (lf 123160269373646) (lf 1103478676735262756) (lf 123160269373646) (lf 123160269373646)) (lf 3490139))) (node (node (node (lf 1597603) (lf 98959939239947) (lf 1597603) (lf 1597603)) (node (lf 12148056227) (lf 7822284272944942678060) (lf 12148056227) (lf 12148056227)) (node (lf 729169) (lf 1035933475868033088) (lf 729169) (lf 729169)) (node (lf 110621361578709332299202606) (lf 828747002958528520) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187979) (lf 123154631475296) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 98964502691892) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465229) (lf 9150666047623862812768) (lf 5436465229) (lf 5436465229)) (node (lf 136905775325369) (lf 972878684514615316) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6641530511650192507012) (lf 954846689658306584) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 100064014319670) (lf 1482805) (lf 1482805)) (node (lf 8120967257) (lf 138001058463756) (lf 8120967257) (lf 8120967257)) (node (lf 3211559) (lf 936849889374634032) (lf 3211559) (lf 3211559))) (node (node (lf 14832345243) (lf 1080949679992553500) (lf 14832345243) (lf 14832345243)) (node (lf 69823350956091) (lf 1035944469373550650) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709890961617) (lf 1130525563401519142) (lf 123709890961617) (lf 123709890961617)) (lf 3506539))) (node (node (node (lf 13221568645) (lf 981884783653765174) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 8855355984270085161004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8043708269824413548682) (lf 1117004865827848268) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507191877809) (lf 7674728314962298044424) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957257) (lf 7084252369413516525592) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 9150503893848021368884) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 9150666050922397696102) (lf 1728595) (lf 1728595)) (node (lf 1720444884563509310) (lf 936849887629803542) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 100065759912082) (lf 8855419023669752184856) (lf 100065759912082) (lf 100065759912082)) (node (lf 135802505339063) (lf 8855392018564662329398) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154224275530) (lf 1103489670777962516) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3359031) (lf 999906881764573252) (lf 3359031) (lf 3359031))) (node (node (lf 1826975) (lf 1080949679992782876) (lf 1826975) (lf 1826975)) (node (lf 105015575691422) (lf 119855223881786) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603336999258325028) (lf 1130514568956166192) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3187075))) (node (node (node (lf 83572548509828) (lf 125353654517818) (lf 83572548509828) (lf 83572548509828)) (node (lf 12416589989) (lf 1026915281496997932) (lf 12416589989) (lf 12416589989)) (node (lf 114912724082829) (lf 1080980467258097748) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056439) (lf 7674512144379207122956) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 7822230218754297856024) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 981883681927544884) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530389) (lf 1103473177297993736) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227913) (lf 999900282681540634) (lf 3227913) (lf 3227913))) (node (node (lf 12416393365) (lf 8043555121041219354652) (lf 12416393365) (lf 12416393365)) (node (lf 106115288719513) (lf 1026920777712959542) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832804045) (lf 1130534358420930582) (lf 14832804045) (lf 14832804045)) (node (lf 3490125) (lf 8781623061066245931070) (lf 3490125) (lf 3490125))) (node (node (lf 12953297041) (lf 6715425585324827770924) (lf 12953297041) (lf 12953297041)) (node (lf 1859779) (lf 136347495776314) (lf 1859779) (lf 1859779)) (node (lf 16577781927) (lf 1130511271360757822) (lf 16577781927) (lf 16577781927)) (lf 83572212875288)))) (node (node (node (node (lf 548883) (lf 981879286095626284) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 864785690750566444) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839556) (lf 981890278997311552) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175177901) (lf 1130525566756962392) (lf 16175177901) (lf 16175177901))) (node (node (lf 7526974222789667537028) (lf 1035944469373550603) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95668988559498) (lf 819754096684089396) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449862223) (lf 1035947768177016922) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 8191237151226128269324) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516339626131) (lf 83569997725720) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686353) (lf 1080962875072053300) (lf 16174686353) (lf 16174686353)) (node (lf 6510288983) (lf 1130534357481406472) (lf 6510288983) (lf 6510288983)) (node (lf 3522841) (lf 7231979452087373643814) (lf 3522841) (lf 3522841))) (node (node (lf 120407194837147) (lf 810733703289798684) (lf 120407194837147) (lf 120407194837147)) (node (lf 483381) (lf 105560230330426) (lf 483381) (lf 483381)) (node (lf 123160269275294) (lf 1130514568150859812) (lf 123160269275294) (lf 123160269275294)) (lf 3408225))) (node (node (node (lf 1409359877) (lf 954862082686615563) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 8412580083304722071596) (lf 12148121765) (lf 12148121765)) (node (lf 50033081294923) (lf 9150666030031676768320) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957436235950) (lf 828753600028393480) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1302667) (lf 1080990361923141643) (lf 1302667) (lf 1302667)) (node (lf 1062946280693907596) (lf 8043645206227906461748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7584096337) (lf 8855473108646722584676) (lf 7584096337) (lf 7584096337)) (node (lf 1121531563521802424) (lf 7453367392674450538516) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7822230220957683957892) (lf 8855392002071987912728) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 8043645207327418089526) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930389) (lf 1130517865075179532) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326247) (lf 8191210149419573297200) (lf 3326247) (lf 3326247))) (node (node (lf 14832345229) (lf 8412580074508629049372) (lf 14832345229) (lf 14832345229)) (node (lf 69823216705567) (lf 116556688949306) (lf 69823216705567) (lf 69823216705567)) (node (lf 1013431976714764496) (lf 134702523826218) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3342703))) (node (node (node (lf 11074183301) (lf 1116992772475125814) (lf 11074183301) (lf 11074183301)) (node (lf 12282290339) (lf 9150539918246993887276) (lf 12282290339) (lf 12282290339)) (node (lf 981897982089117834) (lf 1026937269984608340) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1085498367919390896) (lf 7969930263337716285448) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11879456909) (lf 702645113209454616) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 8412670159695316156468) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 131949851967594) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 7674701301061115166742) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 1008889887871205400) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322663) (lf 1116992771199778870) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029675210) (lf 1130534358286712852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211583) (lf 999913478834339920) (lf 3211583) (lf 3211583))) (node (node (lf 12819095703) (lf 8855446047466539712540) (lf 12819095703) (lf 12819095703)) (node (lf 12953575609) (lf 1117015860944044090) (lf 12953575609) (lf 12953575609)) (node (lf 1099004218327990436) (lf 1130522265537675312) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3383707))) (node (node (node (lf 614411) (lf 7114014731) (lf 614411) (lf 614411)) (node (lf 828759099600830600) (lf 1035922480751755308) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130306155323589) (lf 1080983764853276758) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056419) (lf 7231799293808627335180) (lf 2056419) (lf 2056419))) (node (node (lf 12013723795) (lf 8412526029114077249560) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 8486511179185817124916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510330671253) (lf 1103478674856214536) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244301) (lf 8191327230915257237530) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007061) (lf 774704904928591900) (lf 119309428007061) (lf 119309428007061)) (node (lf 136901614297241) (lf 1035927976967716918) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332690034775) (lf 1130500273828397082) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424597) (lf 8191291225207982391364) (lf 3424597) (lf 3424597))) (node (node (lf 15101075609) (lf 7822230229749414133804) (lf 15101075609) (lf 15101075609)) (node (lf 55531042021443) (lf 136347898544186) (lf 55531042021443) (lf 55531042021443)) (node (lf 843877) (lf 1130525565012131902) (lf 843877) (lf 843877)) (lf 85771235573788)))) (node (node (node (node (lf 1204357) (lf 1035922479140667403) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 1008900880973905964) (lf 15235113123) (lf 15235113123)) (node (lf 1884354) (lf 9150593972437638709312) (lf 1884354) (lf 1884354)) (node (lf 1080994217999302828) (lf 5460866824533992112136) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 139275) (lf 1008926172627337306) (lf 139275) (lf 139275)) (node (lf 26941055131661) (lf 98961818337332) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 119855224012890) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 7453160227091591118868) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525703317) (lf 7822284261949826400280) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959857203) (lf 954863182198292534) (lf 3959857203) (lf 3959857203)) (node (lf 5973401625) (lf 1130488178260787212) (lf 5973401625) (lf 5973401625)) (node (lf 3277083) (lf 7010555475006696325162) (lf 3277083) (lf 3277083))) (node (node (lf 981870491076804746) (lf 9150404801462079504412) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 532525) (lf 981896874993221690) (lf 532525) (lf 532525)) (node (lf 1585320401457315920) (lf 1130496976098770982) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3539297))) (node (node (node (lf 2483134469) (lf 1035926877187244043) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 9150449846254446313516) (lf 15369412773) (lf 15369412773)) (node (lf 58829979607107) (lf 9150539935839179931724) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407076245678) (lf 936849886690279432) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695903) (lf 131948912394251) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 864790091615698996) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353741) (lf 1117018059967381604) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056413) (lf 7969930269934786052116) (lf 2056413) (lf 2056413))) (node (node (lf 84022336846697872777953286) (lf 1008889885857857560) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098977826827436180) (lf 864791191127326774) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136354476007636) (lf 1103472078591655956) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260715) (lf 882809992917844030) (lf 3260715) (lf 3260715))) (node (node (lf 4228112411) (lf 8265060165114212745244) (lf 4228112411) (lf 4228112411)) (node (lf 96114251522628260181950494) (lf 7114244154) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181492323) (lf 1130514568553513002) (lf 7181492323) (lf 7181492323)) (lf 3506547))) (node (node (node (lf 188423) (lf 116553870163979) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 8412697176895033917484) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 9150593983432754987092) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 6051198665889813790732) (lf 811091) (lf 811091))) (node (node (lf 14026940553) (lf 7822194189957278826520) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 9150539922645040398388) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 1130480481410842632) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 7674755344256643710998) (lf 3318163) (lf 3318163))) (node (node (lf 1261056275853262868) (lf 8855473066865280729112) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9076626847213796245654) (lf 8486484158687564480566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956382669815962) (lf 1130496975025029142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3547567) (lf 1071978769453793374) (lf 3547567) (lf 3547567))) (node (node (lf 12953313437) (lf 9150611967044938924060) (lf 12953313437) (lf 12953313437)) (node (lf 1597507) (lf 1080989262411497530) (lf 1597507) (lf 1597507)) (node (lf 7449927779) (lf 134703329247300) (lf 7449927779) (lf 7449927779)) (lf 3506559))) (node (node (node (lf 1663115) (lf 136348770959418) (lf 1663115) (lf 1663115)) (node (lf 101166882275464) (lf 9150666019036560490540) (lf 101166882275464) (lf 101166882275464)) (node (lf 8707854109071898132676) (lf 1117015860944044118) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859763) (lf 828753600296828940) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 9150395792063801491480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 8486529193584326639668) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 1130507969201946632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211535) (lf 972878685588357156) (lf 3211535) (lf 3211535))) (node (node (lf 119309428007049) (lf 810733698726395932) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416622745) (lf 1116992771199942710) (lf 12416622745) (lf 12416622745)) (node (lf 52232909938767) (lf 1130514567479771162) (lf 52232909938767) (lf 52232909938767)) (lf 3359063)) (node (node (lf 1008911880251736216) (lf 8412526040109193527340) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 55531042086981) (lf 8265096213702441074752) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121098341) (lf 1103500669115629636) (lf 8121098341) (lf 8121098341)) (lf 1035913683047514123)))) (node (node (node (node (lf 1335435) (lf 1080958476085461003) (lf 1335435) (lf 1335435)) (node (lf 10773132750418740527108) (lf 1080958476085575724) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436383241) (lf 8855464081656258527296) (lf 5436383241) (lf 5436383241)) (node (lf 69826572574823) (lf 7674476113383164837896) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385055) (lf 119856096591962) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 1035926877187293236) (lf 97318390292621) (lf 97318390292621)) (node (lf 1827023) (lf 8486529217773582450784) (lf 1827023) (lf 1827023)) (node (lf 16577781943) (lf 6494019607249497178132) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626117) (lf 864774699795087384) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 1026920777309962294) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 1103475376589717516) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178789) (lf 7453340383171314171946) (lf 3178789) (lf 3178789))) (node (node (lf 1946378261) (lf 981870486714007580) (lf 1946378261) (lf 1946378261)) (node (lf 368669) (lf 1117004865827602490) (lf 368669) (lf 368669)) (node (lf 15101321437) (lf 1130507971215212582) (lf 15101321437) (lf 15101321437)) (lf 3342697))) (node (node (node (lf 4630814725) (lf 1116991671687872523) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 8043699245025388494892) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385788735498) (lf 9150593979034708475980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856716849) (lf 7453340364479616499720) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1140957193) (lf 6346382606463792283672) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 7822338320538517733428) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 1117018060370149476) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 137455329968348) (lf 828753600967917590) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 100615582834835) (lf 8265123213309972791320) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503578646) (lf 8412634131997808754742) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454554264) (lf 1130500273425743892) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3244337) (lf 1071961177267748926) (lf 3244337) (lf 3244337))) (node (node (lf 6375858207) (lf 8486457122796149047324) (lf 6375858207) (lf 6375858207)) (node (lf 105565935550638) (lf 1026940568519524410) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504007363) (lf 1130534359763107882) (lf 15504007363) (lf 15504007363)) (lf 3424633))) (node (node (node (lf 1677860873) (lf 119852807700491) (lf 1677860873) (lf 1677860873)) (node (lf 11208532105) (lf 8486529189186280128556) (lf 11208532105) (lf 11208532105)) (node (lf 1495239061920104460) (lf 8855473099850629562452) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056437) (lf 828743704692031500) (lf 2056437) (lf 2056437))) (node (node (lf 1204243) (lf 6715425574329711493144) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 98963160743988) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531272257522515988) (lf 1130485978969063432) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3547567) (lf 7010555466210603302938) (lf 3547567) (lf 3547567))) (node (node (lf 14563877015) (lf 7084324429206577840156) (lf 14563877015) (lf 14563877015)) (node (lf 12416639157) (lf 1008906379203444790) (lf 12416639157) (lf 12416639157)) (node (lf 14832853149) (lf 1130507970141470742) (lf 14832853149) (lf 14832853149)) (node (lf 3375437) (lf 7969930293024530235454) (lf 3375437) (lf 3375437))) (node (node (lf 15101075615) (lf 1116978477548781596) (lf 15101075615) (lf 15101075615)) (node (lf 14161584323) (lf 1080990361923141690) (lf 14161584323) (lf 14161584323)) (node (lf 15504007335) (lf 134704671424600) (lf 15504007335) (lf 15504007335)) (lf 83572212318232))) (node (node (node (lf 81000833945388945089052676) (lf 105562445267008) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 7084369478396991160372) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854107422429315212) (lf 1080990361923141718) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007269) (lf 909828289194442764) (lf 2007269) (lf 2007269))) (node (node (lf 46731190542357) (lf 7822239225953552613400) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607919) (lf 1035926877456089140) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215151126) (lf 1130514566271811592) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326223) (lf 7453250308979743342630) (lf 3326223) (lf 3326223))) (node (node (lf 50029725442067) (lf 810733700605444124) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711688377) (lf 1116992771602710582) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418639) (lf 1130534358689366042) (lf 69825364418639) (lf 69825364418639)) (lf 3359067)) (node (node (lf 1335331) (lf 9150395803058917769260) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 954868682575216704) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621361844068073572) (lf 1130522267282505802) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 819749699509993516))))) (node (node (node (node (node (lf 286727) (lf 918828891312324652) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 8412535047308448284716) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 1116998268757917760) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630361895557480490) (lf 1103512764549021776) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552835717) (lf 1117004867103031372) (lf 112711552835717) (lf 112711552835717)) (node (lf 783720904639398026) (lf 819754095341912116) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 8855446081551400173658) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 7674701295563557027852) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321931657363) (lf 1008889885857628184) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030833297) (lf 1116991671688314932) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973401685) (lf 1103503963624030216) (lf 5973401685) (lf 5973401685)) (node (lf 3277079) (lf 936849888703545382) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897477251082) (lf 810733701947621404) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3959775259) (lf 1008911876090232890) (lf 3959775259) (lf 3959775259)) (node (lf 1008928926708908190) (lf 1130500274499485732) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277151))) (node (node (node (lf 873787397950750852) (lf 98965375107124) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15369281699) (lf 864785692227010604) (lf 15369281699) (lf 15369281699)) (node (lf 663561) (lf 1080969471202246720) (lf 663561) (lf 663561)) (node (lf 132507192058063) (lf 7010456377123196321800) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302673) (lf 1035953265466703883) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 7527136372163099492404) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 1080987064327864416) (lf 6510223437) (lf 6510223437)) (node (lf 136905708437720) (lf 999900282278887444) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7822122132367603810436) (lf 8265096191712208519192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1387137825643986964) (lf 7527136373262611120182) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510288921) (lf 1130507969470382092) (lf 6510288921) (lf 6510288921)) (node (lf 3227943) (lf 972878686393663536) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 1116978477548388380) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956087) (lf 116555346772026) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305049) (lf 1130534359494672422) (lf 15101305049) (lf 15101305049)) (lf 3244399))) (node (node (node (lf 10000375941) (lf 1035927976698888203) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 9150503889449974857772) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 927853687049044106) (lf 9150666036628746534988) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507057660081) (lf 7969876220142187741192) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5436219409) (lf 8486204919017992585240) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 918833288486420532) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1080990362862747750) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 972878684648833046) (lf 3187075) (lf 3187075))) (node (node (lf 100066162573463) (lf 981868290106933272) (lf 100066162573463) (lf 100066162573463)) (node (lf 101717107859607) (lf 954863185017077814) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275482) (lf 1130514567077117972) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424567) (lf 936859785516154954) (lf 3424567) (lf 3424567))) (node (node (lf 10671579287) (lf 1116978477548617756) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 1026943867054456890) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 1103496269726875696) (lf 125909316706469) (lf 125909316706469)) (lf 3219847))) (node (node (node (lf 106507) (lf 126450682773515) (lf 106507) (lf 106507)) (node (lf 11879620745) (lf 1035922479409578028) (lf 11879620745) (lf 11879620745)) (node (lf 130305886871749) (lf 1008926169741606998) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023651) (lf 7969660049559096819724) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 810731501582188568) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672337) (lf 9150566944242804670516) (lf 62125695672337) (lf 62125695672337)) (node (lf 117112149942421) (lf 1130494775062216712) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293449) (lf 7674701303260138422298) (lf 3293449) (lf 3293449))) (node (node (lf 14563877013) (lf 8264916049926136627228) (lf 14563877013) (lf 14563877013)) (node (lf 136902151184567) (lf 8855464076158700388406) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 1130493676758532122) (lf 14832803997) (lf 14832803997)) (node (lf 3178833) (lf 7674755369545411149892) (lf 3178833) (lf 3178833))) (node (node (lf 15100780689) (lf 810742494819418156) (lf 15100780689) (lf 15100780689)) (node (lf 14161633475) (lf 8456585274) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 1130514569895690302) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 774704907143184412)))) (node (node (node (node (lf 548899) (lf 1008900883859898412) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 918828887084318764) (lf 12013854883) (lf 12013854883)) (node (lf 15503843523) (lf 981890280339488832) (lf 15503843523) (lf 15503843523)) (node (lf 15906676941) (lf 1103512765085892696) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 1117009265149542484) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 864790088797077556) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 8855473103149164445786) (lf 14027448523) (lf 14027448523)) (node (lf 8523800663) (lf 8191327223218675843084) (lf 8523800663) (lf 8523800663))) (node (node (lf 117108525670547) (lf 1080947480969297944) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607889) (lf 1116991672091082804) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769431) (lf 1103463281961631756) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162395) (lf 7674701309857208188966) (lf 3162395) (lf 3162395))) (node (node (lf 120407060603027) (lf 7084369465202851627036) (lf 120407060603027) (lf 120407060603027)) (node (lf 483373) (lf 1080969471201902650) (lf 483373) (lf 483373)) (node (lf 122610177917086) (lf 1103496268921569316) (lf 122610177917086) (lf 122610177917086)) (lf 3440993))) (node (node (node (lf 2483101701) (lf 98961818288139) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 8486367059599694495788) (lf 11611185285) (lf 11611185285)) (node (lf 50032947060803) (lf 1080969472141819968) (lf 50032947060803) (lf 50032947060803)) (node (lf 1080995317645164718) (lf 855785093397463048) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433739) (lf 1117019159478976523) (lf 1433739) (lf 1433739)) (node (lf 1062944631225090188) (lf 8265006135112823734324) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461298487312) (lf 9150621013826612281444) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136905573990584) (lf 7674728321559367811092) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 7822230220957885309060) (lf 9150539907251877609496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1098979476296319140) (lf 8265006136212335362102) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709622493337) (lf 1130525561656688652) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162411) (lf 7969876242132420296752) (lf 3162411) (lf 3162411))) (node (node (lf 990878240020267148) (lf 864776897476165660) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 96111964126363120197550110) (lf 119852807929914) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859683) (lf 138001058709546) (lf 1859683) (lf 1859683)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 100064014286859) (lf 13221666949) (lf 13221666949)) (node (lf 12282355879) (lf 1008900880974135340) (lf 12282355879) (lf 12282355879)) (node (lf 1679437) (lf 1080980466318360660) (lf 1679437) (lf 1679437)) (node (lf 132507124760752) (lf 8191291192222633558024) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14026940557) (lf 6641602569237720039448) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 8486457135990288580660) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 136347898544234) (lf 14295916739) (lf 14295916739)) (node (lf 3252619) (lf 8191210135125922136086) (lf 3252619) (lf 3252619))) (node (node (lf 48929945346069) (lf 8855464059666025971736) (lf 48929945346069) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 100064014549046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 1130488178931875862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244351) (lf 1071971072872398928) (lf 3244351) (lf 3244351))) (node (node (lf 14966579351) (lf 9150593952646429409308) (lf 14966579351) (lf 14966579351)) (node (lf 12953575601) (lf 123153758814266) (lf 12953575601) (lf 12953575601)) (node (lf 9003074083391570215076) (lf 1130525564072607792) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408255))) (node (node (node (lf 1155211) (lf 9329000506) (lf 1155211) (lf 1155211)) (node (lf 101166882275492) (lf 1080958476085968940) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912724033677) (lf 1117012562409111638) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056403) (lf 7453160222693544607756) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 8486313005409049673752) (lf 14161207443) (lf 14161207443)) (node (lf 91882494649641645491191824) (lf 1008905279691817012) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406084) (lf 1130500272620437512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260685) (lf 7010528450110397169700) (lf 3260685) (lf 3260685))) (node (node (lf 12416393353) (lf 8855211860285916020764) (lf 12416393353) (lf 12416393353)) (node (lf 12953526453) (lf 8855473083357955145782) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034767) (lf 138001058578458) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473749) (lf 8191327257303536304202) (lf 3473749) (lf 3473749))) (node (node (lf 15101075601) (lf 810742496698466348) (lf 15101075601) (lf 15101075601)) (node (lf 5704884293) (lf 8412634137495366893632) (lf 5704884293) (lf 5704884293)) (node (lf 8121098343) (lf 1130534361105285182) (lf 8121098343) (lf 8121098343)) (lf 954848888546885643)))) (node (node (node (node (lf 1335429) (lf 1035922481624170540) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1026915279751823404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1884366) (lf 1008911878103760960) (lf 1884366) (lf 1884366)) (node (lf 1957999) (lf 7010393326728413020168) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 1035947767908483083) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 981883680853540916) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 9150666044325327929434) (lf 1695947) (lf 1695947)) (node (lf 7986667575) (lf 6272631656766815633428) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516071190661) (lf 864774697110732824) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959873587) (lf 100061329965110) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 1103472078054785036) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293467) (lf 936849888971980842) (lf 3293467) (lf 3293467))) (node (node (lf 981871590588432522) (lf 819740902544556060) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 532509) (lf 1008918473160097850) (lf 532509) (lf 532509)) (node (lf 193520556818520) (lf 1130500274633703462) (lf 193520556818520) (lf 193520556818520)) (lf 3424613))) (node (node (node (lf 4630618117) (lf 98963160465419) (lf 4630618117) (lf 4630618117)) (node (lf 15369281669) (lf 864785694911365164) (lf 15369281669) (lf 15369281669)) (node (lf 99739700883462732043010058) (lf 981896874993303628) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 972878683709308936) (lf 1974385) (lf 1974385))) (node (node (lf 1695919) (lf 136348770959466) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 8855301945472603127860) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579089) (lf 125352782151780) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007277) (lf 828747003898052630) (lf 2007277) (lf 2007277))) (node (node (lf 84023517438318590189256710) (lf 1026904284635775000) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098979476296204436) (lf 9150449851752004452406) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123159866671256) (lf 1130494775867523092) (lf 123159866671256) (lf 123159866671256)) (node (lf 3309867) (lf 936853188446388286) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 9150503880653881835548) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372719) (lf 136347495612474) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504023779) (lf 1130517867088445482) (lf 15504023779) (lf 15504023779)) (lf 3252619))) (node (node (node (lf 319495) (lf 116557561364538) (lf 319495) (lf 319495)) (node (lf 1035927981531652258) (lf 9150566939844758159404) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388872717) (lf 8855464092651374805076) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 6124985642184786214924) (lf 679987) (lf 679987))) (node (node (lf 1450129) (lf 8043555118842196099096) (lf 1450129) (lf 1450129)) (node (lf 12819226791) (lf 954862085505450036) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 1103463281693196296) (lf 1744981) (lf 1744981)) (node (lf 3416479) (lf 7969930271034297679894) (lf 3416479) (lf 3416479))) (node (node (lf 10268893333) (lf 9150666008041444212760) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651826838) (lf 981884781439172662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 1130500273559961622) (lf 15101305051) (lf 15101305051)) (node (lf 3162443) (lf 7674728344649111994430) (lf 3162443) (lf 3162443))) (node (node (lf 15100797085) (lf 1026906485403975708) (lf 15100797085) (lf 15100797085)) (node (lf 5033730115) (lf 1117018059967332410) (lf 5033730115) (lf 5033730115)) (node (lf 7449927719) (lf 138002266783818) (lf 7449927719) (lf 7449927719)) (lf 702645106632753163))) (node (node (node (lf 1155085) (lf 9329164346) (lf 1155085) (lf 1155085)) (node (lf 101166882259080) (lf 1080958477025542188) (lf 101166882259080) (lf 101166882259080)) (node (lf 8117504253868195217548) (lf 1080989262411497558) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1728691) (lf 7010528436916257636364) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 810731504266543128) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 8855464075059188760628) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834291348) (lf 1103489669972656136) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244303) (lf 7231979450987862016036) (lf 3244303) (lf 3244303))) (node (node (lf 7969822186296669536392) (lf 7084360458003596869660) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16711622837) (lf 100064014712886) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451415) (lf 1130517866014703642) (lf 69825364451415) (lf 69825364451415)) (lf 3408215)) (node (node (lf 1008911880251736208) (lf 8486313016404165951532) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 117111747289283) (lf 8412670166292385923136) (lf 117111747289283) (lf 117111747289283)) (node (lf 925797) (lf 1130525565414785092) (lf 925797) (lf 925797)) (lf 1116978478823964700)))) (node (node (node (node (lf 1597579) (lf 1116987274916986924) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 1116987273641410604) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 729157) (lf 1026926276613275712) (lf 729157) (lf 729157)) (node (lf 69826438324327) (lf 828743704423596040) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647199) (lf 1035951066443415563) (lf 647199) (lf 647199)) (node (lf 130304007577771) (lf 98963160514612) (lf 130304007577771) (lf 130304007577771)) (node (lf 1958095) (lf 8855464099248444571744) (lf 1958095) (lf 1958095)) (node (lf 136356019617974) (lf 855785094202769428) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 117108525670533) (lf 7822338305145354944536) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 1035927976698921014) (lf 12282388643) (lf 12282388643)) (node (lf 8120901717) (lf 1130496974353940492) (lf 8120901717) (lf 8120901717)) (node (lf 3195173) (lf 7969849217236121141290) (lf 3195173) (lf 3195173))) (node (node (lf 1279038238836817932) (lf 1008892084880883740) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 112158642372666) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 1130514568285077542) (lf 123710025179345) (lf 123710025179345)) (lf 3359083))) (node (node (node (lf 9463472261) (lf 1116991672963498036) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 8265060173910305767468) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 113813212455107) (lf 9150611993433217990732) (lf 113813212455107) (lf 113813212455107)) (node (lf 7583965233) (lf 7674701293364533772296) (lf 7583965233) (lf 7583965233))) (node (node (lf 3288473613) (lf 6641530511643681980440) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 8412634130898297126964) (lf 4228243499) (lf 4228243499)) (node (lf 1080978823360118928) (lf 1080990361923174502) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 69826438225983) (lf 7453250300183650320406) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 100615985504407) (lf 8412697165899917639704) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957911) (lf 8486421108292781178934) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 134702523645972) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 909834889216999492) (lf 3309873) (lf 3309873))) (node (node (lf 1302683) (lf 8855392004271011168284) (lf 1302683) (lf 1302683)) (node (lf 105565935550622) (lf 119853881704506) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504007331) (lf 138001058758704) (lf 15504007331) (lf 15504007331)) (lf 3449251))) (node (node (node (lf 9739988966106397196292) (lf 119856096297018) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589991) (lf 1026915280154820652) (lf 12416589991) (lf 12416589991)) (node (lf 1495237412451287052) (lf 1080980466318524500) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007267) (lf 7010429357724455305228) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 810731499703140376) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 1080962874132316212) (lf 1450033) (lf 1450033)) (node (lf 12544182333624451366932) (lf 1130488177992351752) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3383707) (lf 882806692369694746) (lf 3383707) (lf 3383707))) (node (node (lf 119307280507017) (lf 7527046286976412385308) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974297) (lf 8855446061760190873654) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305045) (lf 1130514567211335702) (lf 15101305045) (lf 15101305045)) (node (lf 3391821) (lf 8191291221909447508030) (lf 3391821) (lf 3391821))) (node (node (lf 10537345169) (lf 9150666010240467468316) (lf 10537345169) (lf 10537345169)) (node (lf 15235326147) (lf 1117019159478976570) (lf 15235326147) (lf 15235326147)) (node (lf 16577847527) (lf 138003206307928) (lf 16577847527) (lf 16577847527)) (lf 83568655269899))) (node (node (node (lf 81000834017446539126980612) (lf 981896878281670732) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 7527091336166825705524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898083468) (lf 1117024657037197398) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007253) (lf 936849886958714892) (lf 2007253) (lf 2007253))) (node (node (lf 29138736029701) (lf 8412535036313332006936) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953460909) (lf 8855473082258443518004) (lf 12953460909) (lf 12953460909)) (node (lf 12618104419557713788950) (lf 1103496267042521096) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227925) (lf 828759099599880230) (lf 3227925) (lf 3227925))) (node (node (lf 50031738724379) (lf 8043591149838238384156) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184537) (lf 918839882200645690) (lf 136902151184537) (lf 136902151184537)) (node (lf 105784551419033653416149022) (lf 1130494776941264932) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391835)) (node (node (lf 2617548835) (lf 810742499382820908) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 981890277923536960) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076604459) (lf 1130525565817438282) (lf 61030076604459) (lf 61030076604459)) (lf 94561892663303))))))
set_option maxRecDepth 524288 in
private def p30816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x235c3618f831efd1b5e227843682f705ec18ac3cd1bc505ee1de8813206636f4527903507820b5c1de8a731442026c0bd86d70ce219946b28355207e0dac1ae8369099629e44ff88db0d123dfc18a8f870f721f343d850358d6207440e48e131afa150480c503380e640ca527d035078e293c0e1809b0d6201ac8208e1320960acc16b82cd1b4e374402b9042a0970f1c1e283390696369c02b8203057a090c39186c70e720f3c6e8904b05d541060359035078e293c0e1809b203641041e283390696369c02b8203057a090c39386cf0dee028c1e7904b8176374405f80c31a623434824c03f208f05640325041a0361ac405780b705660b5c166902f1b4e37446be80572056150481180bf20823802822c465089140d681a8a4ea083112470484651a61293e0e186b1149e384c82083c1016e163a81fd03f200303740719000a083293c7098d6500aa026c35883c720820acc16682d31ba236f40359043a0463e7470450418386410a7e1c0751f85293e6b280550386026c358901b0aee293c03685411afa01c40cb903301ba36f481f83c72082410e1e283631bc5410603886b10326026c15982cd1ba240ac05f81a31a6140fe02a83bd07820ce415982d70272369c81ec7090406090c81dc6d50e55293e2b8857703861ac47008075206636f45278a11070e35f40c981970046113481cc0b703d20f023d0c7c90f4140de39580a30daa1bea81ac813077940be358902ea0670b4c14450319f3a384a04dc09b1afa06cc6b28de320430d0c4b2c3cd0779026e0d8809b012e1ac40388193034206640d18d4d1a6200cc03d86eb0d961cec0d8809d012e25941e083c7079e0bac6e84a6b8406090a4b2c1b10d6202bc05b90310d53163c709417b8d621aa41de83c714a2408405780b3016e0acc16b82cd05a6369c6e88dbd00ae080c0358a6b012e0bac39c86c70e5e09f48188e130b1640cc6be818102f607a44b250338d6207a40c950318d6206ec0db8d651afa40be075819694d70f1c35890231c123e74709901b205602fc0618d311a1a29ac045902d83c20192815c2eb2053028c813c739204b1f1437950238d62031c17587390d8e1bcc051848320314086354901f83860f1280ec0470115406e358848920333f5c7004a51814e02a41e246a994a2199432e836b0d5129ae359866d0cba010c02285ce94a31acc336865d0b9229ac35985f30bf62944324901714d12946336866514a23e82535c66d0cba1acc53585c894a329442f34a6ba02e29ac35985f114ea3e8432450178cda199412985e6a003296c6be4a65846a3f5252dc6b10f6701c40cb46dd893a163a36bc6d70dba298c3d98a518682378a409c3431bc51ece33686650bce17cc52e46dd8dba1ecc70985a120021b5a3d9c6b114aa1ecc53246dd8d6229545328a5b0ae2384c0e886dd016e162a3d9c57714a10efe33686650bcd0ef61df80b307791b5e4098a170f660b5c33686650dae179c52e47b385120f146de81c9070e35f236bca070d622954532839f0d221b0c3e786d70f66285c18b8a5f0b6a19642658a50a0230b6c31a80b507811d2635983b706161b7e3258651092a18d236ec1d10dbe0f12108c6dd0e91083e10782110cf1403e33d837d0d513fce1c889688db71b6c3e047cba0221f2a36fc39f14b615ac8078a6314ca1a1480987cb0dbe1ee47f95015810611fa809c6850d891d063e48740a0131a0480450118dbe1ee4351500fa006403634d867b06ce1aa2805c69309f5402618c8330a00f07441e09005816e1632800d001200728b41c58a16a0031a6c33d83670d553ffe33d86a88d4f19ec3534ffd8d0a1a8a104c209004d3fee3b684dc9ff31a4436247458f9a1d127fbc5951feb1dac3e4878c9fe714943514ff182660cf27f7c67b06fa1aaa3b6c7bf0ed93fb607886788efb1f343be46d98db21d1c19e4feb89f61dd63b4830f8f9a1dd217ec30f05fa02e27f4c6970a223f9e09984fc9fcb19b432f8f8e850b0b4c1424fe385a20a1a261c7bd0f7e1e3a25dc4bb0156130a7f0c67d0b921aec2774fdf8a0e3f7626384da9fb7005401184069fb30f842224fd780ea125c1f0844c9fab1a041b7832e9fa7055c07281249fa30bb47e7c7231f9b1f1439c474b8f8a1d2a7e5c0ab016a07ca7e4c0d102c601927e3c7a90e0d082e05880268413082410586789f8b125c2084fc3893211327dac0d91f693f0606881c102b207c27dfc6490ca20b3c7dec4a101713eee2b0847a8d5b1a6435644af890612ba7dcc0d1038205640f94fb781a23ed60b880649f6714fc7ce8fa49f63059c29e41fb8ac211fa0fac1fb014e07d27d7c6130d791abe33d86ae9f5b168c7d5c49309813ea606b8310888b01d424b84449f4f16a435e4fa599fa15046844fa38d0208d42e84f9780ea0f6c7cb4fa1892216261ec84128b0b162405a85849f3f12442604f9d838a168c249858a9f3712442094f9981aa01927cbc463091e11127cac49108213e4e11e822b004d3e4634585290d453e3e2b486bc9f1b08341424f8b8cde19843098f898ac21af27c3c5b30cb13e163618f838f723e063e687ca9eff1a2428b86a29efb19a4330836d0a661aaa7bdc68b0d453de626784d1004d3dde10682d104ad3dd62b684cb0a893006289852518012d26289852516913dce603850d182930f625484ad1879) (ReplayFast.packedGroup 6 0x91419c85d3078a02dc20b503980de42043988759092232ac6e285ff0a8209fc21d828f089e023a655c06f0d624112368d05b0176025c529809b20aa365c16280571aae070c8458dab040632ac6779057207235b412180e30e521b443838135029605346df8d3d079a06a40f84caba0aa026c52981c32116416c05d8dbf007e365c6d5820300de420416280570d6619b4332865d04d2192c2f38d870b960aac2eb808f048a1c9c36787a71956372431c8a690c46370e13d8bdc995711bc2328dc31b8a170c2ff8caaa0b7294c037809b210241546cb82c500ae416c05981b1039235b403480a30dee1b3c39385d7048a07f4101828d1b55416e529806f20aa365c04d9089211636ac84680b720fe416c83e507f8406420416280570d6240bc6b6908f048a174c7eb907f1b8a028c2ff86f50d961d6483c8dcf0a8210f41ea8412a11f40bc6b69081058a015c39386cf0dee028c0db90791b9d423682a8d970136294c8458dab040601bc8449081058a015c338866507820f141b1833901960d5412180b9205e1c9c6b686cf0dee028c0db849d1b9d422e03786710cca0b4c14482a107820f141468363002e032c1aa904704d94226034806b1ada36ac52d82d3210f0084146507da1020b1402b80a30dee1b3c393908506720f141698dab040641f2842c057048629ac0fe8dab05a60a3281cc3392071416e82b905aa10707a42c5507f8d6240bc6b681b70b1e373a83ec5d70489294e5299039877a0f346df4a53a0aa026c33686650386179c83e8dc91b2e41048198dab04060b1402b833904861c9c36786f71a46019c84086b10ce2199481c80a3017602f46778f9d20fe373c1aa8d5706d20d8c13481f91b0e16ac14b85d71b9a13e452950818d62122c7eb8dc4a0ff348c03386b11f3a03646e7848d014602f46778159092241fc1db80b90036050a83fd02f0d6a3f040d78fc980823f2281cc6b1207240bc6b681b71f3a373a83ecd97208240cc6d58203058a015c19c82430e4e1b3c37b8d2300ce030424380a3036240e48178d6d036e41f46e7502f80e240ba83ec05700ce121c16287270d9e1bdc06080a3036241ee24e90798d62163a81cc1b11aae416c0dd8a572072373a82ac09b05ae4154820907920fa06c41e083c506c60d2c1298dbf078e06c404b82c100d61ac4692829520f60bac39c873b0d8e1b2c39786eb20fe3e7406c90670172295c0d0848f033201ec001803304fe17fc6a3507f8d66193431d8a7794d229dc537507d813641e482a904120660b5c0e188db07820f141a582531b7e34941e386b1052a001c2408487091a41ec05c80d903de162c702507b9042206c30f881694ef187c53b400780d60a5405f8006a0f34154820903305ae36bc1a0901ea0ef037407188131ad541d67eb8d74a0e7017c00081348e7f031c243873e85df0bbc051507180f60bac837c6eb20db1f1c39d505d80ea123c05c5055a0aa096c0e1905c9f8f3f1c051506b8f6e1c12617cc2f184e187c61150698e0a418e3db86f69f8f1be47e38134a0bb0b5c065905500de412c04d83c1078a02e41e3834b20ae417414790628e7f028c31e82ef8df60bbc36ac6d50e7d418e831849d20cf41946bd81bb1a9d41960d981b71ac5418e6df90610902001c248825d20bd001e15d86b105d640ac39c800700aa1b1c6aa872f1fae09fc2ff8d5ea0c301a40358d6aa0bf031c0618d00a0bb0814024806f0d6619c4337866d0cba023c80e833101ea08fc10583f90b91415616b806f2096026c0e183c1078a0f1c1a0834b019602e482b90551b5e356c6df8d6f058206cc034848100aa40ac06384911bb5416e6b681b31aad41666b581b31aa941566df90551b11407603781a9203941561488dae8e031f14380502580be028c81286e0a0a31ea438a504b841a0a32181c339078e413a04dc09b14f2374204dc30301361acc16f82ab05a6236c6f15023856e015c051902b0dee0f1c36783bd0e4e0ce4121430383860c0a800ca6b078e0ce41de43158d62408c8158e09203640c2181c3030296412c82b8d7d20aa0ce48288d0d00a6026c1518dd1054236f415a83150d8e1c043918a6b1b4e0d2c6b2900120a706cc09a43158606052c82a904b01360a8c6e890511a1a030c02982a11b7a0ad414786710cca1b8439c805f20a60bac01683c71a9a0f040b282d706a90c0e82a83392096026c1518dd120a234340618053054236f415a8303062a0f040f882d70352369c6a68a6b005a1c8c36386e100be378c0a683431ac9415e0d18a56a0ab0c541de505380a6052c0ab805f005a3532828c2691bc5413e1758fcf048541363e28722a097026c53c9040a0871f1c38850418d660ab4158807305a640fa181c09b0d66029405380a907820c0c06582ad056240fe103828ca073070c358858f2072161281ac4990b1d3e1e38887c70de929e60e18a59859a0f3c1e0409b8136378a52bc6b1149f01c40c9409b8136236a4b2c6c70dc2017a46dc1c311af0f341e048138392296a04dc965015202bc8198dbd01360b346e882911b260a54698804901160b5c6d38339068635940d181a91afa038c0d980571a9a09a4686814d005a030c0bdc13500be1c043e286e081370c541de88130d6205ec52c81c3062a0f0416b83bd013640cc6de86710cca0e7c6b28355207e0dac1b4868f14ae)) (q (ReplayFast.packedGroup 6 0x204e0738812a0ef41dc16d88daa0ef0b7c04a4d19a0ee346468f50a98d623f5c6da502380e60b4c144828d051e07f481150a78f6e1c9a852cd551a7233ac851c14d0269426e06180bf19a941de14c82951b0541663db86e4a0831ac47eb8cfc9fa3015c8524dc38bfe367a363c055014641a409c4095a0aa1ac4363809514ef3f5c6cf40958d623f5c04a4a6d818e028a04ac0950d8e375a04ac0570d8e026c04a82bb20aa1acc336866514da09a432585e7213e18ec2eb88db05a636d46e18fd094db1b1c04a905501361acc33686650c96179c53b8d8d208218ec2eb82ab1b06370c5364a7784e2416453b504180ea1ac4169828d004a113405a88d694ef1ac47eb90770c7629dc82090838192418a83bc28f052240cc6da505f81b21e9e2d581f88d9f030c05f905f19563352365c0b507891b1e36783cd0d8e428c3d38203013617fc02b806d012a0aec35983bd067229ac39286cb0e6209fc17182e70c96309a363c09b0f4e17fc36790a300da025415d90550d8e0f34359866d0cca192c2f3900105ca420a800cc21185e187461546c78406015c13f872f0e621b1c36587390e4a4004175505986f60da41de47a7813602543d3806d0916428c36790a7213642ac854903320ee015c15d90550d6619b433281c311b60f3405480b7077a0da40f8819920b2415c0d08d1f1a720a646c182690c96179c675863b0bae05344aa505980da1ac482c8d6b01461bd43658711030a1504856c58f1b7542ae81980bb018602fc6758d1f02de418a854d033215642a482c50ab80ae0aec31d9028a15340cc0e48a5b01ce34e452b819900ae0aec1e69057077a347c19c803300f61ba437586c70d961c8c39d824905da186430e8a72a1371b3c85180570136122c03687a7012a0aec359828f2082426c155826919d618ec06190290362415c82c509b8f4e415484d50a7a146026c3d3809520aa429c84d8d54a14f17fc853506d8e6241b417650a78d6619b4332864b0bce18ec841c5d7197d1b3e3d38d5b20aa1e9c64680b7038619943388355077a1b3c0d981bb0d6235bc8418de08d9f41543d38c8d05a602bc332867106aa0ef41e381c314a2428c04d848b00da025415d86b11b5e17fc0038d2520ae35bc07186cf1f3a37842a090a7018633cc01f8fb51bbe31ae27c8c6aa14f080c02b902301460a3c14886f51b121b2c0248711011606640c246cf813641543d38c8d05a636bc2ff90a3091601b404a82bb0d6619346ed80c70c7a1b3a68cc2911a312dce5bb8b730c3a2db2851d0552146366a852c02d00bd420e8418a56a147026c82a80950f4e426c6ca85ff079a1acc33686650c96179c31d8be3071630ba84dc2d3191b19c433281c311b60d541e247a7a0aa323482a87a72136427c6cf50a18f8e1baa814d02905d9427e3588fd6a12f32ac32646cf8406015c3588c9317c6425c0c086c701461ce437b82f10d9e0f1c39383bd20930ce453547a7839a40bc3d39055013641242eb8d68a093026c82481cd0f4e415484d85ff213e41ec6d2509f8ba61acc3588541192a1874649864d213b124420b4fb9a08a3ee284dc09b0bae1e9a84bc6f30e5e028c0c08282a12341ec7024387870e2efa824c1cd205e41843d3809b012a0aec82a86b11b2a35ac02b8fd720f641246da8dbb091606dc2a080a30de61bd437b86c70d961b3c39c87110eb21c9c848909704860ce41de83c705e2426630e86191929425e14786b11fae36d424586b30016003c0ff8185087a10dc6c181990c32187c03c8c99113a347c3269095819e424e024808aa123015c24582bb01461bd436587590de61b1c39c902305da003c30c843c8f4f0734817809b012a0aec82a86b11fae41ec3d38c8d1b2a36ec6b58db5091a4216036904900ae073483d8dbb036e4214051902b0dee0f1c36783bd0e4e0ce412450498176030c05f8ceb2092347a842c1cd20f636ec2a081b700da015c817828f210a028c05d80c3017e33ac68f904520f94216147806d00ae1bd437b86cb0d9e1c443ac87270492091419c800b001e29441e28185086e02bc0cc844f00f2024468f4c8d839a01cc1698289051a0f14111834304dd1e9e0e6907b205e026c04a82bb20aa1e9c84285ff211e35a46468da4a11f01ac02b82030da2423613f872521171f1c3984c8d8136415404a81cd0f4e42142ff86b10cda19942a085e71919421603581cd20f61ac47eb902f1aea367c6ff81b70406123481180bb018602fc67e90491a51418e01f80648f4f18ec3d348b3a0c61c9a3d3d07b205e0aec842848b0bfe188c3d386cf0e4e22cc6d2908980ae1b42459c6b30c961ac44598c930da215046b45085852a0a44147806b20f61ac47eb902f057634a46ba8d9f1b1a37fc02b86d1009212340db87250e4e1b2c36787110dee1e9c0518623018e09ec6fd806f0d623f5c8178d75019e12440459079033237fc0db818301c240746a34dc39b8632fa7e8cd9f19fa1b440618fd094db299c536861b14ed420637987c50dd141fe05f829905d941f6037803f0115416e5f0861b17b5411682390398d6a00fc02081ae9957123c65550218dee028a529c1fd05191b461018244812b415404d8a5320b602ec36890491b2e07348458dab040640bc6b680bb012a01bc16280570d6233bc0628dc920423e741368dcf009240e43658725210a) (ReplayFast.packedGroup 6 0xb546b48d7d00ae297c39f8849871a2c2239fc2b90d620eac1d686bf109235ec39f8f9d1aed03fe07c82e11ada235c6b882b9043619c43328339049e35a41a8805706c603fc16a8d7d1ada0ae43588a5f079230ac1d686bf1af63e746bb887b0e7d297e6be8d6d0d621acc5f386bf1af63e746bb864d10fb18f45f143a3943629cc1d28a3081ff015c6b590610406423453540f991ae35c4170821b10fa35a407c80ff07a60d8c1d1487d9ae2112c82588b910fa286c53983a5146222ee1b183d290fb1acc43e48b99ae21acc120887d8556096c6b7457b94e22e32120cb35143503fe10d82e10896235c12080f9078e0f4c1b1837d06f603fa225c6b300e601bc156881a87471ac40e081c503ba353c6bd833b16ee2d5c2b88b5c81ff015c1708d6d11ae35c415c821b0d6203fc1d18b7710922d5c52987230f8a1ce417580bb018e02e46bb857b1f3a35f435f8d7a874703fc1708d6d11ae35c415c821b0d660eac19d8a73199e353c0a08021051a35ac155908f046217ac65b40ff85c235b446b8d710572086c3598a1b16422f9419d8d4f028200841468d6b0556423c11885eb17a503e66b4805705c235b446b8d710572086c35886b314de0e8c5f38bbf143621bc4368b8d074e2c845298d6f0e561c9c1ae83690f121edc54f890d0da61ccc1408d6b051a00940fe82070562032c0f881a9011234cc2258b9901fe03e46ba842f00210e8e53788d714be35a41708d6d1ae2086c338866514e20d441b483a30176030c0f8904519bd0e8e538833900ae0ae443e83a5074622ec529872b0e461e243e286fb0e720bb431b8c1b1172028a60dc481017218c406c8d7d090e35da529c05714a521f602b887d05d61cf43db872714a729ac1218a531ad529be46b81c114bf35a46b886710cca353c1ac833b14e22c8246bc2e111ad2826393824290d7096c15546e5879635ba170c21b14f20b8432e86710cda1994359886b1ae2282418082ff14e21b941d28ccd14be0d4412c82530b96330c2f48cb694bf197433686b304ca0dac2e58ccf0bea32da372c2e110d635c450482ff14e20bd418086710cca297c12986e506a1297e31690011af928264358d7105c21974338866d0cca1acc53983a5075628c4504830b06c629bc1a8825904a6172c53385e914bd2cd653983ab141129c653883a1075630aa538cb77074a2cd2435c86b05c20e2c372c66d0cba099435985cb14e2097c3328a3118360c0417a8c270bd21b946104a7185fe0df41858a6f14be17d4538486ba05e0b84338866506a621ac17f8a731bb62822435c6710cca0d4c170886b166a30ac6edc3ab1ba521ae338866506a60b846e983a507422dda170c6710cca2f9c50d830105fe0bd45f18b8d14f20b84817886b06a6433a435cbe30cba19b433286b304be09942e58bd30bd22f6c372c5e70613127c31842e197ce197433686b31ae20e9c5908d6f04ca0dac2e58be50bea2f4a10dc21b14f20b8210dc2e1071e2f9c32e86710cda1acc1848d711ade09946b385cb17a6086c54f8fd506ba2e3436fc3a716410c265f386710cca40bc36f835316420c248618b8c861321bc3588bbf17ce1ad435982f906160c240df8be30326415c05c81e9179615c46f08493093211ec6ed84ab17311b7e32e866d0d6609942e58bd3072a2e341be830b17ca17d45f142e1871e2f9c32e86710cda199435988d7217a40bc86882e11b821b7c5c683a716420d641ae825b153e361c2e5821b17a51b7e1478a5b1b5640bc6ab8dc121a20d8c59081bf217e0cec12d8d9685c343441708b8d06de0e6454f42e1a1a240bc5f386710cca1acc1728be305c20e9c590835904a6093c36f42e185c60b841478a5b205e21b44358d5d1b62431c14882951b3a362c693820304d2069c1418cf51a861ccc85d814d0f6e1b9402f50d1a05e2f9c338866507a60d4c5c690cf9642430e1d38dd2a17b35bc6b6838f11ae35c44378be7051e1ac485e80a9016602dc8618d6705220a646b58d1505160b5400b8d7d011e022c35f8d7b0b16433c5f182e503d22e32867c6b3096a1932861c38f11ae35c46b690bd10de0a3c12d826919be030c8618d69016e35c46b682b910da21ac5f38d6b05ba080c866c2830e661cc43db87c70e4e1cec53586d1074e174c865c2f10c6e18aa85ec2b9071e21b4437886b17ce0a3c1448d6b052242f46b38cdf04b6030c6b4820305061ccc39887b70f8e1c9c39d8a6b0da20e9c2e985d705e235f431b862c91af1d2446b88db1add235e3a481c905be235c6df50c98d1e15cc36250c784b6097c6c582911b8143166f3848b1bdd296e0388a5aa187081c14550c183920f1252dc28b051200840598a5aa17f09e41e890571a32348c14b8d86a17b09ac1348d6d0522359a817c1c7205d069e03886b1034d42ee03886b1005600b46938d43034f039c0d381948e930b6c166809485bf072481786710cca0b7c04a82db11ae0f141e0874906a94076065901ca17335ac2ff8d749f4b3e9466f457b8902126c24a84a10af640ac0638e051bf615046bb457b830215ec6bd50b18ca218c283bc2df012a0b6c80f907721620b7c338866506aa09d413780d102b242de0218064a16b125405c50b3856a0adc6ca50b185be025416d90b103860f143a4c2530e9218b2858c3bd04a64042857c48914ed42ae0e683430789))) (q (q (ReplayFast.packedGroup 6 0x374c00390011bde28a481f80c3211928a605a80b30c6202b43588fd71bce15045c28c0d06020a24514827b1b6140060df8d7100d2090409881b10166014c35882c5091a400481f85d7048a1cac3c486fb0146427c05e8de71a4e15046158c0d212717fc6d85001858a014c06180a30de61bdc3e287b70e721c9c17882450c6e18642e99000800f06fc6b88069048206c405380b3015a014c0ea83d1207e030c15b908d1bde1234815828f051236c400382911a4e424c6c5508d856e02d405986350c62174c31b8245132f3f3c178405d826206fc059805d038a265c6468d70932f02cc098805d109e0bbc05a80ad0ce219945b0835916ba423415b82bd058a265c81f508d8482038c02990db048a1cac3c4909f1bce150484650db816a435e2e98416a11b01a40d88717072e06125aec24101c601a40d880530d624234121872b0f121bec3848b5d027205446f58fd71bce12242a080a316b203142b98de90b562d42846c0b5016602b415b82bd058a37044cbcdb11bde265c1444b61826202cc6464997860218c2427cc8d1bd901761e382ef026206fc0d880b3015a014c33886650d660e7c161833b06b2423436f805d0ade01a40e2884f1b9e030c0bd814d1a9622e4592838902fe36ec4cb828d051206a410382b0917306c435888b904921cac3c486fb014610cc504cfd71bfd22e605a80b31171213e19d82c3036202d405980530aea2c9442787890e56092445cc5d30c3e18d4709484f81c601a402987090e2e2d740c1814b02a2066470681f50b56109c702457580d20b0c05980ad00a60e240bf8dbb051a0a2461581fd051e34bc12180bd005601ec45c872a8adf07146bd405d8dbe0cec84682c300ba15bc1d28577162d15be0df81b1016602b4029884f169e13e42ba8d790ade028c37b87b70e4e294a363c7b7141115be3588fd7037e02d405380b3018602f40628d6d1a2a35dc61585ab217213043228d7c80bb42340d8806901c629dc1d2817f132e074c0eb890116c215b42b7805d0d8d29de071806903622c942bc85710aee1b1c58d81db00ba23e2177c131037e02cc35886710cca35a464681c506b236746d282ef21aa150453b50d58d6242341d083a717890bbe0e28da5215e02cc0988c8d1b3a19c43328359037e35a403481b1016a02b402986b121aa369c318863721ae36541468289004a0a3c2268d9f0a82303c1828d9701860ae41774c0f8d622cb460783ab1709435e0e28da5016604c46468d9d037e35a4358838921ae2e4c5c285771705435e0598131191a367415f80b521aa369c3188637038a369485781d521ae365c86cc3d11b35435e0df8d6900d206c405380ad00a6030c177828f052a0a4468d90931afd43560e28da5016604c46468d9d0ce219941ac81bf1ad21afc86a8d9507122c945c981d9122604cc5dc50d5838a36940598131191a367435f82c7215e06fc6b48069036202d405680530d620a341448025051e11346cf8541181e366c1e88d97018640aa869c04d065a05b409250cf80a6433a1d7c389075d090605980ad03fa080c12050d187b21042867c02f00bd431e6de8bd31b25430e0299024a1830afc15a8dc092cb014c4b250bf816a02cc2458e13217b178c31a41a7805600b468d81a71a6d42be35890aea11f0b1c6de50739fae379a0bdc0530dce1e2439582430016000c0bd46e780a61b9c3849072a037123480d48b391660922846c6b116b20e9458c50818d7e0eca82cc0a307661be43d4875092cb2594379504b9856344a822c6b109123f5c6af503f9b820cec6ab4fcd859a43027c3c0e3036601ac1c4833b03062d7483587128e6f1bec13e87890e6d376e6c38dab00e640fa666c2cf0c69330e6618d7c97a7081c5e94cc3871236f265bc207055930ae037829d0511309e84080a298430e240518f870305306e167864897c736ac1c48dc097b701cc4244bd380e60a6c1454b7796de0eac6634b65829a3502376d0590dd92d76071813496af132c2b68546966b0724539c2cd078129c61c58a9e94df1acc15882af14bf0b2414648d78f521cd245cc7890de121ee03780cd0546424a435ca791ad9212610682d105191b4e3c486d28f7b191431846db8db61dc23bfc4c30b2d1dae3e7873f8f921dfa397c7bf0f7915ee37d80a2889735c48178d5c8747356c170d02f1add086e3bd87930fa903fe3e4876a81f3086c17088d701fe03e20c9c6b3017218c4067865081ff112c07f902f1aba01546e086b1037e065c0c990570042008c07381991a4e350c03380bf006601ec37586e90f8e1f1437a873b0e5e0e8c14680b705660b5422682ed1bde379c31e848b1bd2028c7ce81bb1bd90e8e69380671b8236c415a827f040608046ce8d8b04b6374a120c28d1b6103fe817844b0d6219b433286b301fe0e8c120857b07a60df41b781bf032e415c01082ad05620a3412d823105aa179c39f88490e7e0eac5ba8b650bd62db239fcbe517a617ac5ed43a3889619c433286b306b20d4c127904b04b60d8c15583a281ff112c33886650d660f1c1d186df06b20d4c127904b10d503e646b8d7101fe03e436fc3c714e21b7c5f340f98436235c6b880ff04820b846b682b90d6615ec1e980f91ad6418445c82ab1ad209a41018cdf04fe030c3978fcd05d503e617088d71ae203fc2bd83d306de03e46b6821b05a2) (ReplayFast.packedGroup 6 0x14c6fe8e110946265c15982cf05b60b545b08db11172370405e802b052a309c03d49979c22125400386b10c62265c82cc075209611224cbce11092a37f42a089971bce42f46464e119bfa384416d908e9c231acc70880750d62126c22486b5089a0f6c23f80070172064e06681929c2337f42a08de705b6236c6eb49978302265c6f88ded05b642ac6f04df180d2001c35983891b7601cc42482d5051235741468da51bfe07f410382c31c2237c47024e1180a6031424183870ba6127c31a4997800e014c35885411bfa423c16d83c507820ce41a583c71c22125431886351fae18dc32285d31b3e371406182b7132d38466fe908f05b6001c2a086b50d621acc70880750936112422680b907b6032c23f4e119bce0b6c708504b896e02e2813c0cb017138468558dd69bfb15040c08069000e1acc1c4908d00e6212416a8289051a07f41038d5d18d637c62488631017219146f5c0cf0561357603982d5051a0094358849b089931ae0298dfb1b3e127c062848505862ed631a86df8ba60e1a003c0b3016a06fc82580c3017a03140038d6d1a2a35dc65587bd204d001e00380b501661ac40e181c5213e1b7c85e8bb518d637b46ff8e1307120172635cbb50dbe427c0e186b118d62efc5e28d5d0d7e41626aec6df0d6231ac5e280b3016a001c82580c5217a07046b28e09175e13e42b98e110b562eea635cbb5016602d400390bd0dbe427c0e181c10d620e246ae8def1bce17fc6f88c6b1bd537c60e180b5209603145da8389017a349c6f480a70b5612f42378db3884637925dac0b5000e2f6c20883d9084636ca36fd04b017a031405a909f038a070c0e0800717b602cc847908d20c20e2485e90df0dbe37fc35f8bb51bfa13e45dc4bb5816a412c05e80c5213e1b7c6948dfb014e16ac25e846f121b108c6f846df838a02cc05a8007209602f406290bd21be2f6c84681c3211e0e240e090610ce219942a085ff21b638345da8151121a07640ed8b8d17961b7c287835306da2f9286dd04b018a071470280bd1a5e02d405385ab097a11bc85fc4231bed2d866f68de91a4e15045b05061a1c2344c6558d60a097001c05a80b30d62412c7eb90bd204d412e0df800717b641840d880b50166014c86e81c10386071486d90bf01461bd43e387110e621d6485e90e3030a439482550e38d623f5c87590e721d2438a873cd6521ce37ba875cd5521d3038c1c88188a1cf038c1c48188a1cb06140c380e307123572871cd5d1abe10d46ed46fd8dfa028a86ec1bf000e2f6c83081b1016a02cc02986b10382070c0e2908f21b6423485f838901461bd437c87c70f521c44398875121ba3f5c86f90e121c6038c0c150e387120a046ff86bf072e0ec2140c3890bfe0a02870cd630a82357a86fce130a82406286ec007016602d485e50dba1b60afc16090bd1bdd436e5ed8db1217a360a822cd83208942fe05a80b30d6242f480d90bf141140663589018a11f1ac46f68fd70a82379a846d0a90a8236ea82cc5ff1bcd412e0718d54a08b36c41608deea06f02d405380ad0d6a1ac4359808b01220064025844d08e90a061ce8280a04f001c5ed81bf200303e485c8d7c9bb717fc21e4d83857e423a21ac2bf071200340078189086a0a0a606c6f301452d866558de696bb430415c8db0931f263c05140078382001a53bd0611ad6294e101838694531ac42449074931f409c17848b98d621224839487b86020a22427c84f058a0b1c6ce484f9b4e0b0c6f743158bce105a177c385178901762ff8bbe800f071400381bf036202cc05680531a9e354c6b1806900ba41141778d55051a009418a8d65058a213c1c380c3017a412c6ab484f816a15d62e98412862b001c0df8d4f038a358c05680b501660bbc6aa8d530512411402e80690362014c31a86310ba60c541c382b70602355a1c3d03704890bbe00381c51ac641146a9805d037e353c03481b1016a02cc02982bd05de359431a86310ba6091439587890df6028c18ac0c3018a355c3228d6085df001c0e28d63037e353c358909f1abe1504120c5ff070d017605980ad03fa080c1468d54800f19c4332813105de0174003839f06760d644c78315109e02f40e2833b0aea038c19d82c3016a02cc056805304820e241d982490486174c0fe81ff0c6a0a346ed8d831b7a347c35f887b03aa2ce21d9c1b10d621cac39387890f6e1c243a78139076615cc2bb8c0f03ba2d42427c33b131e038c03482c30362014c0e28575109e07fc121872b0e4e1e243db86fb0e121d3c05181390afa0eca2bacde11b9e0f44607857516210c56177805d000e0cec09886710cca0e7c1ac898f0586014c0618a29062a0714709806905861ac45298dbb07122c6459288b91641294e0d880b5016602b4358828d05120094147844d2056122c6ff431580a60b0c19d80c31452263c03481bf036202cc0568241062a1afc2469058862b0c54661828f051128a605a80b30c6a18c42e98637132f265c124498f858606fc0d880b5016602b42b78a530e461c9c3e287b70e721d3c1d986bf1afa18c431b898f1ada030c178498f816a02cc31881bf0c8a109c6bb484f816609041c48ddb109e0f446078b3902fe15c44c781d7165d213e6d78bd31b1109063588a771631001e0df8b611ae20bbc12081310ce219941ac80b3038a213c02e805316ba)) (q (ReplayFast.packedGroup 6 0x124c2508e088d8f001c83c4439843a0e4c175402f805e10be003907a87931bdc3db87270de61f143708dbd00e621246d3839f109e001c02990c7059207fc867828d0486052c0108339067605046b243b1867605ea1c2c2b90586365a160c6b305aa18c46f5865082fb1ac4003817c83271ac40bec4a10b1d00be84f8193005e384c03480071bfe05f405d80c3017a03146e78d2f1c0a29e40378ded050236ec2ff838905820b2c172c49101710b060618dcf017a34bc1408dbb0132384c6d2820305061ccc3db87270bae026402986d085030b24615417d805e37fc0be8ded032600bc04a8007059a0b941e0417d832600bc709848b00d2014c0da82c701461bd43e387110e6205f45ed8dbb0bfe0e2414082830016060a0bec193005e384c2458069036a014c16380a30dea1f1c3988da502fa36ec2ff838904060a0a0bec02f1b4a064c709848b00d206d402982c701461be43d4875102fa373c16086370c7a38141e480a9016e12fc22783850762122c05186f50f8e1d6430d861d0872003c1c343c9800e12446f542c1858e028c37987c50e720f24178417d80e61bd43e386c90de61f14374802f00d2014c1648c2b05120a34697828f03fa00ac160807b085e05f400843b580ea0ed22bac3db019a11fa1dac48f01b602e204dc09b1bdd0b06015807e805f1ac47eb8541005e41642a082c11b6a00bc15981931c02406c0db806900a60e2435f83b50596371406180a30df21ea43a883b187920ec21dac1930a82380435f82c11b6a0e2401782b3036e001c6cf8203076a0ce45f343b580a60ed4363874e858300bc15980a9015e064c2a08e01203606dc034800700a60b4c42482c91bce367c6e286bf0186028c37a86f90f8e1ea4388875105820ed41d8833906760f1c8708dd702b607c40a0819901ba060a160c02f0a820b4c1c28de6805f2fac0c985411c02406c0db8069000e014c0178db5058215d46fe8de720c2028c37a86f70df21f1c3db87a90e621c9c3a890ab1c21418606190609bfb36d41c486bf10ee31ae06c80b88aeb12445f5402f83261504700901b036e01a4635802f0ae931ae06180bd1b8a30ac6944beb8326150480d81b700d2001c0298dfb018a37f415980a30df21ea43a88beb1b6a31ac82cc7491bcd31ae2a08dfb1c021acc1c486bf18d60b2c82c4c6b8a8231ac7004beb9bf6380435982d30592379c3268dc50d7e18f41c28bea9bfb15046fd80c50326380480d81b700d2001c0298dfd0aea36d416080a30dea1bdc37c87c70f6e1ea439887270ea238448328de7215729e482a50659bf6380435983890d7e21dc05c80d720b319346e2863d17d5384616080071b3e41646f383c50672384282ccd9f04060b040db806907121afc13e8395076115d6029807310920a346cf802503fa0b142ba83869bfb15046fd80c50326380480d81b700d2001c029802f1b6a0b0405186f70f6e1c9c6fe908f078a0ce47088d9f0682375a708c05314d537f62a08e011bf61acc1c486bf0c9218e45f54c6b871206dc16086bf076a0ce42a08d9f17cf0cec8708dd714a7056c0a3402f8162064c2a08e01203606dc034800700a621241468d9f004207f410382c51b1a028c01786f30dee1f143db86e10e4e017c121814b067205041e290e10676379a0c9c6b11fae064a4cbc49b1c2218c20c9c193132e01a40298dff14a6125463582b3059e0b6416d82d51b9e36946f68dbb0186080c0da8dfd086643345f34dfd80a60e1c2e98fa1217d31ae5298495032637fc4cb8069000e016431886451b9e37ac6dd8c6b036a41946f690ab078a0d2c13a4c6b856a030c31a85d300a642f46d282030da20e1c39384330f6e1ccc1414a53832637fc03480531c0a03142418a53016e0acc16782d905b60b546e78da51bda36ec10181b51bf90a4e3158637052640a2529c1931c0a03140038053093e18c431b8c6b1b76294c04e81b520ca37b41e283c114f20ce41a583c71b9e36947e7c2f11f9e29aa529c6350ba6064c6ff8483018a01a402990bd1b4a0af45294c6b8c62001c3598073051202e4183865085cb0f2c6f0419383260b6c8478c6b032615040db899700d21ac47eb82e4921b030c05e8d2285cb0b5416c82cf056602dc0298db51b8a367c06182e50c523e8448642e5840618ac2e98245070e1c9c2bc87b717d61ccc3a7827d05ca0ec2635c19305b20b3c15980b70a8206dc03486b118d63f5c0298dfb1b8a367c0628485040637f605183870de6174c3e2862b0e7218dc14982ec98d7064c16a905883271504003805318d6064c24a86310c6a18dc32285d31bd638446f38db51b8a0f0406182b5078e0bc439e87b70e4e37f20c9c0070d6a1ac4359849f21b601d40c950db893e18c463585411bce29e43598650a0c329e46e250598a8242a2635c541132e001c3598c6b092a18c43228deb1c2236d46e280d9017201bc69482ad052a200a708c6b120b137ae359807305120a3405c82071bd531ae00386b50d621acc63582bf1c2201d424d81938892113405c83db032611fa708c541036e01a40298dfb018a121405186f70f6e1c9c24f86350ba637f685e86d11b3d37c60a5814298d715040db806918d635748544c6b9b6a01cc424828d03fa31aa4cbc181132e37f416d8df11bd937f66f88ded11b637825b0c63705e1265e0bf818100d2) (ReplayFast.packedGroup 6 0x66413e828f052a0a4436b8d491a5a36445f3804d0156022a5b0cbdb1b6e1b5e24a8bb4885f109c84a86c7005e01a402986b10dae213c05186f30dea1bdc3e287c70f6e1b8439c87110eb21c9c2178b611bd2367404d8fd71bce1b446ed85d307ae3e846f24b61805e213c3588389177e427c5b08dc31b4d2d86213909500d200bc1c48189000203743588bc5000e014c53586d100be0ce4865814b0282439a217c427212a01a402986d7109e1b1c177802f000e1ac42178de921de36746d88fd71bd6379c054841700e6028c37a87c70eb2174c1c381fd001e0a2c21b828f089e40a431b84be885f109c84a806900a61b5c42780a30df61e243d586f90f521e1c177802f000e2d846d38d95085e368c2488da51bd61afc876858096c3109c84a806900a61b5c42786c705de00bc6d9909916c235fc05b90d6a1971ac430f861d21f22efa84cc6d7084e0bbc01780070d620b746de9103085e017435f889d18d536ce35886b31b6e19347048d7f0ba6426444c4d7f80e6028c37987c50e7222cc1c3833903fa4354145828f05d52d860398b610d8d2fae067808a97c70a2c147902896c30a345f182888daf109c84a82ef00d21b5c8608b6117d6367410186df1f4236ca5f5c06900a6028c37a87c70e621c4424f86c7005e1ac41c48bc510be06240c3800b033209f41478295052235fc02980a30dee1edc39386f30f8a1ce453586df074e432a5b0c427212a01a402982ef0dae430405186f70f6e1c9c37987c50e72127c363802f1b4637a41018a6b0dbe0ce431590d516c11b5e24f82ef000e1b5c1608db08daf43dc2139095093e1b1c177802f00d2001c02986710cca0ae405186f30f8a1ce45f590a91b2a1b5c31b82f1078e4354214835906a203640ad87a71b711b5e034805301461bd43e38759093e00bc318862b01521b7c25f800f0dad42560da90ab21e935fe68d90951afd43de36384271b4636dc6f482c300e60b541468289036a2f8e0fe828f21ed1b1e17786c717c602526e8c2d31bd52f8e363842705de3724034800700a6125416d8deb078a18d46d583390ba642f46cb90bf057a373c0db88b28d8f109c1778dc900d2014c6e081b517c6374416380a30df21bec3d487890f0e1eac2488dc11ba20b1c0da802f000e1b1c6e787510d7e36ac2c08deb21db16440548f9f0c6e435c3124be385de109c6e48495176a109c1778dc9092a37040da802f00d2001c02983851b2e028c37a87c70e221cc41608dab17c643b2883c38906762c6287cc3a505e143de034805301461bdc3db8727005e40ac121833921a94066358863d0d7e3262649c49f21612fae00382c097cf1acc5f54bc18c362f0244cc6b11932324c30f8c8e8ea337048808dd085df00bc00386b10ea22f6c16582ef0902406485e901b21ee026c2458be701b602e444e8621113143de80d802f000e411683d805c97cf1ac47028dfb17ce162a80cc481090e120c5da901885df29e4177875105962f6c0178007220642f487b904521f2441287bcde90136036c1da90f7017143e635890f8a20b1ac46de8db11b6e1afc06d889d0171440e24e849f21fa43fc877805d22031ac41c486bf178943fe24f84911c1143f62488db6a1f7028c87586f4a1f30e245e2885f0d7e02e406d8e088793128424a8e0485df29e41778751000e0f245da904520f637b287bd0931bcd41165ed802f000e1ac42c7805d8d6236ec7098fd7071201746ff43c98ea22f6c01786b121ee41141e450f785de2ed43a8504585de1d441658bdb005e05e400386b101ae02e442f889d0d7e330a43fc45310fd0bbe53c82ef093a43d2177c75117b6127c01786b105de0f266d8809b1fae09061208de685df1d445ed849f208a01a402980a3094600bc35886b307920bbc87b8389177e2f1430d8649178143de24e8dba85df1ac417750f5836a06dc6f6475194f21d42459c8b3014543ce15e8a6a8ea3109c3a88de901b600bc00386b121e61ef404d8fd71bce424c05c82c9048236c2849c6b100e6424c44c47bd859e1ef2879c4270ea243be2488de88ea3109c00386b10ea212042c786b121de406c709848b141143be24086b1059e18c47eb86451c0a12246fd4751885e109c8778750a1e338146dd80db21d11d4603481b50ea20c56336866506291d4600382cf0c6219146fc8da31b6e0b0c1018750a1df06d4213802f00d2014c35880b1016e127c42780a30de61f1437486e10e3a12447028e090d7e2f141c48db71bde2f4c14682890056364400b802103fa0a3c867821d00f6052c19280fb033204946a450ed84061d3e3a78186a1d71f1c3ac50e980e60b2405c50e580ea1122871c38910bd437635884850906282286dc2c9219b035c05c4df980e60a2418380b8886b035c0f943c98dea1f1c3988711036a01a480c83c9086a37e2177c6bf05dd37e637a87c70eb21c440da8481015602c4017806920320f2421b8389089e114422981871bf234c40cc804b0119431e69382811b6142fe3588f9ca1631acc16d90b0a1571ac47ce8de8a0f30d2c1e250658d62418603a844ca0b7416c5ee5059859602e2708c6b11f3a37226fec6b11f3a37be69682811b6d30ae6de82811a612fae16c90b097cf01d4358844d07b6112435982cb076a02e406681fa976b0b6485e46df80a61b7a3a8c05317691d3e1ce827c8e67)))) (q (q (q (ReplayFast.packedGroup 6 0x1afc19d814d164a04d413d870714161ea417b872916f618641254baf8d6201c4003819701ce0374817800d01f2014c036848b0bfe365469c8d55029a0cec09a87070f521be405180bd20ae347a36bc00d005e1ac40388007032e039c06e902f00a636f47098a0900d6406c38387a90df21b5c0514997800e1ccc03990da8daf02f436b4733801a4002217c00d01f21ac4213842f17b643fc87e85ff1fae12446fd43b5801a03e40038d771afa0ed485c442f801a109c399802f016e02c40c380070d62213c5d7902f032e008406e80e7051a3f5c4cb8491085d2ebe2488d768e6702dc058800d01f2001c35884930e6612646bb8dfb032e17fc010828d1b6d265e240800d01f2014c4cb806b01461bdc3db8705141217fc6cf8d5f0ea2351a504c0531aca35343a88da6932f120405b80b100a601640be8d951aaa01b419d80a320d2429245cc1b91aca357c424c5ff1aa91d4619d90a28daf415c6984187801a001c167875104820b3c0068007093e1b5c24f8187048200340038889109222e483d90dc90930b3c424863091730b3c24f86310c6a174c0c38241085e003400380530ce2199483d8df905fa00bc4c78359205e35a41618a7691131ad435886b300e201bc03a8d1508f621fc6ba4849800e0c3482c4187859e003400381870ea335c4038849f2199061e12082cf001a001c24f81870daf35dc363c0712199061e24f8bb5059e0904217849f0c6a174c0c382bf04f2003407c80530d6a1ac43598fd70d8e01c40378d691aea11ec241843110a622241d68a768d8f127c1678007219910be0068007017a031469690571aed0f2601682ef829a017a0c3c187048312543de4099801a001c3588d711b6201c404c4187859e001c24f86311bf2109c6db417d801a001c3588d751b6a02668438196805f06e40de8d63205e35ea006c007001a02ec06180c5005e02644868dc900de0254050c2db2169026653c802f801a0314061802f013205f40508e110ea2373a050c17d005e003406180bd018a026405086b1030e349c04d8cab0481061e3588007001a02ec017817d0712217c0628099018602f4050849101720bd417c8a13072a2e120bec02f001a030c05e80c5013202842488417001a030c0be8099121a01bc6d58849077d05f6003802f001a030c05e80c5013202846fe90c702fa2f6c1658dbb092244120bec00d017a03146fe80991856001c01780bb0d6219b4332817d21e21afc64a889d01720bec64c86190bce32420bec02f001a030c05e80c501321244050c6b11b9237a47048def07122efc2ff86c68133028424a87bd001a030c00380bb121a01bc358802f018a0f246e0838901720b646cb8099131e2c641e98baf207d026600380a1092a1ef400680c501860f246e08389005e02ec486806f01720b646cb8097013201a402986710cca0ce41ac835114d60d8c0ad8bc10e55028600680c5017a030c05d80071b9234b4167806f001f127c05c400d85de05f404a817d001a120421382ef000e0b6c1e083c50c6a18c41e383390c6e003c0c3899704a6028485f842f0c4242bc6d2462180a63f3a217cdc50912373a0c3c2ef001a05f424090b0801f0b6c2408007079210bc00789971b6a122485f8dba82fb003401786b102fa061c80d86d711720e245df8bc50c4240c245cc00d030e1ac47eb90c4830f00342408bb5001a120400386b1030e22e42bec58f1bd9061e50486b11f3a15f4358802f02fa0e24504800d05de001c6d281871632263c19d83d31ac62ebe1bd8146830f0e240178da5013e0284034800700a619c4332833906a229ac1b183690e561e2438b818701b206640f8457d82fa0e2401786b1178a00342be8bae97831e240f887170332061a5b0c295142528260068427000e1ac47eb8dfb091242424c7d0d5181d05f6006800702fa406c36b8723091641ec3acc6b114111c8e35890308df70da41a846d7801a109c3588e0909161b1e7eb8dfa82fb00341778007085e42a4244817d1b7510be24082c0879337246d582d51bd50036177800d07920252007cdb705a6003a1e4c00d084e0bbc00382db078a0f2436b84950c6a094c00682db05de109c00386c7085e0ad41e486d7092a18c431b83c1078e01a402990bf1b4a06dc4c746d79b46127c5f343c98d8e10bc15a8007001a0b6c1e2833907820f1c213806900a629ac39587230f121f1437d873901460bc40db8637079218c2217c00d05b61b1c213800f092a42f4363800705de109c00682db001e12546e886350ba6265c6da83c5067201a40bc80531b2a42fc85988b3210a419a007c007078a0ce41e083c700a636dc039884920660a346d1828f03fa0adc827400d8d8e109c177802f00d2001c02986b1212a10bc5ed8b5d01461bd43e387110e621d6436b8b61178237a404d8fd71bce424c2ff8ddb08760034007844f030a09fc0cc828f052a349c067809097832d7484a80690d620e2442f8189030e2f0400580e1033209f4147829505222fac880904497d735346988d93009a2faa5e0c6b1178a2efc359864d178238225b0c6d7084e1b1c177842f17b600bc00386b10d6636f46d891030b1e017435f864b0c76326236bc427212a01a402986c705de10bc5ed8b5d01461bd43e387310e222d846a486d71bd1352621382ef005e01a4358838910be06240c3800b01c2) (ReplayFast.packedGroup 6 0x36546aa8dbd06761b743588dbb211a0b0635f8b5882fb19c4332809906b2001c35a86b3059e090416080f91ae235d466f8d691a9e35dc069833b093e02e4037817d11110b0604c82c1093e41ec12082cf0ce219941ac86b50d621acc16f80d3017201bc23d82ef1bce423c6f4887f1a4d0bbe35883891082217c437885321c210c419d8d9e85c309ac6e942df8ce219941ac80070d62339c66e8cf51f4a441a160c241059e19c43328359000e1ad435886b319d636c46da8d951aaa034c19d849f017201bc425884502fb11ec2188842813305f404c900082f70bec05c409982fa02640bd81a7800e1ac467a8cfd1a1a0e242ff8bbf20f63e920bec099000e0b3c06b849f017241ec00981a702fa337a0d3c0d7208d05f600386b11f4a438c67a417b82b219c4332814704d60d42005c7310e2215040038cf50712002c3a7409d8d621be43d48787215a001c6758db51b7a122c6b58db10d7e15042c085911f7102660038ceb04d636ba018ccdf04d635ba006c27d0017002c10181891b3e15046d24007a13e00c404c82df001a00c41779055000e026403882d714ae0f041e281e5017212841a5817b1aae06ec6e740998062003400382d7078a0d2c5ed817b0d62419c3998a790581025e2508be6801b427c006809900620254018902f05b63232006c09902f6025c04e8031001a001c0298d691ada05f4039903305a60a3414783c1078a07f4181417d801a05ec04b809d0062001c3998d6b05b60f041e283c70672188431b830882f7427c018817b034e29e4217417b806205ec00382d707822f6c0be82e100e2295c177905503ca0284649803085c300c40068d6b056a21aa0bec03102f6001c16b83c100a61ac4170807114ae065c40980dd03ca02e42408341014601ac036817c868300c400382d7078a0d0419c80530dee1edc38283a316ca04d21d1c031000e0b5c1e28341001a0e8a177ca7900610b86018817b000e0b5c1e28341001a35ba0bdc0310ce219940bd81a7205e10bc59a8fcd07960d520d3c0c300620034435417b806205ec15981a7205e32320d3c031000e0acc1e0800d1ad20adc3728d6c82f700c40bd8749205e3234018417b813200346b68d751ad205ec24484831af642fc6bb417b801a35d40368031000e014c05190230dee1ccc6b587b705b61c9c82483c4813300c400680070ce2199416683c1078a0f2c170835480631ac40189073001a00c42258d710d6201c4003819701ce350c0a68099085e42ec07c806d02f636745ed8db1076a17fc04d81a7218606ec6f682c189423e745f341a789022ed20bdc06d001a00c42258d710d6201c4003819701ce350c0a68a570332026421790bb1fa21b8c3e386eb02f606ec6f690ab20ae349c229807c82f702640188dc1001a112c6b886b100e2001c0cb80e71a8605342178fd10dc21f1437982b700da014c0518481091215f2018c6b11fae003407c817b00622f6c399902f117205ec0188bdb0e661ac40388007032e039c04c842f205e360c02981a71abe351c6da802d029a01ac4b280a30902406c2c78dfe834f05ec0188bdb0e661ac40388007032e039c04c842f205e360c029806d034e028c240848909161aa20d3c00d01f22f6c14980530de61f1437081a70bfe0f2469c41a78de61f14370805307923532018c00d000e1ac401886dd005d00c604c817b109e00c43588071000e065c073842f205e15d40bd884f013200c481786710cca0d6416081a70912122c24187231c11069e52d806d0d6201c4003819701ce0374217902f00a6028c37986f70f8a1edc37087051412104c22481a71aa60bbc69b444980da014c05186f70f6e1c9c37987c50e721ba4147800d01f20bb4815861921aa0e1c1248431000607fc19d807f1aa20a84689441380a6355c69e87511b2d0b063588071000e065c07380dd205e2ebc3944031801a001c6be87331ada35d46b4806d091600c483d802e8063030c039800d01f2014c05186f30dee1f143db86e10e721c9c0188d4f067622cc121861903fa2f8a018c0c300e60034003803100420394145828d1a660a3c0548fd105da0bac0a581530c7a0f1c6bc87a71aed00c6039800d00a60b04867805f1ace00a40188207004e0f646b942c1800e37c2149c8491ac905ee24f8bb5093e112424f80070d62163c04c849f052601c48178007085e1ac40cb80e705820b541c2805302f636540d38d531a6e3694035814d215e40920bdc099093e0a4c038902f000e10bc358819701ce0b0416a8023070a05ec209844d040601ac02985d30dbe1b44244872b1ac6352c3c4833b029a1b9a160c0070d6618c405c80d90ca105ee69c817b1aa90a4e1c2800d000e1ac46ba8d690b1e003400382c11ad6080c0368d6d0186014c0178d7b14521b7c14945759b3e11366af8d4702f70cec0a6817a8893003400386b10b1e00ba217c00720ae24321dad0c116ba36aa0c3c6510c59026600680f90d62061c1da809b013217fc8394099876a02641648db0876b061c00386b50d621acc21786d717b60b2c36383b50e66128c03a8449089a15d482c46d78d623f5c0c3884f085e001c35886710cca265c81786c706b2163c36b472980a635946de8da703720cec81e8a088daf0b243588071000e065c07380dd205e003407c8053005e1b5c5d790a90eb2367c6af8d470406)) (q (ReplayFast.packedGroup 6 0x2cc05a86350ba605f46cf8db5038207141ac8d5f049637fa0bec001016a02cc3188635014e00c433886650d6607040e28359001605f41c482df007e19447da86a700ca07644c78541061238345918513162d05f60e281c10ba60e146ca8dbb1aaa015c2a080e3067643541d98248801700c4005831505be10bc0be400b8d660ab4338866506b2001c3588ceb1b5636546dd8d550a820cec1778a0504d23462000c031070a06d403480011b3e36d402b82030712002c0038cfd007e03840b78dd681c30344032405d818e1214051400b9b6a371435a86b10d660ab46948295017e284c13e8a210e621f1c37a80a30af237fc7ce8dfb08f61294507400180621ac402e8f9d01b200042178315001600fc140800d807e10bc1c480d90d623e741c281b500d21acc2a08da500ae00343e386f50e4a1d3407080a3075e0b8c6f083c914d50ebe06c86b11f3a06d41d790470611038601f8fb50d623e7470686b50cba19bc219842d173211bc7e48df709ea352c26c8ba6801b01a4388873101c20032005c0d90d623e740188385036a01a40038ce705be3e94684805704060bbc005815b0f8e1c943a684492092263a224c06f071206d403480070cba19b435983c7075e0ce40a08021002a03740c487150f521cd413e828f0522023c671846f06de172411f4315871200c41c281b500d21ac435982ad08920c5414a80bf14261ffc50d85410866369405182030e6d112600386b11f4a2d8466a442f871203643588f9d000e1acc6778dcf0a820bbc0b782690556361c509829720c6348a000c0d90d623e741c281b5000e33ac6d58d951b76015c244854105de05bc831800719d605bc3588f9d1b7603640348d1f017e028c37986f50df21f143e387a90dd21c443c3800103e616442d5857f1b7213e46aa814300463e52000c0bf00d206640c282690002346403d43c9874e288413482aa80bb00c435886b300ba10bc6ca8389068212842c5844907920aac1348d9a8893365c6ca8da30d6a1acc156847b1a36114c14a8a0e86830d046d2442f806201740c983be8827120c53643c9807e034483e81e300c90efe02b8385036a05f41df838904060d04702848307910d060be803f01a20d021e4c0d100d2373c06380a30dea1f1c388873104fa0386147907d203a06646a580e103050efe01f80d11b760d062a0828185de05bc032417d8d6a1ac435982ad08f605f41c483150502372470282950a82284a18ac6b3055a1ac46918d2f0a82284c68c826905df19c4332835107a6263a140c6b108a6283c5ca82950a82373a0bec6b3055a1ac433886651b56347c6dd8db70a82114c51e8b95187634641d5826906a22cea02ec385036a01a40038ce71a0233ac6778057018e120c1c4820301461bd43e387110e6209f4147829505223354671806f009240740658cd9011603840cc81828063001c3388665006202b405980a7016a06c402e8d711aea337c6b4806d00ae0b0c0be90011afa2f4c1408289051a122c6b38d15051e005c01a82ef013203046bb856f0d7e07047da83591a9e35e419d84f9169d0bbe22784531aee0c0425f417d9ad20b0c02b8d7500da06c405a80b3015a090431a8d770ba6120c0be8281051a34540fe831482fb35d41208d77090602cc05a86350ba635a40038cdf0362029c17780c11a2a00fc1a0817c85df0b0c02b8a7680bb0174177434183a601920bec0b5016618c4120817c862b03041c3430380ae3e1a160c0070d62339c66e8d0d1f4a342419d82c080bb017401880b50629017601881b1016a02cc05686710cca18d431885d300ba367c0e083591abe0c0c12581c51bfd0c0e43d8db484970cec07182c300ae1ac41c4820316322c94125857706061caa02ec031016a02cc31880ad10f600c40e2805c82fb0c0481b405d8ce219940be8359048200c405a86b50d6601741a0898f211a0c241c4834b21a211d21a0c0b5016618c412081d5060a40da02ec6b50d660d0423d83bf07120d2c184833b00b90efe3588db71b2a347c846845306762cea1a5c6b116422c642188b1285df001c170417d838200c202ed0d9131d00c602e8007006101761a5805d00e60b2400386b302fa33d404d80d3017241ec17283bf211e43bc3248639113105f6034834b00ba01cc1648289051e0a045e982790ce2199435981b520f60b940be82ef06b20efc32483c91b3e38046fd87590c72175c35f8cc687931acc32486b508f60d0420983c906120cec44c86391b450f261e48b730c3e18645bd44139b4e0cec3588e091856437c2298b3a82fb001c0be8cfc85cb036c17242ef80ba01cc16482ef051905f60038d0d0916339c02b817c87931ac45aa8b6d08622cfa1d1c49301710d2e02e849f059237e431843418d661ad423d86b121c235846898453172a30ec1d58b3a85df0084338866504d60d440a4417d800e339c6808ce319aa0b0c01a845301820266613807e80bb001c04c817d20020bbc17086710cca0d64358838900ba367c6af8e0106762c9435f86dd1bfd0c0e3c48709027101761c486710cca0d64358830300ba0d045df82930bfe0cec6d3434186061ac42c7830880bb19c43328359093a0c2402e898f22020f446f143098a82438419d8da486070e243588b19164215042ff86dd1c250b861708cf485df05f480086710cca02641ac86b11b62) (ReplayFast.packedGroup 6 0x415c03681790ce21994817809b06a603e400683d30066263c219843100162f6c1da8d5b00aa06e4017825d1a3236246a08d25007202fc04c402f801a026c6df400b800205e43388665205e026c1a980f9001a0f4c4c7843300661ac403881bf032e037400a8a5720ae01b435a865d0d66002c02e8385012e11ec23e8f9d1f6a0b0401786ab0296078c6ad81350e0e1ea437c80a3032602fc69241939b9e373427c8b491699026e0068001205e001c04d8cfd1bce37146af826304d20e1402a8d9f1b1a0cec0ff82430e561e2437881bf20ae295c694819900ce02fc14c803500f5026e03886b1013606fc068816f032e0054032418780221b4c395409b800e33d4019c06d037e295c0d0819920ae40bc00386b119de337484d8cd519b20ae402a81b90066026c03d86eb0f8e1bd420980a31a0212247ce8d088137001c147829514b633aa006c007001a097c1308cf2801b000481780070ce219941ac82e100e21ac40df81970042297c01180d720ae05e407c902f0cda19940068193030e179c7cd809a834f008c00a840a81371ad4359847b0135064e817817901f206fc82b80710d62065c0108a5f001a295c063801501ae40b2006c3d104d600320c3c071001f0b3c0074097812e263a02ec05d1ab5031e0038cf2801b263c00386b50d66339c67e8cdd19d60cec21885ff001a3434120847a8137375c4c782930862003419d8d950bfe369a04bc4310019017619d8d9a801b069c593400b80aa015c6a94001800e00040058cdf04c635ba005c001000e01740008bdb0d66026c063800b04c609741558dd7001a0e243588dbf1bc2150450982911b11002e0638389013600045ed80070016025c0c3825b19e5061e0038cef0d621acc67182ab0501025e0038fa51f66025a005c00719de33f435886b31a1a09f47ce864d0015031e0008bdb000e33ac1318dae81370004130809a813b070405c409b800e097c679405d99ea098c6e94031827a03d2000c6b10d6600c40008d711aea35b41c2806d00ba3e746bb8483018e064c6be864d0c7a35bc6be8d6900ae001c66f866d0cca09a46b385e703fe175c6638387075a416a02ec0011ad2015c6ba806d006235c41c2802f1af6026c6be86bf00ba35bc6be8d6d000e337c32e866d0d6605bc13482c11ace192c2e58d730c76170c65d405d9afa1afc6ba806d1ada001c66f80f90d6a1acc3268d772032031c02e863d08621bcc62487c508f61d9c01f8fb7095e164c6bc409b9ae202741258d6f1ad235b424a8d7b145200bc0038cdf01a20e1432e866d0d6605bc13482c11ace172c6b985c301360b7c05f818685bf07fc02b83872052174c14882df0c69026e6b684950d6618dc04d863105d20b9c16a82ab1459092e6b48d6d1af628a46b8802f000e337c0688057070a0f1c1e9816f04d2359c1258187a0c6345204ecd7b145235c40178d6900ae0e146b6800719be1acc6bb80c7030e35bc0b782691ace19440ff8387013a174c059862c85bf0b546b541879ae200bc6b680571af6017437987c50e72031c1e3863f05e1026e02b84950c6218ac16a85d314ed000601880011bce003404d8187032707140c941879b3a01a487a8ded091215046e9800719ea034432e866d0d6605bc1348187058237942e782df00e60b54146801700c90b7e6c58dc10d621acc6d882ab0522170c52a42c1808a3e620c3cdc1000e33d41348d8b03fe0adc02b86b31bd2031c1c385d305820b540c342c19b82031c6c58db1052218fc814409b9bda150404d8dc10cda1994359864b0bce18ec44c409d81a20272000c00d0001069e1a583a5168102760f8903900c900360e2907a8017001c6758d01071217fc43e4001800200c40058e011bfe1afc7008dc51b3e19b433286b30139002e005800100620b0400681a71b4a19b433286b30c96179c31d85d7185e416c1d28cc6834f19b433286b3034d09f60038ceb1f4a4404684400d9b9e09f42a0800d05dd0b061c281b500d2001c33886651a1a369c70980570a820bbc4c7816f04d20ce41ac8d9303823f040ff819904861cac3c48717030a03740a1400b800200c433686650d66002c6cf8dc51c0237fc35f809d8c96179c31d85d7198d002e01883d3000219b433286b3001602741608da5034f192c2f381a685830274006866d0cca1acc1b1864b0bce18ec2eb8b7720b5092e14c80bf2055069e35885410d7e226464a86191921027600683c7070a06d403480071a1a384c0b7826920360274698803f000e0384686409d9b2602fc14c824a801b01cc0038cef01a205bc134800d002e00fc537828a801b001c0328cee801700c41e98001000e09f416f800b013a339c6ca8da506820c540069100801700c41e980010ce2199435980a7038207541ac800b058209a4155907c813b00c4000827d05be122c04e80cb00de000401882dd0d6202e417181a7071217fc1df800d177d0b8e0038ceb09220efa04ec057006209f40008385036a01a4003800b062a347c67580bf01a20efc248809d01450b7e00386b10d6634346de8cc31c2609a42a082ab1b260a061488a1284fb001c6778d971b5610bc1df424b9b4e015c815424580ae09120bec38f1331000601886b3000201cc16a8289051a081c15880cb001e1acc018800100e60b541468025016a18c47ca8650800306d433886650002))) (q (q (ReplayFast.packedGroup 6 0x22442148b386e20cda32ac06d0f321eec39f819f0d922264446851b0f4203fc035865509b52266458806900da019c3e38549112e15641d683eb07fa220c253845a91130ff41d6487f8616192a435c8b100da01ac3078609110622b445587850f2a18123d1c235066d1e6645886850f321a8a1eec673095e10b402883dd080d1e662898890833f1e9c3d1819f112e03dc0908113111a1f8c2918852833f01b4033819f0f3222b43bcc6090ef2182c30688a70f4a220c40a858b10d5067e0cf889f10ce155c358838d106a21f634086bc8f3317d43cc486b88be0e741cc83f50fea20d4090888c909f22ac302c61b0c09212e1d38878833f03dc0cf888d0a3601b4035884b109e1eea425c8b1033e223428d8ffc8f2b15e43ae45d181fe15cc294c78d0b29067e42580f711621a1403480670ba2067c3fa81150fc614a42cd84c389861a8a2e8c5d10f2a21ac2cd484b909621ae2878890909722c4425886a90f716ec013486b894622c434286a30f761ee43d08f810d82185c31c88ad0ef219222a4c5710a911f1e034806d098a13343e3485380d201b43b384c91ff61e02427c0ff0f42137432ac6550c0e22aa425c5731121212608f83ac908b16ec2dc8026908711fc251859a9027133421747ff8f2e229a3e6c815073a0e543fa87c983d221e23e3c54b112d1f160f381d701711e7e3cf86bc8f7f048419a47b7822a11323d7c7a50b161eba3dac235065d1ec603680670f5f12a422e47ad80d201b42ab855f0f57225c3d4c76711191e9e3fa839110cd1e8e41a838d10cd1e7e30687908f3b081c143478580da019c3c24799914e18443c8479791561dc6036806b0ee11e4e3098791902a1e261c788668f0f0bfc1e94785895611723bdc72f0d451de6036806b0c12229c45587718b66181a3b3c4c90a951d9603790268ec7156c2194757809602320fdd0e520c20f6c0fd46c78eae06cc36347578eae3ae40dd8ee88eaf06e40da81bd1d751b1e0db81b51d9d0e8e0e280d907451ab605f8455006e01fa13fc03f01190886309847c81cf039c0df81a103210416148820104fd004635686c70022088408242a58eae40740d48047054a0a8c0fa80e90cfe3e9a3afc1c303f11d6e27c8138867f051419f8f948eb307340a145a58b4a1af22c3c53f0b0d177e249858c8bb317642ef86788eaf0f4406b901d0352011c15282a3011a03a43aac5650cfe1af23a9c5670d790d260e181f0867f0cfc1a4875187ca0f8c33c42bf80d60afc610474f8ac211d2378c6f1080d1d360d686bc8e6f06a439b474786320cba3a1c3d91f290f2e1e583ba8e1b0af4101806b00ae4084853870c8e6f055c0f846478c8e1af239ac0bd0056017a399c60b0d791cc61c481b503051c860e887208e57034c03240e9824e04bc074832e8e530144203472782861c8e01184108e430b6c7de43ed893a105a110c3ed04411c7e1ec871b893a104238bc49109791c561ec84068e2319ec35e470f821a0894013470d84860ce41dd4707868607340a342a7854e1af2382c5650d791bfe24f858884ff0ad4836827e8df300840768331047d1bde2e485508deb0f6420546f381b207ca378c3df07ba19e2375c5cd0b291b9e15b86e5817e00d414c86e086af036425e434f869e19ac1ab46e180ce41c21c3c057070d1b7e02b88b28dbb01040324621856e1882050c1c301411b5e6008f7280bf014c02f418380d2060a121c057048501fe033807e84ff01ac13f418580d2061203dc06700f5091e02b82468493015c124413980aa04e209bc055026d10de0368436887701b421d407d80ce01f2141c06b050510f6036843c8da71efc3bc46d18f7e1d1a366c7bf0f2d1b263e4875e80231edc00846c78f6e1c82356c7b70dfd1aae3e28c0c8d531f143ab46598eaa1d0a2e8c7550e35173e3aa870c8b9b1e4c3c845cb8f261e122e4c7930ef5164e3c987708b171e4c3b245818f5e1e8a2bfc7af0ec515f63d787988a9f1f342a745798f9a1e7a2bac7530f5915be3a9879c8aab1e243d5454d8f8e15322a9c7c70e3d15463da86588a9f1ec432c40118d9a00422a6c6c9002113de02b90f289eb038c02a905289e701cc7f1428580e60a12278c67b0d5913be06a8f9e89b303647d6409380de024a047c06f011d12be33e85ca86671a0419943358d020cd2223c075088d0a36039828c850f01cc143428980e60a22252c0731f190a2e039828a889b19fc278444b8d62153a224c6b10aa110ce3588552885f1ac42a6408d80de0232045c06f011502460378090885b19f42e444138cfa17421e4c67d0b990efe33e85ce876b19fc27b43b38cfe13ca1d7c67f09dd0eb633f84f486631a0419843378d020cda197c681065d0e1633d86aa832301c40c8419580e206521a5c6b10aa90d06215800c800f001c82043158d321a9a184c3e11f890bbe0228fb685d3001c68642e7800e3422171c0071a090b860038d0085bf001c67e4293800e33e2140c00719dd09f60038ce68497001c66f4241800e33d20cbc0e50289064e0e081468313184c23a41358296420a07cc5ab03e900ce0348032814716ac260409b838a16840f9409981b21302019c18900660a0a04bc5a100bb07142c640399f961632019c8d70e2900be3a9875a801b29e4000400b8f8a1c3a000c09b1bae000404d8dd2800300040df8a570342) (ReplayFast.packedGroup 6 0x1f0407f85cd09ba136c07b859b035e15a4403845708a239f23fdc7fd07a222bc458890d131e203403887d90ff61f9c0bf8eb70266202a3fdc06f00e206bc09087fa921b22c4037807107221f9c08a81ae9163159c32cc3910fcd0f461be88b114ae0f4432c836f0ff70e343fd48ad80ea01c426284c90866203241dc60b145119663e185fb06de0e3441d43d194ae200c1be88b110820f4432c87ec8f8701bc0398305121919661b788ac87a307a44b2886104320f4407b832d104e0c4c19386590f863e441bd87dc87a301bc0398071035e0f4435d82ac94af0e3c1b78399104d295614b82911cf128f673982951de128a603a806f096a11ea510c6750669284e26484dc931f01d40388559131d282e34b8ff09413131c28584dc916322c443a4a058d2e04cc28580fd09fa1dd426e499784f610c44cb8f1c93330e3c40f49979d7e0cec77e48b186de22c24c7c4cd08652596037807307a20aa2486c60d0559235e11682ae8db31b643e84211867a08443e148b9898211ea458c38d107d22be00d80ad029122b61cd8826842b012c04742138426085433c48ab858606f481048a7822e0cda44fc45108ae3a1244cc68d0d85225e0e180b888cf158423386bc9123035c446c1c50171220e7a1841d1e9521e624f84168f53070c3d4486798320e5452e484f8b66171241ac45308a239823b5ce6702a239422a3c76b0a8d205606c80cb1cc91ffe015845300f91fd62a084368fc7013409547cd8bc6095a0c1c1b301c6060a376c6ed00f51f2603982d301711e0e06f80e31ca5194e34e867885db41bc176445b892e116a300c1c905a60eea1b0c69b06c20e122e5c5cb0faa1e0c2c0861b0c02194c36047b1819a023a3d6c1ab0d791ea616683c48f4f0e4c552479386fe1e4a3cfc99b072e2e023ccc4c70a0a13723c9c5330d5d1e462b990c90f13165c3b9c5cd0fa91db63b687d08b9f1dcc2e781548f0b0df4357477982260cc23aec22d065d181608d8371066111762af86bc825f157c1d74129825e0054094440d8c361b0a0cfc7a7081a117444b88b100d201b4281819f0c0a227a0cfc45d112e1f240cf88af116201a4036875d113e14b4448888d0d1e15dc3b385cb0faa1b141d288668ebb22c4281806900da18162b885490e7e1e342cb445d833e22bc33d86b10aba1af422e88ad116201b403587910c2622ac44186050f4a162c3d84579899a0eba22ec5790aba1ac422e45798aba1ac40cf88af0cf615e43cf88ac8af31574358819f115e19ec35e85790eba227c3c2879311051d762bc819f115e01b4033875d111a1e4c441878908be20541fa8611114d1d7629687968af322c4036806b0eba15e4427445d833e22bc33d806d00ce1de435e445b87c21062206c8b100d201b4033845b113e10343d6888d0aca1564441845d112d10362068799033e22bc3d4888d075e1f8c3348fef10f11ea622d889f0f122054206819f115e19ec3d48519112e1ac435e86130c22183444184bb114e22b41f884a91ed5116e3e68835081a067c457867b08b6229c30886bd0ffe19bc1d7888c88b720d40cf88af0cf601b403387f50d7a184c3068883115a22ac1f8845a906b157c3d6888c8feb067c3fa88ae881b103444c888d0f3213b43c488150c2620d244cc40d0f12205430987ff8f5a067c457867b0f52225c35886bc8f5301a403687a90ecd1e56304865088b712a422d440d91061e541f5806d00ce117c3ae8579081a0fec3ff440d87d6220c3cc879509da013c204840d106b067c457867b0d7a1fd633286a68fc70e5c1c987f5024220d23cac88307d601b403387e311191036036806711321e5422f4405880a0064206445b88b61e543b8486b8cda1af2423c0cf011d11a602584690f8f0f6c20347998f3222343d6819f115e19ec034806d0f8e1d9c44b86b1108e1af2425c675077d211e3cc888d00da019c3c9888307de1f8e425845e8f8f1e6444687a98f0616040cf88af0f8e0fac1f988a711321ea23e3c8470f011eb63e3889f0f5a15843c088830eda0fbc3f147c780d201b403387c70ece225c2ad8883094e0fbc22d884b8ec2211e3b687e39fbe22423e3c06d00ce1e0c2bf87c7112e156c44184a707de116a3e3c7810eda146435d819f115e132426d83eb07e6229c3d4c42d0cce1a9a3ccc8b100d201b40338797112e1e642b2855f1106227c22ec4a70a921e0c2bf845c8f331e5c44b88b100da019c1da844d098a1f1c44887810b961cfc34785770da61f543c6879909fa1b143d4889f0b0a16547b78e8f094e11a444147a98cd2067c4578385033e22bc3d487e302660dac42347a9833e22bc4588f7d06fe212c423479991621a3c334819f115e143428a889f0fc63df41c2884706fe21e41d386c48f2f1564266844c833f067c3dd8798833f067c45387a10f2d195626380ff09b5067e0cf87990f761cfc32a889f0f5a21ac44187a90f4222643d5c67d0d791ea6034806d0d621eac44b83fd0f5121ae3cc87bb0f4221ac44cc8b100da01ac304884f115921ae3cc87bb0e7e195444f87ad0d9219f40cf806d00ce117c1f587ab0d79210e11c83348f5701a4036866f0d620eb43d546558f321eec39f86c9033e2264446865510860fbc44148438caa0fac03687990f761cfc034819f0d9222644468767112e21ac28d87c10b9a156c3c488150f4e)) (q (ReplayFast.packedGroup 6 0xaac1568651045e033c0464cf984ee09fc1584a4f891e293a67ac48f088d33ce180865087eb0fd47ee4cef87c2125c2234ceb893618d2673c23105551fae1cd838d0fd5338e3f4839110491fbe1cd87ee99bf040c4294cdd8aca118c24783af099e13348304c0f85fe09bc138837b00c930366078c0c99b34184247847e909315941ff88488ef71a143bd4cd586c60d3a0e4c1c9078128f61c68a3c9987008c00c812a995f0e2c54b4cab87162a6264ac38b153922d654c838b155d22ae455838d1169324e33e8f8e99230e345c24bc5871a2f12646c393183d312625a85ac98770c041584c2f8d220e9c3614c2b8faa1b024bfc39112fd1e6e2c9879a984f0fa41ed842c9843195c26e4c0f87360e4c4d84c0d93160e5c55c486385fe218a600c68d0c3a1b0255ac17103e50a6e13a829b04e529c630d861f18b9233608181011199295630d861f15fd220e028840a8efb220c71b45998b321df43c54a4f8936193251ec3931721261e5388ab4916b0e4c5c048ab95260e2c55448a9816607e23ccc1030f3120e61f98fde906720e441947d385fe0ac22c0c5810fa61b0a11dc40104760efa442ce9f1d521afc7534881837e02e2436c3f3109d218e11882b090a30e6c1c6899e90730e6c1c689a2906f0b543184833953e0e444c3470f84661c3a19fc161067d0afe0da82be8df3039437c46e1817e1b82415ca551479207602b88aa9037035436e46218186188203fc03500fd153602b854c8eb706ec3ad481981b202820abc1c102ad1f661bf87d89023073440d47cd85b21f323d1c36f0f45200e03486b100da41d23fcc6b1032a008c52780b520c2072400046078226200a024c049047d162e3038771073220643fc806d00ce20ac40e86090b162042415c7f900da019c308860d0b1622a240cc8b50c1a2062402c393071a2142303c7710c0e0e3443648018f4a1ebe36d8f7e8c0f0e341cc86070c222002303c38d0ff201b4033806b100a1ebc30348058b66218a3fcc7f90c22183c40247f98ff22204309839910211fe62fb87f91056182c1cc881c90571fe4402c39910091fe6306861311091e960808a088ee301b403387f91072182c3048837105620cc2c5c7710f4a162c1f8845e8ff317dc41986110ff20e3c4124beb8d32403a5f1c67706a926a61c6838b11c11e7e3cf838b072226a25e9c39b073a27f25e0c55f08992efe2fb85f10bf632ba02fc02b00bd090e0ff82c3048509fe064827e8ddb133422544f38b7e009a106c20d09e5017e05e86ed00bd1cde0e080cb0e6d0de61bc8ffe976b158c537462d840a095a315c62b016e18b25d7c04b0115004601d8010974f142c288851718a92e66022806496f716ac33f867b0a792dde2b283ac96e7068c0464b6d8992136a3e5c7cb0d812d96392824496c319fc33d853496bb14bc0f8454d80d6080c2a64b598ac21cca5a4c42d0ce60eb203fc29900fd2cfe30485b708592cd607f84de964b07fc1214b218d121a8a46dc8db000129e6101838694ef0af48444a6f8c1a1af21a0d0a704890b7e1a082de94db392c22a8e1c94d719f43078f8e89c303fc2704a5f8b6e12ba52dc6811f1d295e3238274911315944444a298d0a1b02420c1ff108128162ac86bc93330dac43249658c1210b2486c4c72015225608084e090ef0e043574871873e0d62437ce391d92053475348698d8a1bae37587d490cb1a6c7ff47058c161c12430c55d0d79212e308823910960cba42fc6930dee402a42dc4c720161654187878a90af04043cc4841856e0e1a162c1ff058a0912413c20b0831208624f841890370b5c83c4817815602a431a480d87d219e20abc15702851296165829d0949202e3408fae9013133c204480386be40223e3c1c30f911966257842d00a21f1a1e8c38907a202bc05682ff0cb11fee3fd83888ffb01bc039861104720aba3fdc06f00e60bfc3f6c22d05511f7611683368fb314c41c2438987121f6443a896510e20f44420868b10061f7435185f510ca0e741cc87ed104e07a43d188610242146c42b47dd90060e743f681e910c21f042e685250ff61f7442d47fb83d2165c43047d987120f443ec8fff016202bc34c890d0b0a216c4348877112a21bc31a861f1ea91f9e30f8eca8fbb15ac2b688a510bd1f6642088af00ea006c009807103d21fb442d87d90a5a14cc42b81270fba131c07e8133140a3a4474a856b0a82169c224885e8fb30f44357438987a222bc3fe838903d21fec1c7880b0fb20e1440b881a8fb31f9c03a801b002601c42968533024e20243ec84c701fa04cc5028e911d2a15ac2a085a70892203240bc0b1015e02b434c88170c6a0f14410861f07563cf24c7c0fd14111fee3fd899892cb0f4405780ad061619621c4c389071e202a32cc3c507a50e2632c83890ad62254452c07500e21574224489d913a39c42288e6c913b114c22a8ed2871319643fe83d1115e02c405780ad078a16340f083888fcb1a647ff438980e601c47728f3b07560e243f281331d81225645288950ae62272452c56d0aee229232cc38f0cb1243605880ad00ea01c4334858d06951ff61c787fc8ff70e3c3fd483b8ac220ea458c5510b26136a456c6090d79203e1858650900f08d433a8fd48ff70f443fe87fb1012196434581e9101e201c26488ad0aba2032403c51b00ea01bc03886a30f76) (q (ReplayFast.packedGroup 6 0x3d5451a4b2d965a15c45974f858aba3e1235fcf391ea21afc7a94f8589aa063c7be8da508653df62ae8db10896111c0c7820a9d83293c8724e918ca23b0432542118d0a08447fe4b938d461ee47c08b93163216cc7484b93871e0e545c94f6f9f263b3c7b74f738d3a3afc33c4eb79d2a3ada7b7c10d06613da61ec8ece9eab0e3c5c84d878a4a361a78ec3551dfb03bc33c4ef18152029c1e04ee9895e19d41974ee5895e19d42dc85bb066a3b4e08680269d9f0c6c18e80269d7f0c7c75f418d8b0a13340c64ec1892a12f275fc321004d124e24984bc9d77245c3259011000137063428dc0831b16142ae8433031a163425084930c9d3ae63dd87b901fe3e0458c86c315522ca41c68b6d17091f2e34287ca9d6f2e441d58b3698df15cc6374ea786a23a9c1aa4ea997260e3455d4ea7839a0f02360c121066d16ce36186c1075616ca58cc6c316321b026dac5671ef2009c087844c83a706bc0e987b2963330bc1d28b1b0ae22c625ffce3700be3a025fdc113066d2c5e1d283a7162d2fd65fa8bfb0a3230525fac51f17e92e0661885f31849244e1d08912926b2ffc49e85771269251e28c8db49277251c2b6893a96532e041d58b289d2b0e9c1d28b229d232cac2a38b2c9d1f158c3884a078d0a281a742c0ab016a07e273cc56702e61132739c32106a139c60d787e302ce06ba110c569044136c62ae842e97e72e145bf8db1170116ce2d98b86955f129c5f94aa9955e2ab45538aa90ae236c2736c4d50895387653e83ab151d384e2538ac297e70fbc28c8f6a922f158c35e4915922a14842838916922b2fcc28a8914887f38742908e1283f73eec0fd843f1f85249628f852b124937ae00d8dea9c3b314428a892e9c27141c49c43c38152029c1e14e1187b21052704c275216e09ba702c5ed198913f634784fc9bef15dc6fb4e01872627aa6ffc45f065d37de2658fe69bd7004c0958d82969b1a3c6fd86c0940f1a3c3488b4c90e317b46f545478d1e15dc26585470d8116f66fb8a0689e716f427944fd861e3e04265857709fa1b1409888709bfb0fdc1d64dfb843613f26fcc3631a491dee864877b0fa1117e1128233004d01de03b845e9bef0e645424df187262a12354c6a90dd137be30a86bc8aa31a5c18985509bdb079405c4d738f9e03fc5044d339ae634ca6f5cbeb191d374e2b38dd29bcf1e243624dd38fb219a46e94de58ad235a26f1c39914d1378628e85969bb715c42b98c6c9baf1a3c3488a829ba70454298844c97ff15c42b989328b6715c45ff45818b0216cc3014d1989360f9c8304d159a320e4c68a4d199a322ac26e8c56d0b2d35be265856d1ade2d5a6e7c3ef1ed63da42298e8a9b9b011c0954dc98626371634984c71161370e6c684329b833e143514dbf816a12f26dec0ef028935ae6b58f749b7712648724db9846a0f226dbc5070a4224d26dac50d0a4e24926d9c11d047a0cd22e8c5d11fbd116628c84589b630fbc25385191fee2db26d7c4cb0ada3fa26d5c66b1ffd369e055858c9b4b12642234da387de3f7a6c9c5b7079115fe3048a5e8a531824209445989920fbc253845916da10c407f8d930a51136e26484310a3211661f784a709b611642bf876e9b3f06bc065808e8ca719f42db86529a7308dc20943bf87f20efa69bcd391a6d2fd62928bf49b3b3674579851915a93676292851f159522e60378075014a02c445c4c5598aa14642928d9c974f315428c8525125e2e9c6284c5598aa147c6cf4c559896144c62a4d0581b234126cfc50718e936762868c509b2f1a14345868716e136562dd8227077d364e584857115c9077e2b3811503be08540d7459996ae15b42cc4d9189963fa26c6c4990b19362e293850d11cd151621885449b13029405681f89b0f14ac28989349b0701c403781ae9ab7159c6ad83ae9aff06bc06581f899b3336423e48ad8cfa22b26bec3db088d35ee34e82530b6e179a5ffc57317fd35e62bb8a289aef09546bac5e70b97127c2084545899615dc2e585449ae70e641c98a2a8a9705e42a54d7187d210b26b7c7810da63fa26b6c13306fa3b226b5c6d30f0132ce2fd85f91965022e023808a9ad3182c3884d678c2e192a6b2c3931831358e1d390c89a6f34dc55c45bf8d3a16fc33c4d61819a022a6afc5770ae231d2693cd2713ed356e1d681150a75355e25385949aab04545a4477f8efe1a8a6a9c51318e135465e9898a92d70e644b54d4f8b76089c2574b5d96ba16b26a6c48f1a97126c3274c278c12309a6a4c37d061609ba6a3c6090c9134363048c27088925de4bb839307363432684c39b1a1134162b4901492ef34144bb4d4395660e544fb4d31891e34c269cc3931a7134ce6998aae9a7b187c34686c09a730e6451a4d37872a27f2699c39513e528de556839513e127fe4ff8393073228da4ffc9ff072a2aea698c4b521c934be07e88f69a5b306c6754c498ac231224afc39b12bd34a62b986c09a4f0e744c24983873a260a2a7c3130d2a153a43dc413095e100443d4d2586160f4a60dcc1b0ca1333666686509a47172434784c70ae613ea68fc69d06a9346e05981f09a330e645164d15872a27d22e7c1330b9d344e25a864882f70c340bd4d0d873225724bbc959072a25da406c39912e10f9e1f3880c9a0b0e5c6824d09873225a2682c39d13d134061808ce699fb) (ReplayFast.packedGroup 6 0x3c2412c825d088a3c9c71b8f4900a6030c329413b82f20fe420a410782f20f745fa86091a9e05e422383dd01060fe424980f301e203ac0c5801b0a7a27fc2c2810703be0e0c1de85cb0d7d041e2c286091a9e0a2c257867d020e08dc09d8ef103920b5c17d87491c120d1433c413b8c1204ec0e94237902e07e20e9c64f05ba322209dc265046d041e1c1869f1bbe19e2041c1790ad2182404183fd1aa9020e0bc84470c12353c0e9842d0ce619d42dc80830882009c10580ad0b1a2292041c60903a610b42dc86750ce6353c0bc83dd088e15a466c806f0106009c0838c550bbe03d409e813b0a6a27fc2c283bd0c1210b42dc8cd900de104c59f8d4f0516171c6cb8ffd0f723e043238475096202e417d82dd0c2e1f2c58c85b316590b7635f825b05b9191e304842d0cce19d433684130cfa111468c82650d7d177e304842d0b7215a40d18cd8888315a40838e6d031e03d4219813b0882163222cc13d06a9074e0bc81d30cda182464941d382f218246a7828b07ba15a433e84af08b201bc03a847b015a01c403a85df015e0f04000806f0036052c0cc8e7103a6191c7e4816500de2fd45128bfe8b8f31bc7aa8e951ec511660bc84470c12353c1fc8027020e15a422c84d5031e1d8c23481ae88b305e422386091a9e0fe401384af07ba15a433e85350b8e11640ef84148ca7122415f45c7820e11a422281af04ce0994075817688b315a41de80010d79111e30484011a710f762b486090cfa0c2c43f8fe50d7a1944216846307fa00040f08deb103105e6304867d02f208c41808a5f08b212ba10bc5b703bf1a741298d748193032404741a58b720fec216418d882612bc2dc840682f3182433e81a503be0f7410b81790c96194431386290972111c0f18065122e236c06341798c12085c0d28b3f07f60f740ef8d4f1b3a05e47c38db482f3069410b8b3f07f60f740ef86091a9e138c2e38627088e05e40c68f7c82f3085c2e38627088e18a430b8b3f034a13ac27185030c12077c6ce83fb07ba353c2db85670cfa3e1c6cf81790392000401380f10cf2194c3418d37172627fc4f88fae8b8f18240ef864a842f077c30485c7042e182432884b30cfa3aec48b8c2720c9171e30481df1db10f7630484031a71085e0f48d9c83bf18240ef8a5f04ce099406381a50ace1eaa0efc60906160bec0ef83dd042e182433e89170d62343400643dd882610b412c82651d4d085e0ef8f13034a0fec20c840307f60bec1858609016202d475f83c1042e0fec20180b1041636d429d8369027a08de1a78259095e089e33a866706a5085e2dd8227049a085a0efc6090cfa0f741338265018e245c1ee8227046e0c2c0d285670c12077c21686730b720eb408781150927362401341df87ba0c2c1138237061a06941fd81df0ace124c08788268927367c0df81f883bf19f40d2830b07ba08dc113826704ca031c1fd85c70d3e3e1c0ef80271ef23fb21eec2fb061a0c2c0d28609082612bc20186730b76095c1ee838300ca09ca1eec567022a113473c82ef04e5069630481a5167e0f7433e842d08b319b448b8ed887bb18240d28d39061610b42dc866d1b2a0f7433e891717ea11647c28f7d0416009c056858c834b182433e81a5092628ac325865109660c0c7c88001122d17862f0867889270694304867d0926171c133865905be245a378c3a511f1124e0d286090cfa12bc3368916860718241818a5e83a307441e041a58606069222cc9ff1a6e2aa41ca89f0834b069430482158cfa21ac25741a58c120f7435a81a5042a3a4476c80a514be194c11b83d91d7d085610a8303846e1c5210ac30d042a0bec0d286091f4a1ad433e8a5f095e19d433385b90b761bc41438045104218240cc8649097a3a1429a814b06d231547408bff1e320a5c77a41a58c123e942ae86b50cfa06943258ed90c2e297c11b8c55060627fa0d2c1a50e290c0e7ed8407004a0c8c378868307d634dc75c8ffc834b0c3417d8609002e08dc022828714be095c24982730c123e941c1814b0aba297c1de8199034a05cc0ad8c550606284422c8b80942331bc5138a109f4b0c2c6cec1e51d212fd66ce839317e93e1e2b38d83022a3622114c5bb045212ba753c6750cce3a9a7b7c0a911513c560df87b29ddf013c0954c898962412a637cd5f18de3222249c4930c92128431a4bf39f0e30c25c2d0e500012aa6554838d170e2e142b88bf285ef0abc15882f7051908f611e8f6e9cef0e2c4f34da5a0ee0a026a6c3fb1a87133c1d649f19ffa1ee47c08d43074a0e3480989f30ae227c26a1c39313cd289e1cc85f31a85289678c8f27052a3a02508cffd0f723e043e08a250716289c5089012905720ac78a8e7705323bba6a5c0751f4928ae2228c271b4a18241ee8db11a9a111a222cc27088a41842588d4a944f0e9c1d28a00944b28945158d23144d177e2ef84489f5f28341c689e89e470e845464d338cd235d222cc393071611646994e6d831e39b2789c2c905113bb62c68448888f309c2234dbf814e36fa76cce91102e192a0e3c1c70285081e103828a86073d8c76c8f131dda0c0c7914fad838e03ac0a04fa587b6009a7cfc399071a2852548c305056111665498a9708b22a427ccd06500011d661aa875906a13e4616d8634942328542b98a109f1b062c0e080f49f0f2fb41d08b7c9eab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44e0898d829d4f131c28484dc9d3f0d7480448d780de01cc46b4e99846a15fa431c61110c502b605880ad00ea01c47764e95852e0a5474c4e798602192a738c0b1003e1042736c6131f1d38061bb87e49bf7097c1544deb829a3a7a6cfc0ad014a07c26cec5a50ca1365e30788b89b2b029400980649aff0a4472d4d559caa170c730487b8c1e21ea69cc45b1f3611ea68cc02500460c8a5fdc60f085927fe1168bfa8ec7008c269876313fe10ba3d5c6110f553436066808c99d708b41554cd98b5a1aec32448fd81a242da460c8dd11fa040c460424783fe091a666c17f1525091615b82448eaf11bc3ab4c938b62153a628d0a100f930ee35b864a9857011437a4c278cfa19fc37a4c1b938204044c5494d8cf619fc340894d15c2314408081031272306c4e342fb85f6093c13a4c1b8cf619fc0f18c54929b147c33e867f0bf231321eec3dd0c9124ee314864a926b24d449d894c97ff1a741ac4bf586de34923c3c37d0f0d1d4e33f875297270d441aa81cd1e3a050a5c0c2310c2212ba5b2c0d103e50f7625083dc940b19fc3588a048d8b1a3c6fd86c48193131c34790c90ae614146fd403f807e032259acf9907b60002599c04f075d2cb67ee84c71fd510e639290a70aa61cf421c4b198c1e104a55ac56707591d1e1ae87468e9f12d43a74aa9984a2e2c1d58b32948f0b5414646d186c6094c137433d8da21b4c19e8a458cae13fa353c52d0d4d290e16d863088bb19fc22e4a41805601ea09bc0e3026d28fe071818494570a5415a82ea944f036c25f4a23814e02d425f4a11891e35f2507c38d143927fe0e5819093e3073c0a3454d857a15324e6c2b505e1272e47588e70ae623da4dac0d1038207e24d5c1c11afd071e07581c693030104095496781a207e24afc60910fd15362a68b6491a7420c13648918c1a0aaa435c37b1a49217e07f87a48bab046c19b41798baa291c44885d5148e21ac4f585f9148205e44af46838c4e179a2eac5d506fa288c4358e008bab21ac4f58a491ffe1abc34d8a0314760c4c2ea8a390a6214b44698a3f02661afc1d58a0e8bab3ffc51d869914861a6c50186af0a061a0c333886b13d6131c2ea8a3f0a66234c09981010be217b45228a4109fe1824216877707d62cd22eacfff1476131c43589eb0d36280c189869914861abc2818683149215cc42f8d230baa30aa435c86b148e23e452083771ffe1a642f68a4291f30ddc11a88a59b560cba435c86b0be6290a3f9c3750fe521ae452886a8ef7143c3bd48db9d9e009c0848330914b08d42bf88918bf62912435c5f914811fce30482351a9e3e8c257833307be013c08480268beb1ac42ae87108bd726ac2fa87f310d617ac4e788a511222732452c37d0616349435782770386034455a4891939622444da860f1301224622789cb11220bfc4b3863706fa18547ff866b14ca2292448c37d0bd227247ff86af04ee199c17783c88bd721ac4e585f50bd617bc4e645eb8c1217ac4e4486b8bea1fcc4d5886b0c1a0c2c4b388db1a4a09bc0e1825104a60f12435c9ab139a2fac2fd89ce8fe726ac3f989c910d617a44e6860d12ce236c2f589cf1122229246dc36f11491fce30887f291232fac1858d2503863ffc357866b0662059c7e581f31f22036432745f58bea26aa3f9c235114a259a2fac7f31122273446d89cf0bde17d44e58a5f1391236e5f5837d1ffe272c33384af130122463f98817139217b4435c5f913962fac4e74817861615fc328864b0826125431a881705b209bc138837b17311fce43589671122272c46d89cd0fe6273c2f588f88fe70c2c4b387f311f1236e44889cb10d6259c46d89818bd22722448c86b12ce224447cc9c911b708d4452c399130122465f5889090d70bfc43589c90fe622462fc89ce8fe71fcc5f5837d13960f4c0e185e9139a194432582db092521ae17f82310556209c4e784af0b6e17cc4e5482797d60df48068f7704dd0d6e1ad90088f6f0d6c3a346478a12191c7fe46d98d221b647fc477f837e0642376c5590dd91cc6784833b1e711b9e350853a8d7f1a3c36c90c88d3f159c3db4659898e13ea28dc51b0efd195630683050c95194e04682b08c8f19543dd424384260a320c3c1ff030e090a110c0890441177e3048d388477184c11d407f817e01fa2e3c55d1cd908a630882288af315642bc415781ca055a23cc0551f8d11de23c86bb08ed16ce027840682930524258c31d0661124e06c90b4888b182425744418a5e2f021eec2cf11210d16666864885bb3a9471b814d1d8d08de2b88ff883a702a40558630831702cc05a863082773c9c77a8e810dce3c22041c67d0c12020c11a8ee9095e0dbc1ba866d0cea245c6d98d891dc9020e304817901060224083c2311875020e0bc8569010604ec1fe81068277182425a8c1b0c922cfc6758474820f18240bc8569010612d441d8651061a041c0f18538820f16b40eb8fbe810705e422385690c12353c04183fd034a10b433983ad021e009c037807508f9020e0bc85690c12020c59f842d0b72116c7cd8474810705e41fc80830b6e1052041c083020e05e42b486091a9e111c1ee83f9092613540c783090865041e0bc83dd17ea18246a7828b020e12bc0bc844707ba020c1fc849301ba14f40cc813b0ba616140ef8383077a3b8c78c8f511e721cc438990a714ee) (ReplayFast.packedGroup 6 0x114c2a081850e32414401786ef086e001403e400988ca211c00c8cf48007000c055809d1c2a0b0c40a40038006002424e80bb1cd100260048e65013a0b0c70a40038012399404e8e1500061074730400387b210440048e65013e003c0758e570eb6127c24b8e6b1cc618f403684150ba6000c0fe8e5e8013027c00780eb1cae0adc04e8e150eb61b9c24880091ce202e416a8e59006628442e9842301d900ce00484910dce39c405c82db0145002606283091cc639ac24886e701de028c3e48e590bfe03ac72b8203013e003c15b800914ee1c94396908b21d615d414186230c6e12fc227843b0a7e060401940ef8612398c0368491013e003c0758e57056e1d6c37380c51422000c07740c58ba64272001c09f001e03ac72b82b7013a38543ad805300121b9c1c386df00060ce419d902502823942051ce5f09221b9c0de8e690b46163204fc09f091639aa04fc0a3013e39a2051c00f01d6395c15b875b013a385406280a301e6397c3738485091a12247328e6b1cc60b6c82e40a389021b9c2458e6b020a39a424284891cca398c82e845b0c52028a082c48b1cd6027e04f800f0eb60e8c43c40eb820a03ac7324105836a0b4472c82d91cd6003c3ad809d1c2a18ec5f98e55020a17fc7318463084639820dac0eb1cca1b9c2488e71017102ee05d8e5c81d7027467540bb868606ec728400f9cb603ac05d8e710dce175c0078e6a817706d47358e71013a1b9c26c8e57037243a405c8e5901760b340358a771cbe429c04e8e150846398438f848b103a39a20a0c14b028106e604e821f1c2906d673886e7001d03ce72881b9076103b67d08e60817702ec70a40c59d6e002437381428177031473284230e863982019c7b31ca500260198e5100aa0af46888d0f01da121c2e981b50012395c2f18e6b01e6394c03481b3017615ec36a855505a6397c26c8e5b0c760b141d3862485a7121c0048e5704a203b419c86e7078902ee24380091cae094400d86e7017503ce07880f30add00260198e51004600240dd871b1cd100260198e5101da0cec72f82bd090e174c0da82d306721b9c72e80090796396a004c009093e1c8a004c2bd0eb606d424385d3142239640198e5101da0cec72f8339068207f40048069078e18021a0ce6b004618f42ee40098eb607f4178800906821cf2169c2cd05a6396c72c875b142106d60118481082103be72f87c91cb103b6391849d1cd200cc72884810376124473280c501ba0af424b8e6300da11e40a580ab002a019467540eb89b2395a019c033016e1c8a019c02308220d1c72b843d0f8e3964101848101da397c02b80eb1ca601a407782bd01ba1b9c24e8497093e39a41a58e631cd606dc2a085ff0dfa00cc386802f036a1e8c1c68ae4887b03142f041b58902008c00a843d08760f5c22784091cc103b60da80ef01da344468785d9004620840dac01b0dce06d405dc0bb018a02e42f0c4911cc906d60da8487804610520dac5d31cd603ac72981b5068e395c15e8021051a39645088023090e17767ca8e64868f0d1c07780ed0042344468782570adf17742f28678857b0af42f08e6b057615ba2f0c49f057a0acc00d80210dce02e41468e59056a396c2f1830d0c5d176e2ed85e0857b395c15e8e5905661f1e010828c868706f452983431cbd1e0e0ae905e85871074161470980320192062c0c50e111b9e37387088ed71aec328475b81861c2604e8e14858b0aec16246e7816a108c16145fd8abe0eb2245c48b0ed515be72d84d984be3972162c63b05e10b0e8688e60843f12442138e64813b02741318e5c813b034472b82c3058a399c0b882ef013a3edc85b8e59003200a472a8d550406087a162c2c5083e398210fc8210ba629dc39285531cba087c1358d7e85870b0c162cea901c3011407042c39cc20b0c20f8e66858739ac1618e611cae175c0b884d91caa3554162841b0e5a39942b785ab0dce17f226cc17111f90b0e31d8a78813b127c06880730f8e0b5472f80b9013a0b0c0e281bf1ca239a419d87830eb61c2481d8b2509b11d6e3ad8e671f6e00642e54efd81da3bf226cc4d91ca93ade0ad8e5c9d5305bc72e4a799cb609ac72e4347868e3972508c06b14f118063008e5288c7118c50841fd856e015c1c3902903fa080c14782851cb113661348e5c8747071424e8e7109b20e8c05c8e6501a233ae2138e1489b3178c72b82b70ba60b543148e5900d6080c1c384d91cca120c3b5c3091cc50ec6728876b07612fce12d8e5c94a706c45294be1865e402402681268f4f3aa41c587a6946b28d41c58a1e96e318341808cea963f3acc1c78395151d2aa65548be107422dc258ecb6b183e0e845ec49ed93da2cc41d58b8893db0e9c1d28b1c92c32aa41d383a5163d244e37889131239240631682768de31bc448049319d6e2fca46ac8cd126122f645e88d512c204044ac48d581f603f44f648bd91aa22f408188ce9efb178c43c4eb387260e641c68a0c9a5f26a4481839311bd20d641a8eae9813302475984551cc9302622b84511cc52ff60e0814291f7012c61348c7918e26f408089848de31bc447d48cd919a34bc4c64bad875621a25a3cb47175a0e845fe4bb997722d3c1d08c089eab132c27d476d8eda2db278ec017004a102a789c30b04ed3ae60908eb89ddb094c13a4ed987d62fea75cc5671b05)) (q (ReplayFast.packedGroup 6 0x22cc1b8899f07a20eb455a8b770ab21f7411a823301261d845eb8b9d134e2edc5e18a1f07e2129c2b680791d123e747464761823622cc11a83710fba181433b83d1156a17e43664461894e12b45cd43d186e2046c3ee811b116601441b8900907a2181418e8b0908c2009c1fd81e10d9b285c1ce89a088c3046c459805107d6267c1b8900907a2181433587d904320c7433b8b090bf2287c013889703c22e744d384a700f211843b086cd109e2f924cfc371023640241e886050cd61f64459831d16122f344cf8051004e0fec50a499f86e2181433587d9179a267c4258a158bf22f1a4cfc11b0c0a19dc55a899f073a2852584c31b0c092c1e30783fd0aca2d22582c66707912bf62b383b495df03f4753470f80463a7c38787468c7318e431f8f3295d317dc5f44881996632d42fb8cca80e301c44404abf959a0fbc55f44078816101c573c60f14bd2496344892495cb157c1da489d9ef20eb226ac6b10cf2134e26a84d3004d121e44e84871cde115c76a41f7838607da56ec61b1ec92b460e285ac954b0e441c6898a953f37ac71740f589aa03d209bc4f9026d2a4e05380b509812a467bd8f83185d2a1e7ff853894f304cc4be48c98372232408188f292c70e6c4b1448d891a269c529c38f12e128ae74a80028ddf3dc431d8f308dcf1bbc37340cd8ac212d4328847b019a28aa22fc677099e134422f87be948319ac33a85e6945711ec5d7847480ff01fc837907e9443125426048d584620c0429487950eae0ac2466c8cd11aa270c07d8ad6925f17e46054323844608bc013420f841e15bc1298322920b24bc48288de925f03ec07e8a929197232c60d80fd01f62b52465c92f1196040c47a4a11874e27fe1d28a7a93f33c8c55249ed975217bc5d24185830a255a4dac4b50ca12416482899b0202230a482c10301f624124c4cc1d07162f524c3c9ed163925765c483971341251e33586630ce219dc121492b8cea19ac338867704262f6c52385e6924f0e3457349258d161a145a747058cfe1c12489ca070d2e2df2163cc6f1935042e0858119004d06f60de82c69203141c69147638d1e34a2221c4430ec523c605f8a2a902f182440b4815804220523fac6730fe905ae0b586dc812f127404b48c7851e2c7a3c1c1c10f05225e2b28dfc91230dd44ff474f8c161d3a446c305112121c60ac89b490c3183454848138ab2204a1d1c1a90745211e24f86b11fae290c00040a181b239c40504757819e1d5a419c6b110433f5c00042f78c1a0bda40ec5f710e1205600a8f848feb134c69946f98d1e37da321c0150df110fe321843e8f93184468045bf863e16fa3e3c3d91a85180624886008f5f0c243a1847a8f17240413a457981962dca104c04d041104960928129009e15e209bc1b3026d05a60b4881a85db0a5452042c7858e420203dc0bf05da01ea3c4c66917c51d4e2af852d0b591cbe08f810f09e51c8e358886081db03b44c347198ae621a237ec60d0ea503b60768b050f5e03b43918b048dab195436a82cc8a3704cc3c440ed8e322bbc37e860d15ba1f1c28d80ed10660784478878b0b2e1e3c39786d316422c1c1b385f5150e3644572478b8e321f24577451b90662b7438c8aef0f162b9428d87c98ae62c2228dc7190dfa18342fa8b0707622b4456e851b15dd1e2e56e87c70e321bf4577856d0f16165425182cc8f172b7438c8aef073e1e2c7c090c91611146e344851a8f8f1c642868aee8f5f17ec5834039838a00e23c4c3ab062e1afa3adc31714151a7e297869e83130c240c4472d84a63352391c5f117d62bf238dc52d0f091c6638c898686070c0c59f471983d220ca386c0fd0f5e3a9a37ec9f9071e2a7a378c61105fe339a377c6ef198a187c66546ef8c36187466046e79992334430c8cce887307fc14c80bf006a10e236fc0191f291b5624a8d2501b200ba321c51312490f761ee86508c5f251c6db89270a2a312a312c565075d188e27584788c0316ac1ab41f981ae07e22f0c04f09d63f6c095454d85ae095a101c2030a9917761b985d7865e19ac1c245c18a5a1aba2bdc38d143d15d604e85e68aab143c59044d987e60fc4619449996160e345f444978c861af20bec17d12ba0e2c4ad417d872a05f2246c39d0722287a245ce4508a6390a243c89d1da111e60278cc3081510f63a88410824f005c0108126887702a468d432d865a1f8a21bc45708aa3d6a1e5c8c7079603f408188ee879724ac07d8ace8123032c04843c189121fd21d8c60d14090e8e0658387808e02321afcdab06610d2e369878f1ba10d1e58b8b2a868731bc6544341977e0d042fc85f319590d065df8cb90b822efc70242dd82d6206a16cc68f0f1234a2169c5651ad10b4626781de859b18341828650858b3b3c19a42c394420f2215ec3ff16ed0a0e3db804d06b5087e18c835f022e0cca108c22d0e8d07f630982b08377008c00c8124837306e407e8101131106e64df80fb15a506d603a8499111906164ef80fb161506067628ea3029a38d20a0c56d190104165e28ae881e7321c6ed8c9881df0b740778e9302a63882077c151029e387a076c30507a503ae3a483c0818b0eac18b81330a2e084205dc39f1b81028e1c78a98813f009c7bc83f71569027633a866706a100ce308823114bd00be16d8896801f1bc448983a70756240a002c4850182) (ReplayFast.packedGroup 6 0x10a0c7cbd90716307a021c5f90086063c6b28af50422219a2e2c79b0b89176e1c58395143115561c98b028a4b155c35e418f808621e40c741eb876e0764738849503d602e2284c30b06ca0f4a0c7c18f0a4a0edc1dc830b0a12193a049c1e1012514961b18d25031d1426738849118d513f631386291bd90bf673882fd127602e2053c0a71b4d024e2fc809285bf0b7c6d244fb8cfe3de47b944d789ae193a279c42f0d7219e20bec17d072e0e741c88a0c89af2f9c2ed84c58d6e19421acc1230e1d08262c681cb0865073625980b882bb182c68940eb9666113205dc5f917ed018610483ac8087063c0218359017603ac36b815d0a2601820aec5f9156101860c7804306b202ec07586d716421ee4280860700c2094c34e815d1482179c27984fd0ce60c2425986490d7618342178a3682bb185c6e083a5023317e454d40eb84a61a740e640bb86b2063c021806101d61b5c05d85030a12046429240bb831e010c03080bb06d2094c34e8a4109e60d54259849d02ba336205dc18f06b2010c075850101761bea1acc18f00860e4c27d8513031e010c1c984d700c2094c26286070aaa0d6430b845309e50d667fe87b9061e3e0427d86851b8235e41cf892f06b2155c184842e8c0f15ac3e58617093a13ca2aacffd0f7213ec34e85551482179c27e8673061236c44974555831e39c431386290f8913160c78043072613ec26b806104a60da4262892f0aae1fd42aa84f30612127421745558c52189c37d836904a639c42ab87f50c0e160c2aa87208c0f0724225411986d2094c34e84591ce204622bac5f9126d13ce129869d202e29042f3865f087904564a98c5b0e1a275a021c36306161b4477688fd06c60c2c77686d10086094c34e8e7108b21bec0ec806309e60edc34180b880c3094c34e80610aea181c08a81cd86320d740e641159b0e1b5c08a877a8c0f140430381f48aeb0184129836901d6140436b85750ef717e457546d78bf22b62292c5f9159914062fc8afa86470e5c4be40bb8c2e02ea030c25300c20e4c6c384d70646045427dc5f918050c8e2fc8c10822b3ff43dc830f1f021a143bd87630ae60e7c30b8a410229087e2fc8c5a826317e44a9411597fe04c428040618726135c2fc86a10dae063c37d839f06d2094c34e845900c239c46088c0317ee13142b990c90cfe0b4460587d50d6215642e685bf1aae2fbc08a821f060209bc2218322822b04544d544d78bf2307a10fc9ad073a28b204ec5250bf2354a030c2530d3a063c73884d700c202741b1830b0daa1b447768043043e08fc18c860706aa190c5f0421f80420c7c1a88c8106a9027628f821f013a0d742fc8a72843f087c03085f909f6246210fc061072602741ae821e94e72bec5758ad914533ff448087c0813b0184129869d013a0c640e6c35106aa3bc40e68a731c1102762fc809c843f147c3d38cab1ffa1f042e6838b1a5e326454a406184a61a740c78e7106d2116437d821f07720edc1858eed00c6018405c84f30d05087e2fc821e8df70da4129869d1ce21bec1a78a41093e04fc31480b90aab05ec0318eec843f03ac1b48253043d03ae1b482530d3a116473880ea89f730442aa8c02843f087c1c9809d95f62bac04e8ad8843f3044601809d183d03ae3408319043e1bec1aa84f3027e03aa262c4cb0d3a13142bb867509f504661688441025e046427983d903bd143e13d8f18831f17e40c740c98736276204ec4c70ae6143c34e84fb0cea02741aa839f0262032227dc6850d3a179c30b84fb043628a264cc5731bc1243e1c6890e9837306c1c9838b1541306e5c7838d156d2f161c98ade8e1f0444013418f8bf62f540c78bc4898b15dc265835106aa0e7c09886c486b31a74262867706b204c427f4459864211620c7c6a1068217ec3038c1a81eb063c07a46078d3a181c18c8e710e1e0d7412987589837306c57b4c818772050a2bac69d0ef630bc30b839f0ae9312e1d28dc098670e7452e40eb81d61d440ef421f8466087a617c5730a1e1f2a60dc38d17a92fce57a8be3873627425e2c39113a52efe30a887c94db08b4459487f861621fc327860b06ad26d630589b488bf3ae422f4a5b8c16296a35fc1330d7d234e22f844c8fa70bfc46987d28a97158440544578ad2152a109c2130515046e1bd86d480f3046c03c4453815602d40f84451977e115c22984511cf5115e79f84571cf9122e2458a6d08a2115c70d4bbf9cfe3d1c22a8f4095fb14ec57e48098ace04843df8afd1782014440449ab9092027a395c2730e5609ba42bc1c713551b6e68c843c85a319cc168455590ae1b6c2aa4baf8e2e193a5d2c6130e212e6e34083190879152e0448221035e10ac2a54b7783d214da5b9c61301120aba5a7c60d1cf12d2611682ff06de0cdc7e48276965706fc0d081f0964b0fdc3124b1f823a3b4a58ecefd0285122e2458e18961308e43088ee88f7f04843df86770899294e34883ab1bcd2856305887c933f142c7ee498382422ad24b4c12115f922ce04481fc8e631cc4763484f82422ad43ecc67706611d86306887c8c0b157c2d640939a12260c4fa407986f61f740f086050a6201e4049837b0fba078403c838f072217e44b4460582360dc480487fb0236181433b83b3116601447b443d1861607ac74840938722294a03cc1ed0c0a19ac3ec86770236))) (q (q (ReplayFast.packedGroup 6 0x85a10fc9d713420eac6e04093812600cc17d821f07a317ec1b4c36907160e5450e436994660e3c5c742fb85f6024c1b782351b2639c41978337009e3da21a2c23515cd0bee10f85fb06050b463a18648843f024c01980930afe1a84041823503ab07541c78391071a25620eac1d513ce0e6c4ad41d5873a0e644ba411994f60e6450040bb96920e3457b4093812617e42fd80bb197631dc62b8119131228a464f8b4915ee20040f6894e8233024c08ac5fb0bf229842fc85fb05a1024e04980bb8bf2144c28f8c4c812717e4049860d0062075408a8b43043e0bec05d4115812617e4018834518f62dac1808f7b0f7603fc6d18c4106d20464536811486d310042168500868b17e404981d50c1a0da41a283d105f60c047bd87bb0f8203fc4808da3088d0f4630682fb18050d160188b4b11fe0c041a28f7e86d3024c2fc81d506d210b43068031124a0c0435187bb0f8203fc20189011b460f44223cc11136a2fba201cc0307261b5a1b4c03116960c0459083458f761f0407f89011b462d6c4da8b3c83ab0d141b48ffd0f761f0407f85cd03a90da65a48402868b046c5a4811883ab0b3425186550c5239c41b484930b3607740ea8c7112922bbc4e442fb9522185c73c40938bf20bec0498031068a11065fa830b06de070c1b24345812600c4098c34517e9031636f8064812717e468a85f9012600c408c85bd042e031436b411998f6087c28088010261031608c80c511d910b6340822d06ea2dc4495832e88072b341cd89bb08060e4c05d44039ce219540ea84fc880317e42fd8cbb191a046e738811a87a3359c54843699ce21954166862903b2124a1b2c3c506a702a41288e0885f70bec8014345877a07b40ec83c5016e18a443f43338bf2400c2fc82fb872a181a16fca6105a30e3c5ea41f783ee27d210bc38d0732285a0fbc38f023106362f98bdc82b302140c6413d87f22fea083c3570f29010e1fe8bfa8063056409e803100861a840fb82c30b6e35ec16882170c2e0fec20781071fc20b7c521818b0a061c9c39685fb15422c346258ab6858717ec19941df846a0b0a0acc5fb02b1041e33e8e710b6e35ec16881df020e3f84216884703a6062c2df80230032103c35d80b9113a0b3c869816b1dd901862b3860f160e2c64087806082b317cc0ac8031071a2f7216fc69f1ab5056609e8031008639c42db8d7b00660b440e9818b03be127c05c81a507f60b3c35d83ad1fc205ac77683631d6504f62fd813d0062010c0ac81f715a5056602181f70d42010c018813d02b2052c29183330d3a16dc6bd8033108e074c0ef83090a72127c00c83d917362fec561808f097e373a0acc5fb008600c409e8345008635ec01881d3093e39c40c580b9059e290c2fd8031008635ec34e849f108e2e6c09e815911e504f62fd8031008604f417d83530a460e641c682df17b90d4e01882fb0c5604f41928c6518be29c46278c2f0a2e314c6e087cb073e15ac1a98bf9074a2ea21a9c14b06c607a409481b911090bee09e814b0062010c33e869d0b6e35ec01988470316127c58e8a430e5a3aca09ec03106a60e344f6803106a6010c17d86110462104c1f585f3027a331a1aec4d3085d0d4e01880431ce235ec0e9818b093e02e452182cf121e05661298369069e0564776434583ee0cce2f98afe85bf1a1c35187bb01fe040444a82df07d60864209861114390c9e4fb838f15390c361cc838d14310c0e17d89fb071e2a8217dc399141d0b7e35187bb01fe1d046108326858739c41e482c30b7216ec1ac413d8c8e31f2083c5b70d3a39c42578d930d66100c1fd8d7709f503360e98a208063010c304813d19e6010c06686090062157c17d813d0d42020c25a84b9011a041a085c10b088104f606686a10086020c0188609027a194432482df061a0c0c2af80b509422d72181c609068a18240d2821685f70054201806100c504f6021860900621a8404184b5027901860d2867d1ce210b4339866d0cce0182066c6a10086020c30488d50199093e0418976819b010c30480310d42020c12780cd027b04f44bb82df9ce20c2c4af8df910321e52127c69d167e16dc129830307f235d2113c2df000107de11a8746827f0d941dc813f069d04f66a78e7106ba0c6411a8fa3095e0ccc2dc83590b6500c63508043010604f401881f50c120c2c4af865103d712541ab413d808600c409e86a1010607ac1b489770c120c0411882ab17b609ba0f5ce7106321fca09ec60907a1018e7388413095e100c422403180621a84021808300c607d422383630616257c3ca8495096e019417d863480c7010c03182310d42093c20083f91ce2020c75f87f312ee1824185895f0ca207ac28440638086093c20083f91ce218246a78027027a0da43508083095e205c113835300c607da1a9c277061a07da12ace710da9093e02186091ce22c6421686750cce177c1b4884508b204f4127825906a6070c644865080631a8402180830c1239c434e8b3f0afe16dc028870d006214ec6c3870f034a35d412a825d05c613ea387c0430e1a0c0a018c0510b6e1a74738870f034a35d475f825509f6009c7bc810b0ff200c2387c0510e291c360218b3f0b6e0fe40ef415d86022ed430686b10ca234c475d40cd82ba182c25a8d2d01991bee517838f17151a0e1c889ac8c0f0e3c5c440438be6) (ReplayFast.packedGroup 6 0x31542568f4b097603347a9861b068a17dc65e40a78a6a31546688ca513be31fc63185730d1e3d440538fab1e96129c623859b1972045c1ce8a748b370fcc596458d894e311a2bfc3710a6a31541df452f93be0e445f4451786e2145c35740f398e6329c2bb80f28283376c0a080f2816f02dc365451786e2059c1af44d1816e0f121dfc6e70a2d0bde17b84d0866738d42118f40860f0dcc35742f79692110211dc561189212d43a78ad1206907ee25a81fb189108e61c680ec811b0c1c04682f6822f08ec3fe823910960cbc08b852e858b284c5b680f7066508ee11c8613066a08ec33a83be847708e43fe8335058a19d411d457599222ab2297c3f91d9d14ae1fe83308a470e541c988ce8a3f159c0d243078c1a02a41838947055506e646481b91259145e3158f528a031ff430884af0cea140221dc43b0ec9144e0d0844a84af0b2c12b45098c123e8a280cdb31dc913f6340891688bb117c4c142d18c1a08b418082b10abe11741de800105a2425a27dc3e3075d0ff633b83fc89d31a2448944e18cc624aa176c0bd05d904f609e887a81273ae404944b18ace1efa221c55b088504f62dc813c8873133c44b435582ce06ac2748128867b1acc157423d856e10e20c3c057030d06de18c8be082171a5c19e4005836e001205dc23d021501e61b780bb00f10d46129835520120394640835088af07a429d40e986de16dc11a8db90f46013c0744197832e12c40a2444188820e741c789a28883286c1c8896c85f70bfc1b7875d045a1a0417d8440813b0dbc3ee812305fe115c5ed809c89af135c1cb838b1185135e46283911205134e2698a31071e2e32269c3950716286a268cb8d072226ba25ec60d08b9124e12882f504d90abe1588493055d12de5b988b309270bd414644578eba08b4136908300ca1fb40548946888f0fcc1f8891e813b08b404e87ec888309dc495827f0fd910c67e581f301a2036426b827486cb34941858364885b2d1c59483a707162c52209c4c108ed100e119804f066d100633b889707f9069675c81a487fb0c6c1ac82bd1d9d0fae1d5875a87a304cc5228a0a87430dbc33b84d1099e37fa1c1c6390ddd0cce1f58456864f1b341c78ff286070c0c4ae430d861a26941c7896e861b0e441ce8a1c85f7184c17d430387161a0a17ec2a30f610bee1b78681045a0bfc3ae892b05550b0e1cd89c4849f2f14602422f992a2aca111c38d07262e2a10fc9611551085e555838b152907de2ed86fa83bf0c2c13b82750c5a0b5c1e941a58242234a08cc119071e0e344f2418d97e20e845cf4077821608cc112807682170cbc19b811d1d9d01de58f8ecf0661018e75988c71cee27a2021c04300ee1a841a08063006239c42fd85f316de042c308822916122e047d183750cea16e41f58955108614ac7bd80f706b21eec2708c5c821701dc02185fb0be629a41c7818c80ef010c031810b1ce201dc0d28609046a3b9422286751b6506962fc80430be6018c085815994ba0e3c5e8410b806203263068b71045a0c047bb82b104e209bc1ba908280ef010c03b8063046a111433a8a6502f901de2f985f918662742031c0430d4217e42f9806305862bd404185f90be62bd40fb85f31a4d018e2f985fb0bf2042c021803102b232b45b78cbf0d1603240308c43042e077c3088231034a104c03183eb102a323c21886a307261eec61186c900ee218a10bc51318f9077e2fd85f30086378a030c3fd00c1032602185f30bf603240acc04302b217cc2fc86a10106085a0acc1df00860562085c1df008617e42fd85f3021632b457f8c5d0c2208c45c0851f082616bc1f5803116de0c4c3458c5d1162131c63e41598c1a23542f985f917c5042e0ef860d0be617e4021810b043e2bd4180823111660564158421f8d42020c2f985f90086085e1c68bd08217010c08581df03ef183446a41df808617cc1868326821717cc2fc8bf28127159c0908d4d0f7e11342688f92810f184c3aa4043810e00cc049804307a1024e0438093021639c40ef818f8f46299408ac3fb06360d62085c5fb00860c0a05dc2350ba9021e02185fb0bf2021c4c480430bf617e45ea80430bf617e405d4087822a010e0218033012619fc02180870abe18342fc80310d4239c40fb83bd130e0c0432586510c2e12e4168818f044608bc7bc810b042e42dc1c18dc1018e2dac2808bb50736087a085ce710a5e042c1ec812e831f024c2af8031077a1834180864b05a21a84127818e85a31d845b88d5d0001063e0c782b0849f183418086510972192c31389b503c6104400c865283ef183432a82cd0c4e093a043c0430066021a0c7c383013b420c13b40878086021c2fc809d0062261c5a786171b82063a043c0430d42024c04382cd03ee1bf433787431ab507de02182cd060a024c1d8860d0d4207dc08d8ec10a7633720fbc0430caa18a4166830501261834111822f051a0ab4067808d0e0a028400040878caa189c166888d10c2033c25e808717b6303a021c09303ee010c17d8609034a2cfc01882d10c4e0ef47cc845c85f7010c0fb8609167e0b44313830b0f2a093e25c81dd05f9072e1ce88ce808707dc2bf823503ee1a84021824e820f072c2c6404383ee024c2db8043167e182416886270616041a10bc5130a5615d20fbc33303ee024c03c8031088107de2fc81f70bf2)) (q (ReplayFast.packedGroup 6 0x36635a86b10d66000459a85bc814b01bc03a80a50162104a05dc0e90852107c2128e44813b12ec20280e88127302441a8eac80f323f40db404d81260dbc03c804d066e078447e40939f9201e602681e9009a01e40f08373012614dc06c884e80f3024c02681e90a6a01e429d4093860e02740268111012615a41b781e9022a0fe46cb80ba822b044408a8051009a024c1b786f51d7204841a84115809a024c2b4809d06de07a419b810d022a365c09e411582220dbc201804d09621bd2049c111009a0454049836f08061c5208ac115034a1012088c04d03d201344b481e1087e03a404e8491013103a60a4841b0846393204ec0e9009a078404e811116ee0dcc06c409d860e027208ac5670ad2101204ec0e9009a0454041812f024212c404e844c825f013404180e903c210fc20282e314290456074804d0ace15a4041840481d303a402681e102220dcc4278b768223115c02640e981d201340f0830706de213c21f82e310fa07a40c784910c8221fa074c04d0ac615a435d8fa4809b0dbc026409d8cde133c0288705081101360268079013a03441fe40e1a03e0f4a06ccfff0d5e19ac2758330813b013404e80d90abe03843db832f066e0e24338831b024621f4074811107ee045478986148223013406c80e1065e157c338887d066e048c33a809d022209dc18583c90665044602680d901c20cbc33b85ab025d038602680d900f20384088830b04ea07745fa822506ca1532088c0e1009a036404e868106b60a0c18c8111203a04c427384eb02820a4c2048bf506160f7c6d28679069a09d20a0c60b140a07ea098c0d906b601340888319050601e43408141025e19a433786730261050607080d9009a01e418582fb0b5621e432740e1813a01340708051040a0e24115809d040a0e2402680d901c201440a0855f044a08f4074861507b621f400083cf1b490816070804d06b60444102829387f639c47c94205809a038404e80d900a205041b0807905f60d020a0c55f09d60d6c19883890ce23b3c1ac887d07f61852070c04d01b20274070812f02820e241d04141825e19a4339866f0abe0de41958111024601e43408131972608142be410992ae17dc4a840e1809a03642af8379013a407407082350abe0c2423b861510fa0a4c20d82e081c316ac06cc09d009a03843db832f066e0c6c1c4812301d20f64070832f0ce2013409887050cee01e434080d9075e1aec4078dbf02110366026807901b214ea098c04d01c20cbc18d8337024602743db838901d219c4098811509da0fdc5df413181c205042ee804d00f20c9c19786770c4a12ec3be40e1809a01e40708233044a2fd40e181f3014a03a41ec804d01c201e45fa81c303e602941d081310a763f2c1858371065610c420b413182620382199c3090665038602180e0845708ac1fd80e8813b013403c809c8283013403c853b02820132074cecf01d10de63ec83ac864f361c19343718fb20eca17bc56508f903861e380e105ed076678481511d79029e61e8c4718c62abc652404d809a029c1b781b79f920cda0a4cf6b084e391a06cc3731149013602688fd014f0dbc02680a717ea0c2c13a82d701b23df432740d9838603640f984b301720f1400d81b682631f9480681de82133e9c379404d814e0dc402685af06e2099c0b181ed07a640240ec87fb0212193c16d83c482132064268887e809b0dc40538f13014e05240848371009a21ac185822504ea369409883bf069a14aa098c37106163bb4098414986e20cc4335837903b207b429a9009029105de63083ef1889029e5a480a7088105260a481768b7b11fc87245bb815202cc0f945af82c60cda053c043014d15f63a8820b087914ae18c868117361d44105450f92220e3c46c43bf84ea15341e941598be217dc0ac40e1814e05041b780e0866718546b08476831f0ccc213841b1c610386070855f00f207bc1fe80c710fa0efc0c78f95099e16ac1d744ef89de17dc63c8c8b0aee32f2277cc7f192e15dc668418f80f2027423684bf0c2a02c40c743bf8abe01e40f783fd018e21f404e830909de0efc23b8615100e36e2277c079013a0f6420880b1093a181427583590f4618521fed0b700ca048c19b43bf8abe01bc1d0901d07590d66275835187ee14aa070c07901c20c9e19385270a1a24e2193c94b0a2a31d2122cf4f1e8e17fc78b423d8aca0e84312844d07ee04441fe8dfe81c30dbc03c853b047a38dc2778f4b083603847a1423d884e108c7a587431e85065e0ff823d048905060cb852d060d03ce0a080f2832f01e45f581279f96105a074c3590661029e05380e90a060c1c21f40e986de049c1938539077e03a40cb82fb86321a741a84197832e3b1c2fb8c7912a204cc5b44127864e14e41b783bf18c6255c4ef80fd1d4a049c17d8a7517d20a2c28743278afa23e45a485f7064d15fe5d1827b149515f62be8beb11f231f42f68c768afb40341b981970b5e15f44c9813317d6278431587e713b115f6806857f0b5e263c3b7857d06e623e47ff8b490cd60cbc10c886d05bd16be5f588f912aa17b44a7457f989e31944968373032e2d140998beb0c5629c476540a783da029a28bc27b1499045e4ea839117ad033653a838f17d1029e1b885170afe029c29a8c55022e32a430d85f71ea632840668f4b068a30f208bc0a70a6a) (ReplayFast.packedGroup 6 0xcd4335867509c23da400c80851bf635d2047c08d00f202742b1801d06ea0ddc0268681019a360c047845f00860ef449882410152089411983291bde081c6c1809f1f1a051c07a871f014e2202054c2410d020cd42008dee811f1a0403c808d009a00741bb804312620ef412080a906ea14e421f808e819b023404e8121023a1bd2054c0a91f4d023604e804d0086117400e837506ee0ef4498808c815311b430a40a781d20444277827b1e410276021801d06ee045c2fb852e811b14e421f829280f300741bb8341003a0dd4026807904d2098c7e483351482062c4b34079803a0ddc1ba808d00f2013400e837503e9023e7ae84271c81023600e8377009a0dd43408ba70a7a027417181f51cda010c06640798a76147a03bc109146900fe43c909d0c91009e4098934803f007c1d583a716fd007e58983a5164d0076013804d003a1a0400f81e3077a00fc3058b59107608f43328671000201dc7ff833107b6048429c823a807f00740138563015208d411681e302fa081c026808f0d5e3ffc334866b066200fc2d08512807f013400e8027015208d411681e30466081c0be8113011e17047ff866b0662043401f86af033201e42d08f15080a427410c80f7011a0ef41848f3b014e108c2138f56811f0ef4021808e822702a411a822d003a009c0f1817d040e01341de80431c02023e498808f0242213c40482ef022a143a054c04d077a009c00e85630d02007c02181e3065e1b0433b86710cd62ed45ac88ad1ffe084c498808f880a14e421f8176803f009c04780770162007c20c408f803a009c0f1808f06be007404788f9009a0ef400f802701ee048403c80a90eba0cbc10c808d04823a3c30a909d043a0f640d48476815336ac04740a79c7a388c7138e3f1c2e038c002408f803e18ac0268043077a0812046c42d130e0fcc046403f85fa023c01f80a8803f009c0988027003e0cc4090875d065e1ed43bc817d009a0ef4700868107c620cc21f85390bb215bc39880a682130e3c1ca8b90803f007401381e3004e04c418e8145003a38040138563003e0cdc11a87c70a72042403c80ee803f006400f801d004e0cac207872b04a21f12053c3bd008624c45ba8b7915ba2df200ec027009a007403b8113008615a42ae8f87027a22dc44d88871146136c447401d803a029c3ae8b7109c20322053c027003a0f64012828b009a010c1de884f0a1204f4498812f18aa14d47ac80a71e3d04f63578fff027a14da053c3f30401007600e80a7004e00940fb8159036e01341de81411e7908066308517175506de0268027014e010c49888f9004a07dc0ac81b683ef08b425b41b7930e087c2f4836882b3029c1a280270086380410e83d90442033606685f7025d04f63358778814f029c1f283d91b72009c427804d077a087400083e3004a06dc0ac875d045a224409e4159877a07dc0ac82de83ef12ec2fb85ed1886136465184a71ead06de02681b6814f0f64013884f009a0ef425d80431c02315429a80a682830da4269861903ed029e49880a71eb90236216808d001e142c10540a981521e2a09ec66b027a095a083cc2d07162fa200ec04d077a009c10e8001003a15a4089807707b2213c52d804d00860f8c1de862b1c02041a00ec027043a01341de814100ee00740398013003622bc3e681130d76157446b80430402380445b889b110e207c43a89971099044e0898d888283050424f8e01082d050601383d9109e0f8c10e804d077a010c083c931020e050210ec07507c201da083c55d1b6210cc25081068417261c216821f011a131c2d885c509bd080603b820b015e18d20b1c0a9015618ca098ce7100ed048e1678310811b02345dc40ad8032009403a84d521c902361a383ab162e2e0a013c0ad0eba19d45c080ad0eba19ac7ff80ad004e1d74338854b015a08b404683010c1a33e2046c0ad024608b42ea804d077a10141418043034a0d043ae831b0cd619c433b87dd045a0bec0a58681064a174c04682011ded02360b1808d0261058e0b1849284030a3c17a8d0d051a3a0c78d80350402087438e8553209a1b8c53b87351e1a098471d408d84fe09da013c0ad0eba0234026812305f60c6c013822d0baa0ef41418043028314d462a858502823d8a141c9870bf224c2046c123015a08b42ea875d06361f7402683bd05f6010c0468931080a12ec18381a5834a0a0c62c43079eae059c05342fb8466229a12bc27704ae09ca013c0270886006c46d41779eb23c7c0bb81a50afe0a0e1f783f3187d06961f883f3186904260d281088247048c0268d9e824701341de8123050602b411685d705c210fc79c42e1808624c2163c04309190a4e7ac84231c810a0e09180ad0eba19ac543423d8d621492102c9310dce3cf20d2c5fb0bf2253a091c2050abe02b43ae87dd0cee048c0d28f69075d069605687dd0eba0c743388677009a08142af852d09d6114c2d5877f0b42112c40583a3008643940d2422b92360e2c4884205809a07d20fdcbcd0722273a09ec681027a420c06980a9026106de10f85ed130d05f63218144815b01340be40278886156c0568026834b11445ce8391136d05262c28148831f370c22541499ea205066378343058e15b4641413da16e019402083368263090c154412f94c60e3c5eb4115953e3b0a088ca630bee29d2074cae917ad)))) (q (q (q (ReplayFast.packedGroup 6 0x52c06b8b9904e908d678481d902a6055c74d4233803a04a20fbc1f71e09035e06880d704e908be1848f0484230d8c108422d8bce127c41b422b8d3214e2112c67d0c22076c1188b1904521af423982ae843f141c486404183b6010210ec0890c2208a411882ae83b719b45c0417b970a1af2096cbdf071a04b20b4c76d046d04b600e8b0081770074048c043012202ec2d686bb0ca2099435740bb8b5a158c60682cd02d102462d686bb012214a452f86fe812318146248405043a0244357826b017502462d685631892087418080910c0a10142ab81a5093e3f64096817b03b604a44658eb1084a3aba10ec76b0b5904b6009801b0fee221c41f888f025a040c04942198a2a402a100c5730dd61d8a0fbc3d708aa0f04354807c83ab13ac77741c98a161414475408183ee02020dec53f0b0905a61008d5082c70e7c3c3415986fa09520a4c78502e2077a09dccf508c635c2095c72f1569049621b889f1d0d03ae7198e390a823892072c5050ae60b62069c6db0821010633e804081573a140b188a90c65029e742835680933a1404c40418c1e3e22018c417082a02ac384402180620564035833902d2034c2e9869d09e200841938f0902923774024804101ca04940cc80a708f204ac3f18dcd1e8600a477a8e81034a113c07589811c6d03ae12380bd18a21c92053c55d01d6029c6ad404189e20c9c0a487971d4a232c2ae804081a705a403580d3064e07d409d814881a705a40de40a7814e034c803834e837b1a6c1c24169933214ea0acc03100d6266429d83270292094c0fa813b8aba0872065c043039101ae018803906c6087c10c40498cd205a201cc04900d6094c01c8363079e07bc704406ba01a0d8c1a08255007207a40ea404980720d8c0ee80490d3a094c3968e730285012680688bb06160d0201cd00d06c614ec19380390332032c03583410ba61a74129802106c63c241db83c706720f3c79382b70492429c39e8049210623f409d40499e123c9c15b8e3704da030c175828f0f3a0124512406b87720edc0cc8363078e0c2c0f28f27017201ac71b908311fa3a0477a88610dca40cc15a8f1880d7120479386371bba0f1c061806b1e3240cc14786fd0c1a39b417984050e9a293c39d8f431d023d2485086ac80d7030c0298199067201ac31082b5139a3c2439d8739102242843558ec705da06cc74081a31dc5032e1b181591a4a0d0201cd00d019600e41dc8b6480730d8c193853b21063a040ac83410c6e0c2c79380bf0071032e80683270a76032c09340399e4e0f1c19c8f39057216ec7e5803905e23d4439c874b037a18d47a940cb86c61a74129802102b2032c78c829b0509032e0ac83b906c6094c78483c7067213dc853873d086a07cc0658f2711e23a020acc36302b1088e256885a844315c47fb8a1283a7074c51e8aa2843f184411886f117b61f4a10ec3ed08b610541f1842e843326640e442138eea284a108cd7b093e084417c8630842335ec24f8a4307a5083e2b88206841715cc103c5950ee63002102cd4b08f508065e9880c83ef000c51582991d39074e1c5838d1571074615b86e0837725c407d88d882ef06ec21c41698ce619dc5c940418082055c42b40a7838e029c0bb404184a6347c1a787890082290208fc3f31579047608e8db507fe047c1da40e5864203940b441cf954a2a8c1cd89a6839307244fe838f154507261cc857a836f1464346818f8ae62cb20c5c3090f5e11f20bbc55902ed05f661e858d194905de266818e82d3094c68f407394aa03b2037c07300de0ab20acc2530d3a1cb47398bfc8043008418f824d0eb10516111822e828300043a4901e827b248c1f7892882630c2c368412f93de0e744be41218736278204fcf9f013d04762678b24822f007410741158d2e0f42089c6b109e504363478718821306644824107871a2e8207ac8bf0722237a074cd1907cd034e6a5835c819b158c3d540c984e60b2c7d440a9803a0752053c1cf0dd9028e00e8062812b0bfc04a409f814627ca04ec0d3056101de34b86f71b5d007603b837710ca007203bc043009a01dc00e408f8eee13fa020c2db008101de1088076810328ac74b404183920744225401d809a00741bb804300ee02040208e990191020600e8377009a0b840208081009a0ef400e83750d02027411683010c1a0ac4168808f21061e7c18184d704820fcc2908b59080a36747ac409d809a00741bb809e811f1a0427e872300020904698826b0ca10206020801d06ee01340218931013a01dc11683010c1a2dc41588279011e0e2c1cb8b2317ae2fb44d38691011202042c08617175d023e026801d06ee010c1ba822b12622cdc6188b91182a0c5c35f8c06808300741bb804d0086041c0268041046a00741bb808f0a02027a047c04d003a0ddc054808f0be2029a047c043011d02a6020801d06ee00cc16340a780860e5c4ed409f808601da047c08f17210276614838b17c9023e1c889b0811b024c245814d090d010600e837700820d0203cc491144d010603c801d06ea0ddc046826b04d2098c047804300820cd40f3866b0cea019400c8d748083420c0208169024201940e983090dea10fc29c84770706311c6e78c62811f013400e8375011a09a4131808f066a29040c581d303e1023e7e4808d80f2007404e8563011a023c11680cd1b06) (ReplayFast.packedGroup 6 0x6fc05d411d8ace04720bdc1b3147d05ae0218b0a822f179408b416784522d3c52387c882af089432a81eb059904ee1c680d6826f027c0218af2813f22d409b8af102b2027a09bc09f0bee2bac09b8af3006617bc5764137813e17dc57588b5026b0bfc3788231104d04b62d58048820f0d8c12a40d781ae041a07ac4191c2216e44b240d79332041c096837d0f0a03d406b8536825b2e1c00e83931531041e0218bcc81af035c48340f5976214c4005804d15320dfc80687e51ffe2c6c5e4866701ea1da441c8da31fbe2f1c76c8b9681eb2ec400584c70a9e16d45e540d781ae127402e40d797622c6c099814b179e2ec406b8bbb0aee064c76440d78612204a061c8d913fa040452640bb834610ea050c61b040102466b58dae81070e34041408b80ce0e644684083803a019e03388f3010617ec47a408380ce02444794067810623dc03380bb11d9019e00680668107022c04188e2811703d404588eb1b16272c30580a105a617d43378585109238347db82e68117182c3ed84b5008623d41ee87528107020c475804311ea14b43c28d2e810723dc25380bb11da362c045808311ce237c08683a50756035c470408b817623b425380c311ea239c045820111de037630f80ec81871a1426188bf0396355c2b880c281af403446e40c3876223a2033c0c311ca239c0e489cb11d614dc48087c100ce3ff447a406792021f543b18617062a23bc0db885b07e6128c03340c391ca239c0e489cb11d623cc06188ed095a17ec10388f5011623ba061c5f711e502ee05d85ed11dd02ee02188f501632fac69740a1808623d2048cd2f17d617c4477400d8c1200342d586510122169c132826701850036304867d0142168c2ce83dd0ca2192403a800d092d02863048c49017604ec304867d1f4e02c4050800d0c9502ee05d86488187031c45640918c1219f4222866d1f4e182400e8d4701220852058c67d0c1208f425a84b30b5205ea057c0af016218d2048c5a70b3a0242060c01d150502d607e80fb1501022e2db8beb11c22e0429140679a8e23b2029c4c9058900960128019047d00de0e18b64801700740838aca800b002c7818005084638b2005c7431e0e02d4002c0051e0e04b40058005800a035c02982ef006d014e3a18f09083e3c0a027c2090b09011e29f9060806f16ac0b880dc80570a6415d863b00f5002e1778f0708363c0a002c00b1e06001420f8f08801700147848743084a3c1a002c02b000a0304781804f09d60f6437a85b30ac2183c0c5400581ae00ac0028d991b36022c1c3861300161694783400b8056035c00283870ac2022c251800b09d60622005c4a30056035c00283870ac2022c0c4800b008e0f642038e10801700ac06b8005070e15840458d991b360a9a002c005035239d2002cfc9006e3c0c0cc802b0342075c0f48edb018600140d9800b0b4616ac7858f09026e1c0c8218a3f0a7e15047cb8f04801738b405e805300ce3c1c09a800b090608ba09acf071c5a02f437487ff045d002e0d980050e02002c35584f503060acc1d4833907763c0201bc037017a3f2471640c18056035c0b58e2d083a16ac78340378186068476d802b03d200dc0cc8005018201f4374800b0306078c00e89a88183113c22a8cef1e0900ae01580c102ce14da060c02b1e12315443b862e805700ac78380c1025b109478440c382ae3af2060c4eb1e0600ac78380d702d61074716402b8056035c38b4099808604b2015cd9b092200aa002c0c31c5a001411a402b8e0a0262002c0d70296001478385ab005607cc6cc81f51b36030c71681c11d7a053474d804d06aa2a4c3998dbe805706640028f070b56030c0a58d991b3604d40d081ab1db6066c7818a57018239d40618e2d005602f40028f0701ae3eac2608f0b091e07da0cdc01d0b5613ac31185e11f62183c3884135800a3c1c2d580c31c5a36646cd8e9b029a3af43c1813503360d5c04c846b0e65066e0618e2d1d36053475e81c10296366c0588153803a01ac0a34135800a3c1c0a585ab0269030e0028f070296035c16080c305ba16ac06ed0b701ba04d609a8afd0a7904d62d585371ffe19a455a40dd8b5607cc0fa8a931a9214ea061cf09000a3c1c0a580d71036019474d8015029e2ff475e40c1800a3c1c0618471018206b46cc8d9b0d79030e06081a91d36001478381351c5a054c3008f0881830014783814b01ae04d471680c303e616ac78481d902a6030474d40c3826a38b402980051e0e1d5c781814b1b3606c40df81c50386070476d8f0b1e023af4034814d1d360a941d18eff089e119406182b91e0a0f5c24490fb07810016002814b210602d2060c04703521cdc0268fd2816b109c716400588363c0c00280b521a100160028ebd01ba106c7818237000a066c75e80551cea03040a580d71b32366c5cc8e2d029a3a6c3d48f01046607c40fc8b2b033206ac2d08edb0d7a3c2c071823a8467035c0a5841b1e06001475e8b991c5a053474d84eb048207a41194241846e001475e8d9901ae052c20d8f0303362e64716814d1d361ea478080551cea03046cd81f3033206843d68edb01c61c7c785823b890a0afc77d82c9053e0a220cdca59069d037678481d9029e38b47e48e9a800b055c74d8e750296071c76d819b0382050c06e841b1e061c7c1848f0b000a3c1211bc41b1e06)) (q (ReplayFast.packedGroup 6 0x1fc33e83410ba600fc06a8495097e00f435c86b70d02107c6ee85e305ba00141378e0903e6057c01d8f95031635641ea80250542037c1018dac80ff19f433d867f022212d4202821e807f00fc214803f0a06036c0988cf6807f00fc03f8d02807f00fc211807f0e3e37d203fc67f0cf614d42d0803f807e01fc06d8429045d036e3a18122807f048c06d807f024600fc33d867f0276315401f812300fe04ec33d867f02cb14d46ee413b8cfa19fc25a84050846375203fcd070276336c0b38d0309f205944a6807f19ad059e091867f007e19ec29a84b50cfa101410a8cf6827719ec33f813b02ca14e468141658cf619fc21f413b82b633c2091c03f022300f4262407f82ca33c201fc07f007a09c433e867f022200fc67b83d9110500fe01f8223022300fc2138237084e19f433f8405007e01fc6d081110d721adc1ec88fb110634e46958d8f0ba6065a067c67f0cfa101435c86b7019d044601f803d1b8e109c67640cf91f6062a03fc167007a01fc676803f084e371a03fc03f00fe18ec31f85e31c0d01fe067803f0cfa19fc11284271be61bd42f1840511f60144703844f1a5601fc6c740cf807e19f433f8cff0c7e089467b840511f61bd42f1844f19a601446858ce100ff0aec03f403f80b200fc01e8271019e04c4091846f022104c620f84231a05048e67b84291be9033e01f803d04e2124425f80cf02231adc01e82b10cfa19ec021820d022201e601e813b1a42345c1488d1c80b319ec33f8218807f016403c803f0846107c68180db82e62dea03cc03f0cf619fc67b84291bea01e41bd85ab0a7901e62148df5025a10a40b98df4807f00fc6ea805980a2309a01fc42319e100f635c867d0d6e1a047388059007e0b3c03c849f0b9643440d28cf7044a0b943228a23031600f413982a3004900f633d867f00b2069401f849f21a233dc20f8d030a721ae435b82250c8a0b3c73882e51446062c06d807919ca172c1ea88790ba61974132816d06f604c46708cd70246336c01e829d01be080c67441a5845209ac6ec803f04d6127c86881fc80f30164130825f19e100fe03c867d0cf61adc01f834080f3197c32d85e70d6e016435c867d0cf619fc13082591a1633840218079031610140d28cf680f3010c02c830919f619f433d88fb094a33dc67485c30bfe32d202cc6b90d6e01640c588fb061208cc23a40598cfa19fc2028059046a01e42138237844a37ca11ac67b0d020c0418580431a6d08ce3a1867b0cfe10a410c822f884637d2114c2610cbe196c248909d0f7a179a112c4230447106c67f421f842a375210cc5ab0a69085602181a4841305c429c420797da2fa430d8be483fb106c6ea41678cfa19ec1a0406b803a01aa01cc1e1007103d62b682228097220c02540a381ea0c2c05140f58c12194432584950e862cfc07a40a382ce028a0c3c01d030e2b6a0fcc37d0025061e1c68bb280d301a40c341f780d22102008c0690021078e034902a83bf12b4709411f87e2047a0d8c01d195d067e5e1801d124d058600e8574820b0074082415789763b1209dc13b052e0a646d4413b9b020a546c2413182c2172c011833f0cfe19ec29c40e182c23eb201cc01d0071027e32b86c48123277c4ee861b13c5020e04181b080db00740f14069808601a2006c00d02ad01a6034801d100a20a41c5882480d301a40f4806902621e1402685330a0601b404f80910ee2019c3f4871101fa155c429883081231e1402685330a06024204fc7f91005024633d858b047a02443eb8cdf0fc10246080885307361fc2036c06902621e14296804d0fde20b2034c09f01c204c400e87850a0601a409d81f900da1f7c265856d16ae1e04369900b03bd01b6048806d00d2067c7ba85491125067e3c086d3071a2fac0cf8859099615b410c409180d201b4033882f099615b45ab80910f02208c3698367043207da09dc13b03f320c41c6885c82771e14298837f02760e340fe413b82761e04369882f03f220b20fec13b0f021b4c42a885903f315b410f81f78fca067a09dc06900da1d9c7ba888a813f228400e813b013d077e5f5819e8263007409840e1803a0384098c83d071a21ca070c01d0cf603843b8872319c5038600e858b0cf61c8c3f540af97060e3400e8aaa8043007445540138296004c01080af11fa04c2057c0130616052c1a980e08043004c18582751dda0944070401384aa0c2c010827703be09d412681f7002602bc4af823e83ef00840ef814b018e01aa010c14b11fa052c185802104dd07364f7838f1529027665b82b0806f420c04e80648043098401086510d6609740fb87b71b2a01aa010c25d03ee1edc01b81e904c60f4c738825d058214a440c9055004100de01b826307a500de6ca80d105ae070c0e6803683ef098c13080d107a60b5c0e18e71016e02e20f9cd3f1a821af20ddc1bb13f907c650384e9190507ae1848f9508ed012e202840b009607f20f1c067071a022a05ac8c1016a2644080897283b3144408641cb9f92034415e8064839304ec09b412f825e0e644b140779ade02442a180768383183467941b7872604da05dc4ad0a1a0282058c0bb0346114a045c01d016224240d8808b026a34ba058c0b10bda242a058c01d016206c6021891083570e3448441a997d626641de419b860226d20c4c4ad0415060e2c985508177) (ReplayFast.packedGroup 6 0xf428a81ef03ba026c1da8bc11bbe2e643348673022203ba03fc0fb0409013607b81ef03d207740f6804d00fe026c2508bc103a6025203fc04d0e3607b400e81e906c6020c01e85150c2e01fc05d809480ff020c07b803d0a2a185c2af83ad017608ac08d849b00fe35f205dc03d02ea021c2658547169a04cc0ce816681230e640494087807a15dc0ba404d809a02ec38d81ed010607a407d8087073206ea043c1e903da1c6c0c28083007a05d4048816f040a021c7c581cb05d105be38d81610abe151408d87ab02db17dc02140bb8e36024a006c083009a003407d816c801b1c6c00680bb02dd05b6026871b02da1c6c006820282eb062c07d8174846b39fc79282991de5080e1cc820284673d342a08ee08457056403742298a1a080210fc511074e358c099821582161f420fec01d0aa907ee00e805a83e714e41158ffe839307142c341b1843e06c42b681c883a714fc2c741d18a7e1eca0cac53f032900962258024830711240124179886600920bbc583004905962ae802482b3156401241498aae009208dc6b1004900d61bd811a805700d40154013803a004a02dc05b045104760ac800c82372fac0a4411383d2044a056c3e90159024e049805b02d5024e0c581cf03a607a409b809302c1041e282820081770e3c0fe40b98a760472049c0bb041902167948edd0a823cb2040c081012605e202dc1d300970034065402f803a074a006c60d001a07a43e18305059a19544da8cfd096612e416a81dd01710036000800d0c1a046c041853d174e012c0cc802f01aa085420280cf060a3cbc0268013078e0a3c4308e8b04d2096c7238f1100b60742025c04d023600045d3853d060a00341128129010a3ac41ec804a810b013402183f303e60e6c0b24001820e02141d8804d060a18340c184bd03da020c00983cd00023b0452781771f31060e08d8083010a0ec4012818303f608cc1c881668467149c119839102e908ce2b88a52830701340fe839b030508be1c681e282bb0e9c086404380860572103c043040d00f6021803c83f7010c0fd41bb808606ea048c043012107c602181f08453010c24c41d38086074a0e7c043039d05f6021817c844b010c465418580860612111c0430dcd087e0218d5e8433010c5db420d80862b82104c0431589081602189b68407010c4b841fd80862a8a0fcc043151507ce0218ad483c7010c5f641c98086320a0d8c0431951069e0218b9c834b010c50f419f80862fa20cbc0431755063602188748317010c58741838086269a0bac04313c505be02189fc82db010c4c54167808626520b2c043138105860218be5003a08e2095c5c700490256266802480b304ac02c4085805e1bf201cc02f007101be217802480af1bb401240378672007c0c6402f83c200bc35982ff0562021401b802f0d660bfc1558bdb05620214459828f0502031c13e8057056e1ac41e383cd0af2000412590e51b761b3c87a8160805f1acc0b2826700de09a41e981e5012a127c0174165818e1ac41e6882082c312040f1415f81fa263c28585ce80c3182c030415d97ae0e3400e8af882af184c2b0806082773d1479f85411dbd04c603383991179048e71485411c8501462028051034e1584309820481d3009435880d48007000c07440d38006034a08bc00314dd02b600180ac8227000c0ae411180062c72084c00317690416001811681e7000c12140db800610f206ac0031cd9033e001874c818b000c3a8407f8006119a030c0030d7901660018678808b04244cd810112e900fe00e81c8807b2b8407d89c68077156c012c025007e0582012c045004a052c01e807f03260184026803b16a2319c0998059095207e46434059804a01fc030844f007a01341be81f902ad00ee082807f0b0a0094030844f009a00f42538059007615cc1be81f909763d3201dc03d00762fac061c5f1030d0166012803d009a01645f581f9030e17a46364059807a041403f8585008a15cc2f6805917d62d5202cc045004a052c01e81931ad9009601281e100c201fc227803d0f0a140c5f589410bda24fc02c810480c3018403fc1e900490186030803d0f0a00940f0853680c300f4012807f00c2031401e80251ba60414061881d0079031680786651bc9030e6428045177a2d4c49f851b18d101fe01e80251ba6011459d8b951872248461b851b020901e626381830f490166051893d1266251449084ab0142250a022c999007900fe1c981b0807b010c0cf403b98d2028c6364025803a00941c6897e804b26741cd8a96800700ec0128003007e19f432f865b0cf60d0413185e6804b0094067841f1ba90096001803f0cfa197c32d867b004a00ec1a085e704c6377201dc003007a30ea012c025007e19ec33f8b610e3e0c242cf853902ea1adc35c84750cfa19ec33f821e804b00ec01f802501aa031201dc03b02de00fa01dc03b004b0094001803d0d6e193432d86b90cbe198c3308e0f1b9616b47058e030c7a03cc1848112804b00fc33d867f0411000e0218025007e00f433d867f0d6e1a04068816f04d23f240329083002e01141588003018601e416a828680071adc01e82b10cfa19ec69a8d3b1a8a000c2e1829914c50096012867b0cfe033c6ea841f02c9009601f867d0cfe00946ec841b18563752012c03f004a37540228c26807701646ee40258cf6))) (q (q (ReplayFast.packedGroup 6 0xa40324005801639fc0a5896703863cdc0fa81990072001412e82611de63c9411a802b057201ec7a786370bc602aa01cc00b10e23b140a5896703863cdc74280d11ede01c477080e3007242dc7794039867601a41ea8410806b4344184841100320f8c7db807500dd00861b58000801b0084005c001009a012c04d8039001a002c1cd80b8801b000401a808b003a003409a812e806b000401a800d026a02cc01d80390f0a140c05484ad031202841cc8a66806b00040068135011600d4186400d806a022c01c80bb0586000405d80b3006a022c01c87850a06131c00685730b2e1e3407f8fdd0f320fcc4e9400d8002021c04d803b00721e14281800d193e2d7c65184dd19261da205dc0c30bee02ea061c03b018502ee00080b3013600ec3c28503018e327405d81630f21031e00080b30f0a140c0c480a8816702cc06385f1007617dc65840c7806a022c09080388167000409a8035011600e41cd80b313c102ee0458d09007102e60008035009600ec04587850a0626fc4e189bd031226e2059c03b011600e42f8896a8153022c04d885100710036006808b0072012c1e3800b020617aa04ec68d0d1e061a045c00103d20784045409980022c147ff408b809614dc3c24087a01a000201cc001003a022c5f580350072061c2f88ade8073000400e808b007200d45f58087158617c45604035806a0002043c001003a022c3c98137010e2fac02587850a0602645698aff0d262cb42b98b0c813300040458793003a04dc253809d00022fac04c409d800200740458793026e021c5f5804b0f0a140c2b9820b0b2a0414567408780022fac00e808b0f2604dc02580390f0a140c04380a303be03b404e83ef159e2b4c1058ad6813b000400e813700721e142818ac301422b1a043c039003a012c020c11f157d00e604581e1007100ee5f58000807300045f580010f0a140c00e80a9013a02cc04381db00822e9409b803b01722b8c01c81868173000425687850a06007407a80bb130a05fc54e4087800202cc04387850a06007456c8af515f6062404d8136816702a4043801d0166047457b40b3800202a43c28503003a028c0ed804115be2bfc5868ba5026e1a4c2b9803b06963d5204ec0010152021c00e804b12f62b2456680a303b601045698ba5026e00ec2568ccd0175026600e8b0d012717c458140878002021c0458035933200d2045c001009b012c0268784810f000400e808700ce0dfc000801d0bda17dc3f28afe810f00040258785029601360268536810729ac2d9404b80022fac02587850a621c6c09340758612104403580230329012e000837d009501ae03580750106108c0638e2a81073d9c2a08eea80eb109c20d812280d701ac213841b1c9101ae72784231ed9012e00080830ace01ac7ff8669075a1e1438d8fc9009606f403a408380021f9484e407586120684075813a80d700041be805b80021f94708404f8fca0002021ce11213a3cd420e8f36807312b4107402f8002159c35780010f0a157c1c081f480371abc000c02f0136007401c808b00720074000838d0315000601c801b036200040f88043003a0e3409b81f901f614345d640398086067c06b821903c612b401c404b812a05640d081e500ae012c0bc401b803a006c065404b816606d200dc043003a024c0e7838d0036035c10c81e308c200e610382288037020c0ac86131172022405c82ff0139000600e8093010e000400e86b300d607840e740018086006c0be83630036000434e8043010600e408d8159012a12ec02581070166013c250816101e60912025c08300020d8c01c869d00ea012c129813f08b2016c6c6805680b707840c8404b8072046c035403986c6010c00d84bb036206f47a6401b8002010c10880830086159445c801b003a00e40e74043803a012a000c01d0106010c00080ca80870074065809b0106010c2b581b108b6041a021c01d012608bc00e8223013205842da8d3d0f9e1e8430182790de2010c2f4805a820f025411540b381664012041c111064a073c0fd802f010607a41c680d703c6065c0a8821d0066050c04c861d020e08620a8c0430bee07ea0a4c3ef1fb9050e06b84ab034d04f628582130df1043e28c8168820b3fd47ee4059956a01640878105148104ee27281a1013e08aa075c13b083a03aa098c14902ee0092088c01d012503ee09b84ad02d503be7628f4b02a23f2471a40c79c96150472740bb8a1a166205cc1e10171027e1198f46813707b402640919b7a0092026c1e9009a00740e7408b871a0832043c38d0319020e1cc838d034901fe223813c809b07a438d8beb06fa007400681290027004c7088ea08027106c84e8ea2801b00340f4801d03da08941be804d00260474098403d875600f2026c1e9003a00340f6822517d60f2c2f881b8808b027c36c403d808a022a00dc01d019500360f681e900361c6c006401b8e36026c0f68083003a03dc02681e9030a006c57285fd0b56025401e807f0952021c7a6403d83da1c6c07b81e9003a006c2fe866f02ae02440dd401b83de026c0f68b9903ba1c6c04180f7009a07a400e803d0a2a06142af80bb089a16ac00d808700ae071c0c084a900fe22240b6407f80fe082200dc71b03da020c063886f0286006c0a940bb812a138c0438f50813703dc02681e9003a1c6c2af81ed0106) (ReplayFast.packedGroup 6 0xf600980c302e6039c29b8567018e03ac01080bb009618c402e803d014a008c06c8043012a0162011c01302e602c484180228087004c010801d01b211dc0018046807b004c0618173018e4342019c0ad1f3100c65018a49147628e407c813c805300cc07940118022004e014801280470c24868801b80d6060a009c013003608c4079401b8026006c257866700f5006e009801d0c22018a009c01d009e010c00981870be20382009c0130046010c01e804f013a007401881b70062006c2818573009a0624596865907e617245b387d51ac5013600d8503009a32b45b184ad02b9013600d8503003a0fcc2e8839301e900c600d850300620134043808b07e61742026c5730312166c0544031817202840188068808700f40278023003602740098503008602bc026805b0172028403485b107e6372202dc573031e0fcc32c85c90faa035c864404d8036140c00e8137012e15cc2cd404380f6199401e804f00460274009801d00860fcc1c98137009a03041d3810f00ab07341cb811702ca25f2026c01b0a06063a021c01d1be200f40278023003602740098503003a0e4c09b8ad90ae6358c10d8658807b0034027801b0026013401cc0c7082d008e0118393007200742f68afa8073008c02781fc804702bc027801b0a060074011806500b6024402f809b062616c4026800d07e63712018c4c70036140c00e85b107e617a47ee80990a9e1da2011c065009e004c00e805b00aa024402f8313073616c4059807702ca01e400680950071004e07d8013003602f40188417016e010c7174013803a006c01d8023017a04a400988cd007a02d2011c0f70206006c2d581d70b4203ec2b1807b0cd20c2420a8039004607440354103803602f401880fb803600ec05e81f281f327ac0808a3881ef006c01d80bd03e63842043c087095a02e207ac137095a2bfa025ca51009500e618483ed00dd007e01c89f90121002e005801f168103ce00e806281e3032c1f980d6806f1274017c02f0832162427d400b801600da053c00b014d03be00580f881d7002c7b740e7801604b2000c1a9000102c600580b08093002c024401f8016007a071c00b1835018e005806281c3002c12740df8016114a06dc9990001035e0058986801f002c00740d180161e9a065c00b085903263538000818f002c74240c580162452061c315000102f6299800081771a6400040b98016304a059c00b136502be00580ae8157002c55340a980163072050c00b1821027e00581f48137002c48e409980162ada04bc00b156102460058aba8117002c60c40878016308a041c00b14f901f60058b3080f73ffc0004075801628c2034c00b165d01960058b3880bf002c60f405b8016309202ac00b182d01362988000807714b4000402b80162c42012c00b151d00461c08000800b002c015801d001a00146eb8011004a02ba008c01d1bae00ac008800d000a0e9c54180258ae616543c786d30cb1001600080050a3a0132008c00100b600ec012801d005600147558ecd009a002c02a80df0b2200140a5814f029a3d7471f82ef04d2098c0fa89671eae3be47878199038a06fc0ff80111ebe3b9c389857102f5016e002815b032500ee1cf801d005600ec03381d9008b002c10b403b8002002c002836d07790096000800b007600ac02d8527000200141b580e7003a00e4002805b029604a401580f700be05947ae80451d9a04340cc8ee70366038c0bd871320d604e434888690ad604ac01281d5065a19cc7ab83c91df2170c56c405f8442003202dc001003a0014026c38100cd012e005875e8057007401581368073002c5088e1c8057002c0008039000a0dac01589ff14f900e6000800b000a00ac1d3836b1c3900ae0158038808b00041b5838101c227c40484039800200141c08067001a14841b5812900723d7475a8707008a3b5a01cc001001600141c0836b00720f0c1a4404580ce03f453c80b48073000400283810252019c006852106d63aac07e80b512fa04cc766804501c2051c6de8577026100ae00080050702019c006852100721684000804b000a0e04033800d0a4200e42b1836b1ebe064c0f381d71d9a0c247ad802b0cee01bc2a08ee701e20742015c001000a37a4352819901b6031424f8f61005638fc0a684231d563d5c0418622805700141359083216e3cac743802b1df1012e000800b007700141b583bc8073002c000800506d60ef47ae402d80160ef2013c00b02890016013800502e238d4211805b1e81009e00084f11e96384420f8f40800b009c00280311c69001601380051e9610847088f40804f000427880058016009c002845303e6105a002c02d1e82009c00284231c6a420c47e8fb7003202640f5807e805b009c01c8ea305de38d401682ef1c6a0664002809707b200ec73f8469035a068c025403b801602f439a805f0dc60a3c850807d089e101439480a3019209da013c04f004d00e600080390fca009a01cc001003a330c3f28414804f0004184852d000a0fb40138f4c800b0c2400e8039000a0604077835500761684073804b813e060a01dc00b003a00e4002818101de0d540a5853703ea3a14272813b034207240bc40398296064c014c865000100160008865000203440a5800503261b740328ec51d4600640a78f4b0a5a07cc20a40058296420c0a580d1000a)) (q (ReplayFast.packedGroup 5 0x7c3614013801600240088067026e036c6eb801301822b241d3851d1bce15c408d80548027002c004801100ce04dc06d821f150203941ca8617169e2792004c063000a002c006801100ce004c09b851d00122d3c0488617040202ba009c00b01b6020c0088067001a0244002819b015e031405581490ed21d141f58024801f028c002400989460704002c01100da00740058005001e004a002c019000a002c29085151591001600280030012024c0028003001201cc34880030d861f442f881870266042a004cb0d15fe2b7c0048133042a2262002c01501b6052c5448a8d001604dc25680490009005600a80210036036c541402181b62a3200dc00b0036036c540401b81da1a3c00d840d01b62a2200dc50b002603f40a587cf01fe006c01080db151229fc2a283f5023603345424021829225e200dc00b0f9e006c06d80b480371cfc07f805301d1004e005801301b60074076801f01a2375c00d8a8915022a0c6b9840c8037002c006801d01b6004c00f801b0a1628243b48745061e045200dc01d0026011200cc0db003d005e005804080270e4c00980db071a00aa00ac0db0231004e0058393001a004c057813310be1c2c0aa401380161484006400f82020032005c00b0b22000c00880388017002c01f803b00061244017400b807e00ec001855f006e16b2004c01d01ba0e4c1cc83250c3e187430b80e3169e01d2003c67100660502001c013018605cc001809f01de037c2d385a10069000e00980c302e602ec00185ab0012070400390831f92098c1358269055208b43398309002605cc84185a7035e3edc00a85a103ae074403740078026030c0b980030b4216ac2d380070042064c184801b0342068c016800a8013004c0618173000616842d585a7000e00840c9802d0612002400d81a10346002e005800f0836108c71f400f9eae109c71d400b88ee003c046800a8013004c01083090282000c016800703ae030c0b985ab0b4e064c2d080bb0192007401485d321063f24131826b04d23edc23b8017002a00641458d750ce601bc0e886c70012020406984810046003c00f81010195008e0428f0d1d063bdc05f81f68013004c010802d003a03c403f8125105600c2003c003018616ac05d80c9005203cc78e840501aa0224028833c8007004c06181730006029c29b8567018e0084025805d0026030c0b980c70042007405d802301b2034a001c013018605cc29b8567018e03ac05d803d0c1601740218d0500e2015c00180892106008c0678009044d000e0098021003a11fc17b842b008e10e4001881b000d010e00980c302e6031c01e8021009614dc2b38b3500c1) (q (ReplayFast.packedGroup 2 0x2c0068001000a0e4c0578695098e04cc42f808e800b036c00785ed00fa0e4c000c0d10002004c002400180c6036c00281c1033612cc0048113021202ec00080068013002c008806701b600340048a8d15c6057c4c6400980120c8c00580db1bae00140cd800d0146005c5a786170022019c4cf87691f02) (ReplayFast.packedGroup 1 0x3a000c01385ed0016003c00080050a42145462640018002003c00881aa800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30816 : (runProg 6 (evenMask 217) (s30816,get4 s30816 0) p30816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h80 h84 h93 h99 h100 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s30816 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4199 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z5208 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,(R Z5618 u107 107),Z1757,Z1757⟩,⟨(R (R Z2740 u54 54) u61 61),Z6672,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z287,Z4531,Z287,Z287⟩,⟨Z1047,Z5317,Z1047,Z1047⟩,⟨Z1977,(R (R Z5815 u107 107) u127 127),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6997 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z456,(R Z4812 u127 127),Z456,Z456⟩,⟨(R u84 Z1221 84),Z5410,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2214 u35 35),Z6012,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3422,(R Z7588 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z615,Z4945,Z615,Z615⟩,⟨(R u84 Z1440 84),(R Z5511 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2425,Z6354,Z2425,Z2425⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4252 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z888 u20 20),(R (R Z5234 u93 93) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1833 36),(R Z5643 u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2839,(R Z6754 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z316 7),Z4667,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,(R Z5337 u93 93),Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z5841,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,(R Z7129 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z485,Z4851,Z485,Z485⟩,⟨(R u121 Z1277 121),(R (R Z5427 u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2257 36),Z6058,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3491,Z7657,Z3491,Z3491⟩⟩,⟨⟨(R u80 Z679 80),(R Z4973 u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1554,(R Z5544 u93 93),Z1554,Z1554⟩,⟨(R u80 Z2487 80),Z6430,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4316 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,Z5262,Z917,Z917⟩,⟨Z1899,(R Z5742 u127 127),Z1899,Z1899⟩,⟨Z2907,Z6852,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z338 7),Z4736,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),Z5368,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u100 100),(R Z5864 u117 117),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7235,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z540 u67 67),Z4878,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1372,(R Z5463 u127 127),Z1372,Z1372⟩,⟨Z2310,(R Z6132 u28 28),Z2310,Z2310⟩,⟨Z3564,(R Z7743 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5019,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5563 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2560,Z6500,Z2560,Z2560⟩,Z3863⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4396 u93 93),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1002 84),Z5300,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5784 u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6893,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4786,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1184,(R Z5388 u107 107),Z1184,Z1184⟩,⟨(R (R Z2162 u46 46) u58 58),Z5974,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3351,(R Z7357 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z582,Z4927,Z582,Z582⟩,⟨Z1424,(R Z5493 u127 127),Z1424,Z1424⟩,⟨(R u126 Z2388 126),Z6216,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3674,Z7790,Z3674,Z3674⟩⟩,⟨⟨(R u80 Z796 80),(R Z5055 u127 127),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5580 u93 93) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2657,(R Z6560 u28 28),Z2657,Z2657⟩,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4216,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z5218 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u100 100),(R (R Z5624 u107 107) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2809 126),Z6688,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z293,(R Z4552 u127 127),Z293,Z293⟩,⟨(R (R Z1073 u93 93) u117 117),Z5324,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z5821,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z7011,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z469,(R Z4820 u93 93),Z469,Z469⟩,⟨(R u84 Z1225 84),(R (R Z5414 u117 117) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2245,Z6020,Z2245,Z2245⟩,⟨Z3428,(R Z7593 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z625,Z4949,Z625,Z625⟩,⟨Z1461,(R Z5515 u93 93),Z1461,Z1461⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6364 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3756⟩⟩,⟨⟨⟨Z35,Z4263,Z35,Z35⟩,⟨Z897,Z5239,Z897,Z897⟩,⟨(R u52 (R u36 Z1838 36) 52),(R Z5648 u117 117),(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨Z2858,Z6771,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z321 71),Z4683,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1123 u94 94),Z5342,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2042 36),(R Z5852 u127 127),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7136 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z489,Z4862,Z489,Z489⟩,⟨Z1316,Z5433,Z1316,Z1316⟩,⟨Z2261,Z6080,Z2261,Z2261⟩,⟨Z3503,Z7699,Z3503,Z3503⟩⟩,⟨⟨(R u80 Z689 80),Z4981,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1564,(R Z5548 u93 93),Z1564,Z1564⟩,⟨(R u80 Z2495 80),Z6450,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4355 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),(R Z5267 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1921 u117 117),(R Z5751 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6860,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4748,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R Z5373 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R Z5868 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,(R Z7254 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z4883,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1377,(R Z5474 u107 107),Z1377,Z1377⟩,⟨(R (R Z2319 u46 46) u61 61),Z6152,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3579,(R Z7755 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z745 71),Z5036,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u30 Z1608 30),(R Z5567 u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2607 u116 116),Z6516,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4404 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1010 84),Z5304,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1957,(R Z5790 u107 107),Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z6898,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4791,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1202,(R Z5396 u127 127),Z1202,Z1202⟩,⟨Z2175,Z5982,Z2175,Z2175⟩,⟨Z3372,Z7367,Z3372,Z3372⟩⟩,⟨⟨Z586,Z4931,Z586,Z586⟩,⟨(R u84 Z1428 84),Z5497,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2394 126),Z6244,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3707,Z7804,Z3707,Z3707⟩⟩,⟨⟨(R u80 Z800 80),Z5195,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1704 65),(R Z5584 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2667 52),Z6584,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4231,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R Z5226 u93 93) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),Z5632,(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107)⟩,⟨(R u126 Z2816 126),Z6700,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z297,(R Z4603 u107 107),Z297,Z297⟩,⟨Z1077,(R Z5329 u93 93),Z1077,Z1077⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5831 u127 127),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z3031 57),Z7037,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z476,(R Z4824 u93 93),Z476,Z476⟩,⟨Z1232,(R Z5418 u93 93),Z1232,Z1232⟩,⟨Z2249,Z6032,Z2249,Z2249⟩,⟨Z3443,Z7608,Z3443,Z3443⟩⟩,⟨⟨(R Z646 u93 93),Z4956,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5519 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2454,Z6384,Z2454,Z2454⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4283,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z903 84),(R Z5243 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1879,(R Z5652 u127 127),Z1879,Z1879⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6840 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4707 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1128 u94 94),Z5346,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2059,(R Z5856 u127 127),Z2059,Z2059⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7148,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z493,(R Z4867 u127 127),Z493,Z493⟩,⟨(R Z1337 u94 94),Z5437,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2284,Z6100,Z2284,Z2284⟩,⟨Z3519,Z7723,Z3519,Z3519⟩⟩,⟨⟨Z705,Z4989,Z705,Z705⟩,⟨Z1577,(R (R Z5552 u93 93) u107 107),Z1577,Z1577⟩,⟨(R u57 Z2509 57),Z6460,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4371 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z950 84),(R Z5279 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1925,(R Z5759 u107 107),Z1925,Z1925⟩,⟨(R (R Z2930 u116 116) u128 128),Z6884,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4770 u93 93),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1167 71),(R Z5378 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R Z5872 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3324,Z7266,Z3324,Z3324⟩⟩,⟨⟨Z555,Z4892,Z555,Z555⟩,⟨Z1389,Z5481,Z1389,Z1389⟩,⟨Z2345,Z6180,Z2345,Z2345⟩,⟨Z3610,(R Z7763 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z751 71),Z5042,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u80 Z1649 80),(R Z5572 u93 93),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2612 u116 116),Z6532,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4412 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5308 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1966,(R Z5796 u107 107),Z1966,Z1966⟩,⟨(R u121 Z2960 121),Z6912,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4795 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u20 20),Z5400,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2185,(R Z5990 u28 28),Z2185,Z2185⟩,⟨Z3378,Z7513,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z590 80),Z4935,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1432,(R Z5502 u127 127),Z1432,Z1432⟩,⟨Z2404,Z6260,Z2404,Z2404⟩,⟨Z3713,Z7845,Z3713,Z3713⟩⟩,⟨⟨(R u80 Z805 80),Z5200,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u36 Z1724 36),(R Z5607 u127 127),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6608,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4239 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R Z5230 u93 93),Z864,Z864⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),Z5638,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨Z2826,Z6723,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z305 7),(R Z4636 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,(R Z5333 u93 93),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z5836 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),Z7084,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z481,Z4832,Z481,Z481⟩,⟨(R u121 Z1265 121),(R Z5423 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2253 36),Z6048,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3449,(R Z7648 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z652,(R Z4966 u93 93),Z652,Z652⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5538 u93 93) u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6410 u28 28),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4303,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,Z5258,Z908,Z908⟩,⟨Z1894,Z5725,Z1894,Z1894⟩,⟨(R u52 Z2884 52),(R Z6845 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4719 u117 117) u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1137 7),Z5350,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,Z5860,Z2076,Z2076⟩,⟨(R u126 Z3205 126),Z7179,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z519,(R Z4874 u107 107),Z519,Z519⟩,⟨Z1341,(R Z5442 u127 127),Z1341,Z1341⟩,⟨(R (R Z2292 u100 100) u107 107),Z6124,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3545,(R Z7737 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),(R Z5012 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1585,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1585,Z1585⟩,⟨(R u121 Z2541 121),Z6480,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3858⟩⟩,⟨⟨⟨Z141,(R (R Z4387 u93 93) u107 107),Z141,Z141⟩,⟨(R u84 Z997 84),(R Z5291 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5777,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6889,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4782,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1174 71),(R Z5384 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,Z5960,Z2151,Z2151⟩,⟨Z3333,Z7287,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z577 80),Z4921,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1393,(R Z5487 u127 127),Z1393,Z1393⟩,⟨(R u126 Z2380 126),(R Z6194 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3663,Z7772,Z3663,Z3663⟩⟩,⟨⟨(R u80 Z790 80),Z5048,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5576 u93 93) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u99 Z2651 99),(R Z6550 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3984⟩⟩,⟨⟨⟨Z267,Z4451,Z267,Z267⟩,⟨Z1023,(R Z5312 u127 127),Z1023,Z1023⟩,⟨Z1973,(R Z5805 u107 107),Z1973,Z1973⟩,⟨(R u121 Z2964 121),Z6983,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z443,(R Z4799 u93 93),Z443,Z443⟩,⟨(R u84 Z1213 84),Z5406,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2196,Z6000,Z2196,Z2196⟩,⟨Z3386,Z7534,Z3386,Z3386⟩⟩,⟨⟨Z599,Z4941,Z599,Z599⟩,⟨Z1436,Z5506,Z1436,Z1436⟩,⟨Z2415,Z6280,Z2415,Z2415⟩,Z3719⟩,⟨⟨(R u80 Z809 80),(R Z5204 u117 117),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1744,Z5614,Z1744,Z1744⟩,⟨(R u52 (R u36 Z2680 36) 52),Z6628,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4200 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z5211,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R Z5619 u107 107),Z1758,Z1758⟩,⟨(R (R Z2741 u54 54) u61 61),Z6674,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z288,Z4535,Z288,Z288⟩,⟨Z1049,(R Z5318 u107 107),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R (R Z5816 u107 107) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,Z7001,Z3018,Z3018⟩⟩,⟨⟨Z459,(R Z4813 u93 93),Z459,Z459⟩,⟨Z1222,(R Z5411 u127 127),Z1222,Z1222⟩,⟨Z2242,Z6014,Z2242,Z2242⟩,⟨Z3424,(R Z7589 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z620,Z4946,Z620,Z620⟩,⟨Z1443,(R (R Z5512 u93 93) u107 107),Z1443,Z1443⟩,⟨Z2431,Z6356,Z2431,Z2431⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4255,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z891 84),Z5236,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5644,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2848,Z6755,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z317 7),Z4668,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R Z5338 u93 93),Z1114,Z1114⟩,⟨Z2030,Z5844,Z2030,Z2030⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7132 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z486,Z4853,Z486,Z486⟩,⟨(R Z1282 u93 93),(R Z5429 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2258,Z6060,Z2258,Z2258⟩,⟨Z3498,Z7682,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4975 u93 93) u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1556,(R Z5545 u93 93),Z1556,Z1556⟩,⟨(R u80 Z2489 80),Z6432,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4328,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),Z5263,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1902,Z5744,Z1902,Z1902⟩,⟨Z2908,Z6857,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z340 7),(R Z4737 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),Z5370,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2082 u100 100),(R (R Z5865 u117 117) u127 127),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7248 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R Z4879 u117 117),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨Z1373,Z5467,Z1373,Z1373⟩,⟨Z2313,Z6136,Z2313,Z2313⟩,⟨Z3570,(R Z7744 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5020 u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1604 u127 127),(R Z5564 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u52 Z2576 52),Z6504,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3864⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4399 u93 93),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1004 84),Z5301,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1951,Z5786,Z1951,Z1951⟩,⟨(R u121 Z2953 121),Z6895,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4788,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1196,(R (R Z5389 u107 107) u127 127),Z1196,Z1196⟩,⟨Z2164,Z5976,Z2164,Z2164⟩,⟨Z3352,(R Z7358 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z583 80),(R Z4928 u107 107),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u84 Z1425 84),Z5494,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2390 126),Z6224,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3675,Z7791,Z3675,Z3675⟩⟩,⟨⟨(R u80 Z797 80),(R Z5056 u127 127),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5581 u93 93) u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u99 Z2658 99),(R Z6568 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4220 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z5221 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1762 u100 100),Z5626,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2812 126),Z6690,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z294,(R Z4555 u107 107),Z294,Z294⟩,⟨(R (R Z1074 u93 93) u117 117),Z5325,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),Z5826,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z7012,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z470,(R Z4821 u93 93),Z470,Z470⟩,⟨(R u84 Z1226 84),Z5415,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2246,Z6026,Z2246,Z2246⟩,⟨Z3433,(R Z7594 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z626,Z4950,Z626,Z626⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5516 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2451 u127 127),Z6368,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4271,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z899,Z5240,Z899,Z899⟩,⟨Z1871,(R (R Z5649 u117 117) u127 127),Z1871,Z1871⟩,⟨(R (R Z2872 u117 117) u127 127),Z6774,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4695 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u94 94),(R Z5343 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2044,(R Z5853 u117 117),Z2044,Z2044⟩,⟨(R Z3120 u128 128),Z7140,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z490,Z4863,Z490,Z490⟩,⟨Z1322,(R Z5434 u107 107),Z1322,Z1322⟩,⟨(R u36 Z2262 36),Z6082,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3505,Z7700,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z691 80),Z4984,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1566,(R Z5549 u93 93),Z1566,Z1566⟩,⟨(R u80 Z2498 80),Z6452,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4356 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,Z5271,Z943,Z943⟩,⟨(R Z1922 u117 117),(R Z5754 u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6869,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4749,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1161 71),Z5375,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R Z5869 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3320,(R Z7256 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z546,Z4887,Z546,Z546⟩,⟨Z1384,(R Z5475 u107 107),Z1384,Z1384⟩,⟨(R (R Z2320 u46 46) u61 61),Z6160,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3606,(R Z7759 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z746 71),Z5037,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,(R (R Z5568 u93 93) u117 117),Z1637,Z1637⟩,⟨(R Z2608 u116 116),Z6518,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4405 u93 93) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1013 84),Z5305,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1961,(R (R Z5792 u107 107) u117 117),Z1961,Z1961⟩,⟨(R u121 Z2957 121),Z6900,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4792,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),Z5397,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2177,Z5984,Z2177,Z2177⟩,⟨Z3373,Z7372,Z3373,Z3373⟩⟩,⟨⟨Z587,Z4932,Z587,Z587⟩,⟨(R u84 Z1429 84),(R Z5498 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2401,Z6248,Z2401,Z2401⟩,⟨Z3708,Z7808,Z3708,Z3708⟩⟩,⟨⟨(R u80 Z801 80),Z5197,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1712,(R (R Z5585 u93 93) u127 127),Z1712,Z1712⟩,⟨(R u52 Z2668 52),Z6588,(R u52 Z2668 52),(R u52 Z2668 52)⟩,(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4232,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z5227 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),Z5633,(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R u126 Z2818 126),Z6708,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z298,(R (R Z4619 u107 107) u127 127),Z298,Z298⟩,⟨(R u30 Z1078 30),(R Z5330 u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2012 71),(R Z5832 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),(R Z7043 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z478,(R (R Z4825 u93 93) u127 127),Z478,Z478⟩,⟨(R u57 Z1239 57),(R Z5420 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2250 36),Z6036,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3445,Z7627,Z3445,Z3445⟩⟩,⟨⟨(R Z649 u93 93),Z4963,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5520 u93 93) u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2459,Z6400,Z2459,Z2459⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4291,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z904 84),Z5244,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1885,Z5714,Z1885,Z1885⟩,⟨(R Z2876 u127 127),(R Z6842 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4709 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,Z5347,Z1129,Z1129⟩,⟨Z2064,(R Z5857 u117 117),Z2064,Z2064⟩,⟨(R u126 Z3197 126),Z7158,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z503,(R Z4868 u107 107),Z503,Z503⟩,⟨Z1338,Z5438,Z1338,Z1338⟩,⟨Z2287,Z6108,Z2287,Z2287⟩,⟨Z3521,Z7729,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),(R Z4990 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1578,(R (R Z5554 u93 93) u107 107),Z1578,Z1578⟩,⟨(R u57 Z2512 57),Z6464,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4380 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),(R Z5280 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1928,Z5771,Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z6885,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4773,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),Z5379,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z5954,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,Z7267,Z3325,Z3325⟩⟩,⟨⟨Z561,(R Z4893 u127 127),Z561,Z561⟩,⟨Z1390,Z5482,Z1390,Z1390⟩,⟨Z2346,Z6184,Z2346,Z2346⟩,⟨Z3613,(R Z7765 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u80 Z785 80),Z5044,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5573 u93 93) u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2613,(R Z6536 u28 28),Z2613,Z2613⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4415 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5309 u117 117) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1968,(R Z5799 u107 107),Z1968,Z1968⟩,⟨(R u121 Z2961 121),Z6950,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4796,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1208 u20 20),Z5401,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2186,(R Z5992 u28 28),Z2186,Z2186⟩,⟨Z3382,(R Z7526 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z591 80),Z4937,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1433,(R Z5503 u117 117),Z1433,Z1433⟩,⟨Z2407,Z6264,Z2407,Z2407⟩,Z3715⟩,⟨⟨(R u80 Z806 80),Z5201,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u36 Z1726 36),(R Z5608 u107 107),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6610,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4240 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,(R (R Z5231 u93 93) u117 117),Z882,Z882⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5639 u117 117),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2827,Z6725,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z308 7),Z4644,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1103,(R Z5334 u93 93),Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R Z5837 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R Z7097 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z482,Z4836,Z482,Z482⟩,⟨(R u121 Z1270 121),(R Z5424 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,Z6052,Z2254,Z2254⟩,⟨Z3458,Z7652,Z3458,Z3458⟩⟩,⟨⟨Z657,(R Z4969 u93 93),Z657,Z657⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5539 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6412 u28 28),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4304,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,(R Z5259 u107 107),Z909,Z909⟩,⟨Z1895,(R Z5731 u127 127),Z1895,Z1895⟩,⟨(R u52 Z2885 52),Z6848,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z334,(R (R Z4720 u117 117) u127 127),Z334,Z334⟩,⟨(R u7 Z1139 7),(R Z5351 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u100 100),(R Z5861 u127 127),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u126 Z3207 126),Z7185,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z520,(R (R Z4875 u107 107) u127 127),Z520,Z520⟩,⟨Z1358,Z5456,Z1358,Z1358⟩,⟨(R (R Z2293 u100 100) u107 107),Z6126,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3546,(R Z7738 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),Z5015,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1600 u93 93),(R Z5559 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2542 121),Z6484,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3859⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4388 u93 93) u107 107),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u84 Z998 84),Z5292,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1946 u46 46),(R Z5778 u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2949 121),Z6890,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4783 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R Z5385 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5962,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3337,(R Z7322 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z578 80),(R Z4923 u93 93),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1421,Z5488,Z1421,Z1421⟩,⟨(R u126 Z2382 126),(R Z6196 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3670,Z7782,Z3670,Z3670⟩⟩,⟨⟨(R u80 Z791 80),Z5049,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u65 Z1692 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,(R Z6552 u28 28),Z2652,Z2652⟩,Z3988⟩⟩,⟨⟨⟨Z268,(R Z4455 u117 117),Z268,Z268⟩,⟨Z1032,(R Z5313 u93 93),Z1032,Z1032⟩,⟨Z1974,(R (R Z5806 u107 107) u127 127),Z1974,Z1974⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6993 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z452,Z4800,Z452,Z452⟩,⟨(R u84 Z1215 84),(R Z5407 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2210 u35 35),Z6006,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3388,(R Z7568 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z602,Z4942,Z602,Z602⟩,⟨(R u84 Z1437 84),(R Z5507 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2417,Z6284,Z2417,Z2417⟩,Z3722⟩,⟨⟨(R u80 Z810 80),Z5205,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1746,Z5615,Z1746,Z1746⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6656,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4211,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z5214,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1759 u100 100),(R Z5622 u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6680,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z290,Z4543,Z290,Z290⟩,⟨(R Z1070 u93 93),Z5321,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1986 7),Z5817,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),Z7003,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z465,(R Z4816 u93 93),Z465,Z465⟩,⟨Z1223,(R Z5412 u117 117),Z1223,Z1223⟩,⟨Z2243,Z6016,Z2243,Z2243⟩,⟨Z3425,(R Z7591 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z621,Z4947,Z621,Z621⟩,⟨(R u30 Z1450 30),(R Z5513 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6358,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4259 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z892 84),Z5237,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u52 (R u36 Z1835 36) 52),(R Z5646 u127 127),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨Z2850,(R Z6769 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z318 71),(R Z4672 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,(R (R Z5339 u93 93) u127 127),Z1118,Z1118⟩,⟨(R u36 Z2031 36),Z5850,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3107,(R Z7133 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z487,(R Z4859 u107 107),Z487,Z487⟩,⟨Z1288,(R (R Z5430 u93 93) u127 127),Z1288,Z1288⟩,⟨(R u36 Z2259 36),(R Z6064 u28 28),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3500,(R Z7692 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u80 Z682 80),(R Z4976 u93 93),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1557,(R Z5546 u93 93),Z1557,Z1557⟩,⟨Z2491,Z6440,Z2491,Z2491⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4340,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),Z5265,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1919,(R Z5748 u117 117),Z1919,Z1919⟩,⟨Z2914,Z6858,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z341 7),Z4738,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),Z5371,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z5866,Z2083,Z2083⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7252 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z543 u67 67) u107 107),Z4880,(R (R Z543 u67 67) u107 107),(R (R Z543 u67 67) u107 107)⟩,⟨Z1374,Z5470,Z1374,Z1374⟩,⟨(R (R Z2316 u46 46) u61 61),Z6138,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3572,(R Z7745 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5026 u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5565 u93 93) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6512,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z4400 u93 93),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u84 Z1007 84),(R Z5302 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1954,(R Z5787 u127 127),Z1954,Z1954⟩,⟨(R u121 Z2954 121),Z6896,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4789,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,(R Z5393 u117 117),Z1197,Z1197⟩,⟨Z2166,Z5978,Z2166,Z2166⟩,⟨Z3353,(R Z7359 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z584 80),Z4929,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1426,(R Z5495 u117 117),Z1426,Z1426⟩,⟨(R u126 Z2391 126),Z6232,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3677,Z7793,Z3677,Z3677⟩⟩,⟨⟨(R u80 Z798 80),Z5193,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5582 u93 93) u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2659 99),Z6572,(R u99 Z2659 99),(R u99 Z2659 99)⟩,(R Z4048 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4224,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z5222 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u100 100),(R Z5628 u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2813 126),Z6692,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z295,Z4571,Z295,Z295⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5326 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),(R Z5828 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),Z7013,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z472,(R (R Z4822 u93 93) u117 117),Z472,Z472⟩,⟨(R u84 Z1227 84),(R Z5416 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u36 Z2247 36),Z6028,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3439,Z7597,Z3439,Z3439⟩⟩,⟨⟨Z629,(R Z4951 u127 127),Z629,Z629⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5517 u93 93) u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6380,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4275,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z901 84),Z5241,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1873,Z5650,Z1873,Z1873⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6808 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4699,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1126 u94 94),Z5344,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u36 Z2047 36),Z5854,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z3121 u116 116),Z7146,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z491,Z4865,Z491,Z491⟩,⟨Z1328,Z5435,Z1328,Z1328⟩,⟨Z2280,Z6084,Z2280,Z2280⟩,⟨Z3506,Z7702,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z693 80),Z4985,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1569,(R (R Z5550 u93 93) u127 127),Z1569,Z1569⟩,⟨(R Z2501 u128 128),(R Z6454 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4364,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z945 84),Z5275,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1923 u117 117),(R Z5755 u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2928 u128 128),Z6874,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4750 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),Z5376,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),(R (R Z5870 u117 117) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,Z7260,Z3321,Z3321⟩⟩,⟨⟨Z548,(R Z4888 u127 127),Z548,Z548⟩,⟨Z1385,(R Z5479 u107 107),Z1385,Z1385⟩,⟨Z2342,Z6168,Z2342,Z2342⟩,⟨Z3608,(R Z7760 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z748 71),Z5039,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u80 Z1638 80),(R Z5570 u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2610 u116 116),Z6520,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4407 u93 93) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5306 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1962,(R Z5793 u107 107),Z1962,Z1962⟩,⟨(R u121 Z2958 121),Z6909,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4793,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),Z5398,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2180,Z5986,Z2180,Z2180⟩,⟨Z3375,Z7392,Z3375,Z3375⟩⟩,⟨⟨Z588,(R Z4933 u117 117),Z588,Z588⟩,⟨Z1430,(R Z5499 u117 117),Z1430,Z1430⟩,⟨Z2402,Z6252,Z2402,Z2402⟩,⟨Z3710,Z7809,Z3710,Z3710⟩⟩,⟨⟨(R u80 Z803 80),Z5198,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1720,(R (R Z5586 u93 93) u127 127),Z1720,Z1720⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6592,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4235,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z5228 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),Z5636,(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107)⟩,⟨(R Z2821 u117 117),Z6713,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z302 7),Z4624,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1079,(R (R Z5331 u93 93) u107 107),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R (R Z5834 u117 117) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),Z7047,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z479,Z4828,Z479,Z479⟩,⟨(R u57 Z1242 57),(R Z5421 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2251 36),Z6040,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3446,Z7634,Z3446,Z3446⟩⟩,⟨⟨(R Z650 u93 93),Z4964,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5534 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6404,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4295,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),Z5245,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1888,Z5715,Z1888,Z1888⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6843 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4711 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z5348 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2070,(R Z5858 u117 117),Z2070,Z2070⟩,⟨(R u126 Z3198 126),Z7163,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z514,(R Z4869 u107 107),Z514,Z514⟩,⟨(R Z1339 u94 94),(R Z5439 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6114,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3522,(R Z7733 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z719 7),Z5005,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1579,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1579,Z1579⟩,⟨(R u57 Z2518 57),Z6472,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4383 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z5286,Z958,Z958⟩,⟨Z1931,Z5772,Z1931,Z1931⟩,⟨(R u57 Z2945 57),Z6887,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4774,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),Z5380,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z5956,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,Z7278,Z3326,Z3326⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4895,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1391,Z5483,Z1391,Z1391⟩,⟨Z2347,Z6188,Z2347,Z2347⟩,⟨Z3620,(R Z7767 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u80 Z787 80),Z5045,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1659,(R Z5574 u93 93),Z1659,Z1659⟩,⟨(R u52 Z2614 52),(R Z6538 u28 28),(R u52 Z2614 52),(R u52 Z2614 52)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5310,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1971,(R Z5800 u107 107),Z1971,Z1971⟩,⟨(R u121 Z2962 121),(R Z6961 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,Z4797,Z436,Z436⟩,⟨(R u84 Z1209 84),Z5403,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2187,Z5996,Z2187,Z2187⟩,⟨Z3384,(R Z7527 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z592,(R Z4938 u93 93),Z592,Z592⟩,⟨(R u84 Z1434 84),(R Z5504 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2412,Z6272,Z2412,Z2412⟩,Z3716⟩,⟨⟨(R u80 Z807 80),Z5202,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1729,Z5610,Z1729,Z1729⟩,⟨(R u52 Z2677 52),Z6614,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4243,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z885 u20 20),(R Z5232 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1831 36),Z5640,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2830,Z6726,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z314 7),(R Z4648 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R Z5335 u93 93),Z1105,Z1105⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5838,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z3059 121),Z7107,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z483,(R Z4837 u127 127),Z483,Z483⟩,⟨(R u121 Z1271 121),(R Z5425 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2255,Z6054,Z2255,Z2255⟩,⟨Z3488,Z7654,Z3488,Z3488⟩⟩,⟨⟨(R u30 Z658 30),(R Z4971 u93 93),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5540 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u80 Z2484 80),Z6416,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4307,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z910,Z5260,Z910,Z910⟩,⟨Z1897,Z5736,Z1897,Z1897⟩,⟨Z2888,Z6850,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z335 7),Z4734,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z5363,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2078 u100 100),(R Z5862 u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7217 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z522,Z4876,Z522,Z522⟩,⟨(R Z1364 u28 28),Z5458,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2294 u100 100),Z6128,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3547,(R Z7740 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z725 7),Z5016,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5560 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 Z2547 121),Z6492,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3860⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4391 u93 93),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z999 84),Z5298,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5780,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2950 121),(R Z6891 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z387,Z4784,Z387,Z387⟩,⟨Z1177,(R (R Z5386 u107 107) u117 117),Z1177,Z1177⟩,⟨(R (R Z2159 u46 46) u58 58),Z5964,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3339,Z7344,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z579 80),Z4924,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u84 Z1422 84),(R Z5490 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2384 126),Z6200,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3671,Z7787,Z3671,Z3671⟩⟩,⟨⟨(R u80 Z794 80),(R Z5052 u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1694 65),(R Z5578 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u99 Z2655 99),(R Z6554 u28 28),(R u99 Z2655 99),(R u99 Z2655 99)⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨Z269,(R Z4456 u117 117),Z269,Z269⟩,⟨Z1044,Z5314,Z1044,Z1044⟩,⟨Z1975,(R Z5808 u107 107),Z1975,Z1975⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6995 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z453,Z4803,Z453,Z453⟩,⟨Z1217,(R Z5408 u117 117),Z1217,Z1217⟩,⟨Z2212,Z6008,Z2212,Z2212⟩,⟨Z3390,Z7572,Z3390,Z3390⟩⟩,⟨⟨Z606,(R Z4943 u107 107),Z606,Z606⟩,⟨(R u84 Z1438 84),(R Z5508 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2418,Z6292,Z2418,Z2418⟩,Z3733⟩,⟨⟨Z811,Z5206,Z811,Z811⟩,⟨Z1755,(R Z5616 u127 127),Z1755,Z1755⟩,⟨(R u52 (R Z2688 u20 20) 52),Z6660,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4212,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z843 65),Z5216,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u100 100),(R Z5623 u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6686,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z292,Z4548,Z292,Z292⟩,⟨(R Z1072 u117 117),(R Z5323 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),Z5820,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),Z7004,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z467,(R Z4819 u93 93),Z467,Z467⟩,⟨Z1224,(R Z5413 u117 117),Z1224,Z1224⟩,⟨(R u36 Z2244 36),Z6018,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3427,(R Z7592 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z623,(R Z4948 u117 117),Z623,Z623⟩,⟨(R u30 Z1455 30),(R Z5514 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2449 u107 107),Z6360,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3754⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4260 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z894 84),(R Z5238 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z5647 u117 117),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2857,Z6770,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z320 71),Z4675,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,Z5341,Z1121,Z1121⟩,⟨(R u36 Z2041 36),(R Z5851 u127 127),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7134 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z488,Z4861,Z488,Z488⟩,⟨(R (R Z1312 u28 28) u58 58),Z5432,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u36 Z2260 36),Z6068,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3501,(R Z7693 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z683,(R Z4977 u93 93),Z683,Z683⟩,⟨Z1560,(R (R Z5547 u93 93) u117 117),Z1560,Z1560⟩,⟨(R u80 Z2493 80),Z6448,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4351,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),Z5266,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1920 u117 117),Z5750,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2920,Z6859,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z344 7),Z4746,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R Z5372 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z5867 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,(R Z7253 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z544 u67 67) u107 107),(R Z4882 u127 127),(R (R Z544 u67 67) u107 107),(R (R Z544 u67 67) u107 107)⟩,⟨Z1375,(R Z5472 u127 127),Z1375,Z1375⟩,⟨(R (R Z2318 u46 46) u61 61),Z6148,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3575,(R Z7754 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z742 71),(R Z5027 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,(R Z5566 u93 93),Z1606,Z1606⟩,⟨Z2596,Z6514,Z2596,Z2596⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4403 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5303 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1956,(R Z5789 u107 107),Z1956,Z1956⟩,⟨(R u121 Z2955 121),Z6897,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4790 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1198,Z5395,Z1198,Z1198⟩,⟨Z2171,Z5980,Z2171,Z2171⟩,⟨Z3357,Z7365,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z585 80),Z4930,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1427,Z5496,Z1427,Z1427⟩,⟨(R u126 Z2393 126),Z6240,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3689,Z7803,Z3689,Z3689⟩⟩,⟨⟨(R u80 Z799 80),(R Z5194 u93 93),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u65 Z1703 65),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u116 116),Z6580,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4228,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z5224 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1803 99),(R Z5631 u127 127),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u126 Z2815 126),Z6698,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z296,Z4584,Z296,Z296⟩,⟨Z1076,(R Z5327 u93 93),Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z5829,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3030 57),Z7031,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z473,(R Z4823 u93 93),Z473,Z473⟩,⟨Z1228,(R Z5417 u127 127),Z1228,Z1228⟩,⟨Z2248,Z6030,Z2248,Z2248⟩,⟨Z3441,Z7600,Z3441,Z3441⟩⟩,⟨⟨Z632,Z4953,Z632,Z632⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5518 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6382,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4279 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z902 84),Z5242,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1876,(R Z5651 u127 127),Z1876,Z1876⟩,⟨(R Z2874 u117 117),(R Z6839 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z325 71),Z4703,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1127 u94 94),Z5345,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2054,Z5855,Z2054,Z2054⟩,⟨(R (R Z3123 u116 116) u128 128),Z7147,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z492,Z4866,Z492,Z492⟩,⟨(R Z1336 u94 94),Z5436,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2281,Z6092,Z2281,Z2281⟩,⟨Z3517,Z7708,Z3517,Z3517⟩⟩,⟨⟨(R Z703 u94 94),(R Z4987 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1574,(R (R Z5551 u93 93) u107 107),Z1574,Z1574⟩,⟨Z2507,(R Z6456 u28 28),Z2507,Z2507⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4367 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z948 84),(R Z5278 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1924,(R Z5758 u107 107),Z1924,Z1924⟩,⟨(R (R Z2929 u116 116) u128 128),Z6875,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4768,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),Z5377,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3322,Z7262,Z3322,Z3322⟩⟩,⟨⟨Z550,Z4891,Z550,Z550⟩,⟨Z1388,(R (R Z5480 u107 107) u127 127),Z1388,Z1388⟩,⟨Z2344,Z6172,Z2344,Z2344⟩,⟨Z3609,(R Z7762 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z749 71),Z5040,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u80 Z1640 80),(R (R Z5571 u93 93) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2611,Z6524,Z2611,Z2611⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4408 u93 93) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5307 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1963,(R Z5794 u107 107),Z1963,Z1963⟩,⟨(R u121 Z2959 121),Z6911,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4794,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1206,(R Z5399 u117 117),Z1206,Z1206⟩,⟨Z2183,Z5988,Z2183,Z2183⟩,⟨Z3376,Z7503,Z3376,Z3376⟩⟩,⟨⟨(R u80 Z589 80),Z4934,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u84 Z1431 84),Z5500,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2403,(R Z6256 u28 28),Z2403,Z2403⟩,⟨Z3712,Z7837,Z3712,Z3712⟩⟩,⟨⟨(R u80 Z804 80),(R Z5199 u107 107),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u36 Z1723 36),Z5602,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u52 Z2671 52),Z6600,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4236,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R Z5229 u93 93),Z859,Z859⟩,⟨(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),(R Z5637 u127 127),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107)⟩,⟨Z2825,Z6722,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),Z4631,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R Z5332 u93 93),Z1082,Z1082⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5835,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3034 57),Z7083,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z480,(R Z4829 u107 107),Z480,Z480⟩,⟨(R u57 Z1248 57),(R (R Z5422 u93 93) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2252,Z6046,Z2252,Z2252⟩,⟨Z3447,(R Z7647 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z651 u93 93),(R Z4965 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5535 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6408,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4299 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),(R Z5246 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1893,(R Z5717 u107 107),Z1893,Z1893⟩,⟨Z2878,(R Z6844 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z332 71),(R Z4716 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z5349,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2072,(R (R Z5859 u117 117) u127 127),Z2072,Z2072⟩,⟨(R u126 Z3204 126),(R Z7178 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z515,(R Z4870 u107 107),Z515,Z515⟩,⟨(R Z1340 u94 94),Z5441,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2290 u100 100) u107 107),Z6120,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3524,(R Z7736 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),Z5010,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1584,(R (R Z5557 u93 93) u107 107),Z1584,Z1584⟩,⟨(R u121 Z2535 121),Z6476,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4384 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z969 u67 67),Z5290,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1937,Z5776,Z1937,Z1937⟩,⟨(R u57 Z2947 57),Z6888,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4776,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1172 71),(R Z5381 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z5958,Z2136,Z2136⟩,⟨Z3331,Z7283,Z3331,Z3331⟩⟩,⟨⟨(R u80 Z573 80),Z4901,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1392,(R Z5484 u117 117),Z1392,Z1392⟩,⟨(R u126 Z2377 126),Z6192,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3661,Z7771,Z3661,Z3661⟩⟩,⟨⟨(R u80 Z788 80),(R Z5046 u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u1 Z1666 1),(R Z5575 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2620 52),(R Z6548 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3975⟩⟩,⟨⟨⟨Z247,(R (R Z4420 u93 93) u127 127),Z247,Z247⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5311 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1972,(R Z5804 u107 107),Z1972,Z1972⟩,⟨(R u121 Z2963 121),Z6973,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R Z4798 u127 127),Z440,Z440⟩,⟨Z1212,Z5405,Z1212,Z1212⟩,⟨Z2188,Z5998,Z2188,Z2188⟩,⟨Z3385,Z7531,Z3385,Z3385⟩⟩,⟨⟨Z596,Z4939,Z596,Z596⟩,⟨(R u84 Z1435 84),(R (R Z5505 u117 117) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2413,Z6276,Z2413,Z2413⟩,Z3718⟩,⟨⟨(R u80 Z808 80),Z5203,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1743,Z5611,Z1743,Z1743⟩,⟨(R u52 (R u36 Z2678 36) 52),Z6620,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4248,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z887 u20 20),(R Z5233 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u52 (R u36 Z1832 36) 52),(R Z5642 u127 127),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨Z2836,(R Z6738 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z315 7),Z4655,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1106,(R (R Z5336 u93 93) u117 117),Z1106,Z1106⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5840,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7128 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z484,Z4849,Z484,Z484⟩,⟨(R u121 Z1276 121),(R Z5426 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2256 36),Z6056,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3489,Z7656,Z3489,Z3489⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z4972 u93 93),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1553,(R (R Z5541 u93 93) u127 127),Z1553,Z1553⟩,⟨Z2485,Z6428,Z2485,Z2485⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4308,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z915,Z5261,Z915,Z915⟩,⟨Z1898,Z5741,Z1898,Z1898⟩,⟨(R u52 Z2897 52),Z6851,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4735,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z5367,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u100 100),(R Z5863 u117 117),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3231,Z7232,Z3231,Z3231⟩⟩,⟨⟨Z525,Z4877,Z525,Z525⟩,⟨Z1370,Z5459,Z1370,Z1370⟩,⟨Z2295,(R Z6130 u28 28),Z2295,Z2295⟩,⟨Z3550,(R Z7742 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5018,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5562 u93 93) u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2548 121),(R Z6496 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3861⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4392 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1001 84),(R Z5299 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5783 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z6892,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4785 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R Z5387 u107 107),Z1182,Z1182⟩,⟨(R Z2160 u58 58),Z5968,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3341,(R Z7354 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z581,Z4926,Z581,Z581⟩,⟨Z1423,Z5491,Z1423,Z1423⟩,⟨(R u126 Z2386 126),Z6212,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3672,Z7788,Z3672,Z3672⟩⟩,⟨⟨(R u80 Z795 80),Z5054,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u65 Z1695 65),(R Z5579 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u99 Z2656 99),(R Z6556 u28 28),(R u99 Z2656 99),(R u99 Z2656 99)⟩,(R Z4015 u107 107)⟩⟩,⟨⟨⟨Z270,Z4524,Z270,Z270⟩,⟨Z1046,Z5316,Z1046,Z1046⟩,⟨Z1976,(R Z5814 u107 107),Z1976,Z1976⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6996 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z454,Z4807,Z454,Z454⟩,⟨(R u84 Z1219 84),Z5409,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2213 u35 35),Z6010,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3415,(R Z7578 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z609,Z4944,Z609,Z609⟩,⟨Z1439,(R Z5510 u93 93),Z1439,Z1439⟩,⟨Z2423,Z6352,Z2423,Z2423⟩,Z3735⟩,⟨⟨(R u1 Z814 1),(R Z5207 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R Z5617 u107 107),Z1756,Z1756⟩,⟨Z2735,Z6664,Z2735,Z2735⟩,(R Z4197 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30816 ok30816)
