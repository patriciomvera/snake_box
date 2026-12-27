import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s13709 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138002265882666) (lf 90117) (lf 90117)) (lf 4094074909) (lf 2023603) (lf 6715425585324827770924)) (node (node (lf 46732801187861) (lf 999876089398935564) (lf 46732801187861) (lf 46732801187861)) (lf 128657491853515) (lf 3391773) (lf 8486340043499488362550)) (node (lf 2214846491) (lf 9076770979996205891734) (lf 3252619) (lf 136353133035596)) (node (lf 12953428137) (lf 1013431976714764496) (lf 14630469643) (lf 138002266234954))) (node (node (node (lf 11074084997) (lf 1130517868967493702) (lf 11074084997) (lf 11074084997)) (lf 13624729795) (lf 7986667575) (lf 112161729380396)) (node (node (lf 10256777044238822162438) (lf 972862187813453850) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 5302214727) (lf 3457325) (lf 12214632502)) (node (lf 123708011454621) (lf 16711950553) (lf 85768618082315) (lf 128657088397396)) (node (lf 3557072917) (lf 7449927751) (lf 7084324429206577840156) (lf 909804098797781004))) (node (node (node (lf 614411) (lf 909801896485928968) (lf 614411) (lf 614411)) (lf 98531217821735768159698950) (lf 2056427) (lf 131952938975276)) (node (node (lf 118757994446984) (lf 891820483057057854) (lf 118757994446984) (lf 118757994446984)) (lf 1728595) (lf 3440973) (lf 12483067962)) (node (lf 810742502000967812) (lf 14832853205) (lf 819754091852234763) (lf 123159932829786)) (node (lf 135252212596886) (lf 991333) (lf 8634112140179386712092) (lf 137998776516630))) (node (node (node (lf 2214731789) (lf 7231790286609372577804) (lf 2214731789) (lf 2214731789)) (lf 5973254153) (lf 3211529) (lf 9150566944242804670516)) (node (lf 18143888236557) (lf 12544308436063486509076) (lf 3375457) (lf 119859653066816)) (node (lf 58827831877675) (lf 12913148743045081579550) (lf 12885426187) (lf 1053968763756265572)) (node (lf 1531963) (lf 15906480301) (lf 105564391079976) (lf 137999715450916)))) (node (node (node (node (lf 1597573) (lf 16845226026) (lf 1597573) (lf 1597573)) (lf 1432179870104207390) (lf 1859795) (lf 98967589650476)) (node (node (lf 117110136283283) (lf 909808493555695636) (lf 117110136283283) (lf 117110136283283)) (lf 1495239061920104460) (lf 3522845) (lf 112162400469046)) (node (lf 2080595991) (lf 5973401685) (lf 3375485) (lf 117661971955796)) (node (lf 1466419) (lf 6913040483) (lf 128649974808587) (lf 137997836599304))) (node (node (node (lf 13221601413) (lf 1130517869235929162) (lf 13221601413) (lf 13221601413)) (lf 15235375299) (lf 16577781975) (lf 9150548925446248644652)) (node (node (lf 117659959222418) (lf 972865486348337184) (lf 117659959222418) (lf 117659959222418)) (lf 7449731143) (lf 3178809) (lf 9150666024534118629430)) (node (lf 2886000675) (lf 52232909840411) (lf 864783491727163403) (lf 981902373222563926)) (node (lf 134152566751380) (lf 16510673122) (lf 7084369465202851627036) (lf 137998641741844))) (node (node (node (lf 81000833945388945089052676) (lf 972852292208803848) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 15436792007) (lf 958525) (lf 9150422829054728552500)) (node (node (lf 50031738724379) (lf 936857579513495614) (lf 50031738724379) (lf 50031738724379)) (lf 14430150867) (lf 3375445) (lf 9150666026733141884986)) (node (lf 10847144912192706764806) (lf 15101305037) (lf 98962757812235) (lf 126458467762266)) (node (lf 4362526773) (lf 991273) (lf 9150359772062875484200) (lf 137999044558874))) (node (node (node (lf 5436088337) (lf 7969660049559096819724) (lf 5436088337) (lf 5436088337)) (lf 663561) (lf 3162383) (lf 123157382692916)) (node (lf 10478020865789331144716) (lf 9003002017000365523092) (lf 3424613) (lf 128655746220096)) (node (lf 24741897609229) (lf 15034212570) (lf 1053954470104891403) (lf 1117021358502264932)) (node (lf 94905178115550791936065562) (lf 1648378493627318350) (lf 117659019165736) (lf 1130514568150859812)))) (node (node (node (node (lf 106663500726404) (lf 138002668585022) (lf 106663500726404) (lf 106663500726404)) (lf 1441187619047702560) (lf 991349) (lf 7084387488397454164012)) (node (node (lf 12147925125) (lf 82467533144086) (lf 12147925125) (lf 12147925125)) (lf 8707854109071898132676) (lf 3309861) (lf 963870382527004726)) (node (lf 6375858207) (lf 8120901717) (lf 3473789) (lf 123159530176596)) (node (lf 12282405043) (lf 15504007363) (lf 15704342539) (lf 137997836992520))) (node (node (node (lf 319495) (lf 1130525566220091472) (lf 319495) (lf 319495)) (lf 6778626117) (lf 991351) (lf 9150593961442522431532)) (node (node (lf 10805764233) (lf 999889283538468900) (lf 10805764233) (lf 10805764233)) (lf 7583965261) (lf 3277119) (lf 112162668904506)) (node (lf 55528894341157) (lf 122610379350171) (lf 918828887084204043) (lf 123159664394326)) (node (lf 4228309015) (lf 135255434215622) (lf 8043618171436002656284) (lf 137998775926806))) (node (node (node (lf 112161729912964) (lf 7674737322161552801800) (lf 112161729912964) (lf 112161729912964)) (lf 663623) (lf 1941725) (lf 8633941016587685855284)) (node (node (lf 120409073885339) (lf 7969930296323065118788) (lf 120409073885339) (lf 120409073885339)) (lf 14698602707) (lf 3359063) (lf 112163071557696)) (node (lf 22542605918217) (lf 14832738461) (lf 100062269456395) (lf 136354072559706)) (node (lf 8120705079) (lf 1126029664987136202) (lf 7822239234749645635624) (lf 1130525562596212762))) (node (node (node (lf 1812127763) (lf 738667307521572876) (lf 1812127763) (lf 1812127763)) (lf 58829979639883) (lf 3293455) (lf 126455917625396)) (node (lf 86322065875085) (lf 52232641372183) (lf 3457387) (lf 9150539935839179931724)) (node (lf 1351112876580175884) (lf 53332689952801) (lf 116554944118795) (lf 16643981412)) (node (lf 4362575931) (lf 1007699) (lf 1080956277062664232) (lf 138001997414438)))) (node (node (node (node (lf 2483101701) (lf 1130517868833275972) (lf 2483101701) (lf 2483101701)) (lf 13356277955) (lf 2040053) (lf 864785693166534700)) (node (node (lf 117110136283269) (lf 972859988790198294) (lf 117110136283269) (lf 117110136283269)) (lf 8707854107422429315212) (lf 3326247) (lf 8634085132875273601078)) (node (lf 10625756950164884652048) (lf 15101272279) (lf 774704900767711243) (lf 14227898452)) (node (lf 12550856883) (lf 6778806341) (lf 8264898035527627112476) (lf 137998104870924))) (node (node (node (lf 11275411588) (lf 5460866824533992112136) (lf 11275411588) (lf 11275411588)) (lf 116561924366530) (lf 2056315) (lf 9150620983040286703660)) (node (node (lf 14563942537) (lf 122052099424294) (lf 14563942537) (lf 14563942537)) (lf 131956429430988) (lf 3547567) (lf 8634058113476532584506)) (node (lf 99517413531813) (lf 9224371956933029609626) (lf 94564711235595) (lf 9150639020528540401750)) (node (lf 34638307581975) (lf 991335) (lf 105563585773596) (lf 1130512368188047382))) (node (node (node (lf 253969) (lf 6051198665889813790732) (lf 253969) (lf 253969)) (lf 581641) (lf 3318163) (lf 112162266251316)) (node (lf 981886983818403986) (lf 46734814781461) (lf 3490139) (lf 116561118134336)) (node (lf 335909) (lf 53332690001999) (lf 102261292744715) (lf 9150639026026098540640)) (node (lf 8120606761) (lf 15906726093) (lf 8264979106917989695528) (lf 137999447212064))) (node (node (node (lf 10403111059) (lf 909804095509184524) (lf 10403111059) (lf 10403111059)) (lf 129206375243971) (lf 3277079) (lf 131953475846196)) (node (lf 990879889489084564) (lf 135804653068487) (lf 3342703) (lf 13691027532)) (node (lf 1974445) (lf 123710025179345) (lf 117654455762955) (lf 9150666053121420951658)) (node (lf 4362575925) (lf 2056437) (lf 126455112319016) (lf 16845226022))))) (node (node (node (node (node (lf 548883) (lf 138002668585002) (lf 548883) (lf 548883)) (lf 4094009373) (lf 2056419) (lf 7527082324569524437036)) (node (node (lf 10182836931262867980292) (lf 76973196427276) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 128657491845314) (lf 3440925) (lf 8633913996089433210934)) (node (lf 2214846487) (lf 9076798001593970114710) (lf 3449251) (lf 8265105231896812109908)) (node (lf 16174653609) (lf 1013431976714764448) (lf 123152013983755) (lf 1130488177992351752))) (node (node (node (lf 13221568645) (lf 1130522267014070342) (lf 13221568645) (lf 13221568645)) (lf 14161600707) (lf 16712130791) (lf 954857685714108460)) (node (node (lf 10256777044239291965446) (lf 999883785980330010) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 6375989323) (lf 3506477) (lf 8634112154473037873206)) (node (lf 15101075617) (lf 1117015867454570708) (lf 1053928081825431563) (lf 9150666041026793046100)) (node (lf 33538661720085) (lf 7449927719) (lf 9150359765465805717532) (lf 1130514566540247052))) (node (node (node (lf 1155085) (lf 882780298319216648) (lf 1155085) (lf 1155085)) (lf 127008023044291) (lf 2056411) (lf 136350985551916)) (node (node (lf 118757994430600) (lf 936856480001851454) (lf 118757994430600) (lf 118757994430600)) (lf 5839167571) (lf 3457357) (lf 8634112156672061128762)) (node (lf 56628540153895) (lf 14832853197) (lf 864790088797028363) (lf 1080983764853358682)) (node (lf 135252212596886) (lf 827433) (lf 9150620974244193681436) (lf 137999044362266))) (node (node (node (lf 5435957261) (lf 7305577262904345001996) (lf 5435957261) (lf 5435957261)) (lf 565257) (lf 3260681) (lf 119858847760436)) (node (lf 15944730714125) (lf 9003002018649834406084) (lf 3408225) (lf 1035933474257403968)) (node (lf 10994520700901422022666) (lf 123710025195735) (lf 963882476215304203) (lf 1080990361923141732)) (node (lf 34638576050203) (lf 1080994218401956012) (lf 7896161319033439420456) (lf 137999715483684)))) (node (node (node (node (lf 1335443) (lf 138001863180350) (lf 1335443) (lf 1335443)) (lf 1432179320012849182) (lf 1859763) (lf 8264961094718503436332)) (node (node (lf 10537312389) (lf 882786895388983316) (lf 10537312389) (lf 10537312389)) (lf 1495237412451287052) (lf 3178785) (lf 8265096208204882935862)) (node (lf 4228112411) (lf 6510288983) (lf 3391869) (lf 9150566961834990714964)) (node (lf 3691421747) (lf 7181475939) (lf 131948912345099) (lf 1130512367248523272))) (node (node (node (lf 13221798021) (lf 1130522267282505802) (lf 13221798021) (lf 13221798021)) (lf 8338874188302428700867) (lf 16577781943) (lf 117659287601196)) (node (node (lf 10805764245) (lf 909817289648717860) (lf 10805764245) (lf 10805764245)) (lf 7449862223) (lf 3277113) (lf 131953610063926)) (node (lf 1351717) (lf 12765696389844703002698) (lf 11274616843) (lf 9150566962934502342742)) (node (lf 134152566636692) (lf 15503999174) (lf 8633895967397272535068) (lf 137998641905684))) (node (node (node (lf 112710479093893) (lf 7305793433487435923464) (lf 112710479093893) (lf 112710479093893)) (lf 5436399685) (lf 208915397509180) (lf 102266661453876)) (node (node (lf 50031738740763) (lf 118754638495806) (lf 50031738740763) (lf 50031738740763)) (lf 14698586323) (lf 3424597) (lf 131953878499386)) (node (lf 10847144912192639614982) (lf 15101304989) (lf 12080021515) (lf 9150639022727563657306)) (node (lf 3691421737) (lf 61030076801067) (lf 9150395800859894513704) (lf 1130511268944838682))) (node (node (node (lf 1204243) (lf 8191020978444014092300) (lf 1204243) (lf 1204243)) (lf 729097) (lf 3211535) (lf 12080414772)) (node (lf 10478020867438799912972) (lf 9003002018649834291348) (lf 3457381) (lf 9150666030031676768320)) (node (lf 1351112876580225060) (lf 15034212566) (lf 1080976068271767563) (lf 15704342628)) (node (lf 16778748082) (lf 1974385) (lf 119858042454056) (lf 16844668966)))) (node (node (node (node (lf 1089541) (lf 138003608223806) (lf 1089541) (lf 1089541)) (lf 1581216) (lf 958565) (lf 9150422824656682041388)) (node (node (lf 14295670933) (lf 972859988790001686) (lf 14295670933) (lf 14295670933)) (lf 8117504253868195217548) (lf 3227943) (lf 8634058111277509328950)) (node (lf 1318945) (lf 8120967257) (lf 3506557) (lf 1053958868151599188)) (node (lf 12550840499) (lf 15504007331) (lf 16643981323) (lf 1103463281961631756))) (node (node (node (lf 1122313) (lf 138002668830800) (lf 1122313) (lf 1122313)) (lf 6778691653) (lf 16712122612) (lf 123156845821996)) (node (node (lf 14563942551) (lf 107756703432742) (lf 14563942551) (lf 14563942551)) (lf 62128917192781) (lf 3350935) (lf 954865382295502906)) (node (lf 88253503491431971867082756) (lf 122610245001371) (lf 954857684640038923) (lf 14362116182)) (node (lf 3691307031) (lf 7584145509) (lf 9150422815860589019164) (lf 137998775959574))) (node (node (node (lf 112161730035853) (lf 7969930263337716285448) (lf 112161730035853) (lf 112161730035853)) (lf 5436399625) (lf 137455329968348) (lf 9150449850652492824628)) (node (node (lf 102265051635858) (lf 7969930297422576746566) (lf 102265051635858) (lf 102265051635858)) (lf 14430134467) (lf 3359067) (lf 7896161332227578953792)) (node (lf 335911) (lf 8265136760400524181660) (lf 12214255627) (lf 15033204832)) (node (lf 8120623145) (lf 137454793089250) (lf 7896026211044618059816) (lf 137999044952090))) (node (node (node (lf 10134659219) (lf 76969975005196) (lf 10134659219) (lf 10134659219)) (lf 58829979607107) (lf 3195157) (lf 9150639001836842729524)) (node (lf 121506572230805) (lf 103367511432038939215151126) (lf 3506539) (lf 116561923440716)) (node (lf 11611185293) (lf 1585320401457315920) (lf 1053958868151468043) (lf 9150666050922397696102)) (node (lf 4094124085) (lf 811091) (lf 1116985074618499112) (lf 138002265882662)))) (node (node (node (node (lf 4630585349) (lf 1130522266879852612) (lf 4630585349) (lf 4630585349)) (lf 13624713411) (lf 2007253) (lf 8633941012189639344172)) (node (node (lf 1237015) (lf 999881586957074454) (lf 1237015) (lf 1237015)) (lf 8707854109071898083468) (lf 3195179) (lf 123157516910646)) (node (lf 10625756967207516225552) (lf 16711885015) (lf 954848888546885643) (lf 9150621005030519259220)) (node (lf 12550824099) (lf 6778560549) (lf 9150341751067296202780) (lf 76974068842508))) (node (node (node (lf 106507) (lf 675614715057192968) (lf 106507) (lf 106507)) (lf 116561454579844) (lf 1007723) (lf 9150638997438796218412)) (node (node (lf 87970997764232) (lf 107756703432746) (lf 87970997764232) (lf 87970997764232)) (lf 15034097868) (lf 3227975) (lf 119859250413626)) (node (lf 99517145063557) (lf 9224362949183415074970) (lf 1053936877918584843) (lf 128657222615126)) (node (lf 65425170161703) (lf 843817) (lf 9150539909450900865052) (lf 1130514567211335702))) (node (node (node (lf 253963) (lf 666609713215078412) (lf 253963) (lf 253963)) (lf 663621) (lf 3416479) (lf 116560312827956)) (node (lf 119859250946194) (lf 12544308436063486623812) (lf 3539291) (lf 963875880085143616)) (node (lf 335881) (lf 53332690001951) (lf 1053944574500093963) (lf 128657893703776)) (node (lf 8120705065) (lf 15906726061) (lf 9150422822457658785832) (lf 1130512368859136032))) (node (node (node (lf 12013756563) (lf 936825693676060684) (lf 12013756563) (lf 12013756563)) (lf 129207314768067) (lf 3293463) (lf 136351522422836)) (node (lf 990879889489084556) (lf 122609976533143) (lf 3482023) (lf 9150621000632472748108)) (node (lf 1581225) (lf 123710025179297) (lf 1053959967663112203) (lf 131957099724906)) (node (lf 4362575917) (lf 2056439) (lf 9150638995239772962856) (lf 7852245034))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138003205521450) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 35738356244535) (lf 2056403) (lf 810742497637990444)) (node (node (lf 12147925139) (lf 675621312126959636) (lf 12147925139) (lf 12147925139)) (lf 1679437) (lf 3473693) (lf 102266795671606)) (node (lf 4228128799) (lf 1777753) (lf 3187075) (lf 8634040113371674230868)) (node (lf 16174817453) (lf 1013431976714698912) (lf 1053965465221333003) (lf 137997836402696))) (node (node (node (lf 10000375941) (lf 1130525565549002822) (lf 10000375941) (lf 10000375941)) (lf 15235342531) (lf 16712130775) (lf 9150539918246993887276)) (node (node (lf 84023517546408279781031942) (lf 87965091282976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 7449731147) (lf 3522861) (lf 126456051843126)) (node (lf 123158188531868) (lf 1794139) (lf 10469212171) (lf 131955623329876)) (node (lf 93091568025196665124454420) (lf 6912794663) (lf 94568469331996) (lf 137998105427980))) (node (node (node (lf 24740152582149) (lf 891787497708175368) (lf 24740152582149) (lf 24740152582149)) (lf 14362927298) (lf 2056379) (lf 9150404814656219037748)) (node (node (lf 1269787) (lf 972885277557686334) (lf 1269787) (lf 1269787)) (lf 6107603027) (lf 3490125) (lf 126456320278586)) (node (lf 10846928731713944436742) (lf 14832853149) (lf 954862082686615563) (lf 14630551642)) (node (lf 16510279830) (lf 991345) (lf 9150666010240467468316) (lf 84670650073114))) (node (node (node (lf 2214731785) (lf 7453151215494289850380) (lf 2214731785) (lf 2214731785)) (lf 729169) (lf 3293449) (lf 8634085131775761973300)) (node (lf 10478020867438799962132) (lf 9003002018649834406036) (lf 3490145) (lf 12885721152)) (node (lf 1417261) (lf 123160269373654) (lf 1008918473160097803) (lf 1117019159478976612)) (node (lf 94905178124558541550665770) (lf 62129856929895) (lf 116559507521576) (lf 137999715647524)))) (node (node (node (node (lf 1597587) (lf 138001997414462) (lf 1597587) (lf 1597587)) (lf 1581121) (lf 1728691) (lf 9150404810258172526636)) (node (node (lf 12147990677) (lf 999880487445446676) (lf 12147990677) (lf 12147990677)) (lf 114912724082885) (lf 3211553) (lf 954863183272247350)) (node (lf 6375596059) (lf 8120901719) (lf 3416479) (lf 119860995244116)) (node (lf 3959857203) (lf 7181492323) (lf 819211) (lf 1130514566271811592))) (node (node (node (lf 73735) (lf 1130525565817438282) (lf 73735) (lf 73735)) (lf 1613893) (lf 16577650871) (lf 9150566939844758159404)) (node (node (lf 10134659209) (lf 882795691482005540) (lf 10134659209) (lf 10134659209)) (lf 1712209) (lf 3359035) (lf 136351656640566)) (node (lf 29140078370853) (lf 12765696389844703002650) (lf 837764092583575563) (lf 119861129461846)) (node (lf 1499191) (lf 135255434215622) (lf 9150404801462079504412) (lf 1130514567077117972))) (node (node (node (lf 94568470126724) (lf 7674728314962298044424) (lf 94568470126724) (lf 94568470126724)) (lf 581701) (lf 2056429) (lf 7527136372163099492404)) (node (node (lf 85231410240267290920763402) (lf 7674737355146901635140) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 14295916739) (lf 3473749) (lf 136351925076026)) (node (lf 1384489) (lf 14832804045) (lf 837769590141796359) (lf 128657491050586)) (node (lf 8120623157) (lf 61030076604459) (lf 98967321215016) (lf 1130512368456482842))) (node (node (node (lf 1543675923) (lf 666609718046916620) (lf 1543675923) (lf 1543675923)) (lf 1663051) (lf 3244303) (lf 8855473082258443518004)) (node (lf 88521223397525) (lf 1761367) (lf 3506533) (lf 136352327729216)) (node (lf 1351112876580225036) (lf 14967062742) (lf 963886874261880843) (lf 1117024657037197412)) (node (lf 16778748058) (lf 16175177937) (lf 123156577386536) (lf 8254898214)))) (node (node (node (node (lf 872488965) (lf 16845226046) (lf 872488965) (lf 872488965)) (lf 1597507) (lf 958549) (lf 102266124582956)) (node (node (lf 99516339626117) (lf 999881586956877846) (lf 99516339626117) (lf 99516339626117)) (lf 8707800064226900869260) (lf 3260711) (lf 9150566945342316298294)) (node (lf 53330676293661) (lf 136903762043093) (lf 3539325) (lf 1080980466318475348)) (node (lf 12148170915) (lf 15772442819) (lf 6715371533333206204444) (lf 1130484879725854732))) (node (node (node (lf 2751602697) (lf 138003205701720) (lf 2751602697) (lf 2751602697)) (lf 55531042086981) (lf 136905708437720) (lf 1116987273641754668)) (node (node (lf 14563942549) (lf 108856349278246) (lf 14563942549) (lf 14563942549)) (lf 7584096337) (lf 3408193) (lf 9150539925943575281722)) (node (lf 99517145063587) (lf 9224371956933029675210) (lf 981879282806915083) (lf 9150621006130030886998)) (node (lf 7986405415) (lf 843877) (lf 102265050841116) (lf 82471626981398))) (node (node (node (lf 918828892453707908) (lf 5534689831825006821388) (lf 918828892453707908) (lf 918828892453707908)) (lf 729159) (lf 3195139) (lf 105565196386356)) (node (lf 119857237680274) (lf 14698569923) (lf 3440987) (lf 954868680830386240)) (node (lf 2751782921) (lf 1826911) (lf 864793387331960843) (lf 9150621011627589025888)) (node (lf 4362510377) (lf 137454725906634) (lf 8264961092519480180776) (lf 137999447015456))) (node (node (node (lf 10403094675) (lf 882782497342308364) (lf 10403094675) (lf 10403094675)) (lf 99739700883462732043010058) (lf 3162391) (lf 128654940913716)) (node (lf 88521223348365) (lf 122610110881991) (lf 3539307) (lf 117661435084876)) (node (lf 129753983254668) (lf 1585320401457315872) (lf 14227767307) (lf 131956831289446)) (node (lf 4094124077) (lf 679987) (lf 11275108392) (lf 138002668584998)))) (node (node (node (node (lf 9463472261) (lf 1130525565414785092) (lf 9463472261) (lf 9463472261)) (lf 14161584323) (lf 2007221) (lf 9150449846254446313516)) (node (node (lf 10256632915856606773254) (lf 909811792090578970) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 5436465223) (lf 3260715) (lf 1035927976699265078)) (node (lf 12953329821) (lf 15101272277) (lf 963856087935844363) (lf 126458065109076)) (node (lf 12550824083) (lf 13134604253569890156580) (lf 92369446043676) (lf 137998105034764))) (node (node (node (lf 221195) (lf 74770951749640) (lf 221195) (lf 221195)) (lf 116561924366468) (lf 1007707) (lf 128654404042796)) (node (node (lf 118757994446996) (lf 118753161887786) (lf 118757994446996) (lf 118757994446996)) (lf 16107839692) (lf 3195211) (lf 9150593969139103825978)) (node (lf 99517413499013) (lf 9224371956382669815962) (lf 1080958476085461003) (lf 131955757547606)) (node (lf 12282380438) (lf 8121098341) (lf 8634058096983858167836) (lf 1130517865746268182))) (node (node (node (lf 9961593097067841011718) (lf 666609713483513868) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 5436383241) (lf 3383707) (lf 9150548929844295155764)) (node (lf 1286173) (lf 12544308436063486623764) (lf 3277151) (lf 9150548936441364922432)) (node (lf 11342749833) (lf 12913153249393756454942) (lf 12482723851) (lf 131956428636256)) (node (lf 1405158271735988264) (lf 16175177933) (lf 102265856147496) (lf 1130514567882424352))) (node (node (node (lf 14161240211) (lf 882782497342472204) (lf 14161240211) (lf 14161240211)) (lf 119860459299010) (lf 3195163) (lf 7084387493895012302902)) (node (lf 990878240020267148) (lf 9076798002144061571270) (lf 3359091) (lf 9150639015030982262860)) (node (lf 1974441) (lf 123710025113761) (lf 119853479051275) (lf 136355146301546)) (node (lf 4362575901) (lf 2023651) (lf 9150666016837537234984) (lf 16844832810))))) (node (node (node (node (node (lf 1204357) (lf 138003608223786) (lf 1204357) (lf 1204357)) (lf 1432179870104240158) (lf 2056371) (lf 9150395803058917769260)) (node (node (lf 99516339626131) (lf 81368021516308) (lf 99516339626131) (lf 99516339626131)) (lf 1495239061920104516) (lf 3490077) (lf 105565330604086)) (node (lf 6375612447) (lf 53332287348821) (lf 3219847) (lf 9150548947436481200212)) (node (lf 16174817449) (lf 1013430876934635680) (lf 15033171979) (lf 137997836435464))) (node (node (node (lf 11074117765) (lf 138001997742150) (lf 11074117765) (lf 11074117765)) (lf 14161633475) (lf 16712130743) (lf 116559775957036)) (node (node (lf 14429905047) (lf 909815090625462304) (lf 14429905047) (lf 14429905047)) (lf 6375989319) (lf 3424565) (lf 128655075131446)) (node (lf 2617548835) (lf 52232909905947) (lf 819747494782369803) (lf 136353669906516)) (node (lf 134152566751396) (lf 61029808136231) (lf 6863008536317934354460) (lf 137998641709076))) (node (node (node (lf 42334217805837) (lf 936823494652968968) (lf 42334217805837) (lf 42334217805837)) (lf 15436669122) (lf 1007677) (lf 100067638165556)) (node (node (lf 50029725442067) (lf 999906875724562494) (lf 50029725442067) (lf 50029725442067)) (lf 6107619411) (lf 3539277) (lf 128655343566906)) (node (lf 10847144904496058220550) (lf 15101305045) (lf 963869282075574283) (lf 8634112174264247173210)) (node (lf 135252212596886) (lf 925737) (lf 136349911810076) (lf 137999044395034))) (node (node (node (lf 5435957257) (lf 7674512144379207122956) (lf 5435957257) (lf 5435957257)) (lf 5973352457) (lf 3178765) (lf 9150593965840568942644)) (node (lf 10478020867438799962124) (lf 9002984002601856041108) (lf 3514795) (lf 126456722931776)) (node (lf 33538124898341) (lf 123160269373654) (lf 112156897542155) (lf 15435874404)) (node (lf 94905178124558541550665754) (lf 1648379043718676558) (lf 8265105207707556298792) (lf 1130512369127571492)))) (node (node (node (node (lf 1597603) (lf 138002265882686) (lf 1597603) (lf 1597603)) (lf 4362592289) (lf 9224480056518695862450) (lf 100067101294636)) (node (node (lf 14295474325) (lf 720658407912374294) (lf 14295474325) (lf 14295474325)) (lf 114912724082829) (lf 3277089) (lf 116560447045686)) (node (lf 4228112407) (lf 6510288981) (lf 3441021) (lf 9150593983432754987092)) (node (lf 3959873587) (lf 15772475619) (lf 1080992560946429963) (lf 1130525561388253192))) (node (node (node (lf 188423) (lf 138002266177610) (lf 188423) (lf 188423)) (lf 5704884293) (lf 2039929) (lf 119858310889516)) (node (node (lf 14563860629) (lf 972867685371592740) (lf 14563860629) (lf 14563860629)) (lf 6510223437) (lf 3522875) (lf 9150449853951027707962)) (node (lf 55528894308389) (lf 12765696388194831515674) (lf 864785690750451723) (lf 9150593984532266614870)) (node (lf 4228309031) (lf 16510673094) (lf 7084387479601361141788) (lf 1130491477466808342))) (node (node (node (lf 112160656171140) (lf 7969876220142187741192) (lf 112160656171140) (lf 112160656171140)) (lf 4765294601) (lf 2056413) (lf 864790091213045812)) (node (node (lf 85232590831888008332066826) (lf 7969885260326791331908) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 14295916691) (lf 3490133) (lf 918839883811356736)) (node (lf 2751782949) (lf 14832803997) (lf 864791188308672523) (lf 131956025983066)) (node (lf 4362526761) (lf 13355992207350703931434) (lf 7084369471799921393704) (lf 1130514567479771162))) (node (node (node (lf 1812111379) (lf 693631311247785996) (lf 1812111379) (lf 1812111379)) (lf 58829979623499) (lf 3260687) (lf 9150620987438333214772)) (node (lf 88521223397517) (lf 52232775720983) (lf 3359083) (lf 8855392030659290234956)) (node (lf 11068316684945203691532) (lf 1843297) (lf 981901273039798283) (lf 16107044964)) (node (lf 137451504287898) (lf 1007715) (lf 1035920280117870632) (lf 16844832806)))) (node (node (node (node (lf 1409359877) (lf 1130512371275055172) (lf 1409359877) (lf 1409359877)) (lf 5033746499) (lf 958517) (lf 7527136367765052981292)) (node (node (lf 117110136348821) (lf 891795194289569814) (lf 117110136348821) (lf 117110136348821)) (lf 8707854109071898132620) (lf 3309863) (lf 119858981978166)) (node (lf 10625612834976808796176) (lf 14564384981) (lf 3383707) (lf 1117009263874310228)) (node (lf 12148170899) (lf 15772442787) (lf 7084306414808068325404) (lf 137998104838156))) (node (node (node (lf 9740061023700435124228) (lf 138003608354910) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 117111747289283) (lf 16712106200) (lf 11543543852)) (node (node (lf 14563844233) (lf 118753161887782) (lf 14563844233) (lf 14563844233)) (lf 132506252353741) (lf 3506497) (lf 116560715481146)) (node (lf 99517413499043) (lf 9224371956933029675162) (lf 1008900880973791243) (lf 126458199326806)) (node (lf 34638307680295) (lf 925799) (lf 9150449837458353291292) (lf 137998776123414))) (node (node (node (lf 139275) (lf 5903624713299868942348) (lf 139275) (lf 139275)) (lf 5973270537) (lf 3260675) (lf 9150503893848021368884)) (node (lf 119859250954395) (lf 14698569875) (lf 3473755) (lf 9150539929242110165056)) (node (lf 2751766537) (lf 53332690034775) (lf 954865381221548043) (lf 126458870415456)) (node (lf 8120705077) (lf 16175177963) (lf 100066832859176) (lf 137999447048224))) (node (node (node (lf 14161191059) (lf 891789696731267084) (lf 14161191059) (lf 14161191059)) (lf 120410282221763) (lf 3227927) (lf 9150666023434607001652)) (node (lf 121506840682637) (lf 122610110881943) (lf 3285391) (lf 119860458373196)) (node (lf 1417385) (lf 1585320401054597152) (lf 1008923970718318603) (lf 136354877866086)) (node (lf 4094124061) (lf 111830139851395718072385586) (lf 9150620980841263448104) (lf 138003205521446)))) (node (node (node (node (lf 10000343173) (lf 1130514570432561222) (lf 10000343173) (lf 10000343173)) (lf 15235326147) (lf 7986798647) (lf 105564659515436)) (node (node (lf 10256777031044682629126) (lf 882790193923866650) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 7449747535) (lf 3375405) (lf 1116992771199893558)) (node (lf 15100813469) (lf 16711885013) (lf 1008892084880637963) (lf 9150639019429028773972)) (node (lf 1482805) (lf 1892455) (lf 6862963500321660567580) (lf 1130512367516958732))) (node (node (node (lf 352267) (lf 972852292208607240) (lf 352267) (lf 352267)) (lf 1630279) (lf 1007675) (lf 9150666019036560490540)) (node (node (lf 118757323341960) (lf 999910174259494954) (lf 118757323341960) (lf 118757323341960)) (lf 16107962577) (lf 3375437) (lf 1116994970223149114)) (node (lf 774711505958748292) (lf 15101305051) (lf 11543085067) (lf 136353804124246)) (node (lf 16510279858) (lf 925797) (lf 10469802012) (lf 1130525562327777302))) (node (node (node (lf 1140957193) (lf 666609714825691148) (lf 1140957193) (lf 1140957193)) (lf 729157) (lf 3178761) (lf 117659824472116)) (node (lf 18143888236565) (lf 12544308434414017740820) (lf 3318163) (lf 117660629778496)) (node (lf 11342741640) (lf 12913153249393488019486) (lf 1053947873035026443) (lf 136354475212896)) (node (lf 1405189058061565992) (lf 16175177901) (lf 8486367057400671240232) (lf 137999447605280))) (node (node (node (lf 1220629) (lf 972854491232059404) (lf 1220629) (lf 1220629)) (lf 128656552321218) (lf 3244315) (lf 8043618185729653817398)) (node (lf 990879889489035404) (lf 9076798002144061571222) (lf 3424627) (lf 128656551526476)) (node (lf 1974465) (lf 123709890961617) (lf 1053962166686400523) (lf 136355548954736)) (node (lf 4094074925) (lf 2023635) (lf 136350717116456) (lf 138001997414442))))))
set_option maxRecDepth 524288 in
private def p13709 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x207c49987bb080e0fec22287f3038e1e5e0dc86848d970124105849b0542078c15282710882111420383fb12721e5c3fc89330372071c34142a188860da415087808937082c0858049007a00b4221805d08da140423b86cb0fe225c440f893309361eea3f8c6cb007a042c016805d08da140423b80490fa7110c1b682ed005a258c3cb47bd92821ef23cbc82712661f020a1c10b007a050a365c20b0092110c365897106d21e0612b825310560de441446cb8092110c129836910660c9e1bc82571069082e024832704da082c4a6432790120c9c154896a8417110c1b4825704a6082a193c809064e0122258c02d08861fc449987b1093725941b643cb8fee0de43fa4327807a042c016805d08da140425d844310021fac1e587ff12660c9c3d943cb805a110c10b83a704820bb41b6432786da01c40dc82ed128d082e40183791009050e03881b9128d012602481430882110c47c8825049e094c40e828d1061050e0248837105a050c4094207874e1b0a0a1c971100d012610380490286110c220828304360c9c4b44143888611041fd88f908060ec4151810d007a00b422281e30286017402f8067051e25dc36283a70f2d050e1fd840307620434220844508de13dc25883cb04161b1436383e50d9605f42ee814308730e843f843cb88de13dc258897d0ff10c9e127880a8093259c40482530092017c4ba4049854600f4086802d00ba11a4282846707f61104221820711f2100c1d8844512ce1fac1d386c50192094c4ba80150fa60122103c329101e0ca440081e30fe606bc20383fb088a06fc34241b786521fcc0948441088a078c36383cb0f020c9c086803d087211ac237850709ee126c25881630416081c0fd81b692fb06bc105497b905e100c1fd84450762250c3624979906e0bc43e049778f4a11ec4194975900e1e64401832908f6200225ec95d101d0d7641387db12720a7c070828e84eb11bc27b84dd08d6141c25e894d0fae201c13a828506ba0dbc1b882bb100525ce22184450f9f078c35d47a988861f5c3d4880706ba04543e786e092e3078c220844512c125be41b8329123525b63e082a50f7525ae4a682a51011246e2218441123525a62218441101a204c47c8329101d259e4a68329100d1f4e14282808f531f5c06f87a88f1f035c3c787d292cb0bb44b1c071013d25861e686c692bf23e441649399272209c150882e926324c441647cb849e1f2a0ddc3a9049106de0dd81b711bd11c6238814692bb0f343a64957888611144ab82050d75256e22186e092b300b40a88019006d0826107820885470aac151495788861a5a230c4f70961020e23080828f8701bc03687c3123e1ec24aac2c706ae0cb20bac44d02e924fe00f803882e705cc49f41c1816607024a9c11d01f123b6003801d01fe03623e7c0ab042512b63e4891f0f6d035e47687cf01ae12b43e447cf81ae1f3c3f7891f03661eda4a8c80f054a20523e7c7c901af035c22086a7080e0fec0df40d781ae06bc3e140d7888212b410286e90886111406b44ad923e12b206bc213023a035a256c40707f611040e086a688e705a40ae87e488bb1174256446188e6141c230478f8f8e0f343e747838f1e1e0a4a7c443088218f4317862b0c420bc4137881e929b110c220880111f21ffa4a5c44308820a041478285002a0122249c501092525262218441054a0aa43f988f90fe1251e017805d125602924a2c51709591a8e0d986a2851f110c22088f905021e7c147882092871fcc1d3881e8f2f1fd423d879691bf0fdc22588df09f9250641089331061143e287844a927f009c0264935806224d249ec01d0099249622780b1124924ee227801d003e03f249cc2a50552207a49bc46d00b924d6094814688f7110c220847a9267110c17d836c926323e4412492f823a248a496c05d125711dc280846c895300f401f87c681eb03d415341dd805e06840ee809d0952141423a491d806e017448e845e9253042404e492781de248a246c50708f9045e2468116924b02b407c4923888a110c06b449788f213dc24a447b851e0a0222cc47b0252051422c849688e3125c02e845908e1247e2228443123d24860948144923f01e406d491d8a0a11a2153c02500990a8e2218441054e0a8c48dc82711f220ba48cc023007110d6222844301b50c5620d83150869245e18f8902922b029c0e14913811a243e20e890e88bb1174284c509089524462858372921f06440d4490d884e240a485c3750a17138c22dc45b0a16112a484c08d0832064c0d442c988360b2418b834f011e0b92483c41b0326024c0d44905884a0c6c481c419086913fe27f83f69203120c265c503099523fe20c84230865132626484d38a2e134a47ec3f709aa140c27f44d18a2e1342253c503094d23ee20a830905860b6a13ec22104f923e6110828291ef10740d341ef888a07ba47ac4f708f123ce0c981a691e3112c27485030a1d23be1a4829685370d2414d4437883210da476c441088a1b1a475c15d007123a6042813700211e3e3c683290f1d0a3610d828c91cf086412348e586fa0da2146c28d04f9238e1a88452865710f4137832b11c3112c26988df8a2e142246ec16b0896128427d851091b70d2422948d9887a09bc197407d80fa0352167c2cd059e004246bc43f031e08140f881e491ab10f41ab82c70655) (ReplayFast.packedGroup 6 0x27e0d887b080c3110422281b90f721f0401a820680bb0fec20183b1088211143418681079a1fe41d28826809f1e3c20383fb0006071c00d84430f0e1ff440087eb0f662024018807103720a9402e823f013e0db41768143014a11e427b8495009e23943eb80610f32007401c88eb029a1f8c0938144809f110c1b682f506d2006c3c3844f08060fec2268803070e018c3cc804f05220ea4473404f803a047c027409f8886259c34b405d88060fec3ff83b104161a92001c0030f1e043405880030f1e033c499823f021a110c220805d101e1f644b48815079a249404f85bd01c21e7202ec933047e1e3c254814b12e21fcc3ee811b00620a8c4b981b700ba027c03087a28297078c499823f088611143ef896f124a027c2d880e10f49033e1fd8403076204342208445019e052c40740cf83c625ec0f183fb08060ec42218441088a033c1b682f702f20f3436183a3087105e641382551069033e0f18441088a2584067883682971fbc4068815074e0f3413086c3019224942e0410d8036110c20183fb088211143c287890f1a1e440f183cd0d721e0c49983b1040e1e2a067c1e306520432001c01b0f0e02c44008809054a1fac018801b0f0e1f1c25487d7000601740308799013f0074492803902ee24f2001c809054a1fac018844308da140425d800312660db43ff82ed042e082c120400388de13dc26e846b0a0e11f440482a50fd6201c19487a9019e027c0018274806b0a343e0401b8036035c2218441088a00d43e4881501b600340a583cd0506203a0a5c7fd006b006c2218441088a099c01a88f905061f3400680da806b099c00d80d7005a110c20383fb088a0a7448f80db038e0034035803506da0bb40bc8215079a1fcc40f87bb025206e40a580a0842b247c40087b3021e0a3a0bcc02d0f8220243fc8827021e06e4094826d029711e427b849502960e7c12340358886111406d806b123e006c06b802d006a0854147894d0fe61eec09481b90d0a02740b084790c1e13dc0bc84950d560f940a5428f8886111406d806b123e006c06b802d00820a941e687eb0f6606e404e847909ee11bc02e806500be1f5c4938798842b006c01a8443088a036c035891f005a202441b826d007e0a8c23c84f708de085402e42678036110c22082a108860a3c1b68369047e0fec202829d123e099a147c01b0886110414782a18506003410d84350f950a3e1fd8403047e0ec400d80d7080e101449c829d123e071c1818049007e0a841e68943105a0a3c3dd42a18886111406d806b123e006c01a87c112f21fe40dc8947042b019402f8214853b006c3c7428f85e21cda024c3fb080608fc1d8820b009109b601687c104da1fe2146c3cd0f6509b60dc809c842b1f7c49387a4841720241d387ea80931fac3d981b90d4900d608781110f7e247c3e8401b842a006c024805f00ce082c2218441006a1e7440a847b097909863f788150886100c1fd8441076220341d38746842b1ff401ac01b0886101c1fd80350bd605ec0df81ba8417110c22288110f9e200a01ac035009106ee4ab895a8237110c2208930821b110c22286ba818f042c08688128093012400d844308822054063880d11f2085440740c7902a027c3f7404984d2006c221840707f61104085804902360da41b780c7037623e449981c712da255c105894903721a5a105c44310661f4c47284750fbe141413641bb88860da449c8821051a0de440b82611045031e2218369047e0aa449c8833051a031a08dc44308820a8c41b82a9054a257c1474049821609a401e802d009201742368501097611dc0dd820b09620124134810b007a00b400d805d08da140425d84770376082c23485050916117c221836906de0db41768355080e0fec0a187bd11ca0a7449981c70f5e255c08d429d8fb604644ac80dd01c21f9c0b9879e8377110c1b48833064e1f4a024c01b0886111402486bb03c61faa024c10b007a00b402e846f09ee137400d8443088a01243e788070216006c20183fb06c20bb40dd40498036110c20183fb07620a3c024801b088611143e78808813f110c20183fb047e027a147c443088a1aec0f187fe842b25743fe409f876201261d387488037012400d809f00ca019c10a426d8916046a04fc2590036110c220880d013e23e44a8426786320c0204fc2590092110c1b682ed003600f4016880d12661edc038810900ba24ac04f42158886204447287d88417110c1b4820b042a085c3c0844308820a0a105c2a908860db41768369005a090412b83a70795006e0248443080e0fec22084450036019402f80670416078c12c828f04ce23943ee87db0faa24cc0e387af0fbe06e41e6868284cf0d5420383fb0882111441489410f7a1fd40e381b90d060f34419420b8886200c47287d68037082c0f182a10036099c0248441088623e413680c5089e111448d829f051e208402188e506ba03ec2da426780360124150829d08861104141821b09360da2063c37904ae093c40d401b88860124150836908820a0c10d810b007a00b402e846d0a0211dc36584b10542110c22080490506086c47c8369042a0db4176820b007a042c016805d08d214143658817003611ac283845508ce04a40a180050f72031c17b894b04ce208a365c2530937095c127881b06f22062150c20b03c6012424d82a10d96)) (q (ReplayFast.packedGroup 6 0x163c29e832f026207fc0f484f483c711cc01d803f0ad614c41eb813103fe15a40b781e3065d11ce1ef83e10ad511c60cc81be88df102c1d640c380e6030a236c23507d911ae1a3811a88d30efc1db83c50ec9119e1e383c50be5117e207821d08bb0e4c00840ed8432091203ec0ed00f9113e032803686970d2c22744598a160dda22bc37f08a51156131826911990ebe1d7884b04b621421d7c251075d0b760b088d6825304a416e444f87be114a1d7c24d10990eae1d783fd07551136213809e88970d14229414789a21382093c127028d0b3e004800f059e036a114c2d30452103a20fc44508a50b661f982d902910e3620f838d11bd10e644d81b3117110d619089028867085c146442d84de2352202c2c5052d100e00a803683cb10fc0fa81e48107017c041803681c3228445480e110fd0fe608e821286bb0d74287437b873a0a32014c02900a107960b081e482a30dec1b54111822224da099c151024e04ca1fbc09101490fb61c5814887ab0e44215840e80df066403743d38c9607fc30a43d1864210da1e7c12304250f2e0d8889287630b0c1838296874f023406343a58802024c063439f8802031a06bc34701ad091e1eb8452847b088412342398472002411e439d842e069a1cbc42512050df60f6828882db00ec01f816c86db064c063436183220d821b1c179040e0a8a0f1c1e3093d0d86216891486bf0d14068810e86bb132c14b435584c206a219ec1e30a1103a604080e88677131c0f4c26702dd0636284818d128a07a219cc19300dd0cde0c681e88567010401d82b2865f010401f832e85670acc1444335807a00ec0fe811501cd0cbe1c582a2865b0b14148432783da121214dc34302150a0e140828304360a6a18ac38f019503fe1a580fe80f301e406942ff85a20cfc1b1810885ef01d407680d285e30bb41af4035872e00d2112c2250446103a175c19111ed0ba61ec80ca85cf0fb4229412586fa0492172c19903dd045e246811680e701cc0544021804200e20f2c45d03c90b8e24b80a085c3086417a824485bf1064229421f91e205220b1c1b302c6125c038421d843e087420741c5842a069a0dec1bd0802071216ec03108e10b6e04888e8806f00b401b42a388760f3a0a4c4130739051e0188146814300c40a4402f805e0282051c02f0145069620b81a485431054170429d882a0b7a14bc41505b9079621f81e4852310f4197428f887a0cb20f4c43f03d1079e21f81e6851b105416d42758a0613fa139c50309d109c6286848084db12e4257426789721292130c4b90911090627384e4847f139c26c421789ce133a10ac4e70989082e2738486840f13ec27841ed89f6130a0f5c4fb09d505d628b817483c7145c27741dd896613e20e3c4df092106ee27b84dc836f13dc25541ab89ee123a0d4c5150895069e289844a82f31444225417589fa0fda0b1c031124101c6038802f125101160808044829710f44aa4145884a0c520a1c44107a5046e20d82e4821f110c19b410d88860ce2085c44306750426221833481bf106c17540db88360b9a06bc41b05c5033e20d82e8819b11041ea40cb88820f42063c41d0351029620e81aa813f1064219409d888a07b2037c44503d5018e221833c80bb108c481404f883a23ca024c2210489006e00d8788808b00f403780df019900d61ca8010803f0f64229401389f61282001c003123e031400d83f9080e0fec0e3801f124e248c076804f002612b43c487ef0f3a1eac3fe815d08e606a43f2817503660172009c443088a036c035800d124603b449380c501ae247c22783f908060fec2268405008a05740ba892f0752004c47280b9048e0bfc1728049006a0a6405287bb0f461fa44168169129d00d600680070475004e009803480bb0684300404f8006110c22280db000e031406b8039008900d602e844f089a0a5c0528801105e1eec41487a3007e043c04e829f00c624b200fc003003e203c06280d70ffa0f3440a401f8006247c20383fb038e007c20183fb009e0ea420383f902ba069c0a680c7006a1fcc41787e90f5a06841d18670806b031c48f805d018a035c2218445006a043c0d8809f01b600340358247013a116402440c780ea10d200fc003009e00e400f844f08861114476404980921ffa052c1bb006a09bc34481b90fd60f343fc409f8362043c3ea87a70fc21f0c10781dc80c30084475405d805e00c43d8404f818a035c022c01b0f1a1e441e68786800b02b4180400388060fec220844500061e3c0858109018e203c3f787fd102a1edc49983cd0762203413083a701961b0a001c4a9080e0fec00181c70f1e013c02e8005101e1fbc40a87b7079a06cc038803100361e2411f8443088211143418693019225a42d5836d12760bb4052847909ee1254490814d0071001620383fb038e11140f180050fe61e5c3dd4005880e0fec0e38005002706bc04f400583c6110c22084450a9a19fc3418271065200d41e6827300e21fe441b812906da0bb40a180a508f211dc27b850108ae127423f800502c60334009804502ca037402687a480bb013c20383fb0006071c20184410762017440787ef101a20543db83a7079a1a8a02ec3fb08060ec4027878f080e000c0e3844503c601743f987bb105e250c0dc868080bb013c3c7840707f6000c0e381e300ba0fec20183b100c2) (q (ReplayFast.packedGroup 6 0xcf408d43db8c0607ec32643bd8cc60d5c32f439d8caa07ec3044281850219520cec62d029618a20cdc19b033a00421c9c43d08761d2a1c3c31f086d037e1a780de870b07e40ff861e8707109c48b40df863e037a1c0c43d0e990df60ff863c86f70c3c144c43d05110dc605a821286c71de41df8768867b0ffc48b433b83f207fc30d40df811e037a19bc3dd05bd0cd60ff81a582620692199c1f903fe1872159c42b0726103a029c0530ca90996132825f04aa23320d2c50f094e09cc0d282b302910cbe098850f04e60c9e11883ec8583072430642b3845a01fc06742b1886613b2156c2c30e550a46187823305190a2e22288e28057086c0154289858a08ea142c1cd0c1508560ff813104290a060ed85cc80b710ec02d423b882a0dea10ac17903d60392105c02700a907a6200809e80b708d420a81a70a1e016c10a8273051605a423641c5826206941fa81c483c7106420f41d9885611c20e2c311052d06ae0e686a683470e74150418d85860d720b7c22104fd05b6161872882830f241dc85ee826709cc1f6412f8eea0ed43b7412d83ae07642f04123858609d2090c77b077a1daa08cc2d3002104460eb86e4821b08cc14e40f5858a0cb4264828c805700ac11d4057882e015a061c0c3018103c63ac81cd0d31039e08a845881cb08cc1f640d7822a039203ec2330291015e0f9805680b710ec1c5836280af10fc0c6405383a2191a01bc43b0ce900c6018811080530064099401d83e60482000c00107ae01f42c5854b03c600ec020803f07b611f429e4001800200ec020801d007e21e2012c28104fe0b2c10d80ce803b000401f803b0a96078c14280e700fa03c400e8041050209fc097800f0012086c1108489028221d443b8871004a0ab414484bf073625140908558804b00ec01f824b10f500762a5807d01e2048c2a5807d01ae10ec0f18417008200ec00e82ad08e50076000854b03c60a1401d803f10f609fc10d822110ea092c43b40018a9601f4073816d01ae03d40f1828500a20094029802908a200f4020800103fe122429c810d065e14d4279823f05220cb416080cf0a6500061428051004e007402980dd0876105c02b800100b600f4020803b007e22fc44e88ab108203bc09688a7006e118c0d5811906e211ca086c0d1021905b62a5807d03c60a140788051001209fa097c451092104b6097812d0a7103c607a80d783c6010401d803f01ae07fc0784121807a00fc19b40e780fa152c0f18041007600fc09080e701ae03c623d858881cf152c03e8121082e00ec01f843b02de03c409581a903d2039a078c03f008222ac01d8879082e078c0b6828501e2015401281a281e3010401f803d113a00ec43c80f103470684444416f8a9601f420b81e3024205b4142803d007600fc13f828100120ccc028886e82db10ec1ef858b067a0cba090c1ff01ae039e0f18041007603d4073853881eb078c020803b07be162c073c32f08f213ca06bc58f07be14ea03ec54b0346152c0f18041007600fc1ed80f501ae10f407385350afa01f4098823502de071414540e78a96039c07a80d7024210fc1ed81e3050a010401d833302da014c3d0407d81ea0f6c01d803f0a6a15f42b78131067601f20e2c267098d03d61ed81ff0a7d035e2a58417038a152c0f1803b008211da03ec0410076078c14482ad051608b423a82b308fe0f6c228803d007e0c741c380df01ae03d4165807d10dd068e23a859082db03442ae4121807a00fc3e240e78a96048407382b102da07e40f9855482db039c158847503c61144020803b03460acc144847f055a0e041be83db02d9068e26381ed04ce121a0b6c47503c61144020803b05660a2c144847f055a0e0418e820b0aae14cc245801302d9039e0f18041007611dc07383db08ea120426382670345039e23a848103c6148c2af80e708fe0acc193833481cf078c228803d008200ec1be838107060ab40898289064e039a1bec47503c60c741c285728563114424881e3082e010401d848507b6123424b817905620df224bc1f903fe14ba246c43d0b010ac615881e2841708d4105448588ea121423f81e3082e114401e8041007615fc2af843d03f205e40d381ed047e0a2419682ad0ae60c741c0448588ea078c15984c703da099c24283db0919121620b857f0abe10f40fc81788243152c23a8121090a11fa248c0d1021e123e20681ee890b11d40f182b3098e099c242848d8a7e07fc0d144878916121c1ed855a8917105c21f81f302f1121e243848983e607fc2964487882e05e421f8486834700ec01f853f03461632243c03b007e15640d1852c890b0f6c2c84481840207fc29183db0a31048e10081ff0a3104862a584510242048c1c141a3826205ba090c47503c60c7409081a304150e16020803b056208bc14484c1099623ec18c857a8417010401d82b1045e0a2426084cb11f60c642bc41a3860a078c20b8041007608d414584c103da09cc26582a1051a0fc416c81a302f104860f18451007a010401d803f0ae60f6c299857103fe04c40b784a30416085414482ad070a044c09080e70a3511fe0f18041007600fc2c283db0a6e160c23ec1ff08f704c40b784a308f30854118828a88eb11d40f18041007613cc10a847785620a2223ac32f0b1911ce1be817883c7163401d803f077e11cc0f183dd07b2) (ReplayFast.packedGroup 6 0x6f20c5c08d014905d6393830f0ebd05c6140867a82cf0efc31f4145850623ba091c311061a1c1208ec30d0da5045e21483a8822318e4098866e82030ed43b940f1813a23da047c6d90cb607243474045877e1dfa01bc2c5058e1c1a009c3f9008a004c01b8913009704443354045806e004c021c6e503a21a82009c03700261dc201bc0130086064c0cc8037008a03c43324045811e0404022834f006e010c0cc8189081a012c1424101802600dc02181930cce1034022834f0c6206240254045808a00dc02181990312023c142838b0876104c09881ff039a069c0bc85090a1e1a2c218821703d605d425382d90389023e01b8043032619a201bc043006e023c080803700261df2080c1990355023e0218037032619d201bc3c1006d012e1c5843b08260cd201bc045059201141a7838b0876010c0cc8189081a104c00980370676023c30686290c5a1084163827509aa012c0ce408f8026104c02181890326066421d838b008a00dc206833b011e0d3c19a408f869e191432e84210cc20b1c13a84d50296012e062808f12a500de0098037008606640258013006e0ccc022834f071610ec0218189081a104c0d240378086064c2068013006e0cec33040438782010a07ec429081e03ee1c8845c8087010c009875e81f30acc00840d1846e033a021c3c1008a0b240688013074e010c17280c5087a104c39f867b01f6190a021c0d100260e9c0f7867b018a1cfc19282c70085012e160861c806f011420d8013082619cc303865d00960d5c163832b0cae00dc06fc3bf0ced034602282c9008a004c3a882cb0675027609a813b0021014e02981cd03ae1a1a045c1d10db1011600987710026190c02284750026104c157867b042a1df202dc67b0dda0724356404b866611c2022c0130e4d010e1c9841300860e2c31d80fb0e95010e02281ff033a010c30640458a1e069c07e823f02961a52021c0fd09a900de1ee828a8027004c3a980130eb62414009803700de242421d838b08261d043198669008607fc28740438d361cc40918668806f24140454013920a012c037809d0026242404581e101ba0e0410687330e8a1dac33586a1058e0d5c20b818b0a120e3426987670296108c02289170e31004e01b809d0096034419e8381082601bc10680dd088a078400981710a12134c02184130a1e1424269838b01be051421982c500b6011419586f480b70d5c194862b00b61bd2009c3810826083406e850909a6004c021c74d0e761c840a583570089004e209817900261424269850f041a03741c580f901be04740a282c5051e0cac06280450c561bd409883510085011628784cb08b6138c18383b112160dcc022810100d2045a0a2c7090d1e048e16380fd8316108413a40f98716104c28780df06ae0efc39e40df8e5a1a5c386818b0842048a068c33b07fe027a01bc413013a012c48480370cbe19d40458663077a0b1c284850f0656134c265865902960d4408e80fd018a03e204ec905013a242431b81ff0cd50276037814512120274224844701a20e2c06f81ff0c56188430782c704de062c21088fd11a9037e1c5865f0c12196413788d509aa135c13982070546059c1f6846d045a037c32d409d921211141a88337077e02720a2c08b121205120b8c351066d051631781ff0cc503461be8674813b19e40ff864080972414025809d028a03443a289090df21dac399866b058e0d5c20b832a81a3051406889090c9e07ec3024145921209fc0a28675039211343534145813a24240cd804b02e2104c13f82d1070205e40f5828903da0514143862683db066c04e8909009605c4209827f05a20e040bc81eb0512051418081ec8513196437f862102620fb40a282330de509fe025809d1212066c0b8814505121b620b8c17104fe104c1c082d10a12134c193863d085a18aa193c413070205e40f5850909a60c9c33a873b0296072406282e50d4d0c9e13788d50cbe0c06098832685a307e41ce427f82e20f6c20983810a12134c32c86f50296072406282e50d11066e484809d00961b8420983810e9a18bc33186f703f60cba0b8c4130da21b7c37086e90caa0b1c1ab838506550276482809d018a012c1c081710dca18dc399874503f6052c11f81a7082e242433540fb83fe03ea0b8c90908260274062844506a20cdc025838102e209fc0fd83bf11c2066a13fc62b0c5e18240a5838511c105c60b883850ca9066e3a7814b0e7905c637086df01f723840a5404382e2010c07d40fd80fe023c1d8865a81a307e40ff8618809703441a2804b01161094168810b02de09fc004845900a20c6c07d80ab0601012e1a280d101160b4414d827703de012c0cd408b81a2123c19d404b8116012c07e433b86d60d7a144c2890ca208cc19d837a85130dd41438617061e08cc0ff8288846b08d41ef43db83f20f6a1bac2870c99051e0a3837488eb064c1d341ed8cb60c3c0f6443382961bd4219870888e7072434b447183f6194a157c43b0ef90a3611788fa83db0b140f6826f0ce90a1e162826f061e07b611782af051a0a1c0f684cc851f0b14147445980a203f2219c2c511b10e0621d8380883f0ccc32981fb0c0d0c4e189871087bf0b0c11d430b87be0c3c189830a87bf107c18883de883f1c0c186870e87eb09141d543df86121cba185c30b0e0d0cf61a7808f063e)))) (q (q (ReplayFast.packedGroup 6 0x5401141e1886e027c2008371018d07761df876680b301643ae41c78d66058431141bf82c218920ddc3bf0ee1016602c874e83470edc3b0414b8296068a08dc3470126071408d40a1814207ba0a9c6d50db60a34367414b83fa07c42d341078326054a03ac0750295006600c8106823b104408e40d1859a0342016c02d1239028e20e80a2834719f40fb85a882e3068c2dc82030c3d027604981c504550046008809d014903c60b8828f001603c20a9c15306d906e609d83f683631acc34687130c460b7436a409583c20f4a043c095027604d4043409591ee029404a8170810f05c404380c6834707f40fd85a4831b0034147416f85660eba07dc74506ae1cca013c41d074e02340c58407004d0226044804b07820f14350876f030e074437240bf81f60ea2010c021017d056e222815a82d70ee4371411f867e114a059c0b3023e07dc10186108097012c1e083b90ecd02662df8637008e1be2008c0990021012e0258088823f07f4059408987920f042fa404b8112061c1e0804b00cb10ac03240898782047a008c089002100e62158038823f0f143b740ff8322243c16d88f681fb0db40c988f7026a04ec20e844500ee021407e4027823e03fc1a58069004d05760b7806282b71074034415982320a140084153810a03c2043c095010d033e0ad8153107d025e04b81c5019d055e20a818c82ab06c444b414f88a2032a0a6c1870135052e0a583bb07861d920a5c5f3076a17da0a0c3bf0d9104860908362827f099c0b54129852a0f0423383c90be1049e12682c0823b104c20a871682330b5c16a8010822f045c08c85a903a616da08cc1cf03b616b208bc5950b3607442cb410b844e0852083c157089d041621f86cc81f30c2439f40d786aa035a073c2b501cd017e02f840281b3034c085407b80f60362009c0f90025040e13b829a81a30d3406841018852090a079c3d7062903a610080e880eb0f040a0403180ea03cc018401380260f84145405b882a0d72029c05300b503e61ec828a81db08cc058403980720ea205ec23304621bba059c0b30b4207c42cf40b383f607d42d740b1882a068a03bc0770231028e0c8821501f1028603a80d4813711a404d83c107721d8a04dc4690eda11a4080406b8016001c09f406987ba236a033c441048d01960c881be80b30d5c39e403988160ff40df403186620352017c1c708c9008e42d8023074621b2011c0231072056c4368023005e216c1d5885d00ca00fc49a885f0926008c41c826304d6218443482e1014200c4435402f8162008e43680230746216a011c02310c600bc48c82e4804701ac42d803910d6008c42b81070556217449a8129092a126403381bb03ba219c1f3829307d60f3415f886506de0bc4024402f8046215c0a6815d10b2216c017805910da0e8c093849508c2217c0d78208805f216c0a6802310ae21b442f885d07460414094829f0556219c017886a80cb20e410b883900ca215c034885510b6055443683a310be016405182ed04c603b44304069816609ac434402f805e21a41bc82bf0072218c011885710da0e840bf817d10b60eac42f8153059500be017803980d20864430803904b6219a01cc069044208640118857017a21a404d885505f600e4107885e813701a410c8221013602f617a837902960d9415f83dd06860a62034c06910b5028e0dc80a280d3091417d886d0046215c42a8103023a053a033c06700d2045a04dc023013602f208bc857004620e2058c83904c6218412c88e710c5028615482ab054a218c435826f10c901ae0a6815900422162017c25510c5008e167814d10b61e543c9886d0746097c05c802310d202c442a81b30142095424a886311ea239c07682190852045c1768409081600bc035845e84bf218412f8300859f02e4434825f12322182051c2e30145085e12c8862829f0bb40a783a30141053e24a88f50366028a050c1b3014104760a68021029d00e601c824501da0924167811d00ba085a180c0b910d10b961268860825300fc094414f829e2162102c6e70d8a081435242d18d421b9410286c08597083c2ef40e783fa039a13ac27508710b2634786b7040a1b62160c25b11a50ace12c8454855b100423742a3873e027a14dc00d05aa034c14d427f877e1c8a137c2f5009105ae0fa816a80a3106c221827e804f009c028417b871e09ba067c34f019d00e6122800902f600e214ac2950be60efc2fe4295878e0f0c3b641b1836606c2149c2ab07d107a60f488f6851f05c40088085018d090e1c882430759085620e82148513024c0524287871e0ea2142c27b0211052e1bc82ba819303240a5428180ce0dda0d8c1b1116909fe1a0845284eb06c40d7889481af07f406b426f87ae050a11fc427086908de14a8451052508ae18e846a827304e40274217842e1b5a0dec1bd0dd9086e169822a842f0c2436e421583220f520b5c16102d50476188811c841b10fc21d86c6840f10f421f86ba822f045c1fa41ed843600420f0c1f503e618220eac72703aa1d7a0cdc19b0e0107563be8701050e1d420e2c40d018d06760ce8642837b1b3410286ac806f00dc156870a8357110c22541a7843205c20d2c5d70bba08142f0419d8efa05843664087810e00420b8c195032e0042096c171025a17fc0ea86ec82eb05d41888312833708bc39340a7814e) (q (ReplayFast.packedGroup 6 0xdb40838193088a1074002842300ba08e415c8225016e05ba002c00301fa013c483823905720c8c185806103c1000e0bb800507a20044002817f083a009403482b700b20f74221800301120a0c0de893d00350096012817f008603b43b8404382fe001404e8239004a06e402a820507820ed40ae887d0df618e402385c2804b05fc002809d023a00440bd804304720092021c089037a0362012c17f011206f4002809d02ba009445d402f8a1e04cc06d402581120672008c00500220f4404d4011800a00940bf8011005e0224002809d023a06f406c809d023a0834059850f04e602240de804302561df407283bf0e49010e08e88f7031204840a081e502cd00be0dc8201071e0ba2008c00507a20042012c32100b90046008817f00861dc2008c011086e026c00881b900aa001404e817f0166009402e841301120abc2878273037a08e40ae887d005e04ac1f68120805f22b445d816902cd0046002809d02fe0c1418c8321005e00440dc839501e100be20980b301120abc06d81a904da0efc0a081670dd60b743544025800a016c08d805d037208e40128135005e0314078402f825605fc0dc80550166081c01780670116031c03d807d062208cc43e888b113e0efc126408b8256081c05e83f30826143c265807f021a022a012c17f00b60174002811b08260e3c05981b9014a23dc03f8085081a053c103850f0996009403e831104660a74162875080fb01f4347408b878209fa03ec17f01161c9a033c1bd06220b22012c239016600940de815d1189016e1c7801182fe0014190831d060a02cc008812b005e0f04082402f878202f40ae83f3047609fa008c17f000a0c8418e8305016606e405288f700fe0214206814f004a0574121400582fe02cc0088005005e08340338099086e027c1ee8905060a0fec200842305be031c47b834300fe04ac03e82d101ae143c0d484cb04da06c402d840502d901f6059820d0826143c139807c81330044002802f01961dbc0bf82d10132017410680b301ae1d4c0d4826d03620c3c06888ca81330044002802f01961dbc0bf82d100ce23fc18d8305041a02cc04c81350276040c3a982b501ae03ec48840d7882a1fec0e3871281a308a43b540cb800a23fc1da83bf0ee9026605280b702bd019e002843702fa019a03ec3b5040601f438e4067860a00bc065820b025600440bf80b301ae019c068876f0ece068c1f2809911050346059820d01a1035e10682d101a302f41f983bf073208ec39240cb83d20012033c8ff000900be017805981ae029447b809108160342017c02f086e0012017c005005e07a409a813b051d00be002831b00ce004411c841d005e016447f82490572065202cc17f00ce002402a816b000a1074008802f072a003418d83050166029447b807f081a053c02c80cb082a1c62065c50f0996054c11385bf01ce1d4a02cc367047223fc02c88b106ce0e6c02c88c680cf038c002402f872a032c017806681c705fc47f820481b71c7c37e82350e71036635f869f0ed2063c07140c5872a003413d811901b10016002812b02fe00440598089018a036a081c103051d036e082811d0efa143c3b8827301ca1c9a062c0db000a04ec09a81a70402031406541a7811205fc0de801101b6001409d8135018a08e40bd844102761074065823d01e209ec1a982e7032b01840e2416b887e1e6c2da86b1008e1852076c3c1077205ac0e8869c81af04ec09a820105d203161ca828e800b031447b8195081610040c4840d014a01fc0bf80110166036c08e8089037a041400280d70efa038c0ba80ec800b05fc0de8091010a032c068814f04fa07b43b8815d1182231412b830b000a210a0aec23104661bc20a7c0d904f603c206cc14f01b1031618288f708160624052809100fe05fc00880b3023a02240de8105018a03443be80d701da038e35f81e50c69035e1258624818b00440bf80a511ee1034205832301b6022408281bd023a02dc0c4807f016608e40d4826d01c6069c06b80c5048e0bd40ae40d783ce1af42d980d70d5d069e47b817f014a102c05b801101b602240de823903aa038e065817b047a091a06dc08903750096103802481a3080417440258822143c26583c1078a089a008c17f01260a2406381350276103420081970112245c0de801101a20094105807b01c60c5c06d81a706d20bf2071c21706ce228c446888101c6171a012c0d10682091401280d8849b038c2e2420387de0fcc1c4805b0e3907ee10181fb0b6d092e38f81e50d69007e220801e823f110c08f40bd88260efc0bc80bd03d60522102c205076a0b42065c3d70195091e15d81c4848b00341a0827b01b1035606a81ee80b303ec02c4243840e02c4393422b84f20ba2066c395019908a61f28766844f1c54202874281f7089c11483b301f508a63a483570e6d089e3ab83b30ea5085e3af875106ae1cfa10ac2d30452103c11b839507c5059e0b38634841f0c0c05782fc841308e40b741c584120714127825d11910826461884304a623020f0c1e104b6098c42941c5908a092c42340db838a036a100c27901e1050e0bd8074805f09ec1a94029805e00a201ac035028507864688269109d05fe0bf81e0835f08040d981af113108061e588b680470184011412382461df20f0c08903c206ee0dd877e804724fc0524015802e) (ReplayFast.packedGroup 6 0x23fc33d4027803e0eec3384025874a245a00fc1cb003b00141e186a0802304c40084013802617ac0028697003a072c331401d802617ac0bf801c80271d1400983bf0e9d004e00981870dc100760e786e08027004c00185eb039e001434b40138cc600142394001800a0074009800103ae076c2a080030a4d007600081d10027004c0bf800500020f042a881cd0a91004e00080050026153c2a181d3000614a2009c001000a07342a74001802600742a580030a5600040e78560803b004c00081c90ac1004e0028552800300041e885928003007c2c3859302fe160421b831f000224141828419007a010401d802509b60984136802f003a00a4009856d01ea03a4013828b0a39004e21b831f0aea0b1c4828437063e009426d826d003a00a413084d5099600f401d80e908320a4414685210026159a017c02509aa132c2a38545058e0a442a44029804a13542658557058a0a442ac4025807a010419688d50ad9007e01e803b0b26106421b801f02fe00943348905063e15dc388800103c606ac1a1851f0aca03a4480828c804b007c0bf8419005200940d58524805300040f180510686152c2ba8437060a00f401d808101d2120c26582a10762009e482822f0ac5007e0bf855d003e152a012c17f0001007e01e803f00ad002e35281cb0bf1001e054800b000e063200cc00500a5003e0468339003e069445b800f109202b444c808501a622840b188bc801f0ce400f81a500fe003c08980ab05ee06bc44c88a10b9e052c2ca8071042223d425a846304e2017c075400f80660ce400f81a5116e067c4548019001e10bc08b80c100f20382007c01f067206940cf88b71152006443f805f08c606dc00781af03bd003e03c800f072e01ca00cc173054e22bc0b280290031007e49f80ce801f045c0de80e0801b0c941b34005889a00140258770800b00e41b080391226007c0c8844d083a012c02c8005121e03fc042809101260bac0078035001a05fc02a804f004a028409580270826066c023802f0716048a012c17300d20adc1ee84430289007e01c8361007200141758137027a243c03f8055089a010c0c8804b00b2244c07f80850126013c01a82af014200dc20980270a12143c26984cb003e0c2c14b40058072244c02a8043004a01642158045025601ac002836d012202fa002c44d009600142098105009a190c0d4813f0d990166012844d00e90136226804b02f61df2022c2eb0071010e0bf8038803f16ec00f86b480731134012804b00720f0c2e54039889a0094096806f089a00940948185004a11340948143009600942268105078617242ed85fb02c207fc0264031860e1792008c4130021009601283cf0096000c012823f00b6010c01280a7047e00c40258727008a08cc20980f90072190a022c23f000619ea021c183004a012c11f8044804b010c0128059121a109c02e81990382084a02ec1810006025202cc14d0006012c0ec88ff00b20614001814103e6037a02cc0590c0e07d4324405983fe07cc30940438096000c0128055089a060c20f403982620042012c0a7004a08cc02c402580aa060c0188059089a000c0258039004a000c1da804280730c2c15780390cf50166018844d00b1016e33d81f90dd9015622680548087104c0888043002300441f783f10562052202cc04b0e4d01561df804b0efd00e620980b103420042018c383009600e40184035888600d2027c441021603ca026c4130262237201ac1190145006e2cc81f70bb1000e00d80650005009e01385b703ee1aba00fc7070e160324387401b8006006c48680030036007c0c88427015e070a00dc01b0069011e209821e80871cd438d83070ea9009e0fe81f10b6500962158286803f243c001401b8096000a006c43d0ea100160fd861d03f6006a001c003000a009c0124009911e06cc4524005800611d40018087004a060c0018025000a0024044800d0432007c01ac0310ee100360bf8089012e00140de8771001a0404018c3b50eed00361858323118a22f411980308013002400683d7006900960018025000a026a018c71f037e1ad2012c08911fe06ea00fc2ad074d00460bc80b1047607ac16c4005811a0a8a001c17f0372000c0c98139020e013c0068005004a004410c8223003e0d2402680d5046e0bfc084812506f20184061401f8006064c222841d020e00441128223004a001400680d500860d0c17c810880230014001801102b6007c21b83ab0135007e002801106920094001810702fe00340c980d505aa04241b6807f120e04e40dc841d060a0c841bc801f01120abc0268237045a00c2008c025000a000c0838011008700340c980d506860b541b581088023000c0dc836d020e0094002807f120e04e40bf801107fa109410d822d045605d404482af00631c9c0b880b0804b00140018107001a064c13b80d480230db400780770326111420e821d041e07bc0188453009a0f7415f8214800b00140088003032610740838221027205f400680d5023e03341f1401b83fa168a008c17d0006241c11c800506da06e4083800d001e04e40c9841d00220af400d4011888a02dc0b7837f08ae0de41f1815901a900160be8003020e0db44838193088a10740028011004a08942128248804b0ae410480b7057208e400dc265024e234412888ce8023026c002c003120e))) (q (ReplayFast.packedGroup 4 0xc1c1618899017220ec00b8001028e0bca000c1f106b60d6410884b704820a04000400f803200340048027111e000c00e802502fe02d400780310bd1003600e8003006617b2004c0090006009c089800d03661fb40098015860a008c06040138032044c0198003003a00940bf8339004602ec03f808d0026179c388801b02ad004e00185e1022a1672006c01d0bad0026001801d0bae0064009800d003a00940138033035e06cc00480b9107a02d419c80a5018e0544206819704ea034c017801f00560124459824f02a9004e00c800300660074012801306d609d417785e3061e179a009c5d30baa0c1c2e8400d800602340c5800d060a0082006c003003a175c0198027003a0234016806d074e103406e819f035e06cc00480b9107a005407780f70026003401788b8802b00540418872805b00b4443403387a20062017c0030bd2000c1ab85ec80270dac00940238006008a013c33902fe00140018026805b06cc00e80050006175a00cc033077e0074017802d030e006201ac737076a1a42009c10f0025007e0318012801f000c0074019803e0062019c0890ee1007e044801e805f02242ff402d81121dfa014c66b000617d200fc003003d009e00e81a480030004016401f8bfe007600f817f003a073c1e186e4803f007400f81d3004e) (q (ReplayFast.packedGroup 3 0x23fc33883b50051001600280010c8e006447f8007000a0edc35240078032001400588ff000e00d2005c005001a1aac0c18309000607e400286a10c1e08cc0084003803223fc00186e5076a000c373400980060004002808e800700241db800303b900260048003025d00260c3800d035a0074001800900160ed42fa400d803a00142eb40098012000433540098012061c000801d0b99002600c8001076a0efc47f866c800f241400c4001800a00644828000800723fc00c4001800e009c00487b50002004c00081130029000600c800d0006009c0bf802500122244007836d110a223c00e85e10bae17742f485e5036a) (ReplayFast.packedGroup 0 0xc8001070e0022000c019000600140e4801d0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13709 : (runProg 6 (evenMask 217) (s13709,get4 s13709 0) p13709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h87 h88 h94 h100 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u85 := (R u88 (R u87 (R u71 Z1158 71) 87) 88)
  have u83 := (R u88 (R u87 (R u71 Z1161 71) 87) 88)
  have u95 := (R u88 (R u87 (R u71 Z1163 71) 87) 88)
  have u119 := (R u88 (R u87 (R u71 Z1165 71) 87) 88)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s13709 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6472 u85 85),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u62 Z1519 62),(R u121 Z2957 121),Z5193⟩,⟨⟨Z459,(R Z7006 u95 95),Z459,Z459⟩,(R (R Z1921 u69 69) u103 103),Z3452,Z5426⟩,⟨(R u7 Z707 7),Z2239,Z3854,(R (R Z5752 u63 63) u127 127)⟩,⟨(R u88 Z1219 88),(R Z2501 u128 128),(R (R Z4647 u63 63) u127 127),Z5930⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6636,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z1698 65),(R u57 Z3034 57),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R Z517 u12 12),(R Z7366 u95 95),(R Z517 u12 12),(R Z517 u12 12)⟩,(R u7 Z1990 7),Z3531,(R (R (R Z5498 u63 63) u114 114) u127 127)⟩,⟨Z800,(R u76 Z2287 76),(R Z4099 u114 114),(R (R Z5785 u63 63) u127 127)⟩,⟨(R u28 Z1302 28),(R u52 Z2619 52),Z4924,Z6079⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6823 u85 85),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1791,(R u126 (R u121 Z3155 121) 126),(R (R Z5311 u63 63) u127 127)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z7769 u95 95),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,Z2083,Z3674,(R (R (R Z5576 u63 63) u114 114) u127 127)⟩,⟨(R Z915 u114 114),(R u126 Z2380 126),Z4255,(R (R Z5822 u63 63) u127 127)⟩,⟨(R (R Z1390 u92 92) u95 95),(R u52 (R u36 Z2680 36) 52),Z5047,(R Z6232 u119 119)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6893,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u36 Z1833 36),Z3352,Z5395⟩,⟨Z654,(R Z2162 u46 46),Z3758,(R (R Z5631 u63 63) u127 127)⟩,⟨Z1032,(R Z2427 u63 63),(R (R Z4467 u63 63) u127 127),(R Z5853 u114 114)⟩,⟨Z1447,(R u126 Z2818 126),(R (R Z5126 u63 63) u127 127),(R Z6352 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6492 u85 85) u119 119),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1578 u23 23) u63 63),(R u121 Z2961 121),(R (R Z5207 u63 63) u127 127)⟩,⟨⟨Z476,(R Z7112 u85 85),Z476,Z476⟩,(R (R Z1948 u46 46) u54 54),Z3458,(R (R Z5463 u63 63) u127 127)⟩,⟨(R u7 Z716 7),(R u36 Z2244 36),Z3873,(R (R Z5760 u63 63) u127 127)⟩,⟨Z1235,(R u57 Z2509 57),(R Z4679 u114 114),(R Z5996 u95 95)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6656,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z1704 65),(R u121 Z3058 121),Z5283⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z7457 u95 95),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,(R u7 Z1996 7),Z3581,Z5506⟩,⟨(R u1 Z823 1),Z2310,Z4139,(R Z5790 u114 114)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R Z2661 u83 83) u116 116) u119 119),Z4953,(R Z6124 u85 85)⟩⟩,⟨⟨⟨Z269,(R Z6852 u95 95),Z269,Z269⟩,(R (R (R Z1816 u67 67) u100 100) u103 103),(R u62 Z3190 62),Z5338⟩,⟨⟨Z609,(R Z7777 u95 95),Z609,Z609⟩,(R u121 Z2112 121),Z3707,Z5584⟩,⟨(R Z942 u23 23),(R u126 Z2388 126),(R Z4291 u114 114),(R (R Z5831 u63 63) u127 127)⟩,⟨(R u28 Z1395 28),(R u52 (R u36 Z2686 36) 52),Z5071,(R Z6260 u95 95)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6897,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u52 (R u36 Z1837 36) 52),Z3382,(R (R Z5402 u63 63) u127 127)⟩,⟨(R Z677 u46 46),Z2187,Z3778,(R (R Z5649 u63 63) u127 127)⟩,⟨Z1082,(R (R (R Z2451 u79 79) u103 103) u127 127),Z4539,(R Z5858 u114 114)⟩,⟨Z1472,(R (R Z2851 u23 23) u63 63),(R (R Z5164 u63 63) u127 127),Z6380⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6584 u95 95),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1630 u24 24) u64 64),(R u62 (R u57 Z2966 57) 62),Z5222⟩,⟨⟨(R u76 Z480 76),(R (R Z7218 u83 83) u95 95),(R u76 Z480 76),(R u76 Z480 76)⟩,Z1971,Z3495,(R Z5475 u114 114)⟩,⟨(R u7 Z725 7),(R u36 Z2256 36),Z3877,(R (R Z5773 u63 63) u127 127)⟩,⟨(R u121 Z1265 121),(R u121 Z2547 121),(R (R Z4719 u63 63) u127 127),(R Z6028 u119 119)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6680,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u36 Z1724 36),(R u52 (R u28 Z3080 28) 52),Z5296⟩,⟨⟨(R u76 Z577 76),(R Z7536 u95 95),(R u76 Z577 76),(R u76 Z577 76)⟩,(R u36 Z2042 36),Z3610,(R (R Z5541 u63 63) u127 127)⟩,⟨Z882,Z2325,Z4211,(R (R Z5801 u63 63) u127 127)⟩,⟨(R u28 Z1347 28),(R (R Z2665 u83 83) u119 119),Z4971,(R Z6184 u83 83)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z6864,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,(R u52 (R u36 Z1824 36) 52),(R u126 Z3207 126),Z5348⟩,⟨⟨Z635,Z7808,Z635,Z635⟩,(R u121 Z2121 121),Z3716,(R (R Z5607 u63 63) u127 127)⟩,⟨Z973,(R u126 Z2394 126),(R Z4347 u114 114),(R (R Z5837 u63 63) u127 127)⟩,⟨(R u28 Z1401 28),(R Z2766 u119 119),Z5092,Z6284⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z6947 u85 85),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1885,Z3388,(R (R Z5411 u63 63) u127 127)⟩,⟨Z683,Z2207,Z3806,Z5715⟩,⟨(R (R Z1102 u24 24) u54 54),Z2463,(R Z4567 u114 114),(R (R (R Z5862 u63 63) u114 114) u127 127)⟩,⟨(R u62 Z1504 62),(R u57 Z2943 57),(R Z5180 u114 114),(R Z6424 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6612,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z1689 65),(R u126 (R u121 Z2992 121) 126),(R Z5241 u114 114)⟩,⟨⟨Z486,(R Z7261 u95 95),Z486,Z486⟩,Z1975,Z3506,Z5490⟩,⟨(R Z780 u12 12),(R u76 Z2275 76),Z4055,(R (R (R Z5778 u63 63) u114 114) u127 127)⟩,⟨(R u121 Z1274 121),(R u52 Z2563 52),Z4914,(R Z6056 u85 85)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z6713,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,(R (R Z1759 u100 100) u114 114),Z3124,Z5305⟩,⟨⟨(R u76 Z590 76),(R (R Z7602 u83 83) u95 95),(R u76 Z590 76),(R u76 Z590 76)⟩,(R (R Z2077 u100 100) u103 103),Z3620,Z5562⟩,⟨Z901,Z2345,(R Z4231 u114 114),Z5812⟩,⟨Z1358,(R u52 (R u36 Z2674 36) 52),(R (R Z4990 u63 63) u127 127),Z6208⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6887,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u52 (R u36 Z1828 36) 52),Z3326,(R (R Z5372 u63 63) u127 127)⟩,⟨(R Z650 u69 69),Z2145,Z3739,(R (R Z5616 u63 63) u127 127)⟩,⟨(R u52 (R u28 Z985 28) 52),Z2406,(R Z4399 u114 114),Z5848⟩,⟨(R u28 Z1409 28),(R u126 Z2806 126),Z5108,(R Z6316 u95 95)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z6976 u85 85),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1903,Z3427,(R (R Z5416 u63 63) u127 127)⟩,⟨(R Z701 u94 94),Z2232,Z3825,(R (R (R Z5742 u63 63) u114 114) u127 127)⟩,⟨(R u88 (R u87 Z1212 87) 88),Z2485,(R Z4599 u114 114),Z5869⟩,⟨(R u62 Z1513 62),(R u121 Z2950 121),(R (R Z5186 u63 63) u127 127),(R (R Z6448 u83 83) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z6476 u85 85),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u62 Z1520 62),(R u121 Z2958 121),Z5197⟩,⟨⟨(R Z461 u12 12),(R (R Z7008 u95 95) u119 119),(R Z461 u12 12),(R Z461 u12 12)⟩,(R (R Z1923 u69 69) u103 103),Z3454,Z5427⟩,⟨(R u7 Z710 7),Z2241,Z3861,Z5754⟩,⟨(R u88 Z1221 88),(R Z2503 u128 128),(R Z4651 u114 114),Z5968⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6640,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z1700 65),(R u121 Z3046 121),(R Z5271 u114 114)⟩,⟨⟨(R Z518 u12 12),(R Z7367 u95 95),(R Z518 u12 12),(R Z518 u12 12)⟩,(R u7 Z1992 7),Z3533,Z5499⟩,⟨(R u76 Z803 76),(R Z2289 u100 100),Z4107,Z5786⟩,⟨Z1305,(R u52 Z2620 52),Z4935,Z6080⟩⟩,⟨⟨⟨Z247,(R Z6848 u95 95),Z247,Z247⟩,Z1805,(R u126 (R u121 Z3156 121) 126),(R (R Z5312 u63 63) u127 127)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z7771 u95 95),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,(R u57 Z2086 57),Z3675,Z5577⟩,⟨Z926,(R u126 Z2382 126),Z4263,(R Z5825 u114 114)⟩,⟨(R (R Z1391 u83 83) u92 92),(R u52 (R u36 Z2682 36) 52),Z5049,(R Z6244 u83 83)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6894,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u52 (R u36 Z1834 36) 52),Z3355,(R (R Z5396 u63 63) u127 127)⟩,⟨Z657,Z2183,Z3759,(R Z5638 u114 114)⟩,⟨(R Z1044 u23 23),Z2428,Z4519,(R Z5854 u114 114)⟩,⟨Z1461,(R Z2821 u114 114),Z5148,(R Z6356 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6572 u95 95),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1579 u23 23) u63 63),(R u121 Z2962 121),Z5215⟩,⟨⟨(R u76 Z477 76),(R Z7137 u95 95),(R u76 Z477 76),(R u76 Z477 76)⟩,(R (R Z1949 u46 46) u54 54),Z3469,Z5466⟩,⟨(R u7 Z719 7),(R u36 Z2247 36),Z3874,Z5766⟩,⟨(R u57 Z1239 57),(R u57 Z2512 57),(R Z4683 u114 114),Z6004⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6660,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1706,(R u121 Z3059 121),(R (R Z5284 u63 63) u127 127)⟩,⟨⟨(R u76 Z573 76),(R Z7506 u85 85),(R u76 Z573 76),(R u76 Z573 76)⟩,(R u7 Z1997 7),Z3585,(R (R Z5507 u63 63) u127 127)⟩,⟨Z864,(R Z2316 u46 46),(R (R Z4187 u63 63) u127 127),Z5794⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z2662 u83 83) u116 116) u119 119),Z4962,(R Z6136 u95 95)⟩⟩,⟨⟨⟨Z291,Z6856,Z291,Z291⟩,(R u36 Z1819 36),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R Z5339 u63 63) u127 127)⟩,⟨⟨Z615,(R (R Z7793 u95 95) u119 119),Z615,Z615⟩,(R u121 Z2115 121),Z3710,(R (R Z5585 u63 63) u127 127)⟩,⟨(R Z943 u23 23),(R u126 Z2390 126),(R (R Z4311 u63 63) u127 127),Z5833⟩,⟨(R u28 Z1396 28),Z2732,Z5086,Z6264⟩⟩,⟨⟨⟨Z387,Z6898,Z387,Z387⟩,(R u52 (R u36 Z1838 36) 52),Z3384,(R (R (R Z5407 u63 63) u114 114) u127 127)⟩,⟨(R Z678 u46 46),Z2188,Z3780,Z5650⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R (R Z2452 u79 79) u103 103) u127 127),Z4543,(R (R (R Z5859 u63 63) u114 114) u127 127)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u95 95),Z2878,(R (R Z5171 u63 63) u127 127),(R (R Z6404 u83 83) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6592 u95 95),Z35,Z35⟩,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R u62 (R u57 Z2970 57) 62),Z5233⟩,⟨⟨(R u76 Z482 76),(R Z7223 u83 83),(R u76 Z482 76),(R u76 Z482 76)⟩,Z1972,Z3501,Z5484⟩,⟨Z758,(R u36 Z2259 36),Z3878,(R Z5775 u114 114)⟩,⟨(R u121 Z1268 121),(R u121 Z2548 121),(R (R Z4731 u63 63) u127 127),Z6030⟩⟩,⟨⟨⟨Z141,(R Z6688 u119 119),Z141,Z141⟩,(R u36 Z1726 36),(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R u76 Z579 76),(R (R Z7597 u83 83) u95 95),(R u76 Z579 76),(R u76 Z579 76)⟩,Z2044,Z3613,(R Z5545 u114 114)⟩,⟨Z885,Z2336,Z4215,(R (R (R Z5806 u63 63) u114 114) u127 127)⟩,⟨(R u28 Z1349 28),(R u52 Z2667 52),Z4977,(R Z6188 u85 85)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z6874,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,(R u36 Z1825 36),(R (R u126 (R Z3210 u94 94) 126) u128 128),Z5350⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z7823,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,(R u121 Z2123 121),Z3733,Z5608⟩,⟨(R u52 (R u28 Z979 28) 52),Z2396,(R (R Z4367 u63 63) u127 127),(R (R (R Z5842 u63 63) u114 114) u127 127)⟩,⟨(R u28 Z1403 28),(R (R Z2767 u85 85) u119 119),Z5093,(R Z6292 u119 119)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R (R Z6962 u83 83) u95 95),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1888,Z3413,Z5413⟩,⟨Z685,Z2212,Z3808,(R (R Z5716 u63 63) u127 127)⟩,⟨(R u88 Z1114 88),(R (R Z2475 u46 46) u64 64),Z4575,Z5866⟩,⟨(R u62 Z1507 62),(R u57 Z2945 57),(R Z5181 u114 114),(R Z6428 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6616,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z1692 65),(R u126 (R u121 Z2997 121) 126),Z5243⟩,⟨⟨Z493,(R Z7262 u95 95),Z493,Z493⟩,Z1976,Z3519,(R (R Z5493 u63 63) u127 127)⟩,⟨(R Z783 u12 12),(R u76 Z2278 76),Z4083,Z5781⟩,⟨(R u121 Z1279 121),(R u52 Z2576 52),Z4919,(R Z6067 u95 95)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6755 u95 95),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1762 u100 100) u114 114),(R u62 (R u57 Z3129 57) 62),Z5308⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z7652 u85 85) u95 95),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,(R (R (R Z2078 u72 72) u100 100) u103 103),Z3645,(R (R Z5565 u63 63) u127 127)⟩,⟨Z904,Z2346,Z4239,(R (R Z5813 u63 63) u127 127)⟩,⟨Z1359,(R u52 (R u36 Z2676 36) 52),Z5019,Z6212⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z6888 u83 83),(R u7 Z308 7),(R u7 Z308 7)⟩,(R u52 (R u36 Z1830 36) 52),Z3331,(R (R Z5381 u63 63) u127 127)⟩,⟨(R (R Z651 u69 69) u79 79),(R Z2157 u46 46),Z3741,(R Z5619 u114 114)⟩,⟨(R u52 (R u28 Z990 28) 52),Z2408,Z4407,(R (R Z5849 u63 63) u127 127)⟩,⟨(R u28 Z1412 28),(R u126 Z2807 126),Z5113,Z6324⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z6977 u85 85),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1914,Z3428,(R (R Z5417 u63 63) u127 127)⟩,⟨(R Z702 u94 94),Z2233,Z3830,Z5745⟩,⟨(R u88 (R u87 Z1213 87) 88),Z2487,Z4607,(R (R Z5870 u63 63) u127 127)⟩,⟨(R u62 Z1515 62),(R u121 Z2954 121),Z5188,(R (R Z6457 u85 85) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6480 u85 85),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1554,(R u121 Z2959 121),(R Z5202 u114 114)⟩,⟨⟨(R u76 Z469 76),(R Z7044 u95 95),(R u76 Z469 76),(R u76 Z469 76)⟩,Z1924,Z3455,(R (R Z5430 u63 63) u127 127)⟩,⟨(R u7 Z713 7),Z2242,Z3866,Z5757⟩,⟨(R u88 Z1223 88),(R Z2504 u128 128),Z4659,(R Z5980 u83 83)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6644,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z1701 65),(R u121 Z3047 121),Z5275⟩,⟨⟨Z519,(R (R Z7414 u83 83) u95 95),Z519,Z519⟩,(R u7 Z1993 7),Z3534,(R (R Z5502 u63 63) u127 127)⟩,⟨(R (R Z808 u72 72) u79 79),Z2295,(R (R Z4119 u63 63) u127 127),(R (R Z5787 u63 63) u127 127)⟩,⟨Z1313,(R u52 Z2623 52),(R (R Z4936 u63 63) u127 127),(R Z6100 u119 119)⟩⟩,⟨⟨⟨Z259,(R Z6849 u95 95),Z259,Z259⟩,(R (R (R Z1813 u67 67) u100 100) u103 103),(R u126 (R u121 Z3157 121) 126),Z5325⟩,⟨⟨Z599,(R Z7772 u95 95),Z599,Z599⟩,(R u57 Z2089 57),Z3677,(R (R Z5580 u63 63) u127 127)⟩,⟨(R Z938 u23 23),(R u126 Z2384 126),Z4275,(R (R (R Z5827 u63 63) u114 114) u127 127)⟩,⟨(R (R (R Z1392 u83 83) u92 92) u95 95),(R u52 (R u36 Z2683 36) 52),Z5054,(R Z6247 u85 85)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6895,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u52 (R u36 Z1835 36) 52),Z3357,Z5399⟩,⟨(R Z675 u46 46),Z2185,Z3762,(R (R (R Z5642 u63 63) u114 114) u127 127)⟩,⟨Z1076,(R (R Z2449 u79 79) u103 103),Z4527,(R Z5855 u114 114)⟩,⟨Z1469,Z2826,(R (R Z5156 u63 63) u127 127),(R Z6368 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6576 u95 95),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1606,(R u121 Z2963 121),Z5220⟩,⟨⟨(R u76 Z478 76),(R Z7142 u95 95),(R u76 Z478 76),(R u76 Z478 76)⟩,Z1951,Z3470,(R Z5467 u114 114)⟩,⟨(R u7 Z720 7),(R u36 Z2250 36),Z3875,(R (R Z5767 u63 63) u127 127)⟩,⟨(R u57 Z1242 57),(R u57 Z2518 57),(R (R (R Z4691 u63 63) u114 114) u127 127),Z6008⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6664,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1712,(R u121 Z3060 121),Z5290⟩,⟨⟨(R u76 Z574 76),(R Z7531 u95 95),(R u76 Z574 76),(R u76 Z574 76)⟩,Z2030,Z3589,(R (R Z5508 u63 63) u127 127)⟩,⟨Z875,(R Z2318 u46 46),Z4199,(R (R Z5795 u63 63) u127 127)⟩,⟨Z1341,(R (R Z2663 u83 83) u116 116),Z4964,Z6148⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z6858,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u52 (R u36 Z1821 36) 52),(R u126 Z3197 126),Z5341⟩,⟨⟨Z620,Z7798,Z620,Z620⟩,(R u121 Z2117 121),Z3712,(R (R Z5586 u63 63) u127 127)⟩,⟨Z970,(R u126 Z2391 126),Z4313,(R (R Z5834 u63 63) u127 127)⟩,⟨(R u28 Z1398 28),Z2735,(R (R Z5087 u63 63) u127 127),Z6268⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z6900 u119 119),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1871,Z3385,Z5409⟩,⟨Z679,Z2189,Z3782,(R (R Z5652 u63 63) u127 127)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R (R Z2453 u79 79) u103 103) u127 127),Z4555,(R Z5860 u114 114)⟩,⟨(R (R (R Z1497 u85 85) u94 94) u95 95),(R u88 Z2920 88),(R (R Z5177 u63 63) u127 127),(R (R Z6415 u83 83) u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6600 u95 95) u119 119),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1659,(R u62 (R u57 Z2971 57) 62),(R (R Z5234 u63 63) u127 127)⟩,⟨⟨Z483,(R Z7224 u83 83),Z483,Z483⟩,Z1973,Z3503,Z5486⟩,⟨Z774,Z2271,Z3879,(R Z5776 u114 114)⟩,⟨(R u121 Z1270 121),(R u121 Z2550 121),Z4906,Z6032⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z6700 u119 119),(R u36 Z160 36),(R u36 Z160 36)⟩,Z1729,(R (R Z3120 u92 92) u128 128),(R Z5301 u114 114)⟩,⟨⟨(R u76 Z585 76),(R (R Z7598 u83 83) u95 95),(R u76 Z585 76),(R u76 Z585 76)⟩,(R u36 Z2047 36),Z3615,Z5549⟩,⟨Z892,Z2342,Z4223,Z5809⟩,⟨(R u28 Z1350 28),(R u52 (R u36 Z2669 36) 52),(R (R Z4978 u63 63) u127 127),(R Z6199 u95 95)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6884,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u52 (R u36 Z1826 36) 52),Z3319,(R (R Z5351 u63 63) u127 127)⟩,⟨(R (R Z647 u69 69) u79 79),(R u121 Z2126 121),Z3737,(R Z5611 u114 114)⟩,⟨(R u52 Z980 52),Z2401,Z4371,Z5845⟩,⟨(R u28 Z1405 28),(R (R Z2771 u85 85) u119 119),Z5095,(R Z6300 u83 83)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z6974 u85 85),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1893,Z3422,(R (R Z5414 u63 63) u127 127)⟩,⟨Z689,Z2220,Z3809,(R (R Z5724 u63 63) u127 127)⟩,⟨(R (R Z1127 u85 85) u94 94),(R (R Z2477 u46 46) u64 64),(R (R Z4587 u63 63) u127 127),(R (R Z5867 u63 63) u127 127)⟩,⟨(R u62 Z1509 62),(R u57 Z2947 57),(R (R (R Z5182 u63 63) u114 114) u127 127),(R Z6432 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6620,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u65 Z1694 65),(R u126 (R u121 Z2998 121) 126),Z5245⟩,⟨⟨(R Z514 u12 12),(R Z7337 u85 85),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u7 Z1984 7),Z3522,(R Z5494 u114 114)⟩,⟨(R u76 Z796 76),(R u76 Z2281 76),Z4087,(R (R Z5782 u63 63) u127 127)⟩,⟨(R u121 Z1280 121),(R Z2585 u54 54),(R (R Z4920 u63 63) u127 127),(R Z6068 u95 95)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z6809 u83 83) u95 95),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1764 u100 100) u114 114),(R u62 (R u57 Z3130 57) 62),(R (R Z5309 u63 63) u127 127)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z7656 u85 85) u95 95),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,(R (R (R Z2079 u72 72) u100 100) u103 103),Z3663,Z5570⟩,⟨Z907,Z2347,Z4243,(R (R Z5815 u63 63) u127 127)⟩,⟨(R (R (R Z1388 u83 83) u92 92) u95 95),(R u52 Z2677 52),Z5032,Z6216⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R Z6889 u85 85),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,(R u36 Z1831 36),Z3341,Z5388⟩,⟨Z652,(R Z2159 u46 46),Z3754,Z5623⟩,⟨(R u88 Z1008 88),(R Z2425 u63 63),(R (R Z4419 u63 63) u127 127),(R (R Z5851 u63 63) u127 127)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R u126 Z2812 126),(R (R Z5114 u63 63) u127 127),Z6328⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z7001 u95 95),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1919 u69 69) u103 103),Z3443,Z5418⟩,⟨(R Z703 u94 94),Z2236,Z3833,Z5748⟩,⟨(R u88 (R u87 Z1215 87) 88),Z2489,(R Z4627 u114 114),(R (R Z5871 u63 63) u127 127)⟩,⟨(R u62 Z1516 62),(R u121 Z2955 121),Z5190,(R (R Z6460 u85 85) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6484 u85 85),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1577 u23 23) u63 63),(R u121 Z2960 121),Z5206⟩,⟨⟨Z472,(R (R Z7098 u83 83) u95 95),Z472,Z472⟩,(R (R Z1945 u46 46) u54 54),Z3456,(R (R Z5442 u63 63) u127 127)⟩,⟨(R u7 Z714 7),Z2243,Z3868,Z5759⟩,⟨(R u88 Z1226 88),(R Z2506 u128 128),(R (R Z4671 u63 63) u127 127),(R Z5984 u85 85)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6652 u119 119),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z1703 65),(R u121 Z3048 121),(R (R Z5276 u63 63) u127 127)⟩,⟨⟨(R u76 Z529 76),(R Z7428 u85 85),(R u76 Z529 76),(R u76 Z529 76)⟩,(R u7 Z1995 7),Z3566,(R (R Z5505 u63 63) u127 127)⟩,⟨(R u1 Z814 1),Z2308,Z4131,(R (R Z5788 u63 63) u127 127)⟩,⟨(R (R Z1336 u92 92) u94 94),Z2632,Z4952,(R Z6120 u83 83)⟩⟩,⟨⟨⟨Z267,(R Z6851 u95 95),Z267,Z267⟩,(R (R (R Z1814 u67 67) u100 100) u103 103),(R u62 Z3183 62),(R (R Z5326 u63 63) u127 127)⟩,⟨⟨Z606,(R Z7773 u95 95),Z606,Z606⟩,(R u57 Z2095 57),Z3679,(R (R Z5583 u63 63) u127 127)⟩,⟨(R Z940 u23 23),(R u126 Z2386 126),Z4279,Z5828⟩,⟨(R (R Z1393 u83 83) u95 95),(R u52 (R u36 Z2685 36) 52),(R (R Z5056 u63 63) u127 127),(R Z6248 u85 85)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6896,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u36 Z1836 36),Z3372,Z5401⟩,⟨(R Z676 u46 46),Z2186,Z3763,(R (R Z5646 u63 63) u127 127)⟩,⟨Z1081,(R (R Z2450 u79 79) u127 127),(R Z4531 u114 114),(R (R (R Z5856 u63 63) u114 114) u127 127)⟩,⟨Z1470,(R (R Z2850 u23 23) u63 63),Z5158,Z6376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6580 u95 95),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u28 Z1612 28),(R u121 Z2964 121),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨(R u76 Z479 76),(R Z7193 u95 95),(R u76 Z479 76),(R u76 Z479 76)⟩,Z1954,Z3472,(R (R Z5472 u63 63) u127 127)⟩,⟨(R u7 Z722 7),(R u36 Z2253 36),Z3876,Z5772⟩,⟨(R u57 Z1248 57),(R u121 Z2544 121),Z4711,Z6020⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6672 u119 119),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u36 Z1723 36),Z3071,(R (R Z5291 u63 63) u127 127)⟩,⟨⟨(R u76 Z576 76),(R Z7535 u95 95),(R u76 Z576 76),(R u76 Z576 76)⟩,(R u36 Z2041 36),Z3596,Z5519⟩,⟨Z879,(R Z2320 u46 46),Z4203,Z5800⟩,⟨(R u28 Z1346 28),(R (R (R Z2664 u83 83) u116 116) u119 119),Z4966,Z6176⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z6859,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,(R u36 Z1822 36),(R u126 Z3198 126),(R Z5346 u114 114)⟩,⟨⟨Z621,Z7799,Z621,Z621⟩,(R u121 Z2119 121),Z3713,(R Z5602 u114 114)⟩,⟨(R u28 Z972 28),(R u126 Z2393 126),Z4319,(R (R Z5836 u63 63) u127 127)⟩,⟨(R u28 Z1399 28),(R Z2744 u54 54),Z5089,Z6272⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z6920 u85 85),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1879,Z3386,Z5410⟩,⟨Z680,Z2196,Z3801,Z5714⟩,⟨(R Z1101 u54 54),Z2454,Z4559,(R (R (R Z5861 u63 63) u114 114) u127 127)⟩,⟨(R (R Z1498 u85 85) u94 94),(R u57 Z2942 57),(R Z5178 u114 114),(R (R Z6416 u83 83) u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6604,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z1672 1),(R u62 (R u57 Z2972 57) 62),Z5236⟩,⟨⟨Z485,(R Z7258 u95 95),Z485,Z485⟩,Z1974,Z3505,(R (R Z5487 u63 63) u127 127)⟩,⟨(R Z779 u12 12),(R u76 Z2272 76),Z3881,(R Z5777 u114 114)⟩,⟨(R u121 Z1271 121),(R u121 Z2551 121),Z4908,(R Z6052 u83 83)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z6708 u119 119),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1743,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z5302 u63 63) u114 114) u127 127)⟩,⟨⟨(R u76 Z587 76),(R (R Z7601 u83 83) u95 95),(R u76 Z587 76),(R u76 Z587 76)⟩,Z2070,Z3618,(R (R Z5550 u63 63) u127 127)⟩,⟨Z895,Z2344,Z4227,(R (R Z5810 u63 63) u127 127)⟩,⟨Z1352,(R u52 (R u36 Z2672 36) 52),Z4989,(R Z6200 u95 95)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z6886,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u36 Z1827 36),Z3323,Z5371⟩,⟨(R (R Z649 u69 69) u79 79),(R u121 Z2128 121),Z3738,Z5615⟩,⟨(R u28 Z984 28),Z2402,Z4383,(R (R Z5846 u63 63) u127 127)⟩,⟨(R u28 Z1407 28),(R u126 Z2800 126),(R (R Z5101 u63 63) u127 127),(R Z6304 u85 85)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z6975 u85 85),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1902,Z3425,Z5415⟩,⟨Z693,Z2222,Z3823,(R (R Z5731 u63 63) u127 127)⟩,⟨(R u88 (R u87 Z1209 87) 88),(R (R Z2480 u46 46) u64 64),Z4595,(R (R Z5868 u63 63) u127 127)⟩,⟨(R u62 Z1510 62),(R u57 Z2948 57),Z5185,(R Z6436 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z6632,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z1695 65),(R u57 Z3033 57),(R (R Z5246 u63 63) u127 127)⟩,⟨⟨(R Z515 u12 12),(R Z7362 u95 95),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u7 Z1987 7),Z3527,(R Z5497 u114 114)⟩,⟨(R u76 Z797 76),(R u76 Z2284 76),Z4095,Z5784⟩,⟨Z1288,Z2613,Z4923,Z6076⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6814 u83 83),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1765,(R u62 (R u57 Z3131 57) 62),Z5310⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z7675 u85 85),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,(R (R (R Z2081 u72 72) u100 100) u103 103),Z3671,(R Z5575 u114 114)⟩,⟨(R Z913 u114 114),(R u126 Z2377 126),(R (R Z4251 u63 63) u127 127),(R (R Z5816 u63 63) u127 127)⟩,⟨(R (R (R Z1389 u83 83) u92 92) u95 95),(R u52 (R u36 Z2678 36) 52),(R (R (R Z5046 u63 63) u114 114) u127 127),Z6224⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6892 u95 95),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u52 (R u36 Z1832 36) 52),Z3351,(R (R Z5389 u63 63) u127 127)⟩,⟨Z653,(R Z2161 u46 46),Z3756,(R (R Z5624 u63 63) u127 127)⟩,⟨(R (R (R Z1020 u83 83) u92 92) u116 116),(R Z2426 u63 63),Z4455,(R (R Z5852 u63 63) u127 127)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R u126 Z2813 126),Z5122,(R Z6348 u119 119)⟩⟩,⟨⟨⟨Z440,(R Z7005 u95 95),Z440,Z440⟩,(R (R Z1920 u69 69) u103 103),Z3445,Z5423⟩,⟨(R Z704 u94 94),Z2238,Z3837,(R (R Z5749 u63 63) u127 127)⟩,⟨(R u88 (R u87 Z1217 87) 88),Z2491,Z4635,(R (R Z5872 u63 63) u127 127)⟩,⟨(R u62 Z1518 62),(R u121 Z2956 121),(R (R Z5192 u63 63) u127 127),(R Z6468 u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13709 ok13709)
