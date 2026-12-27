import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s44393 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 1044957172628963398) (lf 57349)) (node (lf 4228112407) (lf 7822194189957278826520) (lf 4228112407) (lf 4228112407)) (node (lf 4094074909) (lf 918833285130944564) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457250336) (lf 972867688861040652) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 42334217707533) (lf 3441021) (lf 42334217707533) (lf 42334217707533)) (node (lf 99517413531813) (lf 8412471988117571960860) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575395639430) (lf 1026932871938015304) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608659625) (lf 7674728321559367811092) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1812127763) (lf 92368305848360) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 6641602578033813061672) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966989007) (lf 1026938369496318038) (lf 14966989007) (lf 14966989007)) (node (lf 8121147479) (lf 127557845598234) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330320810210796666888) (lf 112158239719435) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3959857203) (lf 8043591158634331406380) (lf 3959857203) (lf 3959857203)) (node (lf 122610110882003) (lf 6493992579054663139336) (lf 122610110882003) (lf 122610110882003)) (node (lf 3277089) (lf 1044957170481479718) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 3473755) (lf 1597575) (lf 1597575)) (node (lf 18143888220177) (lf 810731503863889944) (lf 18143888220177) (lf 18143888220177)) (node (lf 4765294659) (lf 918833288083767348) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 972886380558991372) (lf 15504007331) (lf 15504007331))) (node (node (lf 647185) (lf 756688309610414104) (lf 647185) (lf 647185)) (node (lf 11342766243) (lf 6862999529118679597084) (lf 11342766243) (lf 11342766243)) (node (lf 99740291233317385788735498) (lf 119854821228616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 7010456384819777716246) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46731190542357) (lf 918833285130780679) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538393350157) (lf 8633886966795087544360) (lf 33538393350157) (lf 33538393350157)) (node (lf 6510223433) (lf 1035947769116541018) (lf 6510223433) (lf 6510223433)) (node (lf 3187075) (lf 972885282389524512) (lf 3187075) (lf 3187075))) (node (node (lf 972865490711117960) (lf 1035947767908483083) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 93091568025196665124454420) (lf 954857684640268332) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571270) (lf 972874285662470152) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3391789) (lf 1071975469979385898) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3359079) (lf 4630683653) (lf 4630683653)) (node (lf 2617548835) (lf 8043735262827291246616) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021443) (lf 981883682867068980) (lf 55531042021443) (lf 55531042021443)) (node (lf 125909249589412) (lf 7674521155976508391444) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1302663) (lf 83571944390680) (lf 1302663) (lf 1302663)) (node (lf 2751766537) (lf 837755300651417628) (lf 2751766537) (lf 2751766537)) (node (lf 1679437) (lf 8412679180088710447180) (lf 1679437) (lf 1679437)) (node (lf 131407411994799) (lf 972874286601994262) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117110136348821) (lf 1053941278180196404) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 918826689403387944) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 999913474338046032) (lf 14698586323) (lf 14698586323)) (node (lf 3178765) (lf 972868789983297572) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539944263818) (lf 125352379449355) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 135251876954262) (lf 8634031084182186917932) (lf 135251876954262) (lf 135251876954262)) (node (lf 1558297154224275482) (lf 1071975467697684488) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277113) (lf 999917876343980080) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79791760605869320014209030) (lf 3359091) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 29140078370853) (lf 1026904284635856920) (lf 29140078370853) (lf 29140078370853)) (node (lf 125358554259650) (lf 8633995063081749282874) (lf 125358554259650) (lf 125358554259650)) (node (lf 135805324288199) (lf 8781388850795878055956) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5436088337) (lf 1035913685262712860) (lf 5436088337) (lf 5436088337)) (node (lf 1044931881915957384) (lf 963856088607408156) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114362968260748) (lf 963886876543598676) (lf 114362968260748) (lf 114362968260748)) (node (lf 679987) (lf 1071975468637208598) (lf 679987) (lf 679987))) (node (node (lf 118208171548823) (lf 119856096297032) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452263) (lf 8486484150990983086120) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 972858892499451912) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293463) (lf 1044928583178731558) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397517) (lf 8486204919017992585240) (lf 88521223397517) (lf 88521223397517)) (node (lf 32439015923739) (lf 8486529189186280128556) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338135) (lf 8191020978444014092300) (lf 6510338135) (lf 6510338135)) (node (lf 3227975) (lf 1044946177378304068) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548869) (lf 3375445) (lf 999917878088810570) (lf 548869)) (node (lf 10805829783) (lf 8633850929201975492632) (lf 10805829783) (lf 10805829783)) (node (lf 4228341791) (lf 98962489540660) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 972870987395973132) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 810742502202319010) (lf 6641602571436743295004) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 40136939708425) (lf 116554675683400) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542568) (lf 972886381095862292) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 14161191059) (lf 837764098019508268) (lf 14161191059) (lf 14161191059)) (node (lf 8633913991695816810634) (lf 774711501327269928) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714443) (lf 8634103164865969160278) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 6494019613846566944800) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520954929289) (lf 116556286296071) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148170899) (lf 8633886968994110799916) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 1044925282630533128) (lf 135804653084887) (lf 135804653084887)) (node (lf 3211559) (lf 7305703380186586021930) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 10625756950164884652056) (lf 918817891968155672) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 13356277955) (lf 8634031088580233429044) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 972891878117212172) (lf 1876069) (lf 1876069))) (node (node (lf 385055) (lf 810731505138958360) (lf 385055) (lf 385055)) (node (lf 15503515811) (lf 7896017197248293535772) (lf 15503515811) (lf 15503515811)) (node (lf 120410282221763) (lf 1035953265466703944) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857655943338) (lf 972865490508840982) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 46732801187861) (lf 954862086377865268) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390292645) (lf 8633913988392851816488) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027440332) (lf 125352379449440) (lf 14027440332) (lf 14027440332)) (node (lf 3293443) (lf 972886381901168672) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 126452897726560) (lf 50031738740763) (lf 50031738740763)) (node (lf 99517749035156) (lf 1026915279751938092) (lf 99517749035156) (lf 99517749035156)) (node (lf 9076798002144061472918) (lf 972885280778911752) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211569) (lf 7674728336952530599984) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3359083) (lf 581639) (lf 581639)) (node (lf 6644097059) (lf 8634031073187070640152) (lf 6644097059) (lf 6644097059)) (node (lf 55531042054213) (lf 98964100350004) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 7453178241490100633620) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695903) (lf 774704900767711243) (lf 1695903) (lf 1695903)) (node (lf 92919941079177) (lf 1053928081825792028) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 1026932871938179148) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344681134) (lf 7674728322658879438870) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 954862087519248530) (lf 102263910105146) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449468971) (lf 7896161319033439420456) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 6051162634893771505672) (lf 14430134467) (lf 14430134467)) (node (lf 3162383) (lf 972874287541518372) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 126452897874022) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120606761) (lf 8412679162496524402732) (lf 8120606761) (lf 8120606761)) (node (lf 122610245066907) (lf 5682263784414951669772) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522875) (lf 1071984266475061296) (lf 3522875) (lf 3522875)))) (node (node (node (lf 92368641532038) (lf 3375481) (lf 92368641532038) (lf 92368641532038)) (node (lf 55528894275589) (lf 8634103130781108699160) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687899719) (lf 954865383637680186) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526567) (lf 6494019607249497178132) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456909) (lf 85770967646236) (lf 11879456909) (lf 11879456909)) (node (lf 58827831894059) (lf 8412697168098940895260) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 1026937269984690260) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 7453205266386399789082) (lf 2023603) (lf 2023603))) (node (node (lf 14429708439) (lf 126453166161992) (lf 14429708439) (lf 14429708439)) (node (lf 3288703017) (lf 1035920280117837864) (lf 3288703017) (lf 3288703017)) (node (lf 972894631594852500) (lf 7305586267904576503816) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3244315) (lf 7305793449980110340134) (lf 3244315) (lf 3244315))) (node (node (lf 87971467575444) (lf 756688305114120216) (lf 87971467575444) (lf 87971467575444)) (node (lf 11584834533905444192282) (lf 1035922480349102124) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 105784551419033653416149022) (lf 7305586270103599759372) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408201) (lf 999917877686157380) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 548875) (lf 3490133) (lf 127557846040656) (lf 548875)) (node (lf 12819095707) (lf 7527082313574408159256) (lf 12819095707) (lf 12819095707)) (node (lf 1564847) (lf 98964100153396) (lf 1564847) (lf 1564847)) (node (lf 7181492323) (lf 7305703363693911605260) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (node (lf 1026919682631073957) (lf 7822194192156302082076) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1477220814650114056) (lf 116556286296136) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 61030076604459) (lf 8191291198819703324692) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013756563) (lf 1053936879865249836) (lf 12013756563) (lf 12013756563)) (node (lf 26941055131685) (lf 810740296735686696) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 1053959968602800214) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 25502318652) (lf 7305703374689027883040) (lf 25502318652) (lf 25502318652))) (node (node (lf 119307817394325) (lf 981902375571374166) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550824099) (lf 7822257251347178405932) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 7674593206973476683784) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326247) (lf 7674737340853250474026) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 10805829789) (lf 1026904284635660312) (lf 10805829789) (lf 10805829789)) (node (lf 13624729795) (lf 8412679166894570913844) (lf 13624729795) (lf 13624729795)) (node (lf 13134604253569890156580) (lf 999917873928060940) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1187979) (lf 963853892201398296) (lf 1187979) (lf 1187979)) (node (lf 26940786663461) (lf 8486313007608072929308) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509461699) (lf 126451891093576) (lf 129206509461699) (lf 129206509461699)) (node (lf 7449960551) (lf 7305658333195195957270) (lf 7449960551) (lf 7449960551))) (node (node (lf 99516071190675) (lf 981883684142137396) (lf 99516071190675) (lf 99516071190675)) (node (lf 792728653582860428) (lf 963862685005971496) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027423888) (lf 1035953266674679908) (lf 14027423888) (lf 14027423888)) (node (lf 3482023) (lf 8191291205416773091360) (lf 3482023) (lf 3482023))) (node (node (lf 120407194837147) (lf 8053850119) (lf 120407194837147) (lf 120407194837147)) (node (lf 12013854871) (lf 8043699245025388494892) (lf 12013854871) (lf 12013854871)) (node (lf 119311374647448) (lf 8191246156226359771144) (lf 119311374647448) (lf 119311374647448)) (node (lf 3391797) (lf 1044943977012838448) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1630343) (lf 3506539) (lf 1630343) (lf 1630343)) (node (lf 15235063971) (lf 8412679151501408124952) (lf 15235063971) (lf 15235063971)) (node (lf 97926090784102505085681668) (lf 8634112153373526245428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13208400238163494748198) (lf 7305631310497920057364) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1140957193) (lf 85771235688476) (lf 1140957193) (lf 1140957193)) (node (lf 128104447402121) (lf 918820092333621276) (lf 128104447402121) (lf 128104447402121)) (node (lf 1495237412451287052) (lf 8634112166567665778764) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 24696963152) (lf 8191246163922941165590) (lf 24696963152) (lf 24696963152))) (node (node (lf 10256524826167014998022) (lf 1053944576715079738) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879702699) (lf 954855488033030184) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 7674476113383164837896) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293455) (lf 972891879727824932) (lf 3293455) (lf 3293455))) (node (node (lf 33537319477269) (lf 128652189565034) (lf 33537319477269) (lf 33537319477269)) (node (lf 171531867422760) (lf 8412697176895033917484) (lf 171531867422760) (lf 171531867422760)) (node (lf 122060489244826) (lf 6272559594774731063308) (lf 122060489244826) (lf 122060489244826)) (node (lf 3309887) (lf 1044949475510583358) (lf 3309887) (lf 3309887)))) (node (node (node (lf 221195) (lf 3473785) (lf 221195) (lf 221195)) (node (lf 88255274414891845003001860) (lf 6346436651858344083484) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768226848774) (lf 1035930175722487866) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 7010555462912068419604) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940553) (lf 92368305455144) (lf 14026940553) (lf 14026940553)) (node (lf 90068884532267569981440010) (lf 1035913683048071196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 8634103163766457532500) (lf 5302214727) (lf 5302214727)) (node (lf 135255098540210) (lf 6494019610548032061466) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1677910037) (lf 9060679752) (lf 1677910037) (lf 1677910037)) (node (lf 11879702701) (lf 8634112146776456478760) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470535) (lf 1044917586049024008) (lf 52232641470535) (lf 52232641470535)) (node (lf 3375389) (lf 8191246172719034187814) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 8412471985918548705304) (lf 1302559) (lf 1302559)) (node (lf 104466155454618) (lf 7822257255745224917044) (lf 104466155454618) (lf 104466155454618)) (node (lf 1004422578034032798) (lf 7674539165976971395084) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162443) (lf 1044946177512521798) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 127558248759390) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 810731502253277208) (lf 14966841503) (lf 14966841503)) (node (lf 1564833) (lf 918833286473154612) (lf 1564833) (lf 1564833)) (node (lf 15369789635) (lf 7674728317161321299980) (lf 15369789635) (lf 15369789635))) (node (node (lf 918828891648401546) (lf 702645106632753159) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 88859811084653856798556166) (lf 8412490002516081475612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 1053959967663112264) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 127557845549076) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 29138736029715) (lf 837768490630152199) (lf 29138736029715) (lf 29138736029715)) (node (lf 24741897609229) (lf 8043591156435308150824) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223439) (lf 119854821277786) (lf 6510223439) (lf 6510223439)) (node (lf 210014640652350) (lf 7305766425083811184672) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 7969714099905612644488) (lf 1035945571368353878) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187605) (lf 8486340038001930223660) (lf 3557187605) (lf 3557187605)) (node (lf 135804653068487) (lf 1044928581165465608) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195179) (lf 8191291210914331230250) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 1409392645) (lf 1409392645)) (node (lf 10805813393) (lf 7822338305145354944536) (lf 10805813393) (lf 10805813393)) (node (lf 15235375299) (lf 981883681256456244) (lf 15235375299) (lf 15235375299)) (node (lf 128108474179749) (lf 1071984264059142156) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1695889) (lf 1035911484024225803) (lf 1695889) (lf 1695889)) (node (lf 26940786663433) (lf 837755299040804892) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 8486457149184428113996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 909391) (lf 7010555464011580047382) (lf 909391) (lf 909391))) (node (node (lf 117110136283283) (lf 1035926877187244043) (lf 117110136283283) (lf 117110136283283)) (node (lf 96768634421388) (lf 1035920280117641256) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107619411) (lf 999883787524096026) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 127557845647392) (lf 3227913) (lf 3227913))) (node (node (lf 120409073901723) (lf 1035953265466703883) (lf 120409073901723) (lf 120409073901723)) (node (lf 16577257623) (lf 7896161321232462676012) (lf 16577257623) (lf 16577257623)) (node (lf 14564360344) (lf 8191291192222633558024) (lf 14564360344) (lf 14564360344)) (node (lf 3522869) (lf 972891880533131312) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79790579942186610048679940) (lf 3441009) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12013887651) (lf 981868288093667352) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 1053944574500208698) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608643239) (lf 8781370836397368541204) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 2214731785) (lf 963856091224653852) (lf 2214731785) (lf 2214731785)) (node (lf 128104984289417) (lf 954848889352650780) (lf 128104984289417) (lf 128104984289417)) (node (lf 112713566560397) (lf 963886874932985940) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 8191291199919214952470) (lf 974947) (lf 974947))) (node (node (lf 10256777031044682629126) (lf 112159514787912) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11745452199) (lf 8634040089182418419752) (lf 11745452199) (lf 11745452199)) (node (lf 1531287650685304852) (lf 6272559592575707807752) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3162391) (lf 127557845680164) (lf 3162391) (lf 3162391))) (node (node (lf 10478020867438799962124) (lf 702645109585575960) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1531963) (lf 1026915279752134700) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 7305577262904345001996) (lf 1826911) (lf 1826911)) (node (lf 3195205) (lf 1044957172092092478) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1269899) (lf 3219847) (lf 1269899) (lf 1269899)) (node (lf 125905424130211) (lf 7527028272577902870556) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023044291) (lf 1053944575440011322) (lf 127008023044291) (lf 127008023044291)) (node (lf 8781695141208057757862) (lf 972874286467776532) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7674638256168252833928) (lf 1053934681110429736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102815948431523) (lf 1026906485001322524) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 1053958869091172436) (lf 7449731143) (lf 7449731143)) (node (lf 958517) (lf 972886381498515482) (lf 958517) (lf 958517))) (node (node (lf 18143619751945) (lf 1035940071326973963) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879686289) (lf 810742495758942252) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672326) (lf 7305631303900850290696) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3522845) (lf 1044949473899970598) (lf 3522845) (lf 3522845))) (node (node (lf 6375612447) (lf 6641602569237720039448) (lf 6375612447) (lf 6375612447)) (node (lf 4094124085) (lf 8412553066105004310580) (lf 4094124085) (lf 4094124085)) (node (lf 1004422578034032798) (lf 7453205258689818394636) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3342667) (lf 8781587036667273412678) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 90117) (lf 3490125) (lf 8781650087062056714310) (lf 90117)) (node (lf 6375596055) (lf 8043555118842196099096) (lf 6375596055) (lf 6375596055)) (node (lf 4094009373) (lf 954862082686779444) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457250336) (lf 8191093036038052151308) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 42334217805837) (lf 3473789) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905692598437) (lf 8486258964412544385052) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575865442438) (lf 1035940071326974024) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15638249700) (lf 8191237155624174780436) (lf 15638249700) (lf 15638249700))) (node (node (lf 10134659219) (lf 810742494416699399) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 6862963506918730334248) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040730831) (lf 1035945568885276758) (lf 16040730831) (lf 16040730831)) (node (lf 974951) (lf 1044957169676173338) (lf 974951) (lf 974951))) (node (node (lf 88520954929301) (lf 112159515148364) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482931) (lf 810742497369554988) (lf 1482931) (lf 1482931)) (node (lf 119311441748167) (lf 7674584199774221926408) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195173) (lf 1071984265803972646) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 53328528777241) (lf 7527109335172172431384) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033730115) (lf 954862083492184116) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 8781541968785162420236) (lf 15772442819) (lf 15772442819))) (node (node (lf 253963) (lf 774702701744422919) (lf 253963) (lf 253963)) (node (lf 11745435815) (lf 810733699665920028) (lf 11745435815) (lf 11745435815)) (node (lf 113813212455107) (lf 125351037239368) (lf 113813212455107) (lf 113813212455107)) (node (lf 129207851638955) (lf 8191048005539336503318) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 29138736029701) (lf 918833285130780683) (lf 29138736029701) (lf 29138736029701)) (node (lf 11068316686594672508964) (lf 810740299956912168) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5436416017) (lf 1053962167626055770) (lf 5436416017) (lf 5436416017)) (node (lf 3195139) (lf 8191237162221244547104) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 1035947770391609434) (lf 1269787) (lf 1269787)) (node (lf 99517816152213) (lf 963864884029227052) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 1044931879700398088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3440941) (lf 1071984266072408106) (lf 3440941) (lf 3440941)))) (node (node (node (lf 73735) (lf 3408231) (lf 73735) (lf 73735)) (node (lf 2885984291) (lf 954846690329395224) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 1026919677798645812) (lf 46734412161093) (lf 46734412161093)) (node (lf 127558718357668) (lf 972859992816402452) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1433735) (lf 83572212826136) (lf 1433735) (lf 1433735)) (node (lf 3288670217) (lf 963856087936204828) (lf 3288670217) (lf 3288670217)) (node (lf 44535388921925) (lf 963882478497087564) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407344877774) (lf 8781442895090918227990) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 810733705035423890) (lf 98965107179572) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449485359) (lf 8412634124301227360296) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 127557308424272) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 8191102056431446442020) (lf 3195149) (lf 3195149))) (node (node (lf 8043618171440365453450) (lf 125353654681700) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 135252682260630) (lf 954857687056285740) (lf 135252682260630) (lf 135252682260630)) (node (lf 1558297154224209946) (lf 1044957168468213768) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309881) (lf 127557845778480) (lf 3309881) (lf 3309881)))) (node (node (node (lf 92919001391241) (lf 3473779) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528357437477) (lf 1053925882802733080) (lf 55528357437477) (lf 55528357437477)) (node (lf 125358554316997) (lf 918836586618650682) (lf 125358554316997) (lf 125358554316997)) (node (lf 135805324288167) (lf 972868788909555732) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5436219409) (lf 1035913683047514123) (lf 5436219409) (lf 5436219409)) (node (lf 1044931881915941000) (lf 8412679153700431380508) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 112713499443340) (lf 981901273442500692) (lf 112713499443340) (lf 112713499443340)) (node (lf 13651122103079349665842) (lf 1044957169407737878) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14429659287) (lf 9328918600) (lf 14429659287) (lf 14429659287)) (node (lf 16040583343) (lf 8634058103580927934504) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 8781316786604770230280) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326231) (lf 7674638259462424887334) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 702645112806801432) (lf 86322065875085) (lf 86322065875085)) (node (lf 11584834534455804051498) (lf 8634103141776224976940) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510338127) (lf 1044916486805815308) (lf 6510338127) (lf 6510338127)) (node (lf 3260743) (lf 972891881875308612) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548871) (lf 3391829) (lf 127557845991498) (lf 548871)) (node (lf 12819112095) (lf 774702706844860440) (lf 12819112095) (lf 12819112095)) (node (lf 1432179320012783646) (lf 1026919677798449204) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 7181475939) (lf 8781415867995595816972) (lf 7181475939) (lf 7181475939))) (node (node (lf 81000834017453136398098442) (lf 3383707) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1026915284316102818) (lf 6862963500321660567580) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 44535120453641) (lf 1026937269984591944) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638249640) (lf 8781541973183208931348) (lf 15638249640) (lf 15638249640))) (node (node (lf 10403111059) (lf 94567328710700) (lf 10403111059) (lf 10403111059)) (node (lf 8633913990596238000266) (lf 8412490009113151242280) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972615) (lf 1026938370838528086) (lf 14966972615) (lf 14966972615)) (node (lf 2023655) (lf 8781415878990712094752) (lf 2023655) (lf 2023655))) (node (node (lf 119307817394327) (lf 116557293224020) (lf 119307817394327) (lf 119307817394327)) (node (lf 1532083) (lf 810742498980167724) (lf 1532083) (lf 1532083)) (node (lf 122610110881943) (lf 8781388844198808289288) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227943) (lf 7674638261661448142890) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 10625756950164884619280) (lf 954846689523990552) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624713411) (lf 954862085102796852) (lf 13624713411) (lf 13624713411)) (node (lf 55531981545509) (lf 8191291194421656813580) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 647199) (lf 83571943997464) (lf 647199) (lf 647199)) (node (lf 15503581351) (lf 8043591149838238384156) (lf 15503581351) (lf 15503581351)) (node (lf 129206375243971) (lf 1053967664244621384) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207784521898) (lf 8191075027137100775446) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 83417800140907063963435012) (lf 963869285364187188) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318390292621) (lf 837761897721184296) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912791199888) (lf 1053968763756265568) (lf 114912791199888) (lf 114912791199888)) (node (lf 3318163) (lf 8191246169420499304480) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 126450683084811) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12148048020) (lf 1035922479140896812) (lf 12148048020) (lf 12148048020)) (node (lf 9076798001593970114710) (lf 8191237149027105013768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244337) (lf 972885283463266352) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3391851) (lf 1122439) (lf 1122439)) (node (lf 11208532131) (lf 954846691940007960) (lf 11208532131) (lf 11208532131)) (node (lf 46734143692805) (lf 8486529193584326639668) (lf 46734143692805) (lf 46734143692805)) (node (lf 65427854647335) (lf 972862191839690772) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695919) (lf 810733703893778460) (lf 1695919) (lf 1695919)) (node (lf 128104447402149) (lf 85769960620060) (lf 128104447402149) (lf 128104447402149)) (node (lf 1495239061920104516) (lf 112158239883340) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407076245678) (lf 8191237156723686408214) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 954862087519273109) (lf 963872583899070522) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228243495) (lf 954855486422417448) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 6493884492663606050824) (lf 14430134419) (lf 14430134419)) (node (lf 3211535) (lf 1044931881579446308) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 126451891093515) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120606745) (lf 8634040091381441675308) (lf 8120606745) (lf 8120606745)) (node (lf 122610245001371) (lf 5903624713299868942348) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162431) (lf 972886383914434622) (lf 3162431) (lf 3162431)))) (node (node (node (lf 92369178402950) (lf 3408249) (lf 92369178402950) (lf 92369178402950)) (node (lf 88253503491431971867082756) (lf 1026904285978066968) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 963872582892437562) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 127008828350631) (lf 7305676346494193844244) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14026940557) (lf 85771236081692) (lf 14026940557) (lf 14026940557)) (node (lf 90067113590792198824411146) (lf 8486484144393913319452) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 1035944469373648980) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 972865490777276442) (lf 1859795) (lf 1859795))) (node (node (lf 7895918115861830975622) (lf 128649974579207) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3288702993) (lf 92367030583336) (lf 3288702993) (lf 3288702993)) (node (lf 117112082825364) (lf 7674521149379438624776) (lf 117112082825364) (lf 117112082825364)) (node (lf 3277083) (lf 7674728331454972461094) (lf 3277083) (lf 3277083))) (node (node (lf 87971467575436) (lf 7822176175558769311768) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911276699) (lf 1053936878858616876) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245099727) (lf 8781325796003048243212) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424585) (lf 127557845942340) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 1071975472529522768) (lf 286739)) (node (lf 14966579355) (lf 7822230218754297856024) (lf 14966579355) (lf 14966579355)) (node (lf 1564831) (lf 7822338320538517733428) (lf 1564831) (lf 1564831)) (node (lf 6913024035) (lf 7674638245168773726220) (lf 6913024035) (lf 6913024035))) (node (node (lf 112711552966797) (lf 3506559) (lf 112711552966797) (lf 112711552966797)) (node (lf 1368103) (lf 7895981168451274506268) (lf 1368103) (lf 1368103)) (node (lf 1477224663142154248) (lf 981902372551442504) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 58830516477995) (lf 1044949472692011028) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161240211) (lf 1053936877918584843) (lf 14161240211) (lf 14161240211)) (node (lf 33538393350187) (lf 7527082322370501181480) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 1026940568519573594) (lf 1712209) (lf 1712209)) (node (lf 7986864223) (lf 972874287273082912) (lf 7986864223) (lf 7986864223))) (node (node (lf 119307280490633) (lf 1035945568885194759) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550824083) (lf 7896044227642150830124) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 972868788104249352) (lf 122609976631495) (lf 122609976631495)) (node (lf 3408169) (lf 972886382572257322) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 10805829785) (lf 1035911484024619032) (lf 10805829785) (lf 10805829785)) (node (lf 14161600707) (lf 8486466143189543338036) (lf 14161600707) (lf 14161600707)) (node (lf 1603345245796859940) (lf 127557845483532) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 1187975) (lf 981868290710913048) (lf 1187975) (lf 1187975)) (node (lf 2751782949) (lf 8633886960198017777692) (lf 2751782949) (lf 2751782949)) (node (lf 129207314800843) (lf 128650914381896) (lf 129207314800843) (lf 129207314800843)) (node (lf 909419) (lf 6494019608349008805910) (lf 909419) (lf 909419))) (node (node (lf 117108257235091) (lf 1026919677798285319) (lf 117108257235091) (lf 117108257235091)) (node (lf 96768634470564) (lf 981877083783888936) (lf 96768634470564) (lf 96768634470564)) (node (lf 1728595) (lf 1053967665184194660) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 1044949473497317408) (lf 3514795) (lf 3514795))) (node (node (lf 102814874558611) (lf 9060679776) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819161239) (lf 918828888426643500) (lf 12819161239) (lf 12819161239)) (node (lf 119311374647448) (lf 1044943974328483848) (lf 119311374647448) (lf 119311374647448)) (node (lf 3424565) (lf 8781541988576371720240) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 11476983971) (lf 8486466127796380549144) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 1035926878395613236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012120989734) (lf 7453205263087864905748) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 2214731789) (lf 918820090991050759) (lf 2214731789) (lf 2214731789)) (node (lf 97318121808009) (lf 8412634117704157593628) (lf 97318121808009) (lf 97318121808009)) (node (lf 1495239061920055308) (lf 1035940072535146572) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 24696963120) (lf 8781541974282720559126) (lf 24696963120) (lf 24696963120))) (node (node (lf 84023517438318590189256710) (lf 102263642062906) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702695) (lf 8043744278822639026216) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 8781280757807751200776) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 8191291207615796346916) (lf 3326223) (lf 3326223))) (node (node (lf 33537050976269) (lf 6198808653873847435288) (lf 33537050976269) (lf 33537050976269)) (node (lf 171531867422744) (lf 8486484153190006341676) (lf 171531867422744) (lf 171531867422744)) (node (lf 122060489179290) (lf 6493920523659648335884) (lf 122060489179290) (lf 122060489179290)) (node (lf 3350935) (lf 999917877283504190) (lf 3350935) (lf 3350935)))) (node (node (node (lf 352267) (lf 3506553) (lf 352267) (lf 352267)) (node (lf 88255274414894044227608580) (lf 6641584557038233780252) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217821735768159698950) (lf 102262635233338) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805189808295) (lf 7231916391796985692180) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879587985) (lf 963862688562855976) (lf 11879587985) (lf 11879587985)) (node (lf 96218878664867) (lf 1053928081825988636) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989323) (lf 1026937271326900308) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 972874286870429722) (lf 991349) (lf 991349))) (node (node (lf 18143619768329) (lf 9329115208) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702697) (lf 1035920281325846568) (lf 11879702697) (lf 11879702697)) (node (lf 47834326425623) (lf 7674539163777948139528) (lf 47834326425623) (lf 47834326425623)) (node (lf 3391773) (lf 1044946175365038118) (lf 3391773) (lf 3391773))) (node (node (lf 2214846491) (lf 8486258962213521129496) (lf 2214846491) (lf 2214846491)) (node (lf 104466155389082) (lf 7896044232040197341236) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610177982622) (lf 972862191302819852) (lf 122610177982622) (lf 122610177982622)) (node (lf 3195211) (lf 972891882009526342) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1071978771601277022) (lf 1138823)) (node (lf 8191210140627843104918) (lf 8412526029114077249560) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1450145) (lf 8412634130898297126964) (lf 1450145) (lf 1450145)) (node (lf 15369789603) (lf 972885281047347212) (lf 15369789603) (lf 15369789603))) (node (node (lf 918828892453707914) (lf 702645106632753163) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 10847144904496058220550) (lf 8486276978811053899804) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99739700883462732043010058) (lf 117655797940296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 1071975468502990868) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 29139004465171) (lf 837768495797583924) (lf 29139004465171) (lf 29139004465171)) (node (lf 33538124898317) (lf 810740298346299432) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750395977) (lf 8486529214475047567450) (lf 53331750395977) (lf 53331750395977)) (node (lf 210014640521278) (lf 7674701306558673305632) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 972865490711134356) (lf 117656804851798) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4094074917) (lf 8633913990591875072044) (lf 4094074917) (lf 4094074917)) (node (lf 122609976533143) (lf 7231916385199915925512) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244331) (lf 8781587021274110623786) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 2483134469) (lf 2483134469)) (node (lf 10805780625) (lf 918817893310365720) (lf 10805780625) (lf 10805780625)) (node (lf 8338874188302428700867) (lf 8412697181293080428596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127558718603460) (lf 5903633724897170210836) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1302667) (lf 1035911486507892760) (lf 1302667) (lf 1302667)) (node (lf 2751782921) (lf 8412553052910864777244) (lf 2751782921) (lf 2751782921)) (node (lf 8634058124478226456714) (lf 954875279242330188) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 909359) (lf 7231916392896497319958) (lf 909359) (lf 909359))) (node (node (lf 99516339658901) (lf 1053941275965161479) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 1053934678895558696) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 792727000757698602) (lf 5839151123) (lf 5839151123)) (node (lf 3260681) (lf 1071975469308297248) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868947) (lf 1035953267949748324) (lf 120409073868947) (lf 120409073868947)) (node (lf 104465551376534) (lf 8043735273822407524396) (lf 104465551376534) (lf 104465551376534)) (node (lf 1794139) (lf 1044949471886704648) (lf 1794139) (lf 1794139)) (node (lf 3178809) (lf 8191291214212866113584) (lf 3178809) (lf 3178809)))) (node (node (node (lf 79791760533807327459983364) (lf 3457393) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15235113123) (lf 8412697165899917639704) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 102262635036730) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726957799) (lf 6272631656766815633428) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 3288473609) (lf 85768349646855) (lf 3288473609) (lf 3288473609)) (node (lf 792726454291169416) (lf 8412670146501176623132) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912724033677) (lf 8412679184486756958292) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 1044949472826228758) (lf 974931) (lf 974931))) (node (node (lf 10268893331) (lf 116557292929096) (lf 10268893331) (lf 10268893331)) (node (lf 12819226795) (lf 963862687287787560) (lf 12819226795) (lf 12819226795)) (node (lf 1531287650685190164) (lf 7231790284410349322248) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3211543) (lf 1071975469576732708) (lf 3211543) (lf 3211543))) (node (node (lf 10478020865789331144716) (lf 7526974227183351070744) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 33539064422427) (lf 1035922479141093420) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690034775) (lf 7453151215494289850380) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227973) (lf 972886384317087812) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1400971) (lf 3375485) (lf 1400971) (lf 1400971)) (node (lf 99517413499043) (lf 7822176177757792567324) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023109831) (lf 954875276826345544) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076843046387410583718) (lf 8781442893991406600212) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1204243) (lf 92367030124551) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 8634112140179386712092) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 8412697199984778100822) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 8191246166121964421146) (lf 2023543) (lf 2023543))) (node (node (lf 2214797333) (lf 1035940073810214988) (lf 2214797333) (lf 2214797333)) (node (lf 11879653521) (lf 7527082324569524437036) (lf 11879653521) (lf 11879653521)) (node (lf 12618104422856248672278) (lf 7674566185375712411656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178785) (lf 999917875672891430) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 6862963498122637312024) (lf 2080595991) (lf 2080595991)) (node (lf 4094124077) (lf 8486340042399976734772) (lf 4094124077) (lf 4094124077)) (node (lf 53332689952801) (lf 7674566187574735667212) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375437) (lf 999917877820375110) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 1071984267951456326) (lf 155653)) (node (lf 6375858207) (lf 774702705234247704) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 963869282075738164) (lf 1564735) (lf 1564735)) (node (lf 193520556703776) (lf 6494019602851450667020) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125906229469349) (lf 8633832917002489233436) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 1053954470104891464) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108541542568) (lf 8781532965983954173972) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10403094675) (lf 810742494416699403) (lf 10403094675) (lf 10403094675)) (node (lf 6862972516324592599178) (lf 774711499716657192) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 117655798022230) (lf 13893198023) (lf 13893198023)) (node (lf 974935) (lf 1071984264998666266) (lf 974935) (lf 974935))) (node (node (lf 84122774184073) (lf 1035944469373550603) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550840499) (lf 8412526040109193527340) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 972867688592605192) (lf 119311441748119) (lf 119311441748119)) (node (lf 3309861) (lf 7010555475006696325162) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 53328528744465) (lf 837753100017549336) (lf 53328528744465) (lf 53328528744465)) (node (lf 5033746499) (lf 8412670159695316156468) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 7674755338759085572108) (lf 15772442787) (lf 15772442787))) (node (node (lf 385035) (lf 774702701744422923) (lf 385035) (lf 385035)) (node (lf 127005338443943) (lf 7527082315773431414812) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410416455883) (lf 128649974775880) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857656139978) (lf 8781343815899115896854) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 46732801155093) (lf 918833289358835764) (lf 46732801155093) (lf 46732801155093)) (node (lf 11068262641749675245580) (lf 837761894499958824) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6510223377) (lf 1035953265466703968) (lf 6510223377) (lf 6510223377)) (node (lf 3227907) (lf 8781532972581023940640) (lf 3227907) (lf 3227907))) (node (node (lf 32437673631771) (lf 119855828107354) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148162724) (lf 981879282807144492) (lf 12148162724) (lf 12148162724)) (node (lf 9076798002144061571222) (lf 8781442887394336833544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3457325) (lf 972881984928333872) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3424615) (lf 188423) (lf 188423)) (node (lf 2886000675) (lf 8412670144302153367576) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 1035926877187604532) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 8781325800401094754324) (lf 1892455) (lf 1892455))) (node (node (lf 1695879) (lf 756690508365234204) (lf 1695879) (lf 1695879)) (node (lf 10920688686960707141640) (lf 85768350007324) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 44535388921869) (lf 981896875395989580) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407344877742) (lf 8191210135125922136086) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 954848893111279762) (lf 98964099989515) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3154468903) (lf 8633995053186144632872) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 1071971068376105040) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 1044926384021225508) (lf 3244301) (lf 3244301))) (node (node (lf 8043618172539877081226) (lf 1053968763756265483) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1107989973884518550) (lf 8043744281021662281772) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1558295504352788506) (lf 1071984263790706696) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359035) (lf 1071975470382039088) (lf 3359035) (lf 3359035)))) (node (node (node (lf 756688309946753158) (lf 3506547) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 55528894308389) (lf 83570937561112) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 7896161328929044070458) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 8191102047635353419796) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9731940489) (lf 1053928081825431559) (lf 9731940489) (lf 9731940489)) (node (lf 1400875) (lf 963856090218020892) (lf 1400875) (lf 1400875)) (node (lf 114362968211596) (lf 8634058127770183745620) (lf 114362968211596) (lf 114362968211596)) (node (lf 2023651) (lf 1071984264730230806) (lf 2023651) (lf 2023651))) (node (node (lf 10671546515) (lf 125353654517832) (lf 10671546515) (lf 10671546515)) (node (lf 1450033) (lf 981877085797302312) (lf 1450033) (lf 1450033)) (node (lf 118761551708356) (lf 5903633718300100444168) (lf 118761551708356) (lf 118761551708356)) (node (lf 3490073) (lf 972874287675736102) (lf 3490073) (lf 3490073))) (node (node (lf 88521223348365) (lf 6346436649659320827928) (lf 88521223348365) (lf 88521223348365)) (node (lf 11584834534455804051482) (lf 1026915281094344748) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510338079) (lf 8781316788803793485836) (lf 6510338079) (lf 6510338079)) (node (lf 3293511) (lf 8191291225207982391364) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3424597) (lf 1071984268219891786) (lf 155659)) (node (lf 14966595743) (lf 6862999526919656341528) (lf 14966595743) (lf 14966595743)) (node (lf 1564859) (lf 1035926877187407924) (lf 1564859) (lf 1564859)) (node (lf 6778806339) (lf 7010555458514021908492) (lf 6778806339) (lf 6778806339))) (node (node (lf 95118293082253) (lf 3408255) (lf 95118293082253) (lf 95118293082253)) (node (lf 1026919682362613922) (lf 774704902646890524) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 44535120437257) (lf 1035944469373550664) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638233256) (lf 7674755343157132083220) (lf 15638233256) (lf 15638233256))) (node (node (lf 12013723795) (lf 1026915282369413164) (lf 12013723795) (lf 12013723795)) (node (lf 8633913991695749628042) (lf 774711502937882664) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 8634112172065223917654) (lf 16040714439) (lf 16040714439)) (node (lf 2023639) (lf 7010555469509138186272) (lf 2023639) (lf 2023639))) (node (node (lf 119307280507017) (lf 116556286296075) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466531) (lf 837764093523214380) (lf 1466531) (lf 1466531)) (node (lf 135804250415303) (lf 7231871349203642138632) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260711) (lf 972874287944171562) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597603) (lf 3440993) (lf 1597603) (lf 1597603)) (node (lf 10625756950164750401552) (lf 963853888912949272) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14161584323) (lf 8043744285419708792884) (lf 14161584323) (lf 14161584323)) (node (lf 1603345245797105732) (lf 1044949472155140108) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 647215) (lf 83572212432920) (lf 647215) (lf 647215)) (node (lf 8486285992611741450374) (lf 810733701276532764) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314784459) (lf 125352379449416) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071985919098699946) (lf 1044923084546768918) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 83418980840616371656237060) (lf 963869285632622644) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 95119232770189) (lf 918826688061177896) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912791199888) (lf 126451891093600) (lf 114912791199888) (lf 114912791199888)) (node (lf 3326211) (lf 8781541979780278698016) (lf 3326211) (lf 3326211))) (node (node (lf 85232590957989897410068490) (lf 126453166162016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819259559) (lf 1053936877918814252) (lf 12819259559) (lf 12819259559)) (node (lf 119311441764505) (lf 1044942874816839688) (lf 119311441764505) (lf 119311441764505)) (node (lf 3309873) (lf 7674737344151785357360) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3441003) (lf 1237127) (lf 1237127)) (node (lf 11476967587) (lf 8043744270026546003992) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 8634103146174271488052) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400242012121219142) (lf 6272613642368306118676) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7600842271574581133446) (lf 810733704162213916) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318121824393) (lf 7896125283639350624284) (lf 97318121824393) (lf 97318121824393)) (node (lf 12248998395249496195084) (lf 8486529206778466173004) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1076488969238724782) (lf 7674737329858134196246) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1237015) (lf 1026922978950807610) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 8412670153098246389800) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 7231754255613330292744) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 8191210142822503530532) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 126453166309478) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120508441) (lf 963864886311043116) (lf 8120508441) (lf 8120508441)) (node (lf 120410684874907) (lf 6051198665889813790732) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244351) (lf 972891881472655422) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1138699) (lf 3424633) (lf 1138699) (lf 1138699)) (node (lf 88255274414894044227608610) (lf 1035911485232824344) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217785703672605851654) (lf 981886981401952314) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941383) (lf 972870987932844052) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10805715081) (lf 810740301231980584) (lf 10805715081) (lf 10805715081)) (node (lf 90068884478223274941366282) (lf 981870488727535644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 1053958868151566420) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 8191075029336124031002) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 128649974579211) (lf 1253401) (lf 1253401)) (node (lf 11215841098488869093392) (lf 8634103139577201721384) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118761551593620) (lf 972859992011096072) (lf 118761551593620) (lf 118761551593620)) (node (lf 3293467) (lf 1044942876830105638) (lf 3293467) (lf 3293467))) (node (node (lf 86321998758028) (lf 7895963151853741735960) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015911211163) (lf 837768491569725492) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245099679) (lf 6272586616372495335436) (lf 122610245099679) (lf 122610245099679)) (node (lf 3457353) (lf 1044957172494745668) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548883) (lf 3408215) (lf 1044957173300052048) (lf 548883)) (node (lf 12819095703) (lf 7896017195049270280216) (lf 12819095703) (lf 12819095703)) (node (lf 12819243169) (lf 7896125296833490157620) (lf 12819243169) (lf 12819243169)) (node (lf 15504023779) (lf 972874285930905612) (lf 15504023779) (lf 15504023779))) (node (node (lf 774704907479523466) (lf 9060286475) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 56628003282983) (lf 8043555121041219354652) (lf 56628003282983) (lf 56628003282983)) (node (lf 1477224663142137864) (lf 117654187327560) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1630363545429098570) (lf 8781587009179482718228) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7748434236364146507923) (lf 1053936880133685292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941055131661) (lf 7822230227550390878248) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412361) (lf 1035947767908532314) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449862207) (lf 8781442900588476366880) (lf 7449862207) (lf 7449862207))) (node (node (lf 119307817394313) (lf 1035945571099918422) (lf 119307817394313) (lf 119307817394313)) (node (lf 1482805) (lf 837764095133827116) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 1044926382142177288) (lf 122609976631447) (lf 122609976631447)) (node (lf 3522857) (lf 1044943976610185258) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 88521223381137) (lf 1053925882802536472) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235342531) (lf 8634040095779488186420) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425541) (lf 1071975467966119948) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1302673) (lf 83571944194072) (lf 1302673) (lf 1302673)) (node (lf 22542605918217) (lf 810733702887145500) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314768067) (lf 8043735291414593568844) (lf 129207314768067) (lf 129207314768067)) (node (lf 909415) (lf 7305676347593705472022) (lf 909415) (lf 909415))) (node (node (lf 99516339626131) (lf 1026919677798285323) (lf 99516339626131) (lf 99516339626131)) (node (lf 96768634470540) (lf 92365419773992) (lf 96768634470540) (lf 96768634470540)) (node (lf 5839167571) (lf 1053968764695822438) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 8781587015776552484896) (lf 3178761) (lf 3178761))) (node (node (lf 120407060603027) (lf 8053850123) (lf 120407060603027) (lf 120407060603027)) (node (lf 16577454247) (lf 8633995055385167888428) (lf 16577454247) (lf 16577454247)) (node (lf 119311374647448) (lf 1044946173351772168) (lf 119311374647448) (lf 119311374647448)) (node (lf 3473717) (lf 972888581998198832) (lf 3473717) (lf 3473717)))) (node (node (node (lf 40134926016521) (lf 3375473) (lf 40134926016521) (lf 40134926016521)) (node (lf 12013854883) (lf 8634040080386325397528) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 1053941276905127988) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777123) (lf 7674566191972782178324) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 3288473613) (lf 918820090991050763) (lf 3288473613) (lf 3288473613)) (node (lf 128104984289445) (lf 8486421093999130017820) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724082885) (lf 1053954471044661324) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317522141232) (lf 1044946174291296278) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10256777027746147745798) (lf 102262634921995) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819243183) (lf 8412679160297501147176) (lf 12819243183) (lf 12819243183)) (node (lf 46734814781461) (lf 5534689829625983565832) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195157) (lf 1044949473765752868) (lf 3195157) (lf 3195157))) (node (node (lf 10477894764999764770828) (lf 6346382606463792283672) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 171531867324440) (lf 8634058105779951190060) (lf 171531867324440) (lf 171531867324440)) (node (lf 120410617757850) (lf 7010429357724455305228) (lf 120410617757850) (lf 120410617757850)) (node (lf 3547567) (lf 127557845893182) (lf 3547567) (lf 3547567)))) (node (node (node (lf 614411) (lf 3539321) (lf 614411) (lf 614411)) (node (lf 95119098552483) (lf 6862945485923151052828) (lf 95119098552483) (lf 95119098552483)) (node (lf 118211393151171) (lf 1026922977675739194) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870068535266394310) (lf 7305703368091958116372) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14027071633) (lf 1026913083346157608) (lf 14027071633) (lf 14027071633)) (node (lf 102816082665643) (lf 85769960816668) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 8634112170965712289876) (lf 7449731147) (lf 7449731147)) (node (lf 958565) (lf 8191210137324945391642) (lf 958565) (lf 958565))) (node (node (lf 2214797335) (lf 1026932871938015239) (lf 2214797335) (lf 2214797335)) (node (lf 11879686313) (lf 1053934679835361320) (lf 11879686313) (lf 11879686313)) (node (lf 65427317907527) (lf 8191047997842755108872) (lf 65427317907527) (lf 65427317907527)) (node (lf 3440925) (lf 972891879862042662) (lf 3440925) (lf 3440925))) (node (node (lf 2214846487) (lf 8633832914803465977880) (lf 2214846487) (lf 2214846487)) (node (lf 102816283967642) (lf 8043618184630142189620) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610177917086) (lf 6272613637970259607564) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244363) (lf 8191291226307494019142) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 130857454731374) (lf 1204359)) (node (lf 1318945) (lf 8486313005409049673752) (lf 1318945) (lf 1318945)) (node (lf 12752126112) (lf 8486421107193269551156) (lf 12752126112) (lf 12752126112)) (node (lf 15772475619) (lf 8781532961585907662860) (lf 15772475619) (lf 15772475619))) (node (node (lf 253969) (lf 702645114081869848) (lf 253969) (lf 253969)) (node (lf 10847144907794660253702) (lf 8633850931400998748188) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 99740291179273090748661770) (lf 119853210615880) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962059) (lf 1044957169273520148) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46732801122323) (lf 837768490630152203) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538393350181) (lf 8412526037910170271784) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436448841) (lf 8634103167064992415834) (lf 5436448841) (lf 5436448841)) (node (lf 210014103650366) (lf 7305793446681575456800) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 972861642219094152) (lf 117657073287254) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074901) (lf 837764096744439852) (lf 4094074901) (lf 4094074901)) (node (lf 135804653068439) (lf 7305703361494888349704) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260715) (lf 999917875941326890) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 4630618117) (lf 4630618117)) (node (lf 725166411895472272) (lf 8412634115505134338072) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1613893) (lf 8486484157588052852788) (lf 1613893) (lf 1613893)) (node (lf 127558718603428) (lf 6272568606372032331796) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1433739) (lf 1053925885017407512) (lf 1433739) (lf 1433739)) (node (lf 3288670245) (lf 8486340029205837201436) (lf 3288670245) (lf 3288670245)) (node (lf 8634058123378647646346) (lf 8043744298613848326220) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960551) (lf 7305703369191469744150) (lf 7449960551) (lf 7449960551))) (node (node (lf 117108525703317) (lf 1053941277911760948) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 92367030386728) (lf 3288719403) (lf 3288719403)) (node (lf 6107586579) (lf 936842188833816618) (lf 6107586579) (lf 6107586579)) (node (lf 3293449) (lf 1044957170078826528) (lf 3293449) (lf 3293449))) (node (node (lf 6862900449933387776138) (lf 125352379449351) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 135252682358950) (lf 954857685445673004) (lf 135252682358950) (lf 135252682358950)) (node (lf 52232909840411) (lf 999917873659625480) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211577) (lf 1044949474571059248) (lf 3211577) (lf 3211577)))) (node (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8338730055520019054755) (lf 8486484142194890063896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 116561924366530) (lf 7896125300132025040954) (lf 116561924366530) (lf 116561924366530)) (node (lf 131407277777095) (lf 6493992585651732906004) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5435957257) (lf 85768349646859) (lf 5435957257) (lf 5435957257)) (node (lf 1044931881915957412) (lf 8486457122796149047324) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114362968260804) (lf 8486466160781729382484) (lf 114362968260804) (lf 114362968260804)) (node (lf 811091) (lf 999917874599149590) (lf 811091) (lf 811091))) (node (node (lf 118207768879251) (lf 116557561364552) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452267) (lf 981877084186689576) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530437) (lf 7305577260705321746440) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227927) (lf 1044957170347261988) (lf 3227927) (lf 3227927))) (node (node (lf 10478020867438799912972) (lf 702645111196188696) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 34638576115755) (lf 1053936877919010860) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510338139) (lf 7674512144379207122956) (lf 6510338139) (lf 6510338139)) (node (lf 3162439) (lf 1044943978355015748) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1663115) (lf 3391869) (lf 1663115) (lf 1663115)) (node (lf 125905692565667) (lf 8043537106642709839900) (lf 125905692565667) (lf 125905692565667)) (node (lf 963883583311200390) (lf 981896874993221704) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870068535266164902) (lf 8781505944386189901844) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1543675923) (lf 92368037412904) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 1035913684256079900) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448523) (lf 8486484176279750525014) (lf 14027448523) (lf 14027448523)) (node (lf 991351) (lf 972891879056736282) (lf 991351) (lf 991351))) (node (node (lf 1677893641) (lf 1053954472319729740) (lf 1677893641) (lf 1677893641)) (node (lf 797232803100295312) (lf 7822230229749414133804) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12618104419007622332438) (lf 972865489569316872) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211553) (lf 127557845696550) (lf 3211553) (lf 3211553))) (node (node (lf 4228112411) (lf 774702703623634968) (lf 4228112411) (lf 4228112411)) (node (lf 4094124061) (lf 8633913994989921583156) (lf 4094124061) (lf 4094124061)) (node (lf 193520556818512) (lf 972865489837752332) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391821) (lf 127557845958726) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 1044949476315889738) (lf 286725)) (node (lf 10805829787) (lf 8486276976612030644248) (lf 10805829787) (lf 10805829787)) (node (lf 4228341807) (lf 981883680853655604) (lf 4228341807) (lf 4228341807)) (node (lf 1859683) (lf 7453250294686092181516) (lf 1859683) (lf 1859683))) (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125906229502117) (lf 756690507358601244) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 112158239719496) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108541542568) (lf 7674737328758622568468) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12013707411) (lf 810742500255236140) (lf 12013707411) (lf 12013707411)) (node (lf 8633859947400709554314) (lf 7822194198753371848744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 8486529212276024311894) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 8191093047033168429088) (lf 7986798679) (lf 7986798679))) (node (node (lf 119307280507029) (lf 1053958870097805396) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148170915) (lf 8486313016404165951532) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 8191093033839028895752) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162407) (lf 7231916403891613597738) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3342687) (lf 1597579) (lf 1597579)) (node (lf 10625473221738958618640) (lf 837753101628162072) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 6644359235) (lf 8486457135990288580660) (lf 6644359235) (lf 6644359235)) (node (lf 8634112179769926238370) (lf 972888579582279692) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 385031) (lf 810731504870522904) (lf 385031) (lf 385031)) (node (lf 15503532199) (lf 7822230220953321111580) (lf 15503532199) (lf 15503532199)) (node (lf 129206509478091) (lf 8053850184) (lf 129206509478091) (lf 129206509478091)) (node (lf 130857656139946) (lf 6493974572352735019030) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 29139004465157) (lf 954862082686615559) (lf 29139004465157) (lf 29139004465157)) (node (lf 11068316686594672459788) (lf 8486340035802906968104) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 101553310987325458780586000) (lf 1053967664244621408) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3252619) (lf 7674737335355692335136) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 119856096542810) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148162708) (lf 94564443029548) (lf 12148162708) (lf 12148162708)) (node (lf 9076770979996205891734) (lf 972881982243979272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178801) (lf 7305793455477668479024) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3457383) (lf 319495) (lf 319495)) (node (lf 3422871587) (lf 8486457120597125791768) (lf 3422871587) (lf 3422871587)) (node (lf 42336097181701) (lf 1053941275965521972) (lf 42336097181701) (lf 42336097181701)) (node (lf 56631493189671) (lf 6272586620770541846548) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433759) (lf 774704900767711239) (lf 1433759) (lf 1433759)) (node (lf 97318121824421) (lf 1035913683047874588) (lf 97318121824421) (lf 97318121824421)) (node (lf 42336231399437) (lf 981896877006602316) (lf 42336231399437) (lf 42336231399437)) (node (lf 1076488969238724782) (lf 7305793441184017317910) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 954862087250813074) (lf 98965375615028) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228243499) (lf 918826691014000680) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 5460866824533992112136) (lf 14698602707) (lf 14698602707)) (node (lf 3260685) (lf 972870989006585892) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 1053968765970890854) (lf 1286173) (lf 1286173)) (node (lf 3557105689) (lf 963864884700430380) (lf 3557105689) (lf 3557105689)) (node (lf 12765570287405265141786) (lf 5534689831825006821388) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3391803) (lf 1044957171152568368) (lf 3391803) (lf 3391803)))) (node (node (node (lf 83572548509830) (lf 3252619) (lf 83572548509830) (lf 83572548509830)) (node (lf 55528894341157) (lf 8486529178191163850776) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 8486457139288823463994) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526599) (lf 8781397857995132813332) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715085) (lf 1053928084040663068) (lf 10805715085) (lf 10805715085)) (node (lf 58827831877675) (lf 981870487116922908) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 981901275053113428) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 6272613645666841002010) (lf 2023635) (lf 2023635))) (node (node (lf 14429642899) (lf 126450682888203) (lf 14429642899) (lf 14429642899)) (node (lf 3288719405) (lf 1026913080728879144) (lf 3288719405) (lf 3288719405)) (node (lf 118761551708308) (lf 7231799291609604079624) (lf 118761551708308) (lf 118761551708308)) (node (lf 3195163) (lf 1044931881713664038) (lf 3195163) (lf 3195163))) (node (node (lf 720662262378037388) (lf 6862945483724127797272) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11584825526706189451290) (lf 8634112148975479734316) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376087639) (lf 6493929530858903093260) (lf 6376087639) (lf 6376087639)) (node (lf 3342663) (lf 1044949475913236548) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3473749) (lf 999917878491463760) (lf 286731)) (node (lf 10671579287) (lf 810731500642664472) (lf 10671579287) (lf 10671579287)) (node (lf 12819325087) (lf 1053941275965325364) (lf 12819325087) (lf 12819325087)) (node (lf 6778806307) (lf 7231916387398939181068) (lf 6778806307) (lf 6778806307))) (node (node (lf 112710479126669) (lf 3441023) (lf 112710479126669) (lf 112710479126669)) (node (lf 1026919682631049378) (lf 7527046286976412385308) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1477224663142154308) (lf 1053958868151468104) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1925227) (lf 972891878654083092) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 1035922479140667403) (lf 14161207443) (lf 14161207443)) (node (lf 1417261) (lf 6862999535715749363752) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1035945570093285462) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161204) (lf 7231916398394055458848) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 88520954912905) (lf 116557561659476) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466515) (lf 7527109346167288709164) (lf 1466515) (lf 1466515)) (node (lf 119311441649815) (lf 7305658325498614562824) (lf 119311441649815) (lf 119311441649815)) (node (lf 3309863) (lf 1044942877098541098) (lf 3309863) (lf 3309863)))) (node (node (node (lf 873787397950750854) (lf 3473761) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 88521357631641) (lf 83569326751768) (lf 88521357631641) (lf 88521357631641)) (node (lf 15235326147) (lf 963869282746941492) (lf 15235326147) (lf 15235326147)) (node (lf 1603345245797105700) (lf 8781587004781436207116) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 81605370723245044590002182) (lf 954846693215076376) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1384489) (lf 8412526031313100505116) (lf 1384489) (lf 1384489)) (node (lf 120410416439491) (lf 1053968763756265544) (lf 120410416439491) (lf 120410416439491)) (node (lf 1957999) (lf 8781370837496880168982) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657363) (lf 981883683873701940) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318390243469) (lf 954855485617012776) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027440272) (lf 128650914381920) (lf 14027440272) (lf 14027440272)) (node (lf 3350935) (lf 972891879459389472) (lf 3350935) (lf 3350935))) (node (node (lf 102815008792731) (lf 128652189450336) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819259543) (lf 94566053642284) (lf 12819259543) (lf 12819259543)) (node (lf 14564376788) (lf 972886380290555912) (lf 14564376788) (lf 14564376788)) (node (lf 3375413) (lf 972886382974910512) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1368199) (lf 3457387) (lf 1368199) (lf 1368199)) (node (lf 12013838499) (lf 963853889584152600) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021381) (lf 1026919679140855860) (lf 55531042021381) (lf 55531042021381)) (node (lf 13208400242012121219110) (lf 7231844334202947633172) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187857) (lf 837755296490422279) (lf 1187857) (lf 1187857)) (node (lf 128104984289447) (lf 8043699236229295472668) (lf 128104984289447) (lf 128104984289447)) (node (lf 1495239061920104460) (lf 1026932873280389196) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7449747505) (lf 972886381230080022) (lf 7449747505) (lf 7449747505))) (node (node (lf 47830836387863) (lf 1035930175722176523) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449600047) (lf 8634031081983163662376) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 7305541231908302716936) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 8191237164420267802660) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 128650914381831) (lf 18143888187405) (lf 18143888187405)) (node (lf 171527303921688) (lf 981879283209945132) (lf 171527303921688) (lf 171527303921688)) (node (lf 122060489244874) (lf 6124985642184786214924) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277119) (lf 8191291221909447508030) (lf 3277119) (lf 3277119)))) (node (node (node (lf 106507) (lf 3449251) (lf 106507) (lf 106507)) (node (lf 88255274378863047984037892) (lf 1053925883742339096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 1026922976333529146) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726941351) (lf 8781415872393642328084) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879456905) (lf 92363808899083) (lf 11879456905) (lf 11879456905)) (node (lf 90068884532267570048622602) (lf 1026906483659112476) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 116556286394452) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 8781370839695903424538) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768341) (lf 128652189450312) (lf 18143619768341) (lf 18143619768341)) (node (lf 97318524526761) (lf 1026913082071089192) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761367) (lf 8191029983444245594120) (lf 1761367) (lf 1761367)) (node (lf 3326235) (lf 7674737338654227218470) (lf 3326235) (lf 3326235))) (node (node (lf 87971467526284) (lf 756688306724732952) (lf 87971467526284) (lf 87971467526284)) (node (lf 104466155454634) (lf 7527109350565335220276) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610177982670) (lf 7453178237092054122508) (lf 122610177982670) (lf 122610177982670)) (node (lf 3490121) (lf 1071984267817238596) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 548899) (lf 3424599) (lf 1071984268622544976) (lf 548899)) (node (lf 14966579351) (lf 8043591147639215128600) (lf 14966579351) (lf 14966579351)) (node (lf 1564849) (lf 8043699249423435006004) (lf 1564849) (lf 1564849)) (node (lf 15772459235) (lf 8781442889593360089100) (lf 15772459235) (lf 15772459235))) (node (node (lf 918820095555379338) (lf 9329115143) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 10846892702916925472774) (lf 774704904257503260) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1663051) (lf 1026938369496236104) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 999917874464931860) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1220629) (lf 94567329103916) (lf 1220629) (lf 1220629)) (node (lf 33538124898341) (lf 7896017203845363302440) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436465225) (lf 1053962166686449754) (lf 5436465225) (lf 5436465225)) (node (lf 210014640652382) (lf 7231979448788838760480) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 720660063086346376) (lf 1035945568885194763) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4094074931) (lf 8412553061706957799468) (lf 4094074931) (lf 4094074931)) (node (lf 118211661586583) (lf 7674611221371986198536) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162411) (lf 8781541985277836836906) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3375461) (lf 4630585349) (lf 4630585349)) (node (lf 10805813401) (lf 83570937364504) (lf 10805813401) (lf 10805813401)) (node (lf 14161633475) (lf 963869284357554228) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425509) (lf 1044957168736649228) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1433745) (lf 1026904287253135384) (lf 1433745) (lf 1433745)) (node (lf 3288670247) (lf 7527109337371195686940) (lf 3288670247) (lf 3288670247)) (node (lf 8043708269824413548682) (lf 954875277631717452) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927727) (lf 8781415873493153955862) (lf 7449927727) (lf 7449927727))) (node (node (lf 117108525670547) (lf 1026919680415924276) (lf 117108525670547) (lf 117108525670547)) (node (lf 95119165653132) (lf 1026913080728682536) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107603027) (lf 666609718516678668) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 999917875270238240) (lf 3211529) (lf 3211529))) (node (node (lf 120409073885339) (lf 9329115232) (lf 120409073885339) (lf 120409073885339)) (node (lf 16577454231) (lf 918828890037256236) (lf 16577454231) (lf 16577454231)) (node (lf 14564376728) (lf 972891877848776712) (lf 14564376728) (lf 14564376728)) (node (lf 3506485) (lf 1044946176036126768) (lf 3506485) (lf 3506485)))) (node (node (node (lf 40134926082057) (lf 3408241) (lf 40134926082057) (lf 40134926082057)) (node (lf 15235080355) (lf 963853891194765336) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 918836583665827898) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608643271) (lf 972865490374623252) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5435957261) (lf 954848892238331932) (lf 5435957261) (lf 5435957261)) (node (lf 128104447385737) (lf 8633995046589074866204) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082829) (lf 8043744303011894837332) (lf 114912724082829) (lf 114912724082829)) (node (lf 24696717360) (lf 972891878788300822) (lf 24696717360) (lf 24696717360))) (node (node (lf 10256777031044749778950) (lf 102263910498362) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16040468655) (lf 8486466136592473571368) (lf 16040468655) (lf 16040468655)) (node (lf 1531287650685304900) (lf 5903624711100845686792) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3227925) (lf 999917875538673700) (lf 3227925) (lf 3227925))) (node (node (lf 10478020867438799962132) (lf 6641530511643681980440) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1405189057927249944) (lf 981879284820557868) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 999919527894007962) (lf 7231790286609372577804) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178821) (lf 1071975471321563198) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1155211) (lf 3187075) (lf 1155211) (lf 1155211)) (node (lf 99517145063587) (lf 756690504137375772) (lf 99517145063587) (lf 99517145063587)) (node (lf 127007486173379) (lf 1035930176930496570) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266394278) (lf 7674638249566820237332) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14027202705) (lf 1035920282600914984) (lf 14027202705) (lf 14027202705)) (node (lf 129204361732267) (lf 8634103132980131954716) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989319) (lf 1035944470581657684) (lf 6375989319) (lf 6375989319)) (node (lf 958549) (lf 8191237158922709663770) (lf 958549) (lf 958549))) (node (node (lf 1677910025) (lf 1026932871938015243) (lf 1677910025) (lf 1677910025)) (node (lf 97318390276241) (lf 6862999537914772619308) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232641372183) (lf 7231844327605877866504) (lf 52232641372183) (lf 52232641372183)) (node (lf 3490077) (lf 8191291208715307974694) (lf 3490077) (lf 3490077))) (node (node (lf 4228128799) (lf 756688308335345688) (lf 4228128799) (lf 4228128799)) (node (lf 855786745484361882) (lf 837768493180338228) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122609909481630) (lf 6493974566855176880140) (lf 122609909481630) (lf 122609909481630)) (node (lf 3293515) (lf 1044949476047454278) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1071984269562069086) (lf 1335431)) (node (lf 53328528793629) (lf 8633886957998994522136) (lf 53328528793629) (lf 53328528793629)) (node (lf 1597507) (lf 8633995059783214399540) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 7674737324360576057356) (lf 15504007363) (lf 15504007363))) (node (node (lf 385041) (lf 756688309341978648) (lf 385041) (lf 385041)) (node (lf 10847144907794593103878) (lf 774704905868115996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385855918090) (lf 1053962166686400584) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411962027) (lf 1071984264596013076) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 29139004497941) (lf 837768496066019380) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941055082509) (lf 8486313014205142695976) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223437) (lf 1026940569861783642) (lf 6510223437) (lf 6510223437)) (node (lf 3162371) (lf 7674728328156437577760) (lf 3162371) (lf 3162371))) (node (node (lf 972865490711134344) (lf 119856096346202) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 3557072917) (lf 918828887084433452) (lf 3557072917) (lf 3557072917)) (node (lf 135804116066455) (lf 7674638242969750470664) (lf 135804116066455) (lf 135804116066455)) (node (lf 3309867) (lf 127557845729322) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3506533) (lf 2483200005) (lf 2483200005)) (node (lf 1335331) (lf 918817894920978456) (lf 1335331) (lf 1335331)) (node (lf 46734143692867) (lf 8634058110177997701172) (lf 46734143692867) (lf 46734143692867)) (node (lf 1044961022799544484) (lf 6493929535256949604372) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1695883) (lf 83570936971271) (lf 1695883) (lf 1695883)) (node (lf 26940786647049) (lf 8633913981795782049820) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058124478159274122) (lf 963882476886474828) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994831) (lf 7674638250666331865110) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117110136316053) (lf 1053941275965161483) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 7822338313941447966760) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 936853183950094398) (lf 14430150867) (lf 14430150867)) (node (lf 3326217) (lf 1071984265401319456) (lf 3326217) (lf 3326217))) (node (node (lf 8043492070650799079562) (lf 125353386246244) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135252682358934) (lf 8412670155297269645356) (lf 135252682358934) (lf 135252682358934)) (node (lf 1558297154224275530) (lf 127557845450760) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227961) (lf 8781587024572645507120) (lf 3227961) (lf 3227961)))) (node (node (node (lf 79791760605869319544422404) (lf 3506545) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1351717) (lf 981868289704280088) (lf 1351717) (lf 1351717)) (node (lf 125358017388738) (lf 8486421110491804434490) (lf 125358017388738) (lf 125358017388738)) (node (lf 131407277777063) (lf 972867689397911572) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288604689) (lf 85771235885084) (lf 3288604689) (lf 3288604689)) (node (lf 1044928033423917192) (lf 954848890963263516) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 936861435992506508) (lf 8634040113371674230868) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811059) (lf 127557845565462) (lf 811059) (lf 811059))) (node (node (lf 10671562903) (lf 117656804573256) (lf 10671562903) (lf 10671562903)) (node (lf 12819226791) (lf 8412697174696010661928) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530389) (lf 7674512142180183867400) (lf 119311307530389) (lf 119311307530389)) (node (lf 3277079) (lf 1071984265669754916) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397525) (lf 8412417942723020161048) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576050203) (lf 94566053838892) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001999) (lf 972858892767887372) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211591) (lf 8781541999571487998020) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 125906229436579) (lf 756690505747988508) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035941177349128326) (lf 112156629106760) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870067985174806694) (lf 7305793440084505690132) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812111379) (lf 92367030124555) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 1053928082765594652) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448519) (lf 981902374564741206) (lf 14027448519) (lf 14027448519)) (node (lf 8121147495) (lf 999917874867585050) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797321) (lf 112158239719431) (lf 2214797321) (lf 2214797321)) (node (lf 1466419) (lf 7896017206044386557996) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 1044923083607244808) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3244321) (lf 1071975469710950438) (lf 3244321) (lf 3244321))) (node (node (lf 6375596059) (lf 7527046284777389129752) (lf 6375596059) (lf 6375596059)) (node (lf 4094074925) (lf 837768494790950964) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818464) (lf 8781370831999322030092) (lf 193520556818464) (lf 193520556818464)) (node (lf 3440973) (lf 1071975471858434118) (lf 3440973) (lf 3440973)))))))
set_option maxRecDepth 524288 in
private def p44393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3439c805c8ea71d4c05751ab808605cc0a951a98d221282402c73910091c9e0218726a31305cc8c451a78e9202ba8d2d0f90531468e0bb878ea343010c15a803500b1467e1ef840aa33b1ce43d5510982e6036415c833f0f1f010c8a088250f1e0a5c009800722114506021873d0ec24502896d12d05391f3e42987cea21702bc885822aa22f006405791170e451e7e412879ea337013410b858b02d51f6e43387da8fcf1f4c3f347878f0e02ba8ccc24d05111d2e3a580aea2330f7c05791190355465e8b18226a32b092c144519380860344042805b23231ce43a2518f820205428c6c5390bb61702175c07305d5462e44687c790fe1f1a8c4c04301b207d41138151230f44c43bf5185809603bc03451838cca120a8c0c6fd0bba42b204ac07701d20cbc04a517f8e2221ac43f887c80cb02d40608064a2fb0cbc0f7517b911a207643f881c90db21bc43647518ea202ba848c8191066224a405c87f10151e5e3cb909106d945e615383bca2ef1c142f0871a80cf012c033512781ce449a444c88b111243528bacbd70bce2f328b9c503019945c628785f4a2df0394397516d85da45ae05791170f3145a643b8796a2cf0914324829ea2cb219c3c551638efe1ce64338738a2c305cc113515f808a02bc89781588f8b222c3e2474390f21d0a820c6e30e224104430515da2b21c6a8adc6f321aa456638890411111455e8158836a29701cc023824522960bb43c4915590f21e62896d12d0f1544a6023914a8f0f1d2443b87408e5f01dc04a472b8fce02bc39787528e431e1c3c787210e561cd43f29128a2a71d340574727815e1d243a687210e4e1cd43f09129a25201728a8c0af08da1d348a7c8670fc145363c788250fc9452e122829880cf05b40335149884a15dc2395147808a00c4068817721e545160809132a287011406d82c302ee1d7605787490e9a1c8439387350eba450602c800502a144fe042836d227b1d0c89dc8790f5144e603e913789fa033289ad12f015d44ce89580aea263219c3ae512f8eba44b6433874ca2571d3c84381508f5b1cac3d65129801211b2893c07703ca02523acc8770eb14496022803501b205cc879c059015e43cc39a476b90a61daa849d09306d944168828786a24707ec0a851218096019a88fc8770f0d447602580648ecf21e43b347dd90ee1f7288dc0af22331d9c88bc8790e954456039833d2227037c8875101a2021d42888c047056e0a5c113878710ee1dea887c227221b02bc885d0f30ef5070603c81c08ebf1d7c429878ca213054402c91078eb2441643b87348efb089c095877d0eab21e43aa510381be1e9a87bc07b21ed41ce03e907284d70e7c01f826aa2030a5c87fc72b0f1d43f61af83c0a1f72234425c87f109543e63c780af0e561d4287bc35b0611071603c81c4a1eb091414b41c5821607123d3c36d015e1e9c879c8770e9101ae025806a90b7013c1af824b05591cc6398885aa1e31bf4877c719205b40b438750ed8bba17f2875c02d051143a628984dca1cf0a141d250e580f20712871c70d02c60e341df50ad8a4242b2870c25504ae1bc286fc063033d437611185fea1b7058c1e050d98dfe1c3a86bc1a703ad435637e871a8f6321fc3d850d382764322868c70708d215e2864c383074d18063888601219221f2867d077005d43361c283a6a19717f440590c990fe20aa863c235218b04f40f450c38a7e16b483cc13d0acd1ece38890790f653fe635a84691ff120362348ffe8eeb1dd43b2c86f10191cce39987649037222c40d50c18af22024409c88b102542fe1f883f307220c1a85ec86f0f6542ee014802b0c4d42e611c808f03d542de1ad8304a16b0d6418350b388b6137238fc45100321f5c43b871ea16312b426e50af8e2e1b44444888b10a942b638785318bfa21b4437882c8a5314a405c8530a1571bdc29a8556a15300ac22e424f849e09341fa50a787e20fd4852c07b049a0d6c18350a38b36164c08a50a1809603bc1698064a13f012c16b806aa13b0e8c08381428b5310c42d4509b80fa141421884bea133060c84bc10302854256014828ca1271e1c848c8770f4d423e05a80b90be91f2e43b87caa11b02e4064823ca117012c076818f00cd42263f1908790a61d7a842c47f2107195c33086f0a1030e141d2507f817e0314017507d8dea18cc83dc711107641e64378880a0ef093c12886f0a0eb0144282847ca0e7141c25f50718a1e0332837c6e50dd61692836c20d0be141ae015842d085e05241d186f0a0d303b410481890479419e076804b032a019a832c1030289418e280852ea0c3012c07782d300d1417e02582d700d14176098827b005d416e1ab86ca8b5301f428284b68b4716a437385a2a0b3083411e504d80fa10ac826505789fe17ce028842908fd17be2f980c90bdd415627f852ea0a7012c0788068a0a3083428085f4a09f012c0788066a09b135427e84b6a09713fc23e50498a92152c37783a5208f09fc01750458b7e410e388881b2083222c43d503f86ba0c2281ec253060940ee24c8698a07321ac41cc87f107140de19187110f4a217444150358dde1b9c15383c0a0671bbc373820f04220efa818c4990b8940be084811303d140b6434902b91162222814c113037d409e2a18545005d40962ed90238a7216fa387c6f30e1d408628e85211995) (q (ReplayFast.packedGroup 6 0x459414b5263848246848828296a4c3143423f525f87060e9292ec50b09091ece3d983a0a4b70b541be5259809a0854066525780621234264805b2322021a92ac6170c75494e1ab837ca3b301348ec52518d561bb41288617074e0a323a3c7470109493e1aa8219239941c610c9070a49b05140a581070749492e36586c9249318743555247884211aa922c0ef224147b610a804d23d9490e322847ea48305ac015847ca47f00fc1cf812aa47b46c42305221a4420f8a91dc50f242948e6214847ca46f0edc1d786f0a0e30d8c8384757810a04ac3ab8744a46b187433d5233a24648c63af829ca45f072c1134805900a149a916c5010bed48ae3229214a40b48148e0522987020f8a913c4c9010d48962cd847ca44713fc29552218f8a21ea90fc4290b0e11f290ec42908b9486e016845ea4331fc43a987350fce0174004846aa42f15dc0ac521586c61b2a909c56f0be1484635586170c4a0a3a907c429090948362cb9084a41741dc14752098a1a17ca903c42108d948163c692038f820f3a900c029021a0e9c14751ffa3821d7c89151fd8c7211828fdc0e500d147e60f987478e8e1e0411351dd8e7201828e8c1f3039200cc8cb51c981d6136c04c51c3885211823cbc07306221e5a8dac17d00b146ce07a823c8f2f090c3cb51b1885e10b437851ab80b2441c89151a99102469e41885fca34b035401d831f227d464e2659167900622028a5c1732245394e0f28e52878705ac38683bc87770eec37483c2a127011c849511181be44423cbc33d0f2d44fe037913e8f0f01bc3c35149808e4692896c047225942160289084a28f03648e1472b89e21caa390c0490e4144960fa9124a21301bc8a3488b80ea46a2443c34b236922160249166910713cc8a4487f80de464a43ec1f523b921e602891c890ef01448e8486f83ea46aa433c1f52211217627591b090a701bc8d9484f868a452a02ec04300b90166021805880bf010c02f405b8086016a030c04300c118c637a8630835701c40d54297808e0a5a044c06f01110bb603982ec835b01c40d6446f809211ba236c04908d902160378084893b01d424e446b809211aa239c04908e511c602484708537011c14d4299808e0a6214ec04705390566022815882a701140a94155808a05520abc04502ad05460228150893701d424d449f80ea127a043c06f010d022e037808a9093147c26543a18df20e822adc6f70ab5156637b855885e301cc17844a180ea12822abc6f70aad0bbe03982ee8c671bd4319462d8dea18b2317c6f50c5d21164378844902f21bc40b47eb90de1faa41dc86f107520ce43f887c8ffb21fc3fe47a190fe1e823b9c87f0ee51c9643387248f7f219c3df475790ce1d5a3f8c877234d1f5643b87f08f931f543e447b98faa1ee23cac7d50f291de63ea8778906320cc41848239066208a40cc833103120464198810900720cc40147ef90661fba3bbc8330eed211e42e884e90832174423480190ba20023f6c85d0fd920f642e883c8e5b222c396482791162122412c88b10811f4e3e98826900f1f4c40347c3904a1f0a3c2c8250f091f0642987c08f03214c3c0472390f21c8a3ecc8790fb11e0e43c87828e23221c3884881910a1c4243ec87d0e2121ee43d871090cb220c388486391021c42371c8650dc5218643186e28e5b218437140198e5a0062394c72900311c9639280188e471c8c00c519781b2010c8cb51f787be07f41a3840aa383011c8e051238202011489151f581ca44728c1c4ff230542d603d90b4a16f01ec85b504b80a2412a8f9c0f120a912de03e84b6813701dc04d409980ee026225cc07d097112f603e84bc855b013c156430d80f60c32182c07b06090c1e03d8306861301ec184503d80f640f2185c07b061511fe028847e812f01dc04b416b809a05aa814c079205106fe03c81be837b01e40de41c380f2070a240c0510901120e028848288fb014423e5075886241d28f8c0f120bd47be0729120a3db0d8c8b95197a32e01628f5c623005d1e9642e87a4a3d3185c3554e5381ce08f26fccdf9039607246ed4df99bf2073472951e7868244ee06f836c8f2f1e5c1764799a2761e628c7c1fd008e463a8f2c01d005611fa242c051090943d615c90f48f9b44c43e651e38bea17dc8f0c5470ba9467e07a852c8fa320943e850f581b6468a3c5c34b008e07f48cf90f50f16219c3e651df8bc22f123fcc7d30ff1424e87a82e72125477607e816f02a1476e03c8213239901a60258068a3b3082406651d78a1e46da8eac15b0229474e125828aa2d745ac178503f80f640fa14fc047053d1d3e0769120815f1d3c05751d181ee473e27f80cca39b03dc8e5c501019932f62bb8cbc8f0f1e1c04451c985b201a2895c043015e010c89551c780e6457a8e2c7dd0e691cae02180750e5646ba8c1c04f2305461e8c3822aa35310948d451c3808605fc15d8059000e0a5a896d12d015d47061a290f4a37f03dc8dd51bd8fbe1fce43c87f2a37701ec1a880cc897701f425d512f85761d2602180af0e9221dc39a805d000e46923f0c0af225e054a3a6c0af0e921d3443b88670e6a1f8402d800908d512fe03e84bea373318435e8c5ea36f013c1a980cca36b07f4038810122bd46ce0188088a35f13a40218425235d46c602191af891611b28d6d1ad015d440688080aea35b) (ReplayFast.packedGroup 6 0x4e4603b938f80f207aa9c6c07700f207b29c5c0bf016214ba963d2c710c54e264bc8556a2ff1bcc8bf4dfd839a37f29c3c35904a60ab29c2d10702a14e0e1a9824b058e0ab29c0cb4d167e1114597537f82c614fc2b285a50b4e142c2f9522185ce48829bec25904b61bc29bdd0250bb6207441585fea6f301cc19e8750a6ef092c16582aca37b13c42128473237a12829bac42d0a7e11729b9c4f5084a1924239537182021f829b7d303097d4db603a84f30fe14dae1a5820522a54da6074832b01314d9e10883ed03794d963818718a6c703cc10580cca6c303cc9afc20d01994d762868482a6b70d44194824d06094d660159337204e05129abd3571b460aec7b35357856e0b0c6ca4889911221a29aac5490b3210d43785347809a4d1a9a9c54725a54d463058630a69f4cfc066807907e94d3626284c31bad4d2e36993498e6221c2943d28708d545ee8bd85c0a68f01442d1534581ea039c6ee4e67867e0d0c7335343a32202129a0c83111014cfe03d835b01994cf6353909aa67703f40808dc88fc301143f05339862a091417553378c3e4cd638586f0a66702e405b86c8a6630de404883348f330cf41b6879905d54cbe19e824306220bb2996c0b900d14cae2c393298a16120a966c505259944d60fa913502ad4c9e1f690b6a64b1a5c991c40505ca0fba990c8231126208442386b30d2a4c7e36c8716a63b03a404c531b881a0e2c1f75319812607ba98bd3110bc2202498ad02b0e2d4c4e304862ea62314d42ac530f8c9e209441b53078a6a4c1a986c8390c5d4c2e2f091770bfe4c264188892a60f45dc2ac8765111d4c1609d83a6a607151c2e85301820a06f297fc6b30e314bf63b9882aa5f71bac31d52f98a821592966c43108fd4ae631692a5907621324e5c093067127164bc855a9373097c1d244d789ae14a24d5c86513431cc436b499789b22616215845c83ab07544e54979902222024b3c5dd0bfd243e2a0856683ab0754266c86b259d075626689b91096075495289c491c70e141fa41d5899a26e440e87fd1072075437e807500de26ac4718985259a15ac21e88490c5a1c3c4bc860710e21cc44b386830a421b4435786a509b2135471648e3899a26e440e87fd03aa1bf4379807100ea4a7441992a70e1e268497d897910e612b44878831129e10f485892b90a26238c2fe86050bb207444cb85ce929f202c41c862d0dba155a2e3c5e70b8d24e62a0856a899b26ac967886b103a1ff40ea92f9130a133449c89790886259a49cc4cd087a4b3c0ea887310624b9497d890f2572238c20083fd1272253c143838507514ae604992b8a5f70ffc1fd8939219a253a972d2cf10d61bcc41944cd80ea4b3c435881d00e207543fe92f9130a4a744d088692056212c40580730aae14cc36e84cd12f24ab434d89c4a55b1bf430b84ad0b9e4b9435244cda59e21ac3fe807500de4ab426652f980ea01bc966856b087a116c4b389790a36133297bc54125eb116c2b552f38ffa20aa978c16325df1c342d552ed87064b6a975c70d077d4ba629f8568a5cf0a141d552e58d5e176438b52e38dd618ec216845ca5c314fc2b352df895a175296ec45b0c814b6e3868163077d4b66359869883ab07544d552cb8c2e1a920eac6fd03aa20b641692c590da1c3a0eac117258a07544c289972596268403a806f00e617f42ec92cf10d61ff4405884b0ab21b74267869b12f2271496bc4ad0b9d4b3e37e870e932f4b2c4d085330a8e15644cb88b99016178441a41d5a58a07542a092cd134220742ee8835905617f20ead2c5022e01c403781d5259e238c11188b9027e24e420081db0ef220d42fe85d90bc2265c96ac70d02c616b42d252d3836e17420ead2c5022e01c403781d50ef220d430241d583aa4b3c47152d18c3600ba967c141027a24e41e588b88b8717742e152cd80e201d429985410b8a2682965c07100ea4a74964c537103e4b1e3b28558a58b14844b352c38502497a960c61b0c3200ba95fc82710f54af628985fca57715642ab8117087a4ae60f784e5043a144c30252b78a82173a95ac14107514ace17e86a6a563185c31e43e790f60e043e283e6a2ff45fc38752af85fa0fba956c51b12cd4aae1c283eea5530e041f352a780ea01bc95052a580ea01cc94f52a390da2132950c51f099d4a7e305869aa53b14dc2e24ef5808e1f948a790ff22a6003c14c4ec580ee039c0664ea3a172033403b81ea90c3193c42088609d433a840fd8ec49d433a8c75082031de93a8e10081fd040a3a8a762c1ff03fa3b1294dc7430fbd384e06e80d101b6384a8e2c46d238a0172706c343069e383294cc50b040e164c2e485f0a52f083407a91caa52b01142bb888321120562949c039008a034c949887d0e831d643a05293839e0212948c34108154a3e30e86a4a51b0d04945c7510fa2102a944c037091211b4943d1c500b54a161ab85030d8d4a0e2f592818a8e173a93fc20f021606f293ec5c9205149ee05c80b7242a1874364527982220e140de526781de499a93bc20102a149d606b803d09920222939c1bd0382044c2e751eb80e2011c1a581fd220119b631291ea8ccf199c33686f0a4e310d421986f0a4df1f9c235511980e60d1c88c516b80e60d1c1ef916aa31f463c3af8296a4db0aec8e0526ba3621172934c4ff08fd499e16c8068a4cb))) (q (ReplayFast.packedGroup 6 0xcc15d8761210e43fc39d829d013e46d2a7dd10700b553e637783c0a9ef0e141f854f5884211baa79c31123cd53c6284835d0d421b1aa1ed1c52879017e0bb805ea9df09041598296a9db143ca07c2190be93bae122940e9bfb10042018b8a839307246fe8eeaa9d71c343858480a9c35384386870b2651538628586f124e211f423f866b29c13f762458fdca9d31ad43598caea9cf1c2c30a8674a9cb0fd419490a6a9c736fca3fd47f1ff95386386859b0781537e2268449165953766688445195d536e67b844d19a54d0e0189342a9b318cc9e986d2a843044ca1054d78ebe055aa6ac24106960a5aa69c0e5012d534616a83290c72533e126828aa99b15042e854cb84264c02a64c6f12362531e310802ea98b1bf48168716a98710a482554c18846130c24d54bf8cba498285ac253216952f61a5912ca68703449a18058a97705fc06c8058a973141c2e585f4a96f188c25586a4a96b00cc06d80588d8b01f402683b9076243843788439005d1b0e36180cb0d8952ce17e8332a61f182498986b5261d52c637286eb059e4384a57c353055909c6120829704e252b63c187889c8735840bb8e42a8671924a1954ab890e36e2a54c1e1012d529e29b85569e3b090478e54a58f120a62a51c02109c211729a0d3410c0952860e39366a93f16ec2f8549d8b9606fa9bcc1f501be1f82175c2eb0f3e4de2a4dc1cf0e8f034c3a34df38aa21bc20e4c1cf039237ca2d1c04d00a2168c06280c1121e17d2a4cc2030aee054a7eecfdd091a3fda043c1cf010d525e03982450e45021e0698086a92b0cfc89654938c765246375856aa91f16e42db8d798a7e15aa6bbcd771af6121c6bc548d80a2012c6d98dad090e36eaa45c4871ad552269a486d0a90f17a43e98762a90b1ad43265477a8ee123aa41c0db05720cfc3f887e10e6a001402c548189123faaa3fc48b202150de1229148a2530d148945263856a498a9bfc70d26fd3c76158943e8e5b06dca1b42499e3a122c78f42478492091c396547d8fc6453c8439153001a054aa3dc6150c7951e637586e50b4d368e6d18d94a8ef1fbc43954758d1a1a2ca39c6150c8151c63f987888f1f1824316467d86961e3a33cc67d0dca19e2a37c03121e547f601091fca8db1d640a852f58a7e4bd2a35c6fd0e2d51a625686a4a8cf0d2c89a546581261392a31c42509354dc60fd9370a8c3099c31951c5802e001c8e247d9806e016c22987d90e6d357629a90d09ab701446ad848b091a39fa6adc051009635742438d5a9acb01340258d64a8bf1cd43ee846aa8bb122c6e1545b80a201340258db102ee3b4245ac52111694a262109288a8b30ac415a8da0a8a303140608051009a17dca2885f4a8af0144026853f0b4d515611e8e56a8a7012c6de54518a8e169a6b2ce3b1aca05ec6aac1751aa935960268e3b0096355e6b281711aad38ee0bf817d02ee38eaa27c29f0ebe0562a26d0010c92407aa25d3151051368e1588da2a893013c02683830781511e30a867a906b4fbc41a5445818a02cc2975443824a4c42a20c73b0fc6122c235800900b54a460fb9290a87f0cfc8a4543d8e420a62a1dc6eb0dde0972a1cc30d286f0e2c1f85435848250ce1a68298a86315940a3542f8042009c01690270ad1114627484c3093611443edc7db0fe950b683f847ea85719949bb54298d7e187433a5427817202dc366542589b2508e21584b6a21f07dc88754218b924392a0fc5bd035950760fd810102b1506e07381e10e5d506610080fd02e20542a0bc549282b10e43785413816602c4a08c42b005d060e0c1816aa81f0d1414f540d84020562a05c4a5250550260d184970ba52b6e43288470d292916423882093bf502452289df024a2b6a522c11f02522912a04ca1b155e04846125407809a05ac01180cca80b013c15680250199500e29f94018e1a1bc29ffc44927fb182c31653fb82c61c349fcc5470b9e4b342d553f7888a18b29fac20b267d4c862ee93210dba1b6c9f9c69521f61c5a990c5dd26424f7a9f8c62f0dba15629f7c449129d4fb636e85550c614fae04c81eaa7d312b42714985930a18ea9f3c61705ee1a9a9f2c8651002134a9f1c70d0b414f8625384e0a573182c95c8694a7bf17742df5167a2ce21229eec6b10c221a529edc17f0c094f660498334a49301f403d9248a7af0d9436953d58da64c4c9e9c83b10b14f4603b807b066d4f3e1408330a79b204c2bd539d817e02c403e807727394f2e1318632a793147436853c78c121bd482053c580fa01e42e9499f8bce17844cf53c38a3e46a29e0c5d90ba51ca63e18728a77f4d042ff53bda0561c629ddc8110aad1b8e2ac88110dc54ee63578718a76f0fec97244cd906613329dac6ed07494ece2ac93b1902221cc38753af88c2138a3dac83d0f694eb6388877903b5391e305862e9beb01ec7238df5039607347264df59c8e01dc03d8dd1039237d2494c5370ab1235e03e8079275922be46b8929115204a445749298242047c49448d7913a233409288d6a75b15042ea53ab806201629d4c6550de14e9e43293a58e621b42773c865107a18b2723c07700f601e46f68ee7039e391a9d1c8470d2d4e86173939fa57e1a5a910c3fb24414e7629784e0a737069c29b85591012206c9ccc5dd0b814e5e03e807923c14e56018805b2322214a9c9c23703d5) (q (ReplayFast.packedGroup 6 0x568c1f7567b8e161884378567981d21cbab3bc5e70bba3412b3ad04327bd599637586e72cc959ce03e802f085613940f1856aace30fd41f8835b060d59be20083ff153159b628d85fcacd71b849ef5669a0721c3ab33c38b28055996154867eacc710141f956618bce3402b2fc6ed07dd597643190bd10760e84b298630acab100cb2a56578a82595ab2dc61b04f218f2b2cc7090de1595e2b2842b08bd595604184d103b6594e21e81170ad5594638594c8ac9f2134422864eab33566486a555daaba0c1a298c531259d4eee22493ff277620fab26c5372c9714d467f564987fe2202b23c23703dd557630d955cac8b181c31d564397aa30fc691964187fe4b92b1fc44d271158f608b83a0ac772234b1a5639912658d2b1bc881208220441cc8558ac6b1af43818716ac6711344a75631881a58261539608ac4f0ffcb13562f87324102b16c6f72af656b4821562b819600b4183562983460fcab13c2672bdd58961f586f0ac03580441f5623a16a0ef2b10c5e10e2d587e43888410c99558e30886bd2ac54b46968863caaf320c440c88110e0a14d42f09578ac3b57e425281b72a2e174437586ef214e0fc4320835b09b20c1c0f595bd003e4fd2b0dc38b2c331c2c1e056178dee1332b0ac5cd0de14e2637b9388a8871bdca218880ac2710148ae5611a6361034ad155bd811e07acade81eca8872044a21560f8d7a314aad1d0b52a15505621b9414aa3b568c1d05515aa3a54540db81eb03da08dc0a3560d871610341f8560b881a5826385950aaa3b00a4015951cac0f1174320560585060ccab01d039259d5806408855aabff10e431355fda5de4f8c0b185b8abf70b8ca698338abf3153c0dd85d0abef0e2c99b55f58bc24efaaf9c4310a0a12e2af8c6fd0e0634c2af7c60b2bdb41ec3174adb8c162b6aaf5c41b067157a627e852eabcf1c2433f55e587fa2a8a801cd231a2232cc8018d34abc73154ad58c50aa8355049ee55e18e0a179c8ae55dfa61217f2aeecc3f2302303aaedc4bf09fa1392aecc3cb14d1547e03e802f0286547a416c82d0bfd575e35985e72989575601584be99f7178467d55d3909a20ec9fe55d18de61bd462755cf8de61be44a155cd8056051a801c6b52005550e01490e480430084aa155cb86ea0ce2ae4c549005d571e2ad8557073e4fb2ae2d59b1891570e31d864105061a2aae0c82710a956fe2248c10ab7b08d40a355bbaab2155aaa1c0c5097d4aee4358873101620c495d5497aa86525aadcc7090b4156de159864eab6b204441f55af8a120d74ad755b384b6093431e55b18e160ef2ad7c30d005a12faad6c5372af65676ace881eab571ad487855a9877e569e107810b037d56962ee9554ab471b842ac55a181ea14baacfc5090d9156763b2839d0ab1564eac98d22ab374c846205599880a565e0d183f09dcf182477352c9a59255eaacac5212681564e821957aab23212cac7c8570da1563629086d0ab170dd4ac4c2830671400e2f39002ab0f1c0c35a8716ab0b182ca845583a6261b4c158864eab031484607500388d2400aabfc6b519e955f61a591a299af17742f08cd6aaf714dc9ef55798aae15e424385fcaaef00bc1c995758a961bc2ab9c5af0b72058c0cb480d992233dc4068ce0aae3179c681556f9a32341469685e70d7a406aab6c6bd298955ae2a5816725dd55a669785dd1a45559e40d8828a5530fe49544c71a62631c24fac3cb079227d2ab2c3790671558e234864caac31acca62555f8bc217faaaec24d0c81556e22490aaaab3204443992ceaaaf05342bd5555a15a303aaa9c6b321e155468bb8c34aa9f1bcc37b8c2aaa9b1ad49b2554b840e0332aa4c3f908022ae289ac0452269551e67c8cf52a5a337aaa2c3290839550e1fc8401157d550695190d8a54b4a94317553f82522bfaa9ec21d083954ee29086d6aa7301a40cb553784a60d641865535820a0522a99c5211ff1203635e880caa63395c74785fb1d2d54be41392d887cf0fe41f3552d8d6a54ae2f094c4aa530d74364552797f20ff4557549797fa0ff455952bfa57e4b6288cc1fd223145ae0fe916aa403040c900513f81aa44fa02fc48900bd52163819484a8830374a2051a38576468a228c42308a14dae023936aa62f1c1498b537f8b5a4dfa94ac2032529463e1a5918ea1eb0cfc87a472b81ba1caa7eec5131fb9435e1fe90d6a36b00cc8da5481808e525aa0fd4811ff94c863599320a44f07fca0f40d781ae489aa92c0f724454d8e1aa9362a4b708342fb525781ee496a2e3c5390b8d474606b925682f305e48e8488b89e2222a442c3491109220e024888290ff00c443f552385924652a60c4e9298152e610994b8a93b084ca4e40878072021a0c1c209030521f6022887c90f303bc43c485381a2214aa10c213284152c632c94b0a4fb084c93e503d86b240f2a8ad5150131548625d84b90a82547e215856aaa3b0c1c06584b8aa371924a1e5519836e174aa8bc1b70ba21bbc1fa5515816e02e4183802d0971544e287835d0199487e285921eaa23147c2fe550f836e5332a86c2f50199542e1c583bcaa13099431755079006217a3a6c74d000600449435505a38a0a6aa81c6ed0cf5540606d943c80bf108401b82bb00be1cd43ee911f08da02b414e54fd82ee0aec07e803329fa0544054809d29ff0a748828058a9fb) (ReplayFast.packedGroup 6 0x51aa5d6c6fd0bba456c1ff8bad264242b424c8b9e975b2eb48adc5dd0df221ec815946b0d66177437c887b1036456c202902b0bba561cb06931b034642d48c6950b0e1a1c2c686562b827a591ab0ec70b054e18543408676ab4712f4ad155178d6651aa5d6c3ff175945e63859178a57f545c95f961cac471b4442c886d259d58765e786b307fe1be4432884726360b9485a86972bf218443858d14abf31034a8555bd8c361854a1652bfaa2e4afc25e95bd2bf21be4432887b108e40ac40d8ccb20771acc24c903b0eee1a5417284050dba0fcc0d19030ab7b1be4ade95f987fe2f7aaded0b30a261acc9d355ad8a0614baa83c0772c1a4c6c0f1955d0ad60bfc81352bfab5a10f422d92bf07fe2ecc5d386b30932147426595070da14afe37c83cb257e0e2c5da52bf94764c6c206813d046e07bc9b4841c976b126495f886510f60b94423902b176a0fbaad6d5ad07fe0f2cb4d8a04ab5b1bf425e86f92b46219443d884720561acca3587190bce101498d82e5216a40eca85870d197d568e271957bac1a4c6c20681e12aba0d4420e55179a5e59045ee55158d6a1b4285fc2a910a319ec33b869b8a1a11f22e3c0c7043242fa2e1c081092e5454b0e85c317764c845de45c3810254542e383ff0df2125c2e18ce70d664c6c17292d9108e4d3c4488cd728d5171e24b8ce32c1a103498d81a305ca42d496c88511046171c66c870d2a15170e43d881b10ca211c2ee85c327be068c36e86db0d3645741729662aa2b543c25e4ce5a0ee0a2225ed31b19ca12ecb1584bc99cb116c010960d263606ccaae80b701960bfc25f84370a5e59ca2e2c1a30b892ed6202877692230e2cb3e47778d661a5436c871881032444b46877701021be45da8ce5153a04a4431876526222f2c9a7c40d262b4c6c38695a299cb02043bb8911176a5a3437c8ce504ce218c3b290bd2d1a4c54094951ca62b4b9457f4ce58df213346994bb5ad1a1be45e08cf104ce218c41d931322ce33d24c3c21d03d124463bb80812c46261c4889315086e10ac96984bb19ca13f41ff8be3176a2f5428f844d0bba3f92488c0812c464d3c1ff89112a2a06dca8b84a50ba242e4377962d07e1545624b95aca69f0204a8a81b72a2e57e425285d10dde0fc4b38835b003e56f4207934eaa2b02043bb9623130e339624b86f910f6206cabd9642930f1be45e08cf107fe099c6729517130e5452672c49719ca218c43d85dd1076206c2df86dd0c5d261e4c381b72a2e1294afc85d10dde0fc4ade962d881e4cfab11c7772d2e34baac9c7150da94c5625e95152a2d1dde040962d2d1a4c54ac9962319f21be443188810eca1ddc57f8129262234442a393030346075c1118a6f27f61854384838b0de1564eb16968d0102564c67656558a3a3292ac9d6171a5d4c56b168081262a5a3437c84972c46564c67c5315ad1a1be424b8ced262a345ab16c0812c5a5876a8b961d2a2958b604096932caa125c67c962d1a455a4e0409655092e4464ad6c3ff178256b45ea565599da2f7424b8d1707fe1be498ac87b10365a7494e496ba14e1902401c02f07225322040c0812a1e5a4c4b58803087a5a345f593151a65459e385961092d75a4c040950f2d1a1be424b8d2f100610f422d916719a9200e040950f0a821744b49968d03461be424b896b11021ddc4018aff19aa59545f5496b81021504a8785d12d2625ac697569f8bc243724b5c5410ad6045cb4681a30df222043bb883115fe076c0eb807f01a6088c10f84e50a2617f42f18beb0a2601bc37c88630fd626ac1b4836707aa1eec3f880430092124c4b5569797ba349c133840d263642d4a85870b1a565a56989883d10e24362b49c0812a1e588eb4691198df21332040d119087a588c0408beb1a6659ae1ff931584ce41f288cd6230102446498a856b2cd6348ab3ac223277d59ae08b84970df22fac69983ff04ce218c43d90bd103659ac1d05315892e348c29986f90a7a59d288cd6231a5d0206040845b049f10ac25e4081892e34bc12784bb097a032c27384fd005a020469149cf90f61c0c35a85e12629020618386f9010214f61ff8bea899f1774ac340819102200c43d881b17d6273c66a851f0bba4f7c2e184cf1f321b6c29e8081010644648ae424f9a5e348c127856b022e2fac1ff86f910f6206c43190bd092e4f7c37083a104be5a5c96e5691902e207a127c021213601f424b85330dce1bac37785430c8212fc06585092aba409c125824f07de19fc0d184050b8a208c449954d1a69588eb4996912c4610f4b4a964117595a760d1960cad2b2f54b4a8d1cac470f2cb1186f90ad6133420083ff153a04f4504569ba636103409e90b50ad61b9ca85518186861e9a5d6d18117595a661ff84ccad2f116c2b580210dda186c21c9671097e041406484fd2ce606fab49d6911a4e2f74b49843d2d2b580ca305693ad2612fc21b856b0aca0f2c531931b081a061c85a83baad270324b11856b0796298cb068133027a06fab11c6e70dde4c6c2069622ad235a4425d84bd019600b4183931aad23116cb4884bf005a00ac21b84390ad64b7431d828905aa5834206841d040e077c0df569188b6032caae931aad1f0f2c504568d88025a2e1ff8a9c99f7177467d568980d2067ab43d0bd2d0b1b7c1d05683859a4472b40c3ff153d59fe09e85b6acfb)))) (q (q (ReplayFast.packedGroup 6 0x1c2482486f0976b006c1c290e70bba2ed429086b325b21b42964c01b070a439ca4692c9092e4c8c31c9080a6471774a3a84dd214e144c0d185fd2ace4e62964d6bf25912ed61c28baf167a25ae359836926451fee00d8385097a25ac6658bdf194e33bc22186f7093214743598bb50eee132c36a87fb062654ba4b5c4bd12d62f1465d496b870a5b344b5882aad9b1774b6685210bf95b365e28c86ad530e14b5481b32a1e590c31d863d08ae411ab65c5dd0a6e0e14b64881f111e4e6486a81a3080a53dab64c7652d895b1e24b843d09b952362ee83852a1e5aa40d19399103e20743b2882b294e17f421e848d0a2618eca469642ad775aec66a496b8a6e202c40e855712d64e62b62d6bf0ab15b0e1c290a721015b0640d85c0917322e485556bf822e0e9ab5ed63927315aee221851b2196529ab5cc5e12b0d5ade418885eac73208cb1c56b5904a2152992cbb306d22d02991c6d325b3215c42a884b20561c5c38e86d926491dde42b8855109640ac96c93230eed5a8eb518c0ead6720cc4468716ad63141c25c56af822e07a29d8c701276242aaaaec44321554d26a8a89a1a692436231fc6150c7d25ae0d1843d134225aa00dc01b097a4c6c85a960d036606bc206950b07761c340b58237083a0d44aae559d8a6e56749cc555daaba0c1cb56c02d08b95aae2ca86f0ad532684853863cad4f185499a53998a6e4e62b21c61b0c32590ab3ec61b04f2190200dd34f0035592635985dd2989575e290956f87fe551e1b489aaa9470f2459a4fd386d20c8a4d0c6ed0c3659c2444cd190a6e33ba407c50109b9006e00d880d836e58322e3c0bb0b8d162628084a509b90e4644492ce8103141c2fb40218a6a4e2200dc589010220342068457097a006c40783ef07e60e441c995df03c641fc05980210a5e528a406c0810b12115c9c6880f263509c6025804d033d02062f784bd0b1216bc22b80812bae30b440684570c723d5c314838b2c1a1034a8781e313423f4c7188f7b00760d2c1598270901b4e3420689a11019006e03c801b2cc5203ead9880ea007404479c85fb2031268602790b51013577c1f742ff803e097417f80cc810312f42c485af08ae10f41c5960d081a4c6ca8782e5216a57e4a75880f2b66203408b81e303be020420e84e106ca144c404480facfa590a406d60d03661034abd8237083a499c0d04809ac1a4c6c85a95f90e161bec0d186f9101e20342ad88091022206c439870f2c92588a406c6c30b5e551c40685c30e1d203e98d90b52bf21c2c36186fb0bde16bc2e1870f2ade400a2e1c9a110e102062f784970b8602042ad880f108e4b62ae2c04d00960672a87c079004a59c22c4d50f0b1200ac30c86410c7600b414482cb2af555be2f7956eaaf7583420681af02d60eeaa87c2370b1200b430c863b0c820a2416a9145881a10722c4d57b274912f6aee8589097a1504a8781b70baa141c8a244bd897a162422d95c4ad4b147c2908c00acff18443588696a0631594b3f856a8b1340c42a088d72a1e06dc2b285d50b8e141c2c485f6ad473154af1c6fd215957761c295a382820e9a616c5e10bba30b2818c4bd206214fc2b581412b465716ae295e32bba1acc96794c510e217743988c172ce7147c36855e39832311c60486b3259e576e28e9488aaa3554caf15031ace604f4b519673027a5a4c25e96730282576c81881a307e21014aa856a38dde5a4ab3ec0c3060d5546ae295d7259e21a481595532aa140c6b398533097a0504aed9030ab3707a40f68239013140c6aeb959b259e21ac43888732cfa20743988831080a40c428f86050dae0874b50c365083940c660f9031182d59ce2b696730b6d5a6e1a8968d81d20df2b3ec869205621ac40e9551206245dc6165031a31a40c460a559b98aa310461084992b35571662a8c4118421264ae255dbacfa576cb4696938b6e1592b46c6eb0dde150c96e90a703c64e92b3ec13d2ce708dcabd81eeabaf30e46178c472bae3122b31c3f107e601ecaef564780f201ec1f95643abbe00bcb16c1b32ce158a605c85f0ac472f5c8c68bccabbf0e441c9802ea18f04f40f690c70131576ea47856ca74b576c27152bf86a20c1a95ec43b005d12f625e8541036e1754a878507228a235c2e385f70aca16262c48803071659c28a2c45b175b10ac25c48038722186c378453d808a451225ec4bd08b64afc37c8bad0a7a14a495e93a52bbe2204418851f0bfa1784aef8459087a4f949a0807f043a07ac0f78079036615842b186b320261b0c4d28cff0e12200aaefc45b198d4af622d86f9257a0ffcaef52bd8bba219443d88472056206c95e453d975a12f495f853d1a45541e44085e1234d14f637c85dd0a7a2204418951108b633525d6c4bd08b62eb495f53218d661484b114bc589324c825d8c6110d7a4c949b244bd97622f1425e93a587fe2f5a25ecbc517624afc25e8d230d661be466388652233147c9d244bd897a138c4d29506978b2ec495f84bd0bba44641ff853d178a577e9908499176d2f168598bc50a2620bc39886b30da144662ee86f910ca21ec44088472056206c4188bc522324af635987170e3a1b6436d84050d2e17041729628a2331be444088310bba544466a4bc5a57a42ca5d8d2bf2b462eb65d6911907fe2f545d886b30a3e456c5e290c30796280a8adc5e12bbe) (q (ReplayFast.packedGroup 6 0x136c26c80cd0d8653ac2884bbf8bc25582207d34f081e0e5c00d880d260a4c6c85a8cfb2c1a57e438581a30de62f4468d8bbf1066171c43590d91a0d2efe1ff959d177d346e61296bd18952f465e88d1b106658ea5e0c3ff0b8d103e1c5839700362f945e08c4f07fe1be420782ff1a3e1774419886510f62234423881b2ace0b94359931e97830e145e0439787160e5a18ec31d259d1a5e8568b78899b0dec06643978d2e13341cb8d2f00365a5a1cbd34f0c1613341cb82ff26360b9485a95f90df61c2c8218bc7179e2f6c2f386bd21f61c5a821c69726360b94b644bbd8a862142521c7090de21b8e30f94c68b8f14e444095e110461014acb85c0872f1a5c266801b081e5a5c2e3840f0d2e133437e860b0dea290c1cb86e30a6e58da371d043179d0e5e1ca8397073a5aa429b86e294871bf48218bbc8b8f103c0db83f505ca0fc42028a4285ff0bfc2e35353acf600ba34bc4cd0d2e4c1462346978d2e1334b618b828d2f1a5c9a9556d8bce4b229e6c4550ad54d4e2668bc118914a7e22f9091805a0a2a691d0910af52f06ad1840e93731b842e04893822e26e2266d29f099a224c69185dd279a4f04ab690c326a62f02ab6d3c12d1d4f362ee93c1179614e496492cea7831bd4b4c529f899a224c9828d23269e4a7a9a9d2cf261714dc964c86b10d2207481595990b814a7e9678c3510d62074b4e918ca2cf14e40a692c89a471334b248892899b4d3c2664bd58682038c3d344cd91264c1437a880d1a464c6c85a95f90e16459c5ea84cca2cf1bf482191df2ada2f4a821c2672071348e6168c3f263642d4afc870b2ada30f2521d2cf10d621a4425902b253e435424b93c0930f4f344344893a69e261c2dd840f260a1bd498d960d216a068cafc86e70e16177452188931046588c2e0826707fe1b74370965c9127224c44083ff17d658d45f44a438bba315461b8c532c7246324dcc43d0ad9261e9a7898685ff543c0db90a72ce20fd485a82fe930f103c2e38d2319fe182c2f0931b05ca42d4afc870b1a421af487d9634904309dc01746978dfa26e481c440f8036103c67986f717ca34a44068d1f260a582c627440f8716103c5ef930518920ffc69786f5106621ec44688271762459c696440fa0861a5c1c58beb081e2f5cb0681a327322084411884711262ec48b38be8881f245c0db83f107ea429cb388405216a261c17fc1b707ea096c01683f1081e4d4c2a385eb0baa0bfc85c84b8930f290c5e68117130e4c2a34bd043260a1bd4406869718aa348cb05c3ff10f6206cb4e93988d2f182c98d82e5216a5b24b0681a326360b9462093991042211c34b960b2c1d5b2637a83ff10f6209cb63c60b0d661a5ab62c47b0cfd436e38690daad871acc18b55ef8a924cda821c6f519de2f0c9828c2b07fe5834821934f19c14c161c2962d260a4c6c20690b512221c34abd50fba1f61a5a18ed63310d50c5e37a8317106621ecaf78857104e1b4c18892d2862f0c7442b88391096391c18b92d2aba7574c96942eb867a0baab57c1a32d5d410e0d181b72086339a81cc70f2072391ab5fc44518114b2696485c0a77b4ef442a56bb827a07bab54cc3907fe2f3ab16c0292c5932fe2f38cbe8b8f15042e34bd198760ffc5e856918d661c5cb21d1571c8d2f5661f83ff17a9589e8ef83ff18594c7e98f8696aacf17741f783f5080a068c8ae953b8db61702952c43d09c50c7630586d306260c7495292d2a897512c2ff5043a0864632a97c6b30e0a5aca8efc5dd23bd52362ee85e114994b4e30586968b8f06dc96985d50b8e02029d1d07b27f94c9618e86d2a6474f4c36b48358a4220d2990d3ef2b1d4bce432860b27454b6625285d2a5935a442bd529d8a0e17c2874c509282a12fa522ca450d2920fe97984ca8fdf20fc3f78494a09346c422f503b8dea589a68bd2710909327e37a95ee98f71134a538bb5ab6a18ca5d2c5a50b4e142c2fa4b638a3a132a5aec14703d10c6e05c85f68037006c18d81b72d85290e9838bcc92d71524823484dad6e17f240fc49721d11dde1b485c38b864b3a25ec50709750c6e00d838521ce0c6c3bb84bd1a2e327c5ea8b630dfa1c3c4388731148512f63bb831b00360e1425e881f19da14dc4b5481f8dfa1774b6590ad191d1dde18d84bd19f232cc6918d2f25921774b5d431b8eee0c6c00d838521ce21345ae881f179d2e861b486d2909b006c990884c94870da4a9d484d870a439c5d28b33103f4b3c359836926950c6e3bb801b070a439ca8784bd19ce26946508d192c860c6cb54868b0d66563496c88570bc2202c67f87090de214cc2a585490aae411c21e94748637346465084bd19ce006c1c290e716ca2f5c663851b08861bdc35983692b1a26ac42b87fd1016212c269855706361b7434b47fb8a921bc23bbc01b070a439c25e87fb0eee213440f8b4b079a4c14521481f870a1bf429b96c9103e216435990f10da21c3c202851310d653dc40581a3294e5b1c94e496ba59e21ac40596c4909b1bf41c285dd2d9642b45d0896b165d1dde00d838521ce12f45da884d177a32dc3bb8b4a909b0e1487385372d92207c4268859111e40ec35993250da51dde24c86b306d21ddc3694bb58dfa177485684bd2d962f1463d47fb80360e14873950f0ff62ed45ef89b316d6590cb5486b306d21a2c36992d92cee) (ReplayFast.packedGroup 6 0x3042fb89a9133625c47b884690e1627227b8c5e128b61784028804f009a012c7688db11ee20aec1dd83d5080a10343dd917712a61d6488f888d224647043e392a8af4718e434157a1846e067abcfc5dd261541ee989840320f551263869448af3b17641c8579b8e624f5abc7c6d3258a21624d9c405077526a6bc789a913660144027804d0e160eecbc99799880a5e5e33f97958d5e43c2bc9c04f009a5e4637686e507815e3e027804d07761014ad589b290eb21d4967578da5a6097cbc5c2e506655e263859448ab071824446888f112220e442287312b055e1ea488640a5674acc17e965eaf0b0d749be9438af0719c4b4c577fa1920a32987c703261d05be0b7977eaba3024c27155af8d4256baa33c6f92ba1060e0818182a6b300b49ac528d808e519a899c045226549460fb928ca1270ca492842e985d2424a888c33f222151f6022947caf0319249b9914d05395dfe0fa9702aefb123401b805aaef71e3439d944180b2001c14c528782e65104245908710de00540029286a6e301c49b857798bfa4c2438d57778dea20cabbac37906e20332bb9d0a902895dc614083a4aedf03d48b9576d850242023bac537024215643ba90d6a6c30d5c9b0564586e610721ccc8630eca15649c48399087a5914820576b86720cdc1b8830c962b5dac1e583cd16295dae50983c913d555960469564aed31444af385eeaecf031c06486c8aecb1a9c81e867eaec701dc03e84e2aec3507c6df575fa59a49a426e575d82ce169cb7685a4aeb7059c1e05759ad525b02babc15b07815d5637386e902295d4e22d863aaea31c2c153885081cb039404c574f8c32116431d574da0ce07baba5cf470ba95d26214863aa82302d411a9410ae8f190c31e861908b95d1637686e5077d5d0e150825ca63f1bf498f574180725cfe0fb8746ae7b19bc378573b83260b82b9cc5cf0baa4a0c10980ccae6f1c2c33d56d38e16409cb6957358a82151487257338c3609f431e55b3ab660c32b98c20721c95cbe0f7972d83d604140a35677871e439266bd67719ae34629cbd3972c9600bab82c61b2e095cae01781b32cc55ca62a4843aae4f4394060802e8ff71c343fd57259846529c61c57238496436ab90c383266d5c7e1738322ae3b11642a1856aaaeb1c24aba43f580f201ec1fa51938a36464aaa1d54306095c6e28d9340a82343940f54f4780fa5042704c21907e138067008f8d1c2a0c647a44e019c020c4418f8e089c03380418a8f469eaf3d5c718831f1f815c66b549400ae2f478491685d2ae2b186422b863aaaf706d4abd54018a8e5002b89c35106ae1a9ab88c35106095c3e107816a81af00f406b570d849a0c2a721ce4302fa05c46b6570b84224392b84c02905115c1e1ff83f917295c160169606ae0703f40a9522987f248a2b80c35b06195bfe34882ecadfb10dc25b56fb8dde0e9ab7cc3c1077a5bde10a816a92d75b8cb60896aac5302d4b1456f58d5e1a9aaa7c6f92a9d4c7e382931eade7058c86d92eb2de30d7c156408181021752b77c5e1186d5bb6285847eadd717845c956e98aee4dc2b73d0e503d15b9625a92caadc70e0ca0043c387860eea7d4cd9f1f5212247d6564b8a9e06d4b2596e1ad621752b25c5cf0ba212e40da907e862f0c5cb258ce6adbf0334b6ec5ed2db706c42e856d9965e4c1c59a56d782be086ab64d04707125b22b6ac70b2da75aa437856d1885250b2b67c3c12d9b043c37856cb97fe0b9c62a56c9826a0e9ab60c70d2ae94ed69da863cad7b04d401751998c2e1aac8cc863c87130e1c1c4802ead530e34b54419982b60662b54c38f005d5a76280852aad330d8415656979f3e3f541ef8f00ad1f07840f181a0a907011ca414cff8a36181266bc5e119fd296666b8a58acbb062c9fa83baac9307840858196ac7745dc67f56398a361252117c1b1045e07a2b1bc70d0a960e3c37850d18a72179c8685635a04e00bc09b8566ac5b1c749b28d210bba34b2b11c09309c1583e0b183baac174f8c38695e18dde0ef2a46c5b925e216ba671c6f907cd336689082da94b333642f38ce2949f523452c85e7149d2d4e2f085dd16a51d36024874cabbb11740a38383236157660d885d4ab4705a4977518ba3161c72083c10702121bc2acec38f077956660f5819103d921fe6df887f1c65565e28e89aaaacf146cab3558f811a07aaabdc54f0ba1559e2218fe2aa1f0bf498d54c78bb253129b4c08d06f20cd2763c6b3215d359e7648d6709163b1a9a5c60b27ed4c7e3818d0ea62b2fa41338c52a60b099c1328b0ca2f710a424050fb8c161a52821d12105c1347641083a49a371acc5f1d34b259d0e5e226839697a320e4ac74bc181b213c494445c7ad8221ea207c7050bce14e48bd8716872f112464343178a6e14e467042ff8d620c5a00dc38b072e0bfc00d840f269e3402207c39705fe006c4068d131a522f6437985e70b8e0ffc9828c4285ff0e2c00d8397081e2f446268bc11a660bfc68490c32bb10bfe00d8397081e2f8c5e88c4d07fe2f0417f8d1d1a661bcc2ed85c697a357745e042ff87160bfa5e0d34f00360e5c2078d3319e21bcc5f18d090bc20e2c4068d1d2d962f04626440f8716103498a931b216a103c17f962d2a1e17bcb0681af2bf21c2c373931b081a55ec1dd813d046e01342b581ef083a0d449b480e908aa))) (q (ReplayFast.packedGroup 6 0x583c0ad927f15c2179cb4a8ae715de17442e98279086e00ba191caf507b2097c206931b05ca582457886b52d2a2bbc19186b511ba236c1418a9706ce0dac4d095152b56531410284ed2515224681385648f4721b486c432384be1b4c42b88390f424c4c5778283152e0ffc191457d94fe2bd437986fd0afa2bbc873889106ca0dd41b98a9724be2ab41e5826713ba55041ff931b05ca0c8c96287a2aa832a5c55c954110ae1b4c35786b50d662bc457982a70e161a9c9479765060a096486d9074aa830fec41948918afa2bbc53f90e711225502ac8c70f129e21aaaa0c2db255a10142068ab92a822bd437e870f2aa643c44358af30d5e1f1c35382e52451224657a86fd11ba29fc46d8293054e2bc430486b5261e193c420884511222164ac3954d2a2a1b4c102834125fa099caa0d25f15594ab61dd90690839439e57a90e70dda1b941de84052b562bc430e955315e5439e53f857d15ea1bb41d28aad0c0e2bbc37e88dd11b60a4c1538af1261e1ad4133864f1082211444888592b0e5534a8a86d317ab13b41028bd48cfb08cc31ac413083915f653f8af50dfa237c4d495910afa18d4b2d863d0c0e1bb430a86170c32439c57886c3155a3d7c1cf8e9f005e040c1e083bf0526101432793651082224231aca7f15ea1a04578867d0c2e18d457992ad2692207caa052ad958a586c57a467d94fe1a045788ac52b22190433e92ad2c372b44ad8c51d26914ab621e86fd11be26a496e845715b21c3c435887110162104a53948515ce11a4b8c8ae08cfb10f453f868115e22b1437e86110c262bcc387886b10e221a44058731205651dc4208ad10cfa4ab4ad854778a3a5452956d2dd15b2529c5738547255919f653f868115e22b1437e86530cfa4996a3b870e8cfb29fc3408af1158a237428b85232b5653141a5926526d515f653f959115ea1bf437486e521ce18f43208aad0d0210f41e58ac515e21c3457084692b561c3ca62887110d208143f688411026123c24894850ca6148c33e86dd0af956c62348ae0ab231acc35a8af315e2185ca94c6810c795406142925ea9fb237c4d492ab219a4204a7b82e504ee041410392d3005e06fc579854d28b712d42e7545385ca2a5c1ec83fb207a0f8c20283832b61455eaa6915726254dee11b841ca6430ff441952fd81c613b43d352f38c1620f4423978d0c5d48ceac88694a42f1bd497951cb84460ff49a051ad809a598c085802ea26f0cfca8050d7a52e13fc2d049b3840e01e407a9136934b081c0de4991808646b24a5c289219a42da497c0f1009608648e5492b80f60d6406648e189e21094235425b86120c1412d86a491b3042ca4e47418406485a043c0870e8221f2465c0f12d39231635095289167185c35348298a424c822b9c0db00b9091e4d485e12f61030e12380c3132a031406085f7009e01342d785b707760f04bdc84050dde1744bd38390848f266c061824702da16da123c0c5018217dc4ca89a9009e01344608247022e250c1dd83c1080a1bbc1c59177260e254c446898b2f721f1c09e85d11ee223a40d389a4848f23044d4804f009a012c0cb821d28b617fc414902b136645da061c0c5018217dc4d4804d0096030c0ce82471c862302123c04d00960674028804f1c865e94a298ffb1ef63b7474b97ab29f906ae06880312355030e00e80c3028e0524026804b2f41030e4ca88e12f4e030c495899b1322045c027804d00960f2c45883bb2bf204f40cf84051296236410e90d521ae1dcc44640c391c25e9c06280c10bee2654027804d003a514c06189a50356230409e88e9037e3bfc0d395f912a506ae0bb8edc8187232ca2980c100a2013c026801d1ff63dec76e97ab0186071c0a181bf02da3bfc891876121fe0f24919829b013e001c8d540c3809e3dec0268edd00a23fecbd588cb28a6573c06180c1003a007c1238143037e05b477f81fb0202448c3ad87610ece43fc0d58eeb07b23e741e490f5060a23141ba8fc0848f013476e9453027a091c0b981f5079246240029196848f26a40278f7b009a3b740288ffb0ae6514c79b81df03ca3bfc71880d1048e0f2c459491b8696102a123c70526f617fc27888292056091c38d83c923d5232ea29804d1dba246c465813d2f59246e49780c1003a071c0df8eff034e583448d48e1818a03042fb801d0a821744bde945311c25efc0268edd20f2077c97e88a691c3514c2a085d11352013447097c111d241e40ef8edd11824bf60b98f3691c3514c2a085d10346045c026804b003a23840e384010286067c10e81d725fa17fa470c04f1ef601447fd97ab0a821744060804d003a5f0c83c81bd2c362382be1c04d1dba00740a181df03c63cdc718817303ea00c41e49196af830074be057bd8a82031406085f70ba226a400e85e112565ef4be0c1c72f7f5ee40a157bd8a82178446c90792f4a0f2ca2d453b81fa14ec2bd57b3892e1a924cac9952f655eee35794c4af730304026804b003a5edc20681bd046e04f40cb57b7809e01341dd57b5834e46327b8c38107f20f924cac9950bc226a24cac04f009a0eec202870d0e162654ad58f70af673dc4bd8c04f009a5ebe4d98390af5b05dc45357ab8c9253127b8cf711285458e06c822722c6016abd4c4891fcd5e9e4d485e10bba2642bd2c5e111613dc63868f70a8b717844cd4f71818a) (q (ReplayFast.packedGroup 6 0x37be0e497c89b0301f403b80791bf2360477481cf1bdd360603e807700f237e47244d5988b65d8a484c3f907fe24223ccc0e30f31291624c8a450b7d227603b807903ce01ec44e8d5886330c6418a8e5c95b71bd456d4d4b8dd21bb433a4d49854e0b8244ec07b1bea393471e81731139271e03b807b066926b64d68d490622352a4d6c315063236024d1c6e92a0525ee4d689c713462f144bd5849816201a21fac38b07e9611e03e807b0d55369603e80790ba602fc05d807d00f2478a6c5c56308c1238e03d807911c5354e6a98da5063e362ac22d2cd24d21382a48c45b29224b72c21c02b0a9a586e2ea961b0b9d6106048833705f200bab34d66927f960fe11b813d263160f6b3182f91011598e01781bb2cc560ee22a84a909c560e603d807d23d160de17e94b301d30cdc0748096b06b186c13e92dcaffb5ff48405833880620cac18c67f20ea1a92c17c44d27f960b62fd81f9045560ae2849214a32346444295823b04630aac14c4a70d49609e33f8682b04b14846025823889a3082c10c5cb20d9607e07e8154b03b090415a829ab03747ec8308334b0330f244f85817873e4c4ac0ad5f924fd604e2008adeb0231cd402c47d78fba1f5ac07c0dd2ef9603607281a0b0172b7c0928ab4b01308dc0d058078252314ac02ca6d024a314ac01d1fb0341600638583c4ac87590c97f57ff8c3a1a9abfec2fd06060a2abfdc37706714bce1b292f2aff319fc1d686f0afef161c83a57f5820e00babf9c3bd07820854b67940302d55fc62a0856729971754a6585ceae3f0fecb8f57ef81da08f2bf6c45b0ac95d66bac802ea6c3143c9b0532385820b0c9918632aa3312b4a8c56518a1e141c9474e09842638227b3d6a92ca1368e7b38da31b113d9e7b382b9056a3d2a7b3cf45057e3d9a755c1fb03e607fc75557eb80865faa6bdc0db01be038c6bd57eb808a01246b457e9868246928ced70f057e4672bf3c53f2fcb1c340b185a6afc71774a354d238a6a1c148bb85e11a451f6e211849d0fb6114a96ac53f25a95f86b3493fea18342ac29a90c0afbf143cbe057dd820a04242e857db8d6a1c0c85757d986960a72af0c6e72bc1546e27c951aafaf0d7418657d585ca068c1ef83f318d15f4e27f8482afa35f4415982bd1ecd5f467a582b71e895f3e15382dcaa771774815881b2a761c5abe6c6f7106548d636492350d955f2e1669608ac8b03c48258027019a01a42089644af93377c72581cb1cad5f1e4e1891704ce251abe2c69112dd5c3e01a970eaf8700d402d57c186c61b226b6c17502fe35b2bbdc2b92ef5119e02484670fe15efe01490b6af7b009c22f57b9820e050abd6d37d06095eae10883ed24e55e9e0f99162af4307d40b99162af37197c156578d862a0cf41b65723a6fa42da8ced19d06d95c3e15f8058ad631014a9e569d8062016a5d6c4fd1759596e24b85ceac37084c0de4d5582f6087471d8d54ac130ecc20e479984860c443cc50e7868a439aaaccdd31b9a1e5c6e855418056117a8c3c1f5230d54a60fa8175230f461c0a854fd80e60cf418887a6a9b303c488e54a58c760a3250aca190bc22852a40c10b2e1d514e05a9120a7ab14142188484a7a7004400b9148a66b13ec27785fca58b1854a9450ef8da2530487d50e7a9025292816d1ef05b51ae635c85e30e2d2bc60b1819e91b719ec46d4ae7871200bc09883a68cf7187c23c867a95c314d4aac855895b30e0cb9196f295731bd48bf86d92bd927760a090c891bf1bac2e885d508725ac23d1c6ef0dd216922bec6b317a2391a1b5c51d088a1b449e9862c864715f41918aad14fe097c1428aef15ea0dacb4a8af086d729fc1428aef04be1e8c1b5828104ee2b1457a86fd11be26a44d08ad9204e2ae43598af30c3a277255ccaf50dfa40b4a3587190bb2101420e870f207221ac57988390f8e212c30e86a70c5e53f436f9453157127761c193349343112446ed6690c651e8e1b5828515de097c1b282d5058e1e8c46e8af10da6215c41c862f0c0e1c2c33b48dd8d6a4f521ccc2a707750dae357828515de0a0412f8ac506d62bc457a86fd205a1c6420289a111ba02d4064852f0e5e0e641b2841d13ba082416583ba87330e64a6c49dd816a107411982a720852686360903915e5237657a86af11ba1c3c20e979b10e1237646f89a92ede1c3c81c886b15e620e435f86331d8a0e6621e844509ca2b421b5d313107a21c486c8af4864715f453f83232a92237c53f89a915ea1bf41e589dd06d61e8c46e8aef050609e4878840507320a4c15182c7054e40f433e841d15e208ec06689a115c21c3496d81630dde1bb4b54863b08ea115c56285ab0a522b44287851d202d268637e90d9298a21c42f3884115ce193c303861115e612cc355439995ea0f2c4ee86f911be26a41dd960f02b62b84017974f15b214d41cc48dd86d61e8c37e88dd080a43ba46ec25f13420dac3d186fd205a237438b49a185260a9c9878af091bb17641dd960f24fe2b842f3969515ce2bc438583bd0dde17423d1c6af0d6a1acc5788af3054e1c2c30e867686d7237c4d482cb06d62bc438587a30d5e1acc579861d251e19fc218907511b75aa486d47a38dfa40b438c8717080a17641dd960f077a49fc57086ef0bce1744573436b86d61e8c447436b8596097c46f89a92a9a561c20285d90776) (ReplayFast.packedGroup 6 0x2940018dc90816458cc58c3d9315f071c0de4e67b15e377c0c5911f091611a46ee80f71ba60b0c733841cb15f37848888043019e62bc2458ddd268a03dc6e598b11ba607e46ed807526da62ac19f98b3b11e3752c58d8af0912122c6eb8ddd09aa14a2c57c163222208ec6e581f902da033c05c80b501661d34c578ddd01ee46fcb048dceb15f17ec64a58ad855e0b046f188071b9961de06780b300c25f0c15d8dcd1b9e092c7a3514780a603cc0cb911102c605b407b8ddd019e02e429392391bb246bc24587e71bc61cfc03097c3055e0aec6e68dcf100f18e4c3b452781ee37740798dcb019e02e405a8dd7269a5df424687350e7e1f5440394c10a4e16ec2fd85f11bc1399e1d991471b9e399c14e58ab83ee0d043f856159ba60b0c10e805301f206840b680cf29765c3c0038dcd30aa18e4a1f8dcf04960b2cbbf50e9876637541b083b1077244440ad815f009a05b403e8509019a033c6ef818b1b961f3c6e882530d42509c87494390cd258523e7c1f700e60d1c057910f0f9e071c8fb840b1b920f640de54278d42509ac54c073068e454a888d1111a8e028405684e702c605b4c548ddd09d613a42778dd91bb6379491c93d51bae1914338977d1b9e1cd415d911f053962a68888d47014202b4273816302be05b4a7f8dd909ee627e2fb8de0a9ff48e4be9847d1bae19143859271006e0ec46e782bb29fd44460c69110a28f0ecc6e7816302be01340b6818b031a628c6e58d471bc2451c27b84f3313d451e6f081f90576036428191bf228e62a46ed51bf867e0d146e991bf1ba1451e03a81f901b2011c9b687510e6a43fc8a358a98a060d8c03e80cd01ee374c19f98a7b022629632286cab147140c2fb511182c60624c518ddd222237541d783b7314a376427c892f06c63792c52d2712095628e0b198a189d613a4c4fcdd92c8b41d46ed5111a22203c40d051118342372c0b1815b02be01340b680ab09ce59146ec84f109ee13e46ed8de11bca01f4066836106ba0d5c6e78dd11ba6091415b91110f16071ca4e8dc8b13b0b0c6e9989ba962378ac4cc18b2335625e8d8802eb12b013cb8780591b9a092c01b802f2362375ac41c16d2336377a78ec04909d201d407098832456377c6f092671ba65e6cc4891530fe245943bd8f1d0a426212c48c1f103ea07cc6e38dc9031a162c085816ab107038410e8425009213a403a804b24ce374cbcd98830fea454c0fb81f903ea07cc6ea8de11b8e62446e458939bbe06348cd589180f213a43678de520e24ccc34784a10b7607bcad3588f8766373ac46c50f0d91622610b816ab10713a4212914f08da1914c448de131061b3c05b80b90d963792c45d23b1bc962262748365084a453c2368645043a1b3c6f2923b08393c762748075213e373403582af05a21b3c6e78de529aa3c746ea8645247548ae03a8de324ce374cbcd98731b960384275804903f217ec3a887f121fe1dec915988501724482bcdc33b067a0cfc1a18dd11b9e379412982d12f3548aec398dcb0bf607e403a8de324ce374c07084eb0ef66214035909f055e0b443678dcd1b9e379412094d5287e48ac6ea5887867e13ac02480e30172143c2848de11bb601d4c378dcb03f217ec3f8877b224262160b6822ab10723842bb91213103615c6e35503b0e6374c07182bf006a017439a911f2a06373c19f8241052d540ec398dd301c60afc01a805d0e6a1f74273985b1bca143c2848de11bb601d4470856f0aee371c6ef818b29020ecc6e48dd503fa540ac3fc24b05920ab2497c4f7125e3782c3ec6cf1bc961ee3678ddcb0f3037402e587784965dfac3ac4151ba961ce24598719a8e61be8338ddeb0db05d4891543780e650dac2ac1f103f207d46f098551b8d61ae03980751ba2376c27e933eb0230a74896911f00066042158c2b10572378c6e68d470d9e47c46ee586981c60d3415c98678916546a5d6c4d5175924be27884eb1bb6377403e892eb0cb08140fe8de10b96372287ad0f51b8d618e32e8de291b308740fa81f31b8e37240f788d8b0c348ec6ea81fd29723722c2fcdd50832372ac2ec2c923a5616e3678dd2b0b3162c6ef5857831a377ac2ac58b2459614e83082b31b99614638a8dd4b09f163c6ef584d8c92108427c8472ac5b166c9d4c7151bc1458632d93a8a0f302340f74ea9827a4c0272dc56720f24c026d4ce5b1b52122c7f14e5b890e12246db4d7d828a432238cc7190dfa58b22c6c58d0b061bc22ccc5930b3243824d6cd7d02ee3aa2328c6090ca10c7e06c916086330c647348dd1063e396a18cc319135a374c06d95588b3f167c378584bad524baabe4c70d0b495e0ebc197c91522049454457c9823e04845be57839402275409489f89d1b19c49ae44c7af063a342638ddcaf0713242618ddaaa070d044c8539582e6055a774c20902d5397628697830ce200b42424e4d81fa44ca724c1630b5d38f60fa81569c7703449ca4e07840e08342e84df9857601826fad38727060cda6cacf45058236524f0c9e115ba04945584ded8bea36940664d57822206f26aace3b1aaa355a6d6c48b090e36b26c0c46108561382498c98508c5247e29f9658921305049c649079212247c1fd8906924b1b24b0e44998a3e1812041c2e700fa01dc03d80790106381c6f68499034e2542466c931119a24944a084991b01))))) (q (q (q (ReplayFast.packedGroup 6 0x81c106820b1a8e37246f08dd501ba15dc443591789ee376427d84f31bca376c21894beb22b0ca492b5107a20e0182c82c20b042a372c0b98dc680ab4df4186401f80aa007c6e5986f041264146a3401f80aa007c10e99151a8e0b340ba8dc7042a1072c8ac17f00a9644e06480b50a5d644606f80db30e361c46e5590bb1aa3782c7ec33d062244eac6dc0db2e1d015600f80550596378a02ac01f1b9a0154c6d58fb859e378a02ad8fd1a8e00d402a81f101b6016439a87cb0eb263dcc7d8dd4b1ef082c10a82111b9663dc6e358fb81b60d048ce840b061e0c44c7d58fd803e61bc1668634b1f737441ec903cb1f3120c6ec401f803e63f46a3401f803e08246e5817f31f2007c1048dcb01b2015402c873b0f02007c1048dcb042e378402a81f102d2057c4f685e1045563e600f80c7018202ec01a80371b9a375c12582ad0e160ec40b29896a9e7199415643f782ee351a0a9c1751b95007e05a80691b8e351c0a98dc7003e377a0a9c1771b96082c6ea820d1bc2054cc8598d482a7372c1058dd5040e372402a825504a637441fb83df0466279a00fcd4700aa03640b998f91bca642c12582531b9a374401a80590e6a1cf43ac87ad003e3754a7998fa803f07c4108801f2676054ac7ccd4702e66404c88803531f23732c88c17300aa03640f8991100b200349c25911b20e010c02a81f101b246ac8798dc9069e08446ea590fa23a351a02ac2af016a01540b6911d320e351a02ac2af016a01a402a590d855e63f605a8068b1eb13e46f24055818e351c6f1805526ee639202acde30cbe379402a8dc7042a085cc7a40559bc6197c6f286651bb213e46a380551bc20834c7e8dca80ab37642bb8de50c8a07c40ab87630fce63fc239805500220054899834f08263752c85c0c731720ab2c84d08902ad63ee6f198fb1ba5641e0bf8dcb041264160bb8dc6b20705fc6e5590189f213ec27a8dd91bc25fdc6ed58ff8aee11c2c7ec2af1a8e63e4c7258fb816a197c9299387066d63e66f18d4701b2031c125942b26ee3764322865f1bca13e49448dd70c725dfac7bd14b1b9163d69d48dd4b1e74e0c20e58f186520df2c77d6c108f963b691c8dd6803f62e41298dd1049637342b7802d004a007cc758dd90aee378428790710432622c92d98a301f163ae2868484b1d30d246f2833d1ba662e4c4558e7a70663961608dccb1c703cc8ec582d81ba60b2996c2af0a260b4416782cb0cbe351c6e98e131b9a00d49968dd9091661e439d878131c6540c2878dcb1bc260b60bf982cb1c70d84365532d806a197c289850d0be64cb46eb868f091a61e439a91690faa4cbc6e894f11bb6131c27484230939637636798db9bc60b3c6e9532d86c2143436351ff85a24cb28ebc2cd30b5463ec378dcb02ea012c8eb86450c9237946f18f1d1bb647fc0778dd3067e463ca7751ff8a1201f41b180cd042237248ff94f11ba1475e120829b231f638c3c647718ee261bc6e5817503ea636c6e7918f0f1a421c0ab81510ade15dcc6e933aa31f0904a1994ef0536379419d85033149076e8c78ddd03b61dc615782bd230a374a0edc04930de372c0fa817509d60384c708dcf31c6475c3b091310fa21f0c3bf98a907aa0f3c11582271ba20e6c2fd825303b601c40578341069e374c6f282cd31725a620edc1db0ee240ac3e292a908160d3ca3551d7b0de372c0fa804902ae05442bb800d26763784057807904260d041a78dd31bca03bc8eb58e3b0de372c070817503ea421c3c0815702a2089c2bb80fb2676071c6f0949d1bb63c746f158e184820acc1a582970f1a459484398dfa2a600340a8518fb0de372c0ba81f531b6373c12082b306960a5c8c7878d1b92421c0ab856f0aee63766f082132459636e6f182d120a56366166841cb1af15bc2fb58d58e2a3792c69c6450d9948c69188156a89f19c4365401384020114007915322be4594009829e801f0034007944ea87f01cc122943f31a30abc15c80691a8d633e19d83531b9e0914c66c29f0ebe5072c65cde5016e13bc27d8ddd3193418c6f058c78a5e3772c61c1f531856316c608dc6ad9b0434b665125808644943f898c39b8e07dcc60c3b31ba9090e1218345056a0a62882d10500b9622e0778d47006a03cc6e580f71bba033c05b81f502e663046e7988b09d213ac2cc8ddb1bb20ab49ea82af0ade01648839394b117033c0778d4701e6372cc608dcf02e607d401a8073017202dcc458dd931860ab41578059224a1cd41a387591baa055c1d683b50ade345ac45c0f31b9603bc6a3817303ea01cc02180f71bba033c24592870aee5f0c6f087350e721fc4c54834931163752c61c02d017211fa2ccc4e909d613b46ed8dd91bc216649ea58c183ea0d148d158bf82225b04015866924c248ecab558bd8eb20eccc5dcdc702ee055ac5cc65f1bc562de10c86a10baa17e2c5ad1a31b9d62b6347830ca9af15bc1a694d71bc647c4a778dcca65b1994996847eb0db012c07780cca3bb0eccc368dc69ccf399c6f08ddf0316372c0fc911f222205b402180cf23ba37541d98dcf0576018439d8781315a1fc40078296b15b07e406780b9016a02cc8df8ddd315717ec11551dd83f21f2c888816302b605b402180cf016a458cc5587f11ba60d2c1a780f71b9e37946ee90e90bf6376c11585270efe62b48ee516380e2) (q (ReplayFast.packedGroup 6 0x15dc32498cca51b0114023988f1b8d491e27784f909ea37746ec8ddb00fa21da8f5c17303ea03ec002933b315e465a8e1c3471ba100561008739008a0a54c548dd10e6a1f7400680150fe20d2c1a08dcf1ba6470c6a391eb31f64e1a8f5c6450ce221746ec51c3859a62e49c34e5d8402011414a817322e6470c39a87390fba1d649ca81510ade003400a916b1bca39746ec84eb10ba62a432293871ba1470e14a977d1bae46c402d848b1bb2378c6ef94b10cca163424051738402011414a80030012001401a81511b9a1d8c89893830fce191442e8dd90ce237948b5c4ef069e454a897c047048a01cc14a82bb23d647046e4916526d662a46f081f70402372c6e3810b221b62646ef510786a264522b9c2b90ae531f632286491b9e0b3c9c348cb9b9e09046ec94330f1a1e4487f90870fce232c63e8de10aee620263ecdcf1bb20904a19878d210e459427c834d02da011cc378dcb03b6377414a8ddf031a6244c6f8dc6919713e41a68649008e61bc6e58473002200544658de103b6377414a87513122377a465c16d2932620243cc35722e52016c548dd08e4f13e4024834900e61c9c102879b8e923752393c48b052a13e4024834900e61fc439a879b0e4e19246e793831b9a00d4c73805c8e4f01cc1a484f90f36012414a875121fe122c39398e7110a373a3cdc049052a1d4c3f387f10e6a122c00f86450e4e2174c7f8471055e00246e3856f00b605b40b5838f021e0b04b538dcd219242523a4c295082a372c0fc910d30590bbe1a982cf06fa0c3c35794b108ca141c1768ddb235e1f7c8aa87f30e92198c3cd8dd106921a44445872b05de0f6420481a91baa3724a1097f88f37141c6ed91af0fce1cfc24582950652373401a88788e934e1c1568dd1047e0d24b7f42ed852a007c32287491a8e122c4028dcf06a60b3c9c19387280a0ab41be8dcd1ba2143c283823f061e00d46f28ddb06921a44176879b0e7221e6160805c900b1d246a3864509d60a54024801f0c92379428783570d8e48ec3478dd5100a46ec0668dd100f209148b58dc8900b0d2c0268dc70402468a3a4c01f30de0b646e598491e3a376c28391b730da373c1ab86491bc9076e078906280cf019c21484311bc6076c2c9c8791ba637746ef932b0cba61f20edc4e31195019eb7680671b9e19946f140678a1611f42cd8dc70b2615bcb76804b00ce37740ed82951bc6195c32e8de5069a4dc46e480792da9076e0338ddd09de076a033c50b08fa166c03381db8e9237920b0d0ff1dd5019ec378dcb1b8e07d4a6b401f83e2007c6e799131bba0a540b08c7d1a8e61bc6e581db1bc2085c10c82131b8e37546e4933b069601c403391330a2a461a033cc7d1a8e02d403341db98fa351c05a80673226377463e8d4730de372c2fd84ed052a007c6e7804703e2076c6e38215041e37546e4834b00e2442a0edd9131bba13b463e8d4730de372c14a81db1bb2007c6e780c9220e08446ea834b100a191424192cd0ade376c03a9134a20f007c6e78c7d1a8e441c19f8dd320c237341208dc932263774c378dcb0bf613b40ed8dd903e2032489182b30ec21d8c87f87d30536191424192cd0ade376c2de85e8a20f3724038933b32263774276829503e244ca63ec1613226377414a81db1bb2007c6e780c9091a377c6eb8de30be648e490f86450cba15bc2c78de11bca371cc8b9907069a004c9b88dd5042237223a4d4bf1bc50586c898ddd02c213a46ed84ed1bc2076c6ec97f71bbd0586c898ddd052a31f46e581611baa08546e38175043237842fd82112676461a0b0d9131bba0a540b087491a8e201600f8dcf3226377414a880503e20d2cc86912c900b644c6ee829503b6376400f8dcf019201d403880a51bb63724218820f0422371c6ea80130ade11f23a4cc7d1b96644c6ee82950e9201c4001800d1b92083c1088dc71baa05cca7d92768e93378c63e8dcb3226377414a81db1bb2007c6e780c90e92379432e85f31bae441c1a583451baa374410c990529e23784bbe84c70bf62012883d9131bba0a540b0801f1b9e07c48974749b226377414a816103b6376400f8dcf008e07c40649907069a454c3a48739056a5df402d8dcd1bae0014214863908fa470c2b792e10fc2163c6e34c7db226377414a801f1b9e07c4c3782090416351c6e3957d1ba90a5606e80e130e10586322829502c2351a183c24d06520c1a0b0d86f1b96076c6ec99131bba007c6e780c9016a11fc24192cd085210cc2b78ddb09be448403a934d02da05846e3928d1baa084410c8dc90bae37842de8c7c852b19140ed8dd9003e373c0f880c9052a11fc96684291bb6375c03a80370576264214ac01f1b9e0d2c14a8dd5320a441cc7b41db803e373c0ed8dc7042a37541a599131bba08246e580e1248e351c24584eb32321924a298de4b2330aeca1e54538192031cc52524783b6371c6ef818d28a5463e243924683b7644c6ee84eb003e373c0f899191b9603840ed85771bc208641098dd51b924cec1a58071226605b40b994531a8d076ec898ddd3232372c07084eb03b637541088dc9231e05d49b8518f803e373c19f8dd303b63754c898ddd3232372c27580e1250e351c00f8dcf20c23734159918e83b7644c6ee99191b9613ac07092871a8e02d46f1905f03b63732c8cd9131bba13ac00f8dcf30de) (ReplayFast.packedGroup 6 0x1924c399918a147139c3ce8dd50d36373c023810b1b9201c404f80af0ea2454c3a9876b21fe453c3fc869d1bca428c28284fd1bb23774324885d002e50cc15884171ba5217605c885d1a8e615c89050a382163724038809f09ce1a6c6e78047015e1dac3a987f90d3a37948a9914f017203ec0148ddb21460c341ec92271bc2142c2808dd91bba19248d78d4702b64482851cddb1bca139c038809f008e1d4c3fc9153229e1a3c96590a30b7a378428585011bb23774324842508da147424e50a389ce00ac250849f0846130422f8dd68d3b139c07d80290a1a143c2848dd91bc2376c2de9227084a1a723cec69b1b9e011c0858dc900e2043404f80fb005210140fe879d0fa649743b5936f09ce143428785090ea637646f08ddb0ff216f4913842507be428c250536f8f3a043c086936f275345846f1536f8d961e722cfd8eb26de167a9a6c59b31d549763ce87d3021637240fe869b1b9e011c038810f021a027c01580af269a378492e84eb09d237646ed859b0cce4f5292ec02b021a043c3ce810b1b9207f4038809f0d36373c02387d3015e008c00e801f09ce03349a68de10f1a10140148ddd239a03c46e98d47057249746ec84f11bb61b2c32291291ba21a843b8534d89ee376492ec66724c11f4e00e8023003e033c14a80cd0a0637723cec01d0046007c6f2879d019e0a543e980cca1471a3c3b88dd08f3b37940858dc903fa1a6c6e7804700e2027c3ce90a30ea2454c87f914f24ba15bcb168dd90c9211cc00b829ea4bb4ea434d8dcf008e042c6e48071013e07f4851875121fe00ac92e8dd90c9252f4a7782b1057637346e991c3a0c2351a851c10d021613ec27c84f51bc237646ed90a327a91e76385879ca137007c2fb479d9bca042c6e481fd080a1a6c6e7804700e2043c086809f01f600ac01486f10c3a1dc46e8824507be1e7417886911bb64224057876b035a16ec83993a8a1130434085802b09f613bc27c8de11bba3764851904a8f3b01c404f80fb0f3a45543b5874b035a13e427a85bb1bb2426c6ed477187e20c3234dc10b1b9201c4087810d013e0ee40ad83b30de237540fe87711bb2012484482a70b3a18746f2869b2a6e13e46e883df238648ae3a891cf8fa247da8e1d5371ba20074011801f019e0a54066911d1bba13f46a38ddb313a1a4459450898766375400e8023003e42240678295019a377428185013215422601482ad0ee23764024810b1b920ecc6ea81fd021a043c1dc86f100e2027c8448de52386377427587510fa207f404f802923ee102c6e883d90d3e5f5a8e1c10b1b920ecc6ea87711bb200a415690891bca0074011801f2ede140c06680f72c114226157804903fa01c404f801d004600a400f84f90ea21f443d698dd1bba1f4c066934501ee372c6e9913b25220c3c8fb83d9060a37423e9cddd0a024ea23b8c3b31baa043408783b90de2059c015866b31d612146f2850b275119ce33586730de11a7625083d9315917a632c8de2868f61646f040a5803e1d040ac98d71bc1027e34e8de5014a62e41c7869d1bca0d1c6ec85e90d1e0294056809f067600ac00e802300520ab415798fb1ba60cf41a08dd11baa1a7c35083b3076a1bc46ed8dc7204e044c2128dc90fa6351cc3782d10592372c6e692b123ba1d6c3f9877108c212749a68ddc8fa705dc8d580350edf37349bb8de28d3b17a4052833b00521abc1a18dd30d3a4a3c3b4d8fb05591a762f483491ba21a8c1a18dd3069e375435783471bb2029405680a9013e0cec07d8029071e0ecc1da86f11b8e153c0898dc90d3a191433a876924ce351a3b4c177251205446eb9087209a534439d8ddd1b9a122cbe1469d855a4e0c15782cd1b9a351c01a817723550d1e2f480a5068e376c34e876f1bc91a7601586710d3a0e3c3b4476f868e376c28285e906923744351802b071e63ba1a3c5e9014a125c1c783471baa0ecc3b78de50686374cc4d86a48edf00ac33898eb0a9662fc08a4347871e17a4052802b069e0d1c6f28dd10ce21a7c3b4d6c131d51c9600e802301e2473a2f4c0a50bd237941a48dd12a6e0d3c2068dd48bd303ec2f485030a1a143c2848ddd1bb237846ed86c70e4a371c2bb874121122382392c0a50216043c1dc83b31baa5e148e146c7891648ac6a3469b871e042c1d983f08bd3029419d98b90d8d1676334973c814b0cec6e7834d1bca02943648dcf068a37441a58dd50e4a0fb40158023003a577c052834d1bca00a400f869f0bd2378434d854b2aee167408a469bb16e153c2fc45e99b9e0d146e8834d1bca1a846ed868f0696375439283ed1b920f6419f8dd30046029400e93631b9652646ee80ad015203ec01585fb0b7a489c3b787f90fa612842f484250ade1a6c6ec47259b9e0cfc6e9801f00460cec052834b1baa007406683451ba200a41bc90b6814b00746e794991bba0d146e8833f1ba60d2c6ea834d1bca027c19d80fb0052143c6f080a5082a0c341c78dcb0d3e17ecb6783b72a52371a052c34d1bca14246ed850d1bb210942878de1003a0d146e8833f1ba60d2c6ea80ad014e029407d802b00460f64aef83ed1b9216f491387690ede1fe4250868f29ca37341208725006a351c9338de2a9330d346f2801f0a0646fa9b7c5090d3a4dba12bd49904aa095c2c68ddea93300b42405453871a5994b3d536b869a))) (q (ReplayFast.packedGroup 6 0x37843c48767293e06b23cec2a51bb20fdc6e7864910ba1a6e1528dd909f204346e381fb013e01c402287530fce1d4487f83f71b9e192407d9133225a0a7c15880170482374c2368dcd00ae470a1fbc02907ee1a6cc888dd306a61da234dc1a30f3a1a6c1ac835f1ba21c946ea469b8d363794038810d1b8e07ec04f804503460fdc3ce80af210e0a946ec80fb0052007c156838f31ba457c3a081151bba15bc6f0854f0a0217c234dc071021a371c0fd809f008a068c3ce80af210e0a946ec80fb0d351e761528dd9021a0074011801f09ce13e427b8de51bc20d84066838f022a153c2a5962887ef068c1528dd9021a0074011801f0f3a0d7c46583f71ba60e3c08a854f0a96297427384f7019a58a46f04a5d821a371c0fd8071013e03ec899914302ea61c21fbc071021a371c0fd809f0f3a0d7c4658045054a37641fb8ddd09d602bc84391dd04410fde0d1879d06be232c03882a51bb204346e3809f003a008c00f80f7249e21e40668de107ee139cb749267082a3552465c64510bb0a946ec810d1b8e03ec00e8023003e033c14a80cd1bba140427e8de1252a376a3cec10d03465d541c783be8edb04346e3807103f6027c022928a8e4b04346e3807103f6027c022922a8d371d046f0850f01490fdebaa8d4b0cea1bac08a43e18576373a152c2a50a1637840868dc709ce080c27f8ddd052a03ec04f85051bb601d4899816d017244841fb42a5821a371c04f802b003e11f423f856f0c8a1a6c6ee83e11a8e61bc39280f11b9601a489081f5055e0a940b692311b9d0f861f08dd3005611f42a5856f08fe04346e380fb1bbe161c6f0820302b2421c0bb99110c8a04346e3809f2ef6373c3398671022237946e484fb26e10f8634d8ddd003a008c00f83e101ee21dc43c98ca8d3700ac23e869b0ed737843afc5871bbd1a6e14a802b08fe191423e854b0ade04346e3809f01f6080c276915f00e2003c6e48dcf022219ca33cc59f00b9175e15c85730b3f001c14b43e1821a371c07d802b07c20d4c1aa83511b9e37546e8847d08fe15bc322940d09e71d7c77543e1821a371c04f80fb00560074011801f019a61b406780f31a8e372c0b981f5226601c46e48111022642146f141e78ce611fa0aed1cf0ed9043604f80fb0056042c086810f1b9201c40f385d702ba37941ab836306ba0d846e98dd51ba2373cc8883df008e19e41f08dd9269a37842cf8ddb244e13cc88d43e183ce05746f283571ba60d846e782b706ba37448e081e702ba37941b08dcf008e042c6e483631baa0d746e883df048a0d5c6e999110bae032c038809f01f600ac3c4916522aa1d9c8a982f1035a13c434783e08cf305746f2810f021a4ea20aec1e702ba374c1a883531ba2373c33c87890d361914775469b8cf21e240f3815d1ba60d4c6e783511ba21a6c4428dd88d37079c06591e48cf3042c6e481e702ba374c1aa8dd506a237441ef83531b9e09142eb80cb013e03ec01591550ece0bc40d6868f0d220f862dd84bf1bb505760f380cb021e0434015815d1b9e0f846ec867302ce12121f0c0fb021637240f3815d1b9e0d7c6ea83591ba20f7c2eb991100e2027c1f08d47008613e4057876b035a16ec1b286cf0e2a377420e864ba0a237821f0c1e702ba373c1af986f2d4105760f380b731a264441f08de109f6175c0858dc900e2027c0ae8dd90c9244b20aec1e70196007c0ae984f24810576015815d08f90f8601583e109de13e46ee864b1bb10f8602399110bae079c0858dc900e2043c086809f00561d4487f83e11baa175c0858dc900e2079c065802b244a376432494bc87c3032c1ad8dd1048a50cc1f08dd88baf079c06580b702163724087810d0056007401181ff03e607f46f08dcb1baa41c4c37936306be37946a38dd31b9e0f846ec9869318d0f862cd8de3210612120f3c023003a007c0f380cd0bae372c9a283e11bca638cc2d45d787c2379484485d68c97166c82545d7821637240f981e70c96376401592430d36373c0858dc900e2027c011801d003e079c06680cf0bae44b2325c3e11bca175c011801d003e079c06680cf0d36373c0858dc900e2027c32484f90c96372c0f9912c8c97033cc3793450c8f61cca8d8d468baf008c00f81e70d36373c1f08de50562374cc3683da87c3043408781e71bc6458436541e783ce0abc34d8dcf017201a41edc2bb1a8d079e34d8dcf03ce428c6e884e7008e042c6e48071013e0f6c6ec850b1bc207fc3a890ff23810f6e2eb8ddd0d36373c0f390a31ba20914273804702163724038809f01f634dc33c8de50a1e14246f08ddb03fe1b1c057915322921dac8a786470c96489c47083db07c215c48204679848a139c0858dc9013e50cc3248791286e1f9c0ff885d1bc210942838dda8baf079c8518dd109ce02e43ce8dd50d36373c0858dc9013e008c27f91ed0a0237646f28de10c9207fca1b41e78f3a375434d8dcf0216043c14a87d31bba379428084fd0bae49740f38d4701b603646e98221882a372a0f3cdc9052a377427e8ddb0a0237842de84ff1bca61bc6e581e701be374c11092670cf10886c378dcb01be374c6e782951bba13fc6ec864915d62d8411082d314ba232c6e6525d8562374c15d98531a8d428e273869b1b9e042c6e4809f214607fc0f98de11b96143c285850130de37946ec8ddd1a8e) (q (ReplayFast.packedGroup 6 0x373c324811102a604346e3809f07ee07d46e5986f0c8d05561528dd9014a373c324800f1bc2044c0888153021a371c04f801d00460ac41fb81f51b9661bc94b8d4730d23772089c153014a373c1528dd9021a371c04f811302b205546f28649002637541aa835b1ba6374415886cf225237743c887e726e661346ed904d1bad05660a980a51b9e0a946ec810d1b8e03ec04e99111ba60d5c1a881591bca37443b0864902c105560a9810d1b8e027c07d836306ba37546e88201238d044e0a9800f1bc205746e4810d1b8e027c07d85cb1bb601d408981551bca0d8c6ea820122bd0556089815d1b92003c6f085cb1bb616ec0a980a51b9e0a946ec810d1b8e027c3248013237a3754348835b1ba1044e0a9800f1bc204346e380fb013a64446e9835706a205646f28dd10eb61fcc0894153814a373c0078de1054a376400f856f02a664440888dd301960d5c1a885f11bca37443248eeb28e2044a0a9c2a51bb204346e3856f014a373c0078de1013e0074011815303ea372cc3787691a8e37940aa92971bba61cc15d951a82ab032c92d4153821a371c2b7800f1bc2027c07d8155053e3794392876902a644ca14fc155014a373c0078de102ba37241528dd9021a371c022809f01f6007432484f322a644cc896914f22ca05b4158829f1ba6005c12091db08da37346ee848b2142351a279c00f1bc205746e4801d0046007c03a8ddb0a0e172cb1480cc82ab003c6f0815d1b92007c065815500ea1a746ed415582aa374c05b80a51b9e04346e38045013e03ec8a9913322ca05b42798de506ba37448e082af0572643a279c2a51bb2027c32482b1053905560528dcf054a37640868dc7008a027c1ab83511bca3744324807321f23baa057c16d00d6351a052c00f1bc202941ac8dd106c23794039809f06a6374cc88810d1b8e01141af8dd504021d4c3fc8113019603ec00f80af1b96484c442411382ba37241528dd90b76172c4458dda815f02941ac8dd100e6027c1a98dd3322204346e3804506be375410087530ff20d846f280cb001e37840ae8dc9054a3764057856f0e9a41b46ed85bb111502be05283531ba664440868dc706be375410083591ba201cc1b08de5016e003c6f0815d1b92027c07d87e102da4164c2d81b520a23772052c00f1bc205746e4810d1b8e027c07d801f022202940578de50e4a143c8af82011baa62fc2fb40af814a13cc1528dd9021a371c07d81131a8e122c057864508e21f8c843817702a917a60bb8060815f00a4c6e82ac814b13cc0078de102ba37241528dd9021a371c04f80290ade1d040a780a51bca044c6a381731b961d346ed872b31ba191415640a5821a371c3a0814f001e378408882a51bb2011404f80fb0e4a143c05790870149044e0ae8dc9022600ac00e80230052475c15685e92da91d060868dc70ade003c6f08111013e03ec3a0913303ea0804c2f47698a1e496a3a6c50730411d060078de102ba372400f80751bb6141c34ec5cb0be113ce0078de1022205746e4810d1b8e027c07d801d0046007c6ee92970a02372c06681f501e2351c0b984f30ade17c42e58ddb00ea44aa279c00f1bc205746e482a51bb204346e3809f01f61f843a680750912376c6eb85cb2099044600e8023003e033c14a80cd0a023772007c00f1b9e13cc1af810d1b8e080c1528dd90aee05746e481130222027c07d869d22be01cc03a8dd11bb60fb4a9b86a3076a1bc234ec0293222217434e8dd289e7003c6e7802909e664446e9835310ba1a76322876889e737541528dd901f604346e387412262003c6e782030aee011404f915f315237441ac872531a9003e34e8dd3054a37643e68de50c9213cc0868dc7040615dc04f80fb10ba003c8af44f3854a37640868dc701f60d446e884f30e811f3634e8dd3021a371c10182a51bb215dc04f80fb06ae1f4c392915e8edb61d46e5472582ba3724015802900e601d46e887251bb51a760868dc704060a946ec8577013e03ecc88869d1a8e61bc6e587cd1bca1db4442c1750fc11db6014807300ea37446ed876d0d425f5a3e6d911021a371c10182a51bb215dc04f879d8c920ac41fb476d82ba37241528dd9021a371c07d83d907da37543a087cd25211a76c88869c8e4b1424350830d037612fa34ec10d1b8e027c34dc20323450fde77a93d308e505760ae869b1bca0fdc6e7810d1b8e07ec04f8023003e0d5c3e9869d30da468c6a3469d8d3637940868dc703f601c41528dd9008a027c27385090a1e140c3a98ddb1bc237743f384250aee1b1c235415d9ba605741fb8dcf054a37640868dc7003a008c00f869d1baa1c9427384eb125e1e7406647259ba6644434d8de5021a371c0fd8071054a376404f80fb003e457c2b785771bc2143c2fb469d82ba644434d8de507ee373c0868dc703f601c41528dd9008a027c00e80230052007c442874b110e1c943b687670fe615bc2bb8dd107b2378434e830d019a1a3c3508ddb084a12842dd9628910b0a946ec810d1b8e0074011801f09ce13ac0668ddd01e21e769a28d4710ce372a0aed9110d3637940868dc703f60a946ec80fb003e0d8c1ae8dd51ba20f7c0ae8725035a13dc2dd91711bc11a6e3ce8dd332221a6a3cec79d01960a946ec83f71b9e19240868dc703f603ec00f835106aa37446ea8245319e0f7c9b5856f110a) (ReplayFast.packedGroup 6 0x16442bb8de10ade15d46f28f1d1bb6142484d4591b0de372c0338dc703b6377414a91851ba65e6c2759135230a374cbcd80671b8e076c6ee84eb30de372c0fa829528fa15d46f28f1d1bb6142403980111ba211cc1ae86a131a515d68c28dd330f6076e2ba829f1bca019c6e3986f1b9603c40ba81db1bc213ec8f88dcd03ea0114025801f32225e6c82982d11b9e53bcc7091651baa61ac8a9406780ce37746ef818d209d08aec88822a80cf1644c378dcb00ce07e46f0859b1bb23c7446c8dda8cf3613c6ec406780ce15d22c8c00f003e615c0b54575a4ce374a033c6792f360d94c378dcb052a15d46ec859102da019c1158de10ef6058c83a8ddb26da4a3420e4591801e007cc27816a8aeb61bc6e58f1d1bb6003c2ba8dd700963d1c2758049052a007c6ef818d213e01ac0b58dcd055e16442c294fd26fa374233cd86f1b96003c2fd98931bc115d627580492f3661bc14a800f003e121c2108ddf031a427c0b58dcd0ade11ac3f2914f21fe454c15e94ef11de5f2c6e7457189d6121c90343dd9bb2373c2b88dcd07ba61f22b8c33f00920a5427380b90d9e3794284850f1bb6378403a86c70ae21d443f890ff0e6a378c33c905f1a8d15c60fc82031b96371cc3781551a8e23843f287e721fe1cfc33c43dd867e0d942848ddb0a1e37843638075052a139cc438d47006a540c4c8831183f2372a175cde50a12376c2878de10d8e109403a823f00920a542738d370526092c1298dcd1ba20cf418887250ea2454c175879f229e4cbc235846d0d2615d42b8857710c2371c1ee98c08e4b080c10298c48227044c6f14647a656377a057c17f01b2010c007801f0c8e374c1a987cf248e02bc6f28ddd09d613a42768ddf1bb2376c6f086710b0e4f5234ec2c11bc6373432f9382815f03dc1a9801f09ce491c8db80af1bc9191e1b296b08bbf0f6494845999ba2374ca9e833d00e605fcc61821d3222014c007835f07660ed41d685991b8e065c8a185df312a228415388ba8bbf139c00f87350e761d643c08157045615bc2ef989e8be3374c161817f31866444007801f00f65ac46ea83b3076a0eb46e398950e6a10343ac91eb02a11666161817f31860874c888053001e0ecc1da83ad1b8e065c8a087ad0b32374444e98950e6a1cec3ac878122460c7ca508dc88b331914c7e876e8a5703cc6e5817f2706373401a80f31b9603dc6ee8043019e02dcc6182c11bc601641678739055a4e1c2cc8dd13152622cc6244f3b18608aa189c6170c810ac66e893671b910a961b0865f28090a7e1108dd31bc6140c289801f2b5a02c405980b7268a03c46e58d47053e373c6ef88671b8e0a946e882b103f237842c598a285630b0c0bf86af1a6e0ac46eb80372976465c39d87c1079e10049d342b1867e05fcc8892631b9a0934161800f1e8e00bc6ed84291bb213c4c5342a59bc656b40788d470a060a7c6e782211ba60cfc16199110d5e144c69b91c122ca1eac1b68313274d0a7e05b865f0d95095e87a8d468443140c0d6c0f70a5d05861d9985082ab003c00f856f02aa05aa0aecdd702b3135429541558316377a0a9c3530766371c0bb81531bb20ab4322801f31723794923928901b208820a9c35329e6378a089c2cf04ae0ab2086c339264d029621284f50fba11b43248dcf0c8a23842b780490faa45a403a800f003e02946e8888b0d2216ec0868dd306a60b3c156823f05e20f641ef8111a1ca3722086d169003e644499787f11b9a08149bb8de1019617c2052c42509ea1f7423686491b9e1914024807506b231f49c393771ba60abc6e699110fe244946e5800f040208146e3910d1bc1028607b8878813f351c05080ab015a0294057801f013e0d5c8e640af801e0094013807d1bb6378c2788dd90cba50b2052c04f3169027e6a38dd3014a373c0578dd51b96351c04f80ab09ce007c2fb85f5021a15bc38685bb0a8e4cec6e493950eb61d843b387d10f5a06b48fb83d91ba25eb418782c323cd043627394b91bb613c4a278dd8815f372c6a380a51b9e139c05794b91bb613c46ec8671242902be00f84e70bee15bc0b980a1001e4cec4379087075a0ed439d82c33129029605080ab015a468a04fc36110ce373a007c2a51bb205746e4800f09ee13c46f094b91bb5003e0ae8dc9021a371c04f80fb003a008c00f800f1bc2054c08981551bca1c9428780cd014a37749a291db01e2372c6e98d4702e64de2052c113001e37840aa8de50e4a04440a9810d1b8e027c07d80a51b9607d444240a582aa37940078de1014a373c1528dd9013e0074011986f26c261cc6a38dd3015e1f943f390ff0e7e175a057c2a51bb202946e79873004600740aa8de5001e37849b08dd3015e61bc6a391370c8a04346e3809f008a054c08981110e4a486447098611bb502be0aa8de5014a373c0078de1003a008c15780af1b9661bc9b08d470572374a057c11302aa3794392800f1bc204440a982a51bb204346e3809f01f607d494380af0fc105560078de1022604440a9815d1b920a946ec810d1b8e027c07d801d0046007c0aa8dd323b637740ac82af02c2372c0fa92871a8e61b40778507223a376c0b680750fc10586089800f1bc205546e98153021a371c0528dcf0222027c1528dd90c92004cc3a41598226003c6f0801d02ba37240aa8dd323b637741528dd9014a)))) (q (q (ReplayFast.packedGroup 6 0x37848868dca84df080c91d8de0848701746e7824500e613ac0338d4702260cfc15c9911008644020aac05d1b9e091403984eb00ce351c089833f057264440218155220105860b58dc682ab13ac0338d470916044c02e8dcf067e0ae4c88800f003e08046e382970f22447c39a857300c200240b6816b0ade49ba02ec15506c23794089805d30f502963238de080bb378c0aa83591ba201cc1af8dd506c2379419d811300ce351c02e8dd90cca460c93492cd086a376c27a87fb0762371c100914280bb05541ac836100ba02946ed8bad08561354459845e814b05541ac8dd106c23794089991106ca1a4405282af05965562052c15506b237441b08de50d220174089991106ca0584403955880bb05541b08de506be375419d81133222019c6a38dd7006e12241218ddb014a1cd4161805c8487019c6a38dd7091200dc0aa83611bca13e41ac8dd100e60d7c6ea833b022602bc6e582c33222019c6a389910e4a6194325416180ce0b0c6a34155809e007c0aa8ddd2272376c12181611bb1090e0aa8ddd009e007c27f80cd004e378c332926882c305546ee98c902aa3774089829f1bca1c941a1842509e201d4c8880671a8e010c8a9914f02c20d0cc88807500ce351c02187530ff2076e3588529098212720aacde30226055432f987c82ab05546ec811306ca007cc2d81db055a0baca0241db82260d94c2d932d1bc90556089987d0cca007c28686928227374c6f1815503b6373c1a986650225076e0338d47057609bc6ee8dd302aa01440338d47003e076c6e682951ba20a941218ddb00fa03341ab83551bca3754277912e8487076c6e682951ba2374c15a82a5048609bc6ee815500a2378c0338d47003e125c274912f1baa0d5406688f70cae19743568de50d2223e2152c34500e609bc6ee8dd302aa019c6a3804309ce142c897879b1bc10a5612182ed1ba5076e1378ddd1ba6055402882b500ce351c00f81da848709bc6ee8dd302aa014415a8de300ce351c00f82af05aa0b3c6e68dcf03b7076c39a911f048650d46e88de50a1a46ea0edc0671a8e0a54007801f234205b40bb81db1bbd09be6e9905502ab055429781551bb20ad400f8ddd04de376c1528dd100f646ec8db8dcf009a371c0338d47235e1f9c39f848b052a17cc395834b1baa10546b28df88be707d4100876c854b0b941378ddb1bb2019c6a38ddd091605546f1801f0be6373c16794b1054a46dc35697c51bc917ce15a80671a8e46bc3f290ff057644a2137cddd02aa007c03e91b71b9e376415a826f1bca17cc4628dd08be713ac0338d4709160a541a2991887b762a4177d1651dd50bb61a898f084df019c6a3834d0576019c6a3829530cd090603383da82ab0ad46ec82ed019605541be80671a8e106c6e5841705820aec6ea8dcd1b9e0ca40578dd082ab0ad46ec80671a8e05546ee8295091609042848ddb235e1f9c39f80610836640a120cdd900ce351c15a81551bba0bb46f282411bb6141c6f087271ba209bc1948dcd006a164c20d873b1b961e04c16426f81960df2120c4e71bb20ad40338d4702aa37742458295238a1c846f294331b9e378c24b82ef0a21055615a82ed09ce032c06280bf1bc6019c6a3801f053e473427e8de506fa37846ed8155006e00d46eb8dcd0c721a320aac30f02aa373c1208dcd220e3744348884e82ab055439a87dd02c3220c0b08dc6848350d4a56824082ab10940338d4702aa11cc3f190870e4a0584c5d415580ce351c2bb8dc702aa52ec6e54241861e090413785df8c521a32176c0cb018a02fc6f180671a8e007c15782d5059e37346e7803505da3794a1a8791223e1f9c39a94bb1b96164c6ee91cd09fa37846ed888326e605546e34593891661e2176c0671a8e0a7c6ee82950916164a15ac2b505da376215ac645056a3774a929057259a138a15ac0671a8e378c15a82d51b9a00d415785df1b9e191414a85f309ce142c282850d1bc2376c6f2834d098e375c21484811bbe163c34d8dc6898f144c24684c7084661e435887350faa12722f9c0671a8e378c15a82d51b9a00d42ef8dcf055e191400f85f31bae1234c3c8735223e53546ea83550d250bb62ef8dcf056a0dcc3508ddd00ce351c6f182d51b9a00d4157848b05da61e46f087350e76447c3c094d5305a1db20edc1db1b8d0ad62ef8dcf0c8a378c15a925306fa379406583510c9237642f98dd70d0e4b348f486c71bba138ca9246c780ce351c24694e8856b177c6e783710d42377418786451bc6019c6a386870c521b1c6ec86490916379415a8dcd0652416c361850923d10ad615a8241006a61e413787850e791b1e32285df1b9e1a846ee801f259a1a4c28586c70a1a3792363cde11bb613a403a80671a8e010c1a6874930a11a4e028869301991a86322801f053e37943248dd909fe21dc349c02708fd177e3228de3059e0d4c9c19387066e0df22c9d81d006a44122c8d0e1055915d61a191528457177c0de406780ce378a0edc58f02d5019ec378dcb00ce371c02281f503b6377414a857505b20b4416b8dd31b9e37340ba979b29de1e3487f90870f020544115800d0a321d422bac1db1bba0a54c378dcb00ce371c0fa8045230a374cbcd85751bca16446ec865d259a164c6ed806b1bc24db42fd877b31091646c378dcb00ce371c0ba80671b8e61bc6e581db1bba) (q (ReplayFast.packedGroup 6 0x19c6a3852b07660ec4c618dd5002e0f64205834f1bca167432f85851d31005e0338d47002600240798dcb076637540578dd10a560aa41bc97108023004c00480f71bba03cc6e5805d1bbe162c6f085fb0022373c3bd80cf00ce351c0bf84f280231cd40338d470576004c00480f31b9603dc6ee805d019e019c6a38ddf0b1e3764245817f00c1002602e86791ba6028c6e7833f00ce351c15c805d0ade002439a87dd223e0044089826f0532005c237411380ba15bc00487350fba00446e980a31b9e0cfc0338d470572447c6ee84eb08d6005c14b401180121cd46e980a31b9e0cfc02e856f00ce351c2458ddd1bbe09bc2c580111bc100266e980a31b9e01742b78347067e019c6a382b9002613dc08981f91b964d14c3985930bae002493787908227004c06780671a8e010c1fb826f1bba122c0a740a39ba601742b78013019e02c40338d470086003c38683b3076237541a082c3022637640518735312a620c0bf8de11b9613dc392934530e6053e90c80030b25028e0898dd91ba6028c6f183b31baa0d041d8805d0e1a15bc0a786450cb2004437885951bc1053e0338d47001e0b0c1d98dd50682004c06780b700864ddc6e68ddf2336378427b872529fa4db46e88ddb0e2a509c6f241138762017438680130172165c93881e68147058c02e401189ee1f7400980cf00ce351c021847108e6122c008934506221fc202ec013019e02c40338d47001e007c0b5816d00ba37640898dd30146373c1dc83b10586625439a8e67002602e484d40a38226374c02e8dd9001e007c0b5816d0026033c05c80671a8e0ae4051826f1bba122c03087350bee399a051c1131ba60cfc0338d47057201746ec800f003e05ac888816d0026033c944943d053a60446eb848b223e028c6f193450e6a58546e5411380ba3764007801f02d644440b68013019e019c6a380f71bba122c0898dd50766373c15d80610e6a447ca828013017202dc32498a51bc9044e00980f31b9603dc6ee805d1bb2003c00f816b222205b406780671a8e010c0fb81131b9e0d2c9318dcd029e19143248de51bc60b540aa8dd70a4e5df46ed873929e220120aac6390d0d053e00980cf00ce351c1a592631b9a03cc6e581f700864a246eb8de329a20f6c6e84113802603cc6e581f700ba37640338d4701ee3774245800f003e05ac888816d019e010c29586452512451c6eb8ddb30ee43a439a87391bca1f2c8b1916a80bb003c00f816b222205b400980b900ce351c6ef82a52472017407c85272c890176007801f02d605b400980cf017202cc0338d4701ee53fc6e991bf068262ca009c113029e37640098ddd02ba05640098ddd02aa053c6ec8051022601746e7833f00ce351c15c801f03521cd488f91c1052e0a746e880070c8a01ec9ea920f019a376c6eb835d098e37920d4c159002637740a78dd900ce351c089805d1b9e0ae408898ec82b3053c6ec984f029e37640ac8dc704061daa0acc1591ba201ec0098ddd029e37640288113003e06a4066835d30f906a6089814f1bb2004c6ee815d8a1a61f20acc0131bba05540a78dd9022601746e7833f00ce351c15c9911008601cca1b91530c8a1ce40888dd708524984c3e4111806e1234c3c4013853e053c6ec84ff00a2019c6a3811300ba373c15c801f02ba056499f8dd100261fd48b291c08027053c6ec84ff0222191423f841f0026376c6f2801f00a205740ac933f1ba21a440aa849d0982488a0b0c1f51b9504460098ddb1bca053c6ec84ff003e01440ae8159267e3744348805d1b9e09140aa8113067e019c6a382b9001e44a43c491550fe60bc41ec852d0982127c2dd81a9022105760098ddb00ea0574089805d1b9e0cfcc8880131bb601d40338d47008605543a987f91bca053c6ec84ff0c8a11fc20f81da82bb0554089805d1b9e0cfc0338d470572644489641599baa13fc00f8201040a371c6f0859b0bed004e0a78dd9259a19146f281591baa053c6ec907502aa044cc88805d1b9e0cfc2b780132c5a371a0acc14f1bb210c427f815500a2044c02e8dcf3222007c99f8dd120964b34322943f1bbe163cbfb8dc7040637820aacddf09ce05546f084ed318d0556c808de5029e37642c3986326b9053e007801f029e02ac121815d0ade44440b5414f852a05546ee80671a8e044cc88805d1b9e0cfc15c826f053e3794a1e84891bae0ad40a797811bb613f40ac414f82da003c00f856f029e058215ac05d1b9e05546ee826f00ce351c08982b9067e0a7488f87350f221f9c14a99111bbe003c00f8059001261542398dcb0ade0a946e382031bc2140492d42a5831605aa14ac05d1b9e05546ee826f02260cfc0338d4705726444007801f048605742b7816b02da6042137c64904ad057613784f109ee376c0ae8de084df05546ee811300ba373c19f99110f3a095a0aec1551bba14040338d4704de12240ae426f82aa3774089805d1b9e0cfc0338d4705726444a8d8257853e3792121c11300ba373c033825682ab1194089805d1b9e0cfc0338d470572644400f986907ba122c2758de5287a19140aa8dd100f60d74066804d1b8e090c44a804322a626448b2859e848708041378dd482ab01746e780671a8e044c15c833f09d66444245943d0c8a61a46f2846507ba003c0aa8dd506c6090c1378dc724b201e46e481ff03e6) (ReplayFast.packedGroup 6 0xefc1dd86e704de0b3c20e8207037e04142db856704ad09be9c3931b0386070401480c70559095e12095a725d617bc2da83bb009e090c16782cb05a20a8c20e925f040e42340a58ec51c86293c3418e971eae5624bc142418486071c12092eb07761a2c15782cf05960b4420e81df03c216dc2f78e43149e36f47188f5726850906121868300f2013410794810216071438683c326360d64129938726ee0b3c20e81e12b96244430b824084871c2c1df810b29020ef432c82a9009a01e4120c7fb005d08ae8098fcd0e2a403a0f3cdbd1b821c546d341db9b5212346d741a9ab762c520b0c61d0c2e1a0a0aec207047905666b689ac82ab150437e856b087a59a20a9c5ad25c1053e35886d082271b7c303845b25ba15ac12f963c822314e4ab6410d825e4c62079c2e71f3d02be2db856681570fec5fb40a58a6a11342ab40a3843217da04fc2fd0d55019e9f4845500c300bc312830300bb12b4355405b805e409c9e6403589ba138c075872e803f335c38b40178dda1b941de401585064b12009c0df0ae900462de8cbc801f1b0c36585090d550026253928e8007019c00b8003002600246e980f90686095a004c05b1b9e000c0048dc7002602cc05880671a8e003c29580151baa00446e898e9069237346f2824b058e19bc1d6801e802300546ea805b1b9e00440048dc700ce351c00b8dcb02e6004c067800f04a601746e491ab006a373416383291295005600980f71bba016c6e780110012371c0338d47002e372c0b98003015a02a4067834f22e6379402c8735002a51b202ed36720f24c9a02dc0170006003c1a583451baa374402d8dc903de4d9a02dc0091b8e000c1a28dd100260cfc6e9801100ce351c00b8dcb02e6033c8d58037006a375c6e694d11bc500460338d4707c2000c0338d47002237541a0834f1ba61a746f2401180ce351c00898e4802f000c00980671a8e03cc6e9833f0682373c6ea8017057e00446e640178006004c0798dd3068237541a18de5067e373c05480091b8e019c6a380171bb2016c39a98bd0ade15dc3b48de080b7004c9a280671a8e03cc6e980171bb2122c0048dc7019e17a200bc003068237541a18de5067e373c05480091b8e004c06780b90162019c6a3800f0ce20eb41da8d1702ee15bcc4a98bd0e69000e00180171b9e01742768de100b637643af98a080bb00246e3801300ce351c6ee934501ee372c4338dd2802f016c6ec80ab0012371c00980cf00ce351c00b8dcd00ba37749a280f71b96374c0b9970f0e6a1d640ab856f2306378a02ec05b1bb213b42778de11bca19c4323401780b63764009801700ba0b1c15380611b964d1427680a480c3019c6a385f10b31017600980b700b6376412582ad0ce23794c808dde80b700246e3801300ce13ac27c84f71bba4d146f2809f1bc1005e1258013016e0abc1568de32856197cc7a8dd88023004c05b824b055e0ab438580b30162019c6a3800f075a625c1618dd702a6374a001c013016602c40338d47001e00440018dcf002e0abc1d683b505860b046e98dcd0496007e02e81531bad005e0048dc700ce351c0bb80091b8e016c0b0805b00c21cd43ee91690012371c1018de103f6372400880031b9e007c00b8dd300264d141d683b5014637640578dcd02223744129810c8223004c997868f0d9e4ccc6f240af80264d1405980b100ce351c007805d1bae1234210846b0ade616c3b48de4814700246e382031bc207ec6e48647253219ca02dc0110006373c00f80091b8e004c06780671a8e010c3ae401f8026003c03980711ba237241299367264e106483c400380ce351c0048dc702ee090400880091b8e004c06780671a8e010c69b801f1ba6000c39a873b0e7a028c3c087ad1b960db40fa831f0fe2100c03893ac8007090400980cf00ce351c02c80610006016a051d11f0eb200246e3801300ce351c007823924da448c1584061802600246e381f51b964d141018de1019e019c6a3977d00c2375cc398dd9243e377a02dc01f1ba609040048dc70026033c05c80671a8e010c3f8915321e6520c39a9165000e15bc030829908d21914c7c401f8012371c00980cf00ce351c0798dcb03ea468a00bc0091b8e004c0798dcb03ea03dc6ee80cf0172019c6a380430fe243cc39a8005006e01843f08dd7091615bc91c8dd8802337540088dcf002e007c6eb800f00e6374412980751bb6504c009401f802e003400180091b8e080400980cf00ce351c00f8dd301ee03cc6ee8dcb091a05cc9c2805a803f005c0388dc9001a00246e382010026019c6a3800f003e028c9a28dcb02e605448c48761038e1f4411540a38012371c0338d4701461d640bb81508147019c6a387350586044200bc0091b8e080400980cf00ce351c02187f122a61dec89880170012371c1008013019e019c6a38043001e007c6ee934501ee372c6e9914b24a23724c58831e802f00246e3820100ce351c00b91431ba501761259896802f004c06780671a8e010c0048dc70402454c898800f003e03cc2958dcb0e160a9c0b9914b1cba37241c598af221d004600482930775002600b8dcf00ce351c15d80171b9e004488f91c11ba201743868013001202dc1bc80a32f5a16146ef40a3802e373c00887cb002600240798dcb07b210346ea81f71235005e02e80110f96004c00480f31b96))) (q (ReplayFast.packedGroup 6 0x1ed626085472be6173a3d8d40b2eea0ce419980912a191e7e3a490aa8f3b023407c47898bb21bf43c4479b8a66555c12b426f988e147c298420d841a09ba3c8c7e70ae11e26623955518a90d8630a94470cea0d84c464785855209723c0d77718991dbe35a95832b0d1db637b92c68ed7181c3164769930e1c3a2e3c1a70b8d170629b89292d5e1702266c37309991d9e30a92dc8ebf0f3450f475d85d6117a3a9c40310c51d3610881c08e9356d431647418e82218a0edc1db1fe51d065c483fb08062ff400d8ab28e7f0dd4b02473d8dde0e2c1c681bd2e95075e09481d68e6b18bc3da83a08e571acc35a8d348e4f01bc02180d128dd1c9638485a68d7b184435e864e8e4307e40fb83908dc35ce425996de8dbf1bd437b8c8a8d8f1874310830c8d5b1acc5e893fc8d431aac352835d0d95191e9de86d08b23158c323407380e645b21d0c38107f20e821afc3bf07820d7c2c84245848a439a34ec6ef0a86151482383130ac20ea22ffc1d10bfd1a6e1c1896a8d2710341c592da8cf3099c41c87b12d0a18ba338c4492b8d195630386d927721a9a2e4c6f9024a172437c81250f65172637092c687d3005c33b43e785ce4aa210cc50f014607ac0f78105081a5c2c10c867100f21c341f3923b24f650041d6867b2e310f9e38681eb03de0414206970b0b96508410c8671034601e420286af0bb248ecbef927b0cba45841bf83af071a169c1b1802f08760f9c17293272aca18e4a62918b07d231d462d8c69105231ca1f3c05d23d2118a1b1c563257908661b1821903d610142878679297245c42fb85c9036e48ec32a96e32b9e068c357924b05ca43c44a183e712a519e6028804f04320d8c28785f70e1a48d2338d38f20e105ce0b981f5232d19be85d81428bb7176c8d445158a2a178c2984657a1aa22343e3881d13720f92325c40307fa2e722f4c6f7138916f62de85e91685191eae684608bf749c423e45f3805205122f8cc0b1802113460145e9a70216f42218b368baf04d437145bda9be4e022d2c9e10b4a04840948a1c8b4b291c08f8c26831306241dd459f89ee15dc239459b81da4fd22c9c59309d6517a2ccc2e72cfd161671990111fd647446df4575821257222b9d8d9077514ae11d90de8a4f0a8c208960e89eb11a4b0f90d889e70e0cb90935289d304140df44c781ce025a238d271090111be2a7854d208d10c6bdd867e884f1774a254425b04a30ba207c6ab066e1424a1243f78a3620fc67f43e19b2a0aec1598d8887bb00b4182830b06ba52da1edc62500b90d66014828a82171034b06810b077d0d1e29f85432ea10d16226862c863f187c23c8674863300bc098977e85e30e0c86d42eb8056050a158c121024a2aaa14fc07d0a0e4d7a14acb5b078e30da120c29f04820a5472183bb05e20ac411c9120852b0a542db417182e239040be8d6a82e305c40bb8d5e854b40543678fc6852b0a7c9758295054a095214fc07d04ae0eec08294b9053e1c3497592ef21c20e2c2189726853f0a7c0ef824105d60c462db8158856b33f42f08d14853f0bac0828241037e070c103838b056a0562120c29f020a0eec12081bf0386081c1c5841d077e1c2c9c1925f0285090e35a840e84830a7c0ef94b9077610740f18105048201f4027825704860a84163802f1e8e497c218943125de16da121c3bb06a6095cba2831106fa02d4121431180fa013c6fa870b05525b547a397212bee10c431d8675051a56bc19b42eb87760bc40ef82ea85e30eec16682eb883a03bcb4142cd840e5fba158c41d059a47d40f7429f853e0a9412a82b4854b5d140648207054a0ac40e1838b056b4bac2db42b184ae07bca12856b0b710a961c796c10b6d0a7e14a8241149e0a5480c829984264a7214ac2570e1a4bac2d2838b071e084c872424384861c2c1df8255871659da121d38726364394014802b055a5a6406586a7097d09061dd804f04ae5d14121824107060e2c1c790e50386031c05a8213040e107416794f306fa1a34ad185b704aa10aca18917d0c81095603e96a884870eec12a824284df42342fb42578dce1bbc1df424384ae0efc37382410486172c13792d7096a0eecba286830d160b2cb03426f848609bc107820707761074167868a84df09042e58243259a173424b825700f20a9414c95fd290216d41df83bb0df6013c81e826f036a0a7c34582cb05460b3c20e823903c2033470084a513fe282c4fe95b1140d09be1dd903d05264c040de80fb0d861a0c34582af05960b44a8082cf1c865fac20e823d283603d4700978313fa281c1378e8f0a2e0a52152c243259a09042e685cb04ae1a0cafe94810d160eecba282cb2b96265c320429f8482172c12192cd0b9a095c0de83c30b7257f4345948105a205640ef8e4285334c6c0dd90b507850a5635a829505324b3cad5934910e2081442087310ca6193c36984270c260d04071829f12264bf214fc3191aa600cc245896d222d0a665378beb15fe315408f8318852b4f74308964e84df2824ab08a0a84af09042a0824300f2095c0d881b50d060f0c02792c1280640c422c802f05421a2a12bc2410a82090c03c82570b6e1c3497581692806162c1de804d24fe52c42e7931b083a1a8ca0b8359211a08f485a84b902ce4ddcc2042578482090c48792f9020a050cbd1925e8483090c12095a725d6) (q (ReplayFast.packedGroup 6 0x3e920e4c2c900d202dcc3f804b00d602c41258dc90cb21c2c8308ec11d7202b61d697f91bc2409c2d740398592418457580392c123b0a01cc2c900d60c3c0548aeb23f60d04056816d031a064c7578deb1c8a00e4a4d40ad9dc20ecc7eb40a7861e02b405480a7059201a4035816d016a418457591fb1c163acc75b83b3030a06341d8815b07de3a6c83c8f3b1f8a3e840de81c92229382e705834906863c247028f8d2526064c7344e0b9c2e0cf47d08e0b1e16064c9498e6e9c2f3f1470b8f1503264a4c73d4eb7a0c23acc75b833d1d853ace830834f06920d0c75983b31f093bd677a8fb306923e2277ac33d06863e5a462c2030aee64244624ef383ea080478d453d80e214f2777c07d0de210dc6494eab9fbe13247114ea584aa0fbc8724dd78d4a375a733c079206637542744e5d8d66239a008cfaf1f563f047da8fb91de6130c0084e418e1a169ca3c86ef1bc137e67f986cf1f5d37d637a86f719e53796813856a9bbb10846ee4de39c523a3c9498f2e9bc31fecbac4ddf9c2a3c4c9498e789bbb012427c91509bb71c2c6ecc383077d373e03e8dcf15cd375ea9b83349bab1bc46e9c54f0a9a00ba6e8c28d0c2a52926e7c4372e4137360a681f51d56080c7764dcba52639d26e4c70b0496539c33a828d0c3e2b9a080c101230d01960c2810300ca05aa6e3c1090291271630b89c50d41291630886b1148936a614192c50c2e570a6d3cc49074231ca6cac3fd07f22ad26b6c5b72cad35ae31282fb0d4d35966b28eaf03e63a926b2c1fb03ea3bba6a9c2810755351e81e90f7077934de2a781149a2b0b448ff8665005a01a405b82ac999b4a6c93a4cb980f6544a1f5c21107d6355a641cc83197211246664cff8bce30ba67ec6230c4a2382662c4c30d2932f686c92a32cfd32767f78f8f0d223f824f0c9e120dd324e02597f495170fe454547578072035418a87569917031c05a837c8eaf03fc0e6875698fb0e0c86486f10ac248f262ac6ef0a86151441092b4868b1134b0083448cef1ba4376867698a31cbc2704c4d8c124fda623c2fb0c4a5d0a61fc4ad251d30d62fd867e98535fb437592dc983f0e3c8ea4c0f8d5e22ea5fec2fb17e7189412e4bd18d164ac25d6c6f527452e262908c10930f261c4354b618a3e1b5a590c53f02a616b443788e108521592575c0ed00d12aceb54802f0c4a500a32bc5dd0cad0cc603b833094bb00ac0a44a1f8dda1bac503c16702292786b769478938b1b049474657834e195a4c8c0bd2d52264224dc423093526e613a802e935b42a40a4499f81aa0db24c8c70d21fa612a068c0d12755261e40589288243261cc058121023e30aa4c3ca4b13c604a4510496d8d6a59ca4b5d7cd10561bdc221851b0bd218140e793e4928312b4270493faa8215aa49ec99528ad24ee2c5927f260524be37486ef00a924ae20083fd17e523e6aa488f91559246e46b899e922740248078e311b7a13162628e3a91f355241fe8bf68af314e42f3857891ef0fe441948ef8a42147466248e1826600ba46cc15b1ecd075e20081d68d7b1c0c35e410b871e042a465c33f2671231627b98fe91771c14b10489d8952610a44ac0d52f19194637f8650911700a4b2544f189e2518a2cdc04b0b35221e275918e910b0cacb4d431f8e120c7a441c32d299d21e60c2909690ef0344b4e486f8b5a5f9a33dc7090cf5218628488c485670acca6a485d809e24aa41fc1e5098d071610781c4900f009c9ac4805a15257723ffc6ff22fd1fd637b91928fdf151cb9c47e5871e5b3a1a6c34d2f011f8608296488fab1864ade47d3871a59ea3e7c429086615aa3e6cc930bc232723d8d4872e051e7e83a94c309c11e2637986f91881172e07394a88533172c14c4781865e5a3226cc42b09b2117a3afc3ed016a02dcb859543020a41e23a9c5cb20e51d2e37394f883b736a40ed8fda88e31b9437684708e8304dc37147138c121e7a266c44d2b21111eaf992b687ef0d9428986d687c71784bbc4085981e31546238085186a09be2f08705215902161f18c5504de2acc042893d12821e241fb8c3f2502151cabd84a92d52290a1fbc6fd2b4a311a1f1cc5518a24364439883110d240ac1fb8b2118a231541378ab3010a311c49e89410f121ad4ad597e3080a30fc2a3940b2db60f8c266841c87c7311c10e83e287ef31546238c5121b221a481587890d6a5f8c61f93fb0ebd021660f8c55188e147c137893b127e1bcc967886b10e221cc43687fd0e6220c42fe86050bb207e43a085dd0bc60c3c61f96730dae4a0435d80df092e303c3a5884925421d0c223808484df071c49e89410f9a1ad4628870904de307c3e78c3f0a8e1f4c1fb93030b9e31543898715034612a4379870f10d621b441c875317121e04a4b81b90f62097c3ea8c4d0c5e181caef86f08fab1854b12983c8f031f1c49e89410f021854378837f2bbe0f945fe47cf988e17741fbd6a3188d09be3e686b518a2311c3e787d307ee30fc2ee826f18a91f4e3c48c548f9f4b9462a47cd98aa1bf438788710e62311cac086d087c75604302407380e60f8a3dac51b27ee11143f746478d6a191a1fbc709038e525c2a387b50b4219142dd8c0f07ee11142218c4d18521854b3343f7981e311c28f856f0f9a46f442483f70ffe07441118765143e156c2d68c288f9b303c62a86fd24c9) (ReplayFast.packedGroup 6 0x36b46d944738a42147c62b4453827e43221f7c45b29250d2666286d08593200cabb4299820e158486742898c36092c31e422780f2552a100c5f1184a110c60d41c9985a33fc61c40fd9e6638b49498e92815b1a94bb540a79fd60af42de408796fa0fe45c840759dc63cf471b92931d3900e60c7841c8023012c12582c900d201ac05880b7017261fc0088d150cd600e421496a91bc211f201cc70b0162012c6e8838324e22b9a008c2c900d2012c12580f1002202c405b987f0cd200e41c18de10e163754035962921a61bc4813865f23f6097c8648193192641ac777863b008a137c80c87cd0bba59846448c7b18fd01167f58ffd090e404201cc04b04960b2403480b1016e61fc008866920c203c4146865f1ba200e4144870b15d647ec20e83ad066a2184270926a80731164b694011859201a403580f120c201d400881931bf23ffa008c0a700ea0b248fd90610022388c3678e108023029c03a80ad00220b2403480b730fe012c03580b10496372432c870b02da033c575806f0072394479680fd09de44cc10082031e320fbc7954039814e01d40568045059247ec035906100d202dcc3f870b009602c46e48659069200440b680cf03ea021c7458e7f1cea13bc264803d0f0e0c3c18a80391cd5021e0fa806f01fa021c89984ef1d55029e03a80ad059201a405b987f009601ac0588dc90cb203c48308aeb23f63eb470f8ff31e4e064c7439293061e0c5401c8f9080eb0b2403480b730fe012c03580b1049637248fd8aeb019e03c4385865900220d2405681c9044e19140b680a71c3237ec7178003084207d427c80fd10fa14f489987631be201d43f38e2508e6167c2b782991c55029e1648069016e61fc025806b0162092c6e491fb15d6033c078870b0cb200441a480ad0392089c0b6806f014e395479a80fd09f244cc1018ef31e620fbe1d68dd51bc258a2053c06f059201ac0b6806901e2033c83081f5014e3efc73b84f91c99029e037814d059201ac575819b02da092c03480f1019e02c48fd804b07de13e4053830f062a00e47cd43efa26a15bc6f285ae844f01140b6819320263cbc7148c93020e13e40fa806f0fe214f489a877b1dfa15dc113900f038e527493e843a8693092c31c8c7d051907260568011059201a405b987f00d6092c32280cf20c22bac8fd81c906920fbc2b887e3210e114c0c986cf1c69114e001887d0d9e37fa1f7c34904960b248fd806b15d6418403480cf016e61fc3228011015a07243678e1c8693092c164806b15d601a406780b730fe191400880ad09d6012c0588dc90cb21c2c0b680b9016a01bc1a483ef0326114c72780fd226608041018f171e460eb4bfc85811baa58a2229c4eb03ea44d4899856f0aee03f42fb8e8287df13ac0a6816d0096390479091350aee17dc7f443498ae20fbc3ef86290e86474c1879274839307240c98fc51e2638547d581f500de121c6ee41c982da5dfc31481c9000637dc70785f910f90726275806f07de3c3c73981f51c9902b602582c900d202dcc3f806b0162092c6e4864501e2418457591fb03920d240568ea71bce3afc76081932efe38fc31c81cf1d76035c94d857087df132401e8487084215c43eb8452815b0b241f7906115d6107402582c900d202dcc3f806b0162092c6e486590e1602b21f7c349059201a40788ee10d9e3b5a1a4c2c920c22bacb0441c9a0c20b2403581c91d7a06347d741c9859201a405b987f009601ac058824b1b921964385816d23f60724187952300720e541c190d31baa0d240c2818d2b4e3a247108f930eae3be21a4cde9062a3ad20e4c2c900d203c40e48ed30d9e3b320e4c2c900d605b457591fb076606140c68e891c423f2c79481cf2e8100461648069016e61fc025806b0162372432c906115d647ec0088ef500720c3c1a481c9076606347e583411f5d0d261a483431c463ffc796929303263a2a1a4cfaf1e2238440c98dca83933b4c1a18ebc80230b2403480b730fe012c03580b11b9219640088349039200e6025824b059201a405b987f0e1602c4a9183831baa01ac86980b5207a00e4378902907e1072683082c900d63acc75b818d03910d26025824b059201a405b987f00d602c46e486590e160044a9183831baa434cc2e863902da03c406780b520c22bac8fd814d1bb65fe4814803907de0d241a18ef11c0a3e2c7848f87039647e406b43ef8392064c86441c99f8a0cf47d04039859201a412595230706617405b987f0e16252c85a8eef25950046054804b059201a405b987f00d602c41258dc90c8a05b4078906115d647ec18780390022385c1a080a703923cec0c9977f1cb218e407e8f250bf205420e4c2c923f601ac575806901e2092c18780a7016e61fc32c870b0c8a41840e481931fae0eb477783ee83935dfc31c81c9252621f470e85f98f221d8a0e4c0031d0a33342b840a7a0263cd4717819325263a52008c3430072012c1648069016e61fc03580b104963724053830f0cb21c2c07880b9016a418457591fb03920eb4bfc8dd51bc237ac6ef8c931dde10b46eb84df07da17e40084deb859201a4058824b009602dcc3f806b1b92196438597f9075a375407880b920c247ec0c9977f0c721394b7e83ef881a375a0e4c343069e38347868fa52526064c7384039859201ac8308039069e0d0c0e483b3031a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9485390cd1cb304140a24ac7958e10046064e558d6659ca62acc550acd195e1fe86569ca30fecbbb4c95896a1a923e6c7cd0bba179c64a4e4f85ce5b1a707c375205a572a706ce0d0126383a47ec6b311f9393635f86c10199141635f94290a0a4a3a5c6d37d061524fe5c6894b17d913a681481bf09d224fa722c13d046e07bc0f480e51c8307140cb4e3f887a045c9744e2f8b6e243a715c43d11b9389613383a09c470dec1b980cc9c4320dc41392d29c3f04e429f8a429c3b10f483e4e19afba050a70bc76b0de1385608a802e9c2306bc6e54e0f921e159c2a285a38b4607b2706c5670ada150c22f4e0b9b7e05dc76f4b8d87f20ffc5c64dfb9bf628c21fbc3f728c938163e789a29bff0b7c92282dc868f1bac1a34c358dd61bbc61a43a98be60ea26fdc3cb18150a66200840316f1007600e82989bcb00746f24cb9803a32e2113c01d044d37e600e8e409bef00747334dd5803a37526e9c01d1ba5378600e8de09b9f00746e74cfd803a33f2164c01d05912c8600e8b20956700745594df1803a433a62ac01d18a926e600e89b891c300744704991803a264246cc01d11b11a7600e869c8e8300743a0473d803a1cf2370c01d0dc10d8e00e836288df00742374319803a0c6214fc01d053d15d600e85748dc700743714a43803a290a2ebc01d0bad236e00e88da89e700742794ded803a44e26f5c01d312d028600e80a080b7007402d4de9803a612a6f3c01d2da9377e00e96629bbb00749604dd1803a37b2448c01d1121202600e88089b970074bba4dc9803a5dba6d9c01d21ad2b9e00e8ae69b5f00749cb4dad803a5caa3f7c01d0fdd368e00e8f469b3f0074b8c4d7f803a5b2234dc01d0d3535c600e9634871300741c44d5f803a59726adc01d2d51208600e88209a3b00749684d15803a547a67fc01d2991201e00e8806999b007499f4cc5803a3b12649c01d1d452e4600e90709393007482e49bf803a411a066c01d019900be00e802e9367007481349a9889a28a24cdd481077d256e643839712b6329a39ac2670e69265693985d293170074049931928ca57444d981ec92e3528c604495f870617ea4adc51f1fc5171604995d103da125c2e249538c3a5d924a5c3fb07f22de24a1c3f92bc924f6049833691fb1cc497986d291d319fc2d486a480c3115403048df85fa597c04f4067803a019a460c12927650fb645883ed25bd22d628791e2916312b402e86a90c3a48ea455d2d72a321bac256805d2f56174a1cbcc91072e32b244fc01d1ba6516c0174061803a117c96f81bb00c1200e33686f08f5f235c46f866d803a19b23c3c5ad121d19a600e8d1c8b475cc40f7431188aa1592138c3ed0381091e00e96bc845b576c387417196de0f2c58e413f820605aa062d6cd02d5030e2448f6a818335c40bf8eac81670f2c042405182ee05d46bf404f8836065a026c5350ed9012e14393b4803b007420b97b6803b511400e8051009a013c02580b30a7e432406040b3809e00743c385b7018619a41d3404b809e00744b887871352013402588c10a4205c2027c01d045a013c02580b311fa0b6c12f8117018a030c09f97890b6e200a062c04f009a0eec2068953080a5e4c028894b289217644a183a10f5e40ac38d871d0e061abc4e440b384e202ca060c9950b561764bd840b3803a031406180c1016601340258141027e08f418888aa818b26a400e80c5018202cc026804b0186050409f823d0b6e0564bd285f7116a403a00ec0510096007412381170b4616bc44f81db29c647f492f80c2913f256c570895e8fe31b749864271809e09c2123c247009601340ce85a30b5d1ede37e882c8b47013c00e8271809a252c2ec97ae848f08b4028804f009a012c2dc8e43113e22ac17082db23fa076a00ec051009625c4027822d11fa0b6c17091fd03b6097c02689a90b5e16e400e88e9046e266c20e81971286045c290840d12a60e844a587b70bb2469a00ec98b00a2012c4b8804f045a23f416d82e123fa076c2dc85af003a071c12382f10291091e12f822d11fa091c094894317224334142864b137e112483e424780a2012c6ad8e871d0212246af422d935208b44b880c50166013c026852f0a42091c20b83ba848f1fc4027804b1ec60aec6cf422d879a091c116804f009a012c2d185af033e09c416182bb2f6e10547b245a38b46091a453c68b0c75168e028804f009a5edc3a592f1080a5e72123c22d048e22c42dc93470e1a5142116c2470b4622c41e49793045a229a2d1cc930b5a24f42d14c9388a6030a644c1410cd24ad2138c04b009e364c13882b71b421054bdb422d809e01343a596e2845317742e0409d845a027411449c9abce27223f8c04f00960b0c3f84c7f89123c9a4cdc04d009608dc4cd4b91809e012c1ba8b9098fb14d49dd4749889218243a4955a89d705042b5446b89d611aa63dc1410ad9315e3428da2927b04fc49e4b9185020b6a4cdc13b032d252e028804f009a1d2c977480380a2013402589711182266c4e484691b5e05dc76747f1856e36423f1d4690dd64b5a15fc2bf1b251f5e11c958e8f2359bc5c28403155d1e1e22995c50b5a030a3bdc3fb07fa2a7a2b8c5711b765ea47fb47638bc220b23abcf6105763662334c6ef0acd17e616598268be31a94355835d2f59167e1ad892e8b03111446e45719fba) (q (ReplayFast.packedGroup 6 0x4cc6ee51078a3e59cc24c95110dae4cd41a181f92225441629a92baa0bb49e482e4235846a41e2880d1fb24ce0ce287fcd59306a26ccbf64d1dae2a26fc68e50fd87120e9a87cc5412dc2533287ac615123d190ea3a8642848f091c1d250ef8d6643ba1d4c3a9070a433472c9670a1e704dc6ee50e9a8ca368cb1143f787ee272a5eac6b31a36554ca8b8bd50da1439e290814e8d631ac4b394fdd8a42332275ac9b305f250ea6d9c0cb1b65278630a89e086ab0d4c1aa46e98dd23ad22bcc7050af119e61ff86788edf1c0c3b74c8992123222138c3fb1fb908461088270911700ac4454df58de637d22afc54327990d8e2af8362881f103c353431986320a3246dc70d11b51cf61c7873c9cb71014bea4db3817e36ca3fac4430fe91b862a386e08b27122c2c9406791ae019a6efd7351cb535feb238dde957f036c8ce4a99ac8e46b234ed8390d392026b238808922b1c1cab1490d9afe0e922cfd2e50b3e1c2c1c182a72586540492f90d32c620ef412f8a9d1532101437e96428b3f2afc972925f04be167cb1890d72a02208448a8d53121a0fec4a64915922a0fec4a850e1850a49349734abfa5ca435cb188a9d2a02497c54c825f1aa52a7654e840307f62afa54ecb9b07fa2a7286bd76d21ad354e37e90388db75f8436d93ba8c7f1a0431f459f8e160e0c15390c9077a0f0409a96f680735dc46a9976d05020dd419995370b3e00e416d50df81225fea7f6cfed200212246e150d786ea0a0419995372ee20a0416d91ef22424f3c05b892ea1ab3b3c25c80c926023be2867c36f05b928e62248445147142ee8f78338a1471bc48d8856108b9428635794c6a13718847ef4e1f91c60e1470f90cc90430e0c38582a70782059caf788208baf238c2eb4c559212050462a50979f3e48147be5089871242227edc6ef0a8a150c3344b039fb629d42018b0293f70fe41e589faa1071acc98b4b978a3e420a54cca991576100c5cb4a9987f60ff454c46d58daa1014b5043a984fe0ea2779c0b51de5422657380290cd14146197931c8bcf14e42f385c69543414454483fb1541421e5588403170d42160949310a1071acc8ad4e098342040c0cf4d138a061b22123c27b048d33ee67d8d12841f083c0f181968ba706e484185d30dde3822841c1b90ba941cea9b82e0856b0ad42ee9570957b2af454d83fd17312af620183fb157941c68388a7188020ffc538507194e6100c580506b87d6084482ed301074d415e1d28277048d0e961c483a49f7f3efc5fc83fb1709091e1c48247074d41561d283a706b205121d4c3870751414620183fd16ed411e0d98dad083207a2820c9cb2e8d40b6073833499130504b8e8c890ace15144df50298c2a5d4a813c5ad0a7e0c4447081529fff0e247efce83074d17b629f85cf0baa3b042f68d56951b0a6454683ff15453f7620183ff15413f6e1fe83fb14e13f5e20195f49f9747bc1714fbf87f20ffc5cb4fb58792302a7d9c24b05593ebe22c8d709f5b0a8c821437786ee018c1714f63a70e3d8a7d5c10702893e9630a9447085221427d0c6ed06bd3e6e2a58f189e5711647954f978ae6065a7c9c1a307cd3e462a282789f1f456445d469985ce0f9ca0486989f1b185415394472e925d427c5cdd30b9d3e26049958a9f0f5d2413c4f85970e0fec2018bfb00362ac27b5c3ff07f210045cc801b153509e613c802e9e4706143a542158dca1bb4375835f020605ac06382151e452c9e58f83f9164d3d9e05b80969ec70ab41a983329ec3322c31a4f57879a2c4a7a3c4571cd53cd62cb83c09e5b0ec40ce4f2b8c2a3af2794d3332b593b7630b9636835705645278e311b7a3b740d58efe9e4f38c477f81cb1e6d3c960b3835e9e47186c790c2ad002d3c76156969927cd3ae62098eb8833304bc0cc4f1b820e067278cc70d2eb93c5e04b83349e2b497c8648139137d0a2637682889e27116c97d97ec85131b94144469b937e186434d4d1d8c86115c68e4f11833a2bac0cd428987820efc14496f087df5d3c22d83ef0c76186c47049e18c322782787c40102521db2786d0bb2c6d3c2ea4083ba93e72c7c1e589f29e1314fc2d54d13acc2344a77cd4cd0a0e3b3a77acc4307922d9a5aacb55079230c2779c23103624faa778c5472db9096e12d86a89ddf414c0cf4a1b94360ffc1fc8b029da70e0c92f91d307793b3e2a094ca9d8b151c2f695a29d87293c1e581c894372c3c1fd8b00863702d418d41658e160ef41df82ab02ca501a0b8ca1b079a05c44f84a1bb032286a760c5410de13afe15497f29d7b26cc6f34ebb81b24a221adc35b0d8d3ae60af83ba9d6f2964a354eb58dde0ec42d54eb3818a0efa757c3c1070605ac08183a69d5b26cc2b3856508aa2382755c6210dd6187c470856693370e2c4cd83f09d4f0a341994ea3a47a137274ac6eb0b2e5cda745c13d00b53a1e2a0920a9d0b04140e14df987161034ad4960c8be735f42f981671bf13a0e09c802e9d030dec20e43e988220aac1aa841c86af1c2c1538e7f09e50d56385835506ae0fa273fc38f2ead34de0da8d3694a329441e58c309cef04dc6f24e7582b600ba739c25f022e0e82738c7e52df139be150827705bd39ae6ad8de09487208492f45d7a19a0e141d282772eda15d47358a430bae187409c81311ccd39ae2ba96589cd315245214e67870a) (ReplayFast.packedGroup 6 0xa04008816d072a432484b8185214a0eea176d25f00b202a483082d715d6107420295528153497c17685af10ea0d2c6df828704761cbc719816d219204c40c18c7d015222541dd86c32706451a054c415214a3f0c7cf831501510d2e14282871c12067c13f816d072a36fc79c8c7d20220f5c20e8fd5012a0d540fb8e3327061b0c7be901d05760d2c277872687af42941d983d698fb14a49c58d1c90eb21d4176828518fa1a2a43ac2ed04fe0164142868b0b5e38240d083a30cc2067c31b870b06a61074b04979886a70a14345870b04fe18dc0d083a32d4e37dc70486610c720a1c0b680951b1e384c0ed835306fa02c418d8dd50f9a36f48078e311fd23c9c8e84795858a1e5443a42ed82da01641ca80f305da08ec2d78853055e0a0439783a724061cea429c5af1b7e106c7e182c310a632760b6839523a6533c84b48539f8605b418780a88e73036c19f836d0f561ce48b294408153036c161839521920f3c0c187bf0f863b7c3d5914101520db2183d4e31c750bb602c80f302da0e5417685af033e396c15782c706e60c1c84b47379b3232742448f9485db16bc02c80f302da0e546df82ed299e474c1ebcf9f1efa0aec90242ed80b203cc6df8e090342067c0b6839504f60bb420e8fc3058658242068411061a425a176c30f00b203cc6df83a302da02541948e331f3e0bb42308463247a363421484c1201638ec385869129c64a1480e42ed9c6636fc7668feb0e6e1d0c93a88532022130429440f38d06167c3464059a4be016417685b51bb60f5c0258285075201acb868e0b141603cc51343d785da16d402c83d7224241840789333228d0f5e17683d71bb616d402c8e0a9bb70e0c66f43d79bea28da176c2ed050a01642d783d710ef2bac0349061017203c420e97c1228d0f5e2d782ed04fe0a1402c804b02da0e541eb821d04761cbc20d8ddb26ae31f47d9969901960f4c39595a109061f0471a8dc129c61cec43b4ddb96a22a1c59e8b0d16d61bdc201959498fb106444ad0c90306376a1ebc04b02da0e540cf83d7083a4294b049357212d0f5e704827f050a05b41ca809507a61f0439d83550e564e0c3618e351efe3cec6e08031057652ea1aac04b0e160d544af837d2666539a176c16d072a0bb415783d70f821cec3df87ab050201642d78c7d04761cbc7b9908b20c24334b8688949ee716bc157816d074d31f62d7816d072a0bb415783d70f7e1eac140805918fa45bc830841d214a22527b4d0c907061c2c0c283c0912b38cc7cf88951f8531f62d782ed00b2067c63e8e5bac120b8263ec5af02da0e5417682af07ae1f0439d8059012a0e9e6df80d11c650bb602c83a7046608ec57585af1b7e0bb47e182c316a22d6c59e8c7d16dd0bb620a82ed25563f547cf905d1e025a5c72d8c5b18d631f463a43a780b23da41d38f72868b32446588cad068a321a7b9c0591edf16bc39586c320393da60349061017203c420e97c10b5e451a1d3c0591ed210742d783a71b7e3f0c08b82c316a22cf489b8b6e9ed3016404a816d072a0e0c38583d3247a1f0439d8ecd8b5e3fac7198dbf301e21dc808941f1d5f13fc0d64059a4be3b3414282cb0d0601641abc3830e160ef420983569beb44e4525435787061c2c75740599d9a0a1434182811bea0b5c13b82d5055e0e540b683d70b5e1f0439d8f6f1ed2087411d872f1ee601642308027085a0d5a02cc0590cba076a7b9cc9b15962ebc7eb8ca69ed306841d18f690e1649ac7b94f6f9d9a0b542d782d705020a1434182770a523ca47b495a1017e13fc844861f0e1617e27b4c1a1033e10741d183b71b9e48f401a4ecda4be1a34766868b002243241c196a700ca1d2a766d25f1d9a1a3431c868b0b5e3da413f86391edd3dce08b83a3026219840ed8c9b159632445d7853508061db2330c6610bf749c483f85fa9edf185486483830e165a9c08b81310a6637dcb06895f03b62b2c6488ca518b5257e1c1895f24e241fa7b4c529050e09fc6e780349d9b1a2c3468e1b8c2a450a709c3830e16364620b83bc9b1f1a341439257019606b23abc7571b3136366d1842b04fe11823abc2bb0eae3e0c3488f729aa30aec7c14d4f9b2236342438d8e874f0e9c1d781968187030c246848b1ed1030e0618f6e806700cc01880029a9b35346a884871a9d3676b6c8b309b37366c2438d9c9b6b12342448ecc80b3452c70980d100b200dc70d4d999b6a36643488dc4a29736dc6d086cf1b813fc6290884c9f2b40147f886911f2943f622a90fca29314a49c58fdb0aca159c22a81391485451e80e8fc30d9e4042376c6ed0875426e376861f2135450e8648d7d0e16041a89cca5718fa29aa17fca3313fa0bfc5185137889258049ff513594ae34141118ae4a0cb0b9c5e1484d909a1b5a678d7df2ff1337e83283a68cd719ac1e0476f99da337c5a78cf519e217843b7513388a61db467c4ca587fa1db264ccc99191e4c1c6524bb588922ed4aad512fa11a5682594ca8507fa2ca2896d24d075544ae37b8865107a112431686dd271144a629091ca868b18241a251259bba356ca0144bf9ab2116cb8e93a51bca60d439780b901d612fc859511b8a8243e421585d4a22f0e2c44e8d5aa22b4cdc889c6e31bcd0d464e5893d06a20152713c4a9036a00ba261c4c30992389a888c70122fd44366ac949125ba))) (q (ReplayFast.packedGroup 6 0x841428281007209dc15f84370dbe192426a86831129192651989d9146241ec4fe42bf88c6118421594b70056188c355835d057d10de01c83a908e210dc26a81da88e341d49ae84710d49135605485b4886f008414283a92fa602a42d886832ec10ea6054838580720b5630e9142857f0c140a290cc815302a492f41798626368c8f440d389620332054c5af00420ea4010828104ee0a1401c82cb05aa058434180a921920e8c0c19618815310748a28dcf216e1aaa010c02100d60084054925f02da47ec5759061002201a4078831b0b5e01be80c90031c663f0c8088f7d1e7207e4276806f067e011c06940a98d16497c0608021a4be00840548179219a0514082841929ed05e605481790042238c01c823b04664334098818303220e1492a8d8d057e4b2c18080cd0d7e3ecc20683ba870b05e442980a981521c9c01040a9804245144718039219a04c43368179086e09fc92a89bf1b1a47a418080a9070910de01080392ffa4c6a007c00f0d4d0e16143925506fa363405c86a0839741d432e92ca82f3008439380210d1a09fc31b868b11c62b9c054d0cd070a5c843858df72c19012e6d594ab1b61008605480210b5e00e40bc81cb009609fc21b82bfa4aa185c8f488b320ea24c428484ad09aa073e83694e30f9a40620e5c0a902f2376c01085af04be36fc44a81cb05860aec7e18f7d082a4e0cba29142839727dc4f389d313e20ff455c4179815200e4864813102f2012c13f92551b1a47a4965835d060905e601080a910a5008605480390b5e0afc6ed815902f2012c13f861724aa008420e906b216e47a44599075132e24c4284805d09aa028c3244021815200e492a843d0c2e4d6cb8991e906fa41d407b94e313fa27645168a2b080600820bcc5af057e376c0ac80a91b7e3ce40e5841d1f86101483582c31e0227bc4f689eb02f24c1a0e5cedf03ea0254719803103960d646be41cb861e1d1c0e581cf1e02396474c42bf8b5e02a401c81a11c12067c08b83a3057e1074b048405076e4d5c6ce872f3072012c68e92e309911cbe1d1923d193a5d8413d895e857f16bc70480a900724d6c15f98390c2e347443a42bfa6b60684704872f23a60a2c0168625057e5c4c007865a8e5f4d6c13d83710e5e21de32d905b001e188c83f472f87464924397911490eb26148f4465b8d4e1aa403e866c857f1c2c42840a990ea16bc346828704fe00e40b0868b083602a46ed82bf0d4e10de1768304857f197c32d80f31f562c0c72189f72c2e27aa054c8750b5e1a3431c828704fe00e4c1c868b08362b9c8648117074602a421b903d07ba03cc29482be886f47a4459843722c121d643a80390d1605848a14875807221d420e868d0d1609fc14384111b9e0c148f4487580724d6c346868b23d209fc6e7472f8c3a49244e484370d550afe0ed83aa85730afca2c8d8505723d2215fcf65057e3d02324ca4f29c63c9c4ec44c9a0ee1bc46f8861905150eae5988b2f15c22cf2041c96f12b2252448588d101062582069c0d322150d4e26483158c92320a079c0f3056e0aec6d040f39b260b0c7b24059a6ba10ea01cc0f3007201646ed85b511890166079806b00730c54840805906a603cc2d7872f00720eaa3b7c3752bf50c56079835306291cbe43b925e86a703cc1a982d724bd0d4e92f80f30d1603060088f6880a3014406040f386a61cbc6ed805901e616c444a8edf146a29545318a6f0e021484856859f202215dc27794c31ff91cbe92f85af06a603cc1d4c28102da0abc1ca90c9079e1f0439d83a70e5e449c04a8e5b0a55030e0618d4e81e7497c1a9828501e6097c02c8d331a2233e45da8cb286a70ea41a9912c875301641a985af0ede21d414383a9153a2254537911114a921d62d7876f04be01641a98875112b376c705487594de28d45248a690dfa26823b7c68d06a61a2c31b914286a72f041a9805921020eae54e83ab022e4b946888cf90a6a44ca1ebc47122f618ea1a9c35300b216bc864811702620f5c3b786c318fa384c80e917b29c653a21ebd0c90262045c02c838306a616bc5e0816d0e160f5c13f861518fa5a9c2fd85331bee538c8538ac9191e329462c43d787060e548e98ed307820f5c6df43538b5e2f04346868b0c6e09fc02c90c907061c2cb5385331bee429c54e8875112a0d4c20e4875a192045c3b6887519f12f0692f8bc10b5e0164143868d10a6068408b876e9c271b0c80e84ef29d11dbe361868d203a1cac37e870f10d6202ca7484ef087a156c3b74bc1850e09ec32285af0d1a214c0d083a31c1205b43858dcf12be48f46df8f391ffa402c5e08fea9beb12042b84d99a12211822f3c3fd0bcd21d62068a9d25c902a61d181310cc1016605485b500b221d46ed88c5a25a0abc1ca801105ae09dc140874f1e723b7c733830b02ea425a43ac0a900d60162277cfeb1b7e5d8424697d320210d2e22e8529021310a4a71405980b20d2c05485b521920e0c0a281092d4e13ba393d0c91cb258321aac48d2096404202cc0a91afa00ac23080a9069601642da835509df1b0c359901c86ab19142da8ddb1c163b7c86483831afa0d5c8a181090ce65d147fe9761080a23141c8434b80b202a407990e106950bb605b82ec8697016407980a91c361a2a176c0c7047902a605482ed24be0c5683080110b5e3df47e182b710ee) (q (ReplayFast.packedGroup 6 0xe1c76f82af07461eec3e087590e76448c1d381e31e01060e6df817f1c16060c79c438780de497c01080a906961184215842d0d3a08546cc96231c16644c91690190b9e293a1a5c909028243f2054c21500de008434e8357191242a4b56925f050a0a1c6d192e30a520d2c1c383a502b202a21d2cf6102d50e1e864802103be175426a435788c65ef490d814105ff26cc2b3421580de0854324863908ae4e741d24215804201bc10a863924bd08563468c5508c501be010869d05fe01bc86495010c76185410a406f80421a7417f838724be43241c19501050e09fc09a868b06ae198432f81db00de060c0b58c8b2c1101be3858dd9080a103420c895302b201bc51b43878042434c010852905fe13fc9ce991324be4324a808287026a24346c7868b02d613cc296864506ae0aac2378257003617bc20c970b02b2324c52784e71f8236f47fd8fe901b64a2217fc02121a619240108727070a071c86482ff09ca078c0f28dbf1fd63c0479c803702fe5e9a17fc0210c921c9c1c290c9026a0e0c26a8da505fe415c18a8e6f0a9a11c431184b5113e538421d42ff804231ec3248727070a0e1c6df90c9022e497c0e383ab05fe0b0c1e68fc3065e1612393c02121a6008463d864909fe5d84c898529219204d40b581c71b7e3fac76f80372f42382c79c8a37145628bc51681e5220a4b3a27fc52920ea13fc27186df811e14ba324c0210c921a7609d98088c931a3418a86828a5b12aca5b84e3011e39321c3c52912b50e167f59011091a36fa1aacc870a3e329a17fd0c9022e474c6df8f7d05760eaa15fcfeb2ec20d546df40a9a022028e514851f145d01beaa98a348043008422980a9224201ac0588fdb0b6e159c09c806f005a0e1c334406f8042114c054912101623ffc0108453015201ac890837b01da02c47ed85b70aca116405a8567027205ac05c841d014603c48f7925f057e004403782d59e7205d476f40a9a4be0bfc16a8021050a09dc05483852f7902a616a864900420bfc13b852d0d3a0b8405484531ffe188c01590c90706201c6f583b5083a4234350452d80fa10ac7ff42ffa4be192416a80a90042114c12f82770d3a1b7c17f807d1fb65a4a17fc2e105264954393802700ee02c405f848109c614b42b882fe8e4f432409c8fdb1ffe19b421d8e8d0d491b7e16a86491a921a7616a8373058e09dc054802108a643241ab81390d3a4d6c43b469dac1a103478546498c92497a343ca4f201d198e290851d1475192616a802108a60a1415f42d585aa497a1edd07526ba4b2a16ac0a90042114c864864905aa158c33183db3072116478a43dba3a64a7c14594cf06ae0f6c312917b09aa1aac82694e28cc700842b18139050e09ec1a98da30a525ef422f8dbf0cda10a4a3f809f1d9e135216ac0210152192422992550cc6474c1ab84530b6e0b52331c383219202a4010845304f6088416a861d2492201c75e464987061a34345869d2d4d130e25780cc8183359c6da80c0874705dc1e74315854e0d5a17fc965261e25a215fc68d057e1a0a054c0a924bd0306a458d6881530084060831501520a148a4868305aa36fc238917b28fd02a618a802108a6030405483950d160b548bd82ff04fe3c4c22c85291ffe538c1acc8d711c6020a17fc68b06b211c4a6791d31b7e3df4a7182bb322605ac261428185fe28d2060c02101820a046a480c10042114c15fc2cb06ad0a0622982c706ad03060108453062a02a4060864904fe18e422c845b057e3ffc05f88d711c611f4a718082818302a434386150c760c54054868704fe008414083a308a603041ab861525f2199433181db0de226cc4718d5901051a1e01084530c93474c1ab45b5816202f41be40a98152497a2b4c2ed0839130e7059096815302a413d82870042114c86b8687062a0b548bd847129c60e1429444718d860ea6a74901c870b11549ce8ffe85ab4be427784d4815302a4010827b00fa3ffc21589b3062a1592054c0a90042432413d828707460b541a9c455273a3a0a15fc52929863ca415f432191e222b41e68972815302a413d802101820c54190807711210c86143845321ae1a3414083a304f60cd403d8e83213626cc21d8667228d0c56010822188a616da060c02108a614a4bb185b7112102a613d802106e20de404a80a90182088486482870746138416ac70b20910886294822129860afe22a939d1a963f7a060c02108a616dc04a84e30a520302140d6fb0ad10306010845321920e0c385880702723a0c83f85fb0176076ca03823d02b222b2054c2870042114c86b868c807323bc2908cbe8043497c05480210072004416b828504ee0a048b780c122420afc05b80b901e216d4272831520ea0b543658f7d1c6640447f58ffd06a6407218ac0a90042030489080f1050245bc01c828504ee0afc27282d70b6a02e405b8011064211c43658f7d20223fac7fe901d09860c52190c385018302a4010828122de0a1416b9061007216bc06083a908c60c8403e9089096a13563e685ef20310c862948fc31c6640447f584c3173e321c37e832122fd0ea603183a909c210de03e84ab2111030683085af05ae0a1406084370a52118c8088feb090e3ff49ae9146886f0b5c14285af00c60ea46c090111fd6137c24390751ff90ea629780bf0a0652dc84440a9815244b405483a904be) (ReplayFast.packedGroup 6 0x40143678fb08107020c44384870fbe53a409c91551f463e0c7e48e3905d2232a041cf6d1fc20d347f7407da02e3de4803834d1fed00c692f80210e1a00c44ee90d30706020c9618287247a030403e80b1017e5744297868d08de0422060c38300421c3401889dd24be020c143923d04f6432409a90d3048e3784af7827e810700c4864813500422774869925f0106540434d80bd017e60e436480b1017e14bc2da870d070616e48a386370c721a2cb71832103b6199479a4083804200c44ee90d30706497c0418025051601dc03e870d247a02c405f852f09be009c2dc810903b6030438682cb241a0f02084c97312b2259418e895c81070e0c010870d0062277491e90c9026a434c92f82811da613248e994cf08221bac1e0859701065cdc007810885030e0c010870d0062277491e90c9026a497c869905710421fec13fd2710c46042209cccab22ae32ba084c6c30b72020cbb083a8818304241c240838d1a1a0c7349056809714843014031a4be09fc143827b00624b0c010870d07064324025939d0aea020c56c8cdf06bd020e1c195ef0e1a0c6406084d480a349241ab404ba4be09fc14392c30d1a09ec018825f00421c341c190c908a614fca01813906a65d8c1ac85652136014402586c306be57fc897919b09c6020c95b80951106101420696f126ae0d1439b8280868b2c9459e8a77166a195c599428196522db455c8b7484ff0084864925f006209fc1c4870d07062b641ca834519be0a047d543958a7e04e483b84c91ab20a2a1c4c27f00421c341c1925f0062540413b8389247a0e54bb1870d247a3784aff8034872b008438683832a0248f48648035273a4b3421b84d4871309fca80925f04ee00841c190c90062500c09c83592bfe189c22a803486b34e7433643458706474c178905484ff0e0c92f803100420d149ce827e868b0e0c92f8021068a474c145868d2c323a543e94345a4be097c1c180211042175c153802300ee01f405880bf05e214bc6be84df042a10f42cf89c320fa0b1e3bd864b15810a062dc89e084971bf446e4157874e06b20a2c511019904c6c46848a80a3008402892cd02723474098847f285a49a405c827b18a104c622a909108ea137427180910a5d014623c909b0712247a025d0771bd61bc46f8843909b900c6010870d0706432492f8529006249c4025805102622b64b7685b91f56337c8374131804214a492f90c90062012c02883830e1a49c406092ed05e204c4202840d049619cc01785470b06051433283a2828b25cc4a488d112c6195c4b040c187063eac66f866a80a30e0c38692710a7e500c09c90771be21f54a16807b00fa5ef434682150ce6199cb0c858f070a23c43ab896e80970e0c010870d24e2432492f9501258609dc2c2942d2dda008c09c854b240210d4be44031a192497c010803100962b6402885290062497c010804b15b2432434583ab0e1a0e0c29f9403027241dc060869b050e60e41ac40c1a4be008456c870d0706030417682ad08320ef2060d25f0516432409c868b00421c341c18083081a216c83587af082e13ac9ab866d16662cb459a8bc51675020ec7983bc809700c4010870d0706432492f85292bde051422992ed05e204c4935840d049600bc025857112e6252446883fd25c9012e1c180212bde497c8648031028a0bc41258131005e02c403b907f05264bb4206906b0822104c386845324d6058c0b6825f0a5215bc1ca868d0cb20a1cc1c940106fa020c2fa8419018237340ab876122621f0c3bf83cf07a60a041638d770f2a012c06f98aa858f0b0c11042819f520b0c6bd8d771a9a48bc6b9414580a20e0caf785292806387c87a821521361a3486a83ab12c225bc4ac8bc512c500c6864811700421c341c185292a024b0c2c286830062114c976926b080a10342b883452b560e92018d5010b0a1a0c8648021006201460a2802309a900c629490c907564b0c04d83830042500c09c8051211a0bb43658031016202ec11e4031855e00842b78a430cda107ca748e39200a405c0188dc480a3432409c852907564b0c92f82772a0200843868587058e582420e8f09081a42dc91d865b00a20a022c3c38300421c341de841705c11616961950124be097c1c190c900420a9cb18882105e2586403e8cdf1d9e0854041859f13a2270c810857c886b16e42c6843515cd14b64268ca689e713cc2d543ab8ae20eaca7144ffa4921b22279c1870b4113ae03d80b11e2d13562dc85f289171c24371867e890716e43d140318062164a084c10908c111be23785b90709111e2c3844688df14fc27543ab8ac65dca1d3c0cb01720df21d2cabd25c90e8ea71921d07090e1e57c8d1f18ea1dd467943578c3a0d2a13fc27f0c2a0d2eaba8e69005d0c56966926125950a16a1186a0844312342458fa6842b187448f41418e1233c42d5413b88f61442054c68b0c7901be290851d168100860378021219204ec09a8141209e02a48f784e509c2363492f40a9815201bc010813b026a422c035904f23de448405880b501720dec82b841d005a07ac18d925f05ae0a141ab840d062a4394241889f008a11c2037c06f015308842d7406f804201bc054821508ae4e744864215804201bc054834b0d3a0854230802b085a10ac8648183070e5204c4485d5149e40621c3c215004243240c18dbf072a)))) (q (q (ReplayFast.packedGroup 6 0x33320d4d7130342067411998e301f3393425986a481e70c4c19c84c7132e107426492ca81c70c4c85496ad0c2e4ac4345870b01c65c4c1d3837d01e61b04a11840d2a16197c96540f38b9a5c44a0986aa81c74ac401080e30d161c2c189843d0c2e03cc360838b081a1bc49bd8533035103ce95880e30d160c4c85496ad0c2e173407c80f30b7103e607192b10c2e008434585cd1de60c4c85496ad307203e403589fd04723934459903d0572286c97240f9a562185c2e680f391364dea071c31321525ab430b92b1004226b404d8bd10e1614a407985cd01c65c4c1be84172e2202d445981bd0d5e197caf094c70ba103ce85486170d820e2cb0686f1206606fa071c6170626038c2d785b9280219f439e40e3a562185c2e6868f145201ac07c82ed060a22cc700865f2f0603cc73c8e8f1cbe39b4071879681f360e431a841d01f242dc72688b294534ac430b85cd0e1660e433e89fd047601a4726819d0d4a5b944a98163096611f24fec41d113742dc0bc45cd8e160e2c206960d2a161bc432f85cd0d491dee38696ab25d50ac658a92cf10d6202ca53855b05621dea360c6170d165ab444d86bf0d82508c18286aa93e3286c41949eb810a27ac1fc8c6093db0c34b56967c93cf4f444ee845913ce0be41998417101127ae269851f2ca9279e6b8802f0ac6411a358c9e707f20ffcb838f6b17361ac45c749e7810a02ac4eb86b11f0926fe435880b2e4a22b44df49e188b235c401785630366566a4e2d2c50c2e0c4c85496ad050e032c6d189c493bb1904879978693b73bc4ab281350dc2372c17b833293b32e6c1fc917e93af2dec1fd8bee815702ac5c148ad90e21cc443587fd1159234653c8a77088623420e9c873106221ac40587fd0ab607440e989d518325a9430249d58a3a134a4e9cb8108062aaa495c92b15512726553932117e126fe60994a7182d26a64a18bec9343100497249958686037c0fc87a692d30f2453892e48a3b1474b528c089217242c459496585d643524b1c959155925864b0840107fe2a424b0cb7d08062a9a4afc949154925764ae840107fe27524aec9f90806275a4adca9707fe2ab24acc40312b5241604284012d160212481c869205621c4398840308022414481895892b710045c1495997aa02124a4c40308022dea424cda30d410a665b1884905322b12486cd570101242e9be97232e22107213fce2f028600a418290b704fd24265678acd204a2b42478c4ad28d2027c350850f01922652477c2fd081d238e8c880d091bb025c213865a91a329f4a538a7a919712b4a3486a1084e140c62848ad909259cc24b88ac8cbb19742d492ca918b023445cce4d0cb522b635792ca8f635dac7b3830c856b1ad415a420384061ec244dc8b325960c140659422912b0bec20747698e021da2441cddd1ba921d61548e70878b0f14108811490a716b4974484d8c3a60c2410c5af0d163f0a403ce211c8d1fee29095468fbf36fc9a18e328fab2a0453d831d14f11f0e632831d18b91ebe0e5868c8e272d3c5b68b4516e22d6422687128f4714e49e347959136441c4ed44bfa5ee12fa3bdca4d215629023baccef089a332a3b0c6b315ed08867d482211b35078e6e984a90baa173caec81e3245a13823abcbc322562f9234fc69f0c811d3628e8fdc872f0e241cb4737850e032c142472f85420a8c1434727872a00ba384c5210a3a2b42376cbeb175a2f92331c4b70d55028e33180a28d3f46c46f9469d8e1e21ac41c863320724c4ca6e469b8e1e21ac405883920724c4c6868cd1014a33d2339c74d077519ae78583f08cd3101487843959ba60e520d5c5ef0355199e1a191028cc3009c230976287bb19b41ee802e8cb7196c03d866d192a00ba32cc6831bfd192e36c834c8c93182432746478a1e1a8231bd6572fe1189e494855b089a331a301d2cd256e5bb49aa9328849335dc124848d18fd097630b825d02f117cea0584ad0d41175e2ec86af0fc516d696692090d49168e72686a48b433b2c6b784891da1167e3598a6e8b1b28ac4d48a30848f18941234587816e33622c2d5e909c5160e82784e4848f19b4123807b0cb515c6938907f1a2d1356acd84d50b4515a635a8a6c89ab026405a90e489931014bca44c3836e153425a85d488df0394ba6445399f2419463444398d6655fa139c1e30ba909b637786ec800f09b40038272886f21942f49389107a4fb221ac62307bb0f7409c4427816e02e436542478d8619b434f80bd048d0eae072819503dd01160ed82d700890ea625a9170872b12d421d40e981d20cca1c4c389072a33ca1d2c52111710e562218449199d0e26222844919750d568108354870b157c140961b095e54821c1ca6d22ae29aa1a9cd2d0bc2343a1a6c6f52bd90d1623f9261259a032c12d43218c460a1a140c02b05010c66b26876c85e334bc2f08d1085d322746d2802e85174c7c00f4287860a003a140c4b52c3509fe1b9856884f71c0c3234277b08e3782123c6230cb641fc365413989561aaa040c0810ba104d6259928282133bc426187ee8183106c0f54083884e347a03eccd7203d00c6251843a804300c4010856f24be43241c1870d04be4184008908b083a0bc41e08405081a47bc0359121213e413c0b382af2a024b0c13b80b10172033c3348deb216e3784410921524e2505c311807d0106) (q (ReplayFast.packedGroup 6 0x1c2c0f781eb2146117403c90e51b46374c1d684290b9e5f7c33f43b981ce185401c83b906660ce432089c7012e1a1c22c8d5b0d5654dc38580b9266619fc48f847c8d570be475e4687ad5a11743d8842d2bed13464b289388773039c115c021007208ac184d2e504e32a84138840115150b3e34097ce85330e343c24259869600bc37784790b5508b638590f7216a0c2c184903f171a096406594533002165c61a422b8e160e2c206931b2c1a42d4c0a980081cf00e401080e7045608b419989e7067201eca9b807f13ba10f414c868b05b647bc33e813d26f608dc37e81e9080a5c043879735005221ac87287fd21e20e442ec85cf092e4b9426891b907f2554214cd5370c7a5cccb808016845b00e41dc822b807208ac19c94d306660a64a9b822c85330b3c19c422b807208ac010821684571034488822b0e1a0a6232ec53f0b5a1c340b18ba48bd745eca71440f8a7e4b841758f190285039e01c80e7081e0ccc82083390d1617ac9bd841d23de078416d960d2a6d17ae208840d13d9103e01c80e70773008400d86f3259e21ac43887310d6220ca1d5c19307550d761e58b1081cf00e407383330672534c15a82db2a6e0b3e20684c708390ad6345974684bb1034b8040e781ce00e4010825d042e0a661c5840d263642d4335827f809e0b6a12ec0e70b5e00e411585290d16208431e92e31eb2404404d86e5171a0af40378e01160908ae20689110dca02a2073c03901ce08ac19983392a6e534c116c2db0d165ccc3d8422b807200840738217a5ca23e455e893f0a424d220e9d6d12fc90576144863c81cf0e2c206960d269e0ce496d841d01ce05720c4d5372e020ef2071c2db2c12065a027c189083900e601c92b10626013c962861708b260e46ad94030f5e3af4a2986af1bce0aa433495e08073038c30b804f06261164c1c8d5b28064ac45e8828503a6032c05c80c906ea0b3c007809902f200e4aa180c0807300e497286b51579074e5e880e30c2e013c18984593072356ca0186fd0e1e21a481581d3042e22547d785b726f610141158718842f185c18982850196003c06480b9042e550c39790c719b1085ec1c830313c1074e30b804f06261164c1c8d5b28062f440718285017210f401080972b96085c0e9422b856a1c6a10bc49725961abc01c41d38dfa1c3c435881d0ffa4b9414c8949121100e637e870f10e21cc4a6287cd0da208b401c4179881a0c0c54c83ba81c7185c027831308b260e46ad9403256200842a080e32d4e05e40e9822b1de61cbc10b808106f6105c20d81b501325aec1e1422b8a82185c22c98391ab6500c39f82fb005e3ebc09b81b523aa16da10bc021256260e41898617009e11646ad80e30a825a9c0bc81d31d821bec38788710fda21ac3e39403087a1bcc779872f01020b6c0da805301ca0974172962b0786101410b92290796288c4568a24842f20cc49f89d72c7202aa0e9cec10a82500c10b971306ea0b3c00781d31d7209fa10bc2172b96534c26382db076a107210bc72f05b6074c05a867d2241074e040927f037a0eec0148411050d05e6189804f08b260e46ad85412d4e2f4207cc2172999013e189804f21525ab4962843d0c2e4ac407c8179050a02e406481d306ea0b3c39b8099071610341e183bd046e436c37d81ef0e1e045c43588691b46202c81592cb0ab61abc75b41d3809e185c07c92c5062605e414280c9017216d429490a90042074cae5899708ba4b2c21686af22e252349f190f1080a4decae6912102d6390c32e41d38626013c96280f90c2e05e414280b9038e14a4b5682af087a008439b8099081a4dec2dc92cf137e0f2c0518fb91f9a38a4bf48f5082f360e418990a92d5a4b1430b81792b96265c32d8647113d05e640689c481f30c4c02792c52d5a10f49588021135a03e40bc9267059e0dd430b9713055e60e4143838b081a500433583bb0b5e1bf40d098e30e1e12cc438886925961cc481586af03a60c8c45d8acd27922b0a0e9c70f22fe258420081d281f34b1430b831301f2572c04b80b9050903e618990a92d5a185c1428737019203e20bcc313009e42a4b5692c502f22374ae541798626013c85496ad256208ac16881790cb60d74182840d255908ae02783130c2e4b1411585af004226b4b56843d05b60a8c1dc86fd050e5834a408e4312ba45fa1dcc19d1e5a0ee437886fd0a661c3c435880b0aae25848bf422b8b6a42a4b5685472bfa17ac42441a9a63658349c395a7077503e60df960c81c7103498d83031afd013e189861730724ac401096ad2152038c880868b009e543c07c81a9081e0cac20d822a8cbb028c343422b8cba42a4b569839045616bc2dc8163032e15d46d1948d25965944a07865f2c1d08ae854822b0b9b051c0f7422b833e071406041a9aaca276c20d85af0352051c5ae81ef036223120d4c19f02be22e207cd565062660e419c899725963934079c2310c69013e958802101c60c4c88090a9087a185cc1c89ad306e03cc1bc8097066e013c0e1841b2ae637bc0d08b15259e21ac4df880b07922342027c379012e26b4345830f215210f407c81a90b5e16e40b1804e83535c4c294868b03521734846905923b2390c1dd80a30cbe08aa2e6c2b924fe2c5496788731022155c299961b0ba212cc10b8dd0857314a46aa80a31bc63b5a07cc41301f2) (ReplayFast.packedGroup 6 0x497c9728349126641c44a4840113d60e6cc1b851f0afa2a124a4d25f20e224cc53983fd161e4c6cc1b893585ca0214b6395c11ca924ce58d840114fd2486469885891cb0f2450748d598320f245a048d38c1220ec42295b72625233eb0790e3055923265b483c91889231e1e58a3c89a7099c1a643498692008405492e509a6306c2008ad290032bbc2008c4289a70d2401080a925ca1e441ba830f055e4b3c43888690e6240ac2698935155e24cc5ea83fd12920212269c9d9080260dc4b2442398325afc4ea4349a5ca0abc967887110d21cc4815834907f210041ff83230846134c46a88d3156e2f54c1b8ad689a710041ff842307f20abc40092cf10e620c4434902b10e21cc443587fd0dfa395495386b909322d84b3988e509a520061ba92cf10e620c4434902b10e21cc443587fd0dfa0abca5992a70d7212645b09673119e134e390866688474b3c439883110d240ac43887310dfa0abc46388c9151e1ae4883849916c259cc112872123010d269678869205621c4398886b25ca008415786f30692257c490892313da0c3c5ea983701090d269678873106221a481588710e6221ac3fe86fd25ca008415786f310020c3c1ba83490d1e52ccae588f913ea01fc24c951116c2147c35c86bb2542134c06f85dd06da108c25087f30f5120069678873106221c43f6886b0ffa20e401082af1446247c54647958e62200441e844526964fdc67686070f29272637e92cf139221c4a8788fd01092726379870f10d62724b1989ec94731abc42646a79c9a1a9a51ac4492761163651c858c94630a9c1cc959d311128ae5bf8403155128a64ec95268ed7243c97c8143087a1dac083475d8ace1d742b240abae0e02aa084c02702110a062a082808c4700ac7cd4621a18640c214cc621053104e631181388623150c18845f98bf21a320b2c38f02c922ae2af8e1486c704dc1b142898c2a0a2244fc0212415171e1fe85c6841f0784107453da78a227a1f6c3ed115507ee0fd853c87c71c141f1475f8ebe084227ac70109e918fe31f9474944b38644874a2392b20c8a4fed2492ca2372a4fac86b10e244644f6caa526422fba4f5c40107f229d24f0cb7b063a2df24eec1370cd9276620083f915750fce30e8ebd00564a3c6d184b11bca033441f863485fb105c17e841b06e235ac1f9832b0d4e5ffc79043f3ac5607ac0f781050cda196c35281c504810bf617e88df07e64acc2848e10938b4e1c34297d0937f4e1c62b49998426372a4cbd34b305e300a4b6c4cd18450d2641c808527fa182c42586b3069125965778e5515ed2526a598bf8923f3134247451b983a113461344cb947a2b4cb4f8cc0891f59b428d8445269617742f084cb237a123a488c5411de606dc040490992c24fbc5464903963a0ffc58548dd82c6423c97743138e161854c1c83131e560e3475f48d191ae150497c88b98fa63caa456c8d70a82379a44dc5092bcd226605c93331869225648a80849093356c86d47c79b463e2a3d8c70d02ce152c5d24797871606cc097815b205e04523cad3c916c61e1635797b28ef71c0437f89988e7b60e41898edd042d1cde97c893911c216da384c6eb1f411bc6b0790e3295d1b96042840115e62bec4b68ad68d5722643ca469f84e220ca19bc9f50109085e22c9124837f19f409e82371bbe07a209dc13d046e6034b1540e78a82243476040a9837e039c01c813b042e0dd41bc89e70c8601a422c80a90d3e0cdc03b832b1ab61aac0148d710b6e059c87a868b02b91aae6ee802f0c7a0a64345433786ea0dc419b86ab0d1656ca34fc13d046e390486240a98c86116444588d70a8237746f380a88bab235c0849124849f15040f585d5053e533209dc0e706ca00e4010821706ea190c21e96ad02765dac03f824e857308dc1dc424fa5ca4b3c43587fd1a3627aa09dc1bf0072039c10b83750c8642a4294838b081a0fd4b0681af101a372c12782b90c2a1c2ca3d869f2a161dec32f813a85730dd432196ad1ec61a2c00b863c842f06fc01c80e706ca0084972801b1a361bf404283ff13b106fe0738039037e085c1bc809705721aae19b807b0c2a190438584590d56356ca9b8d908573085c0df86150c82039c1bc8097066e00540348371061e1c2c01c8021135a5ab4186838b081a583415a85b908360ae44cd94012b4d0ad620d83b88457041c0a44217845606fe0738039037e0dd41bc83710d16025c31e9733066e1b94186807b021637720dfc039037e0ad4010821709730e2c206891108fa1b94a01447d8716103498d90b50cd50c2e46b893b1bd106fe010803901ce0ad410b83650716103498d960d12224b6c95f90b50df600a40168eb90e1e06fc18583a7055e4b944388731151a240c38486d6861717dc25c92b6856b039c185837505690c2e010830b06110ee60d08e49032d0c2e073803926365c1495f40e78072039c30a83b906160ccc32089c708fa279c22c95371ab61c2c76097f30d8319f409e82371cfe5b9a23ec70b2d5a117421684292bee54dcbeb867e8617039c167864301ce00e41dc830b0036008423e86b1920e4b9223ec6151e5608b414c430b81ce51cc07380390772185401096ad00360c2c167847d047208dc04c85b91c021a1e9728a1b079a0f244fc447d8e1618d420e847d01324ccc22e842d08525fe223ed0a92d5a))) (q (ReplayFast.packedGroup 6 0x2aba18ec045004219842db86290d0619142c683cb259e248418e886b10e221cc601879510721ff43f68831091d1636294862908c616340518fe28cc3066c1ba80f3008a16dc31486830e160a9cb188aaf1c1a101409f97910e9640c422f84292f2d01160cd8629008a024c16c837526f608dcc1f95cb0cc216bc206931903d609d40cc879dae161b060f1802e85b30b6416b89ca808b066c010862906ea03cc9bd85290d061044206870b054e39fc3608463008a559416d83330b1201543a581850b5e1bd4967886b107220cc3ce839b073a397a3cec921132e0212022c5af080a18a4341823706ea097c13a82d73012067c08b83af0bf60114967886b1072391c64c879d0b111b06341870b26f610342088237027a08d486293910d821624b9a893908be1b8c3e9805508521f1c199988d0bf108d609e823483370084314837503361a0c38582a72c62383c12f84c9955e2adc264884c955f0a9c385841d073256747744a41854e383c2db939d06221c2c54882a7137226cc6ad959d0ace5864209813e8b134924726884c8aa3554ca4b419b86ea18a45578ac32c622904330819b157658c41ba867d054e1c2c73f81bd21be0ccc13f8ccd2e0200b4230937d0aa2162496c419b8b5e0a9c3858e7f0cfa0084426819b1c9a08ec564c1490771290655783750cfa2b0c38582a71cfe4e74562963100422904a4b92e49577008455d4ac5909a393486f8aa913712b0e3148682955f0d2416586290d0658c40108aaf157b0d2455dc25f156f2ae45209496955f1c2c1ba867d249221343578e4d047619a4740420b9e52567c26f419b854e1c2c73f802100c639340a4815f0336082c1dd4aad854e356cb0c4aab8a822274889405988aa52dc2558058955304e422a84ab154f0cb4271464f80424b3c435864f1546253c159851a8c9f20e43274a4780424b3c439883110d240ac438873110d6202c41c82af0c9e02940058a971839193e1e592e507360e74989864f148d2a96ad5895f92be30723e1c6fd0e1e21a4815886b10721bd48bf88f707361f0c8bb8c7095470acc6134aa18dfa1c3c439883110d240ac435884b10164b9454e83fd0bfe097c19982e52cfe0214a878a9711f12a761cd8a988bff31146198c27156217842ff931087fb1c3c435883926265ddc81c8ab107fa0214a878bfa9533202c41c93130c5e5ddc36e8401073a156456e4a97ad720aca54ac3750cda572cab28333087607942588635199a1072198c07b06612a46014838d05425be2372c8390dea4c4c43186e52a1e2764a8888f8951f202422a84ab09b92a2e049972d26312a16726800895030a3c12692108987130c21a4a7f849a0a3a323c6470d4929f613a8e77137129ee36e8607196e0fb465a453daaf614f253ccb4b169228d459f4a4d81262934b974887862235c23f8c25f04ea379421e86328c9f1bf4967917f276621ac1cd87f08c9b218cb43834c85674b3c4388731108221ac41c86fd0c124c4c3c795152b561ad4327864d056645344434a758196129c531825a94e74b3c43887310bae51a420286af27ae1072538c1ef03d604bcb854a63894e140e28184dc903f1acc40f92ce94ab57548724a4f9de2502c71145a3a1ca07ac85c84d90b45293611c823106ea4f6417b80cd094e5744b118dc9296e1182050d7670142567cb11481f90d620e49fe843d10e21cc442590fb103e1b4245ac46127d1174e2fa9171305106de25694692a3206dc2e988b494932fdc5f8822917e926562268c668f5300b414644fb9ad6196a005c7fd2c6654449538b612ce6126449384fb13290006a88849916c24a9c72a96730bba179406f834306da1e9c3d4800100161fcc89f84a125412786439883110e21cc443587fd254e441a4b6d77713c2275c728831d17e120264048dac814b30bc61180a518310e4e0db839287e325b460c439387e20e4c5ae4a4397ee247c5f741bb84e25dda075c4ad2fe1019e0d3939880c3150446b92d725be01840dd906301d6019a484c2b7261d1e6696788710e6221ac42586fd20721acc68d96c70da20af43cc409f813e1bf4967917f121221aa520d2cf11fa21c22ebd0f10bae0e42404c303101101862a08061216128f62db81430acd28eea0a843a91bf5ac441643edafc61e149ef409f895a027c46f86eb07d9274e4e9840113a60ffc54a4a358bc254424eccad52642317a4eac4011571261e90d828e92bf0c746134949892e4f7a49ac2a121b524866098c01146a30523c8c987259d135e30e8de6869302a41a484d724be05c49728791100228a4a87840d07164b6c49083c9183602145cb8c3092432c742008a8089af0d24972925f09ae235449083c9079a257c5088aa507fa2fbc206838b2a1e4b6c0428bbf18292486589840114f1135e92f92e512920f241e689d513b2135c98d950f1269135e972894924be0f241e689d513b2147c51d83fd12422fec26b885710b2217c41c87fd0fd620c424789a894774b9492f894907920f344ea89d90a3e248455884d710ae216442f88390ffa1fac418848f1545135e28f8e552ce62d84a4b86af06ca0af4161928f0672135ca698d8292431bf4a8a86b51241283e55383fd17e127661e4925f11f24c6ca8782e5010a5b1c359884b100e215c15e86d293ab09c44b1895d081a0e2c28f92db145625962f085309293) (q (ReplayFast.packedGroup 6 0xebc1db83332e6a200c02a43b586620ed41b286fd0e1e21c439886d30d6a13fc1e48b5716d2108459c44ff9866311460684218bc23fc21dac331068e1bf41998629067247ec4df870f10d620e41da843d0f1e2a0c4d08b1e876b0c3c005816d068e0cc419c91fb06664e1c31489bf0dfa4f44387886b10720ed4210840d1d6a10742b281910ad5108637e870f10d240ac314833923f60ccc4df83fd25ca0e6c49996b912550ff659392e4876b3d2c6c48f4526261ce21a3c3310c52097c84a87a90dfa0d1c1b8938306520cbc75c931b2c5606f41da84172bc2005c040800f1c564e921a3c62906621ea433e8347307e08dc9bd90c5081a117cb9a8620868f0cc437e825f2d2a0ff41a38ab881e347ec03480f109c90ed637e92e50d3a0ff4a878377879227aa1a3c3c908022a0a198c00b055e0dd433e899706621c2c15396312f9e35240278e7f04be018c208834706ee19ec86d88db20fe13fc33b43778c8a0c3c2d785891efa0c347cf8d53109d0d1e1ba800b06623524153804f080a018cbe7825f0e1639fcb1889970cfa0d1c18e858906ee08dc09e86212722248a1bbc55115710cc6210852702c6002c1ba89970cfa0cc49ce83b506ee0b7417189cb06660334a05849d0326065420e840d075a08441868de1143e19b224ec70d0c462e942a4802e876b0cc4210852700160ed41ba899704be108c11b937b27b2024c98c840d14e20c3409783590be5108e37e85808663108400583b506ea265c37e849d0ede0cc416e937b075a0ce46f0807f0c0e1c3c8bf886b10d220e43fe902b0c5e18b41cd8423152e146a24ec6fd0dea18a412f870f0d3a21aca878839262618cc28d8c8311ee2652210c00b0ae20ed49ce84c10dfa1c3c439883110e22104435883910da16bc1ba8fc30cfa0abc187866904be0ddc2ef82dd0666272c066829305ca139c2ff878f197a194432484210d5e1adc8a3922d1bda4064805849d0fee1eb438a913b1faa266e20c8f388bff202c37a8863153a17fa334c00b0ae21bf41da870f10d620e42d783750cfa0abc0b6830f0c6610f42c081c726f6024cae8946508221f7c0318dec8b031c3c4358a9907f915c61ba83b50b5e3f0c29490110b021b3c334937a876b4dfc4cd939d0dfa1c3c435883906ea265c756857105ba0b8c4d9818d032606542b58573087a0ed41d68e168ae30dd44cb8ead04be18bc31989b30c0e10f42b581912e7604cc470841d076a0eb42b88a3a93370dd433e89970c52160411b937b027a4e440f48405081a3794aa08da321ca5e7495b45818692097c37e86f50e1e1a74435950f10724c4c4cd858113b1266e1a4825f158e2ae2022c2a70cf637fc6ad80451371265e150827505b9249e46d82a916412146755885105523ab2491c9b91c0a37aa1b7c2a306de0b822b6c5651e4615b2084c6e1021236ba3ead2db2c1e0e347b145df8546433a045c36d227a022a295c04727a1002e00585de89f708c43d844cda59e21ac4058839162a1bf4266852b22fe0e6c27d458d881a266a295cb1522fe18bc36e8559073a13ee7ab8a1087e35514bff43ed85320e341298bfc814b0d2411b81c702da2ae437e80a52072045c1ce80852aca0fc41f640a5a59e21ac41c862f0dba202c2ac80a487e308bc0f48e4d036a13ea052d2cf10e620c4435880b14f20f24609892713c202921f6d2cf10d620e431786dd0c0e18cc439883110d240ac40e880b15720fc4226855911aa0e741f68c1687e3296453c8a7b07925444052413989562a9c09c424b84be18a455c89c9079210043ea4047804a0a32022c1672c31002e1ba804500420abc18786290d060a9cb18852b0496002c9ce8e0f04ea011c0b381691372152423c95fd091645c40a3850f113a4c64ad090e8808f09d43419631054e1c341cc96192f22104c1c78218801716e4294858d07961bf496783f110d621c443488732d4a1cc481588310a623ee47ba800b0da21ae430285e50686011c49191028497011429586290d060a9c1ba85f904ea092c9ce897d27b2221c1d4858f02ce122c371805b10c20d8a4bed39d0d0617e413a80210cc2059c4dc87958286157a125c6290d06011429585f904be092c92486fd207225f42c0896e8bf30a9c707424b808a14ac29f86290d0658c41ba870d04be09d43ca83a902ce1b8c4dc84790bf203cc91b841d04723934beb83351ca6092c2b543a986ea03cc13a853f0d060a9c38683992c325e44208838f1ab60ea412c84791b4617e42d38363172208e483c479584ea097c2958629004219840b381431bca092e21e824a8cc314fc3419631054e1c341cc96192f22104c1c78d5b213a096423c838522e217e2295c6290d0658c415383750e1a058c293867d2c1e436c73f90352f220e34295939d0432272c19982e900aa174c12c42198d0626e412c84790bf245c45c8889d0472024410c452b8c520dd44e3868306ea19f418e8463054e436c1c681632f2240d43868e7f0a4e58c429583a92aca0ccc06680552ca209621d4c6831372096423c85f92e520ea4c46452b86ea19f418e82a721b60e340b197910e1a39fc293802106920b5c4dc814904b20ee423c823b053e5ca218ec52702c616b443792d50a5611ec6e8419b9ab65d6a022c19b063a024c02280210c5216dc1ba95cb27b209d403d8887149a1a0c247d6312e02) (ReplayFast.packedGroup 6 0x58241d681c11156500c17585910cde5d7c253880f25dd02e620c80b902ce42642af89b881731c341df8de9213a157a024c0a5001601541fe8275055e0c3c4d98a3d005605dc31a841d081a041405c80cf2662109c18d84852e021f8c76181c11e7a407c8008fc71e0613e41a1804900e207cc3d34105883a1044206863500aa26cc51e802b001603340d585b7224212042b385651b7e060c0828ef909b651fc2f79003145d06ae20e840d0c6a0abc19a9701094e4f84827922d0b6e410c96b92732c1206aa0bbc275136628f401584c1061e0bb4846820d0d96121420c8177012203d407685b70ace38cc6df8183060d05de11391d90ba20eec7618011203e40046e18fc71e063b8c27c834301b605dc0fd40a580aa02941fec25f2d2a0fa64f983cd07922872052c4eb00aa0c3c05283b5948e15bc32740a580aa02943869603068f097c31787f10c0e5ee2052c27513660154005825f0dfa029431a92cf10d621c4439886d10721cc441887f1028604140408ec320721b92053d6030fe10296176908d0d9614a42db914680ab002c1a380a500aa058c1da93d10e16029c96d90e32e8a0e3c6f4825921420c7a198d3d101825dac282899904b1029e20b8693046e4f441f4870b0cfa559419980cd0a0a54dc46d40a5876a0cc40058055046e071c1a3816d061e18a41ad80a50b5e029c049803a814f16bc31484630a523fac80885bd07921474490403b9e723d64719841700765cfc7ea40a5866218a4005834700aa0ed41ad93d1139616bc23180a5014e3f0a1adc23727a260fcb15813d046a0d6c195829913663794a9c954108be44543e783b113450d6e11a867d26f60d6c19943b5868e0cc40058629076a0ad602382b505190ed61988629068e011c3d490950e16002c14686e3217d070e11b962b027a4314197832d2efe19f498d97350fa501561a38331001618a40e1816307fa01541a493d1076a0de421092db2c1e0e3c0a484231b9611ec6a5850f0dd1108e119953888430d241da837927a20ff40b18405082610546e5847b2a725e74ab58148876b1a4c9e8870b0cfa0ce4199809111b621742829536849701a45784055866218a4005834703860ff40b1825f212a011c0a4805506f20ca4830931b032e10841198e4d2ffd0156198862900160d1c0e183fd008e058c84a814904961ea4230825f0e1619f4211823b076a4b6c871960f04ae0e2c75382ab00aa141442e43b58e16103420883b50841108e07883b888432ae41bb89a9292e1b6c50743fd87fa4f4449343fd90de11e484a8047005e0ad615488da83870d1c198816d00160c3c0e183fd069213049e885af1eb210841bc8417056a108c719855100d236fa2a8c2c111c5108e385832b1ab60a6473a83be856b297403482b488433d64385864502da0c3c33e833906663f0c04891fb057a36fc39c8abf1efa0d04154885d1faa141412e43fd8662070c0b6800b061e18a43d4824b098216bc23083fd20c20cbc6df82bf1c7638ca1fec6290f52097c7e180f11b7e0afc1618a7713aa2c420e1c34700160ff41a493d10842108c20b81c309ff1c2c6ad83bd077e0aa473a41c38e1600ac2af84550a8657dc44e81c30322061c2f796d7077e372c251847704d9108e9e884210e1619f419c833301220d6c20e85510322157a1adc70b081a1044666835b0a0a0154a9b8bbc88430c4427f43fd868e1c2c198800b0c5242543d48047084613fc1fe8329065e4c6c5558417083617bc0e196d71b9614149d2855d1ab633fa1fec00b068e18a419887a9008e108c27f870b0cfa15441fe84212661154620e818b1ab60efa1fec00b068e18a4198804704be0ff455c44ff8e162142211c62906621ea41a3870b0016108c194931b09fe150428dc7d3051913fe55e861d0a0a198a211c331001618a4294909504be1bd433e8ab9084608ec18d841d081a06f41bb88f9299a4b3c4fa8c2d0549108e3148f170843093414643fd8e16101420684110aa20ed628280cc868f0cc43148347076a10841fe8423082e1bc2211d3d102c61c3433e937b1396103420884630e12559419980cd270e436c6ad892f096211d4b9443fd88420ed42b7833106924f443ea8405081a104420984231b96502c1fe83c9056631145588bfb0cae30f21fec2b307f9108e3ea93d102c60ce41998091270e333486d874b2f22502c6ad892f0ba611d49784421876a058c3868347066218a412f90950f52011c211842127061d2c6f84421a6f6216c42443b5876a13fc1a3800b076a0cc40b6851b06ca108228dc5af1eb20c3c4108339066647ec9c38dbf1efa0cfc55f43b5868e16bc198816d00160c3c314825f0f52118421181c7076a418419784ef10fd13fe27f836506621bf41a3870f10e21cc411b86d70a26146c49e809326320fdcb1193d103d64e1c0978da31d720be46e584a521c9146e37e870f10e21cc436986b50c52346c972851b0792257a28dc7132a1e2c9a27fc34726f6272c202840d0f862a92210c6fd0e1e21c439886d30d6a1bf43878873106221ac43685fe876b18a437e825f26f610441468251049a003c9ec869a868f4dfc198800b0c520d1c1da983f046e58ac09e90c523f61bf40cb87e1041e1c3c4358839076e0dc419584171d4a24e421e921b0f1e4ff47b1887707c22dc21dbc237218a4e449bd840d0822))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4c00d841d05ca0c040e485ef03e20d941be80ef04c64f2c19280f71b0e47447a942fd87920ffc1838b0685ab4b3c43580af010e08dc005880d25ca286c1e482d516fa08be9f7893e815f021c11b800b2c5602bc0958e45081a4c6c442841c825708dc09e81e92c56157c8fd8197038a1034404801a810f08bc00592cf10d604ac34992e5127e4fbc04393c11ca22fc2095d2cf10d620744058839046e08bc157816d00164b9409581f105fa0c1c0e485c117010c1e1cd839d27e10bf65dc8a59010e2eec29c81fd87164b220f8c5ef259e21ac40e880b0dfa08dc0b693c11ca20f3c0e487bb298a0e443e5834f081607c439081fd105a3bb45248c3918460954985412ba5ca4b3c434881310d61bf40e3800b101a02ac16a8087129e113c17e83cf16fe1ef457085e10eaa14ec09542fd87f20e745708b9285ab4b9405592cf10d240ac43593c11ca25b0c54b896d17f6021430e8a72845f002c117413b827a04ec756890f005205e2117c2370dfa04f486192cf10d621a441c902b015e08bc0aa81790052056c3cb8de51f2e10f420290b72cd218b41c8865523be2f72117c237015e4b3c435813d218605540bc815b0a8a3e5c127840503920e420aad62b046e391404c840d1d0102be967886b10721bf411b813d03d258ac8618629101a24e40aa822f121e06d421e84d90f1e4adc18d85f7243e0264065850f00b6096ca2980af17cd05e609e855f046e07a402d82a11d72439498d81790035093e41c86792ca65182113c53f25be130c0da8ab2842320e433c9461022e10f4a4792e083570e3449a40d581aa4dfc8138183871a0aa486d40d58a7e430c386889f069102be387886b107259a4a3080848117213485893e914c61b7a02ac54115560e2c88a40498d660212005c02101160dd4314852b01160dd402a80d5015e002c1b280490e16133468d83370a0a372c1188a8a81ab022c1ba86290a5601540458375015e1bf41b280d51a360cda06ac37506ca0bf4357978e815f022c1ba8055015e2c541b292e5259e346c435833727de060a057c08b06ea18a4295805501160dd40248629015e05dc1a480d5103e0cda06ac61d03f502be005805501160dd41b280490e164b3c68d8871066e1cc430e86d30d5e4a3c83a867481170154314808b015e271c06a84cd13964f6484a87a9049a00ba06ac08b00aa02bc4e380f3009218a406a853f02ee0ccc19c89cb2aca0b943e981ab066e097435995d3083a10f441f856a83570bdc72683f282ef14fc28d40d580aa02bc005808b01e601243858629259e21c447e83370a0a03542fb8541256e4b5c6b640af8116012402a800b015e0c3c4e38045054e0abc3228aaf0b663f0c7be833f053a45943d5913b133502be6a480af01624482057cd49054e410c022874f0b6e1f5c5209481015d022e02a808b138e05dc58a92cf25ca21ac43893ef11fa0cdc0c1d50f06ee26a20bbc00b00920154022800b00925f3c12f80552c620a9c38584c88117015400580490116271c0bb853f03560d2419987d303f6187430f86e304ba060a0fdc53f2c6e1e546f341ab8a7e18a428d417780aa002c024808b0dfa1c2c2c6870f10e223f419b861d01aa15040738e070c69035676185ef014b16dc80c408b9a92271c8f78045155e104c20889c71a9258c44cb870b061e0cd424786c70a0a3af406280e70bee166c1758ec300e9012602a804906ca0dd41f486b517c5012602a808b009218a419989c507d21ad430482b3298a13d42f08b348117012419c805500163f2a024c05507fa0dd402481c700aa002c1878629055e09d405284c10126271c0bb8a4d2e5e1b0c0458f0d137216e42a490e90e1a36ccad0408b8b663f0c80e8e33068603540454177938e4f6413a8887136616dc38680a7083a4c642068411026e37c4554830c814f09d420c874f06de029c0c189b8814f157c55481df28710296024830f001601541da8275138e029c01580a50356107420681fb0fae4da4213817683f7107420884050e1a03cc066847503f6582482141fbaf3a3c220d5c9c701e608e420c8fad0e1a029c0158275136604240668475035607ec2c5852920861ba436288030d8614420fdc9b30aca410c0f9c3b1236106ae05384750e1a09d44d99745174a3c2428392cf06c621ac41c87f0814b002c02a8049061e0ed44e380a7005609d44d980f302d602942db80ae82ef1d7c32d9700815f0b5429480a320210296079802b02d60abc11c841907760a8c06684e70149029e4dc8137014d0296079802b02d60eec00880af047220fc0ef824f1d8617bc7e38fd91c6e370c7718ea106824422024c05507fa0dd4005805507fa09d431480a5138e01240a58aa1022a18d420e840d082205dc36580cd01224cc4b8094b7137258dc35193ae82ef502c0e081771372356c2a58a0682ef16e423a84a30a921c349f185a70a020ebc8d884dc822b271c13a82ed211a1b2c08a8177012203d427284e10856368c0c1c1671bd105de84682ed0e1a41648ec8483077d045684682ed138e09d42068413047a331499880f501da5c0417094b707660eb44dc854b022a25041084049814a271c02a800b07fa09d412f862913660124967886b107202e420e840d020a0244998970115522accb1b86070d464a943184105883a10442068635081e271c06690432816) (q (ReplayFast.packedGroup 6 0x1bd42b5864b03f9094637a82b31dce2fa2117c2670c5630849fb8c1082f31bd4432883d080a10f431686d922b905562a0808081cb002c314813d01ca08d411b8375307e07a431a852926f610342089735019a15acaa0921b08be5c2c21787cf0f8e48dc28781970cb65c04199905f00225cdc09dc72b06aa405a072c13d02da0084157800b0c5258ac1ea87bd0fe60394260855f1ab604ec147802904a209340bc8ec100ba22b42dd893929d61cac361868309b24014278900c827704f4072855f1ab6002c0b682af07aa1ef43aa813b2186071c31481550bde335c0bc80fb02b60c1c3418f5d247e3a720aac13d0abe356c11b81e90a8206d4745911505421a0c16e841705bd0396010862901ca08bc0aa40e5827a08dcb1580e501c60dec04c42df86c60b7a1dacc7318920e041f243b38bde18a466b86831eba099c6248c5318221484bed436f82b634da1b1c18d07750c9696b84ad0c8d0ace37a966b1dce314a117c13d130e24e20fec6ef2c2645e2088ccb1088a334a070c3551355021e47983c91259002e043800b00f2583401086b0810f0084043800b01c20c9418083cf079a0ed496792e510d209c48159631152e421a070c08700160ecc11780e118720df496792e501560e2cb18811105663112070c0e1076608bc043800b03fa4b3c972886b10e6202c418840307f610841c5836306de5e7c58a436381c20ecc117800b010e07f4967886b101621cc41892e508060fec210960d081a068c00d886920562074b1883630ade2a8c9cc8a971879100e5be8403170110865f88bf5080724a41fec17b12cd07f65098a1707e64b3c29b85dd03f908be1d9880d259e21ac070800b045e2df49f78b78845f4b3c43592e507f608bc5f843f393f24edc50643b381c2021c00583cb07664f045008a0325ca0e743c843b3810e002c40693c113f64b9216ac26705a9093e71f80f681c3093c070808700160c9418083cd076a0f3c1d98b8115121bf42ee822310590f3e4b192e4876b41c497243b3849e002c0438325259e4b944348271080640acb188a9715610c961e5830192ba4b9216ac2d52cd5093e043800b049e0c24967886b064a5904180437d94320f3458d436f96320f3450b43258716103498d960d003606bc0d983c3270e1c2c10a861d1d65093e070808700160c9412786fd06de2e0c5c085dd0d2d0dbe1e58a03140a177497283910a6227ec2028513151e006a127c32501c2021c00592cf10e620c4127836f2c62103400d8a8f0a260df487692cf10d2204c6048c4521a20aca1bed34918790dbe04380e1049e4b3c439883110d240ac435800b25ca39440558a0d17ea246448e97e312ce4cd42ee82250e420e441a7928a866f10d426b424fa59e21a4409886b10721bf41e582670422093c9898ec30dce1bac37783912fe61014153879b14a50c96070800b066e4b3c43888730e6220c41b78b8317020c945bd436f838e021c00583cb140a2294451910713fd0cde070800b066e0e2c206960d003606cc1b1870d0a7e200a1b1c0871d865204a62974504821abc352433781c2002cb2092cf25ca21cc05583fb13ae20c45fa83258bba5442184c30913f20f34580430987920f2c4f24307854e5862113d66b01090386043800b0c5203841488307044e0d22183c08701c24b3c435854100162034343824f06031bd44f883cd1ca228320e8ca151432544450840e1810e002c31480e103a2089e1848061097107460708087001607441138307064a0f2c1804325903e2822183d2cf10d615041278301903e02120e8c0e1010e4b3c43588390a8218a42db9031110e10f415087d30c66097c32c40e1810e002c31480e10692097c74386fb051e00a40a18e2b12710386043800b101a4b3c435887110e620e43fe87ed10624b9405580e113f62dec5bb891f129503869678873106221c43f6886b0ffa20e41ff83fb148624fa04fc1370e1a20342a08ab30cda12d42f840878042021c0058301013d03560e4930a813f027c04380d50016038437e92e520e225841e48b7f15122e0c57081d10ec5038604f808701aa05b400586fd259e4b949e0886b10d241c44b084031456258c41c881327962b842f08531105a113c29d80e10e421df217ec26701ed0356314800b01aa027c04392cf05fa4b94138907113a60e2c1e4811114550bf6043800b0c52027c148834912d24b3c435884b0c520c2498d806105ca0bf20ddc8df0721027e0dd82af010e002c967809f25ca09c44b08a2313a60e2c34996272615027e005809f06031a4c184409fa59e21cc4188869205621ac425883910da002c1849631071617fc9898bb104be0d24972809f12090b5644980f6837718a400580d5010e4b3c43582d5060207240dd92e5298a58c435a908686034b3c435881d055e0c04206960d0346569c12b824f25ca100451189d3231a2a4a180d2cf037621aa16ad2cf10d6212c314800b01aa021c16a830926360b9453f834900c20bf6b63808485ab15049678869205621ac0058629049e0c241ec963126361e640f8806106060a3c1a441f197ce2f74b5c8bca81ef1bd432640af846e04f4c01962a810f021c11b800b015e4b3c43588391016207416a92e505fa03dc5c08b7d04522e0a07bc00b259e21ac41c880b25ca0bf440e87a10c520a4411b81c702da0fec524840d2636) (ReplayFast.packedGroup 6 0x15bc0b682af07aa1eec88f87590fba1efc01a80210dea191415383992c321014009887b0f8a44ac6088c5b02a63dc491494f5283a470475884791ab504c61ee802f04b211e4098416f88c614a41cb83551d9217a40b7860483f30dd415381632f221c3473f8eb9073206ac34989cb0432236a009c6f5192233bc4c4898d0a4256548d493a7135607e42f1801284d7002c0b682af07aa1eec3ac803504e209aa14bc5351e1d09ae314826b02f109c6005816d055e0f543dd8759006a1c2c153827104d71bd443d88632056204c3b2912b04d509c66708c9119de1c142f085211d8e42bc51c8cf883a714842fe96b70da105e62d7868319c2324467b817903a509ae6538c9b22ee4c4429a85e10e0a50642bd40378a52118c2d7803684a314840fe40db81b6439a11fd3e914ea1b7c85842278a6a58bc026420b8a421bd40fec6b5274d074e2d78cef1922338467b84690a4213bc7fe91f32021065638184690bc243020c7d0750f3e138a0bcc46922f63ff20a9c6f50bd20e7c21b40e5869a0e7c3b640dbad6a2452027c5211fc5010e290883527de20a43f4882b10ae4cd424a86050dae010c06d81f9230100fe37a886510c620f43b2878f19ee571c6294037872e0d547f14035807e002c0b682af07aa1f0439d87bb223e0394314803506ea013c0a980590d861cac34189971d5a064c2b181911b8a3fbc79f80372975054e1ba867d0266045c010870b054e58c41b18ac502a6064c43c83111559054e1538021025a0b6ca4b8d9511f2097c04dcc5b00fb14842be404f809e01f409d409585f24c6a03ec3750cfa04cc15786450e160a9cb1883630dc6039c29483550129013e1ba867d090a543c140865d19ae17bc02780558a520d543419014809f0c3c0b682af0c8a1c2c15385890a520d540318db91eee1ce47dd4035807e002c0b682af07aa1eec88f87bd0fe6039401a804f00fa1b0c395937f0982045c15786290d0601542dd91170c064014278900d09521294470823f05423ae47c18e23052e0cfc7e4407d826658c41b186e300fa104416382a70e16045c071809b025a064c2b6412d854e008423a82da813759e404d40e38042034621e82268137082c33f90751d5e137a03ec2a7073257840c3844f0ac9013e072803f006a002c314813b02661c2c153963106c61b8c75c80e7009d00d601f80e5001601f408b86f5006a4dfc201805599ae008415783b3151a37f451185212fb62bf201ac1332c620d8c2278055058e10d401a8cd710f6356c26b84972056206c8bc85330b7e1014b1d8d1880fb039401f809b001605b415783d50f821cec03e862902da0084157852906aa1a0c716811101a209c46dd840d031e21e42b9407d86c6129c027c52906aa04b201fc03f001605b415783d50f821cec3dd911f0eb21ef43c180e50c52013c1ba807d0abe038c34186c30e56265c74f8fc91d5a00bca5a815b1b8a3b940ca887d1e7d038e0a9855f061e0abc322870b054e39fc02a89b9005e17bc66b823f053639941358f4280fb19f4157852906aa04ec322870b054e58c418e8e7f037a01f404ac5ef19ae3ddc7dd833f053901f62a0838521f1013e0058629007e05b415783d50f7a1fcc0728021009e13042af8153012a1a0c361872b0902401403e85bb127213c421e92b9120a094204ac1530dea1c2c15396311cfe0b1c02a8cd710ca20f404a825f0c6610f40fe40958e160a9c73f855f1ab600bc6a38298809f00fc072800b06aa14a4314813b0e160a9cb18812d1cfe3ae43c381bd02a900fe347800b02da0abc1ea87bd0fe60394314803f0982157c0a9804f06ea543c33e8d5b090600bc4d98c1f09ae070434185bb25ae12b491685f709ce143c24f900d1f6e1b3c803404f801618a401f81530abe05b415783d50f821cec3dd911f01ca00840718683090205e42f78cd71d3a10847ae80951b860b4c008804f15023f1c7c0982b067e513414e4095a96a03447e380951c6d05e62a092d7095a0c6c8318c5081c7054c38582a72c62129c75c884d058e335c35f8e4d1c4608ec0318e8101c605e4159403f81ca00fc1ba830f001605b415783d50f821cec3df87ab0c5214a41aa81d30d063a4c3b78fbd296a36ec00894d31ef238b419f899e83a70dd433e950f02da0abc1ea87c10e761c2c153861d063a039c66b85890bde3a440678063236a36e201fc0e50a52002c3148355007e04b40e9868319ae17bc80a412d82da0abc1ea87bb223e191415396311d72197466b85ef1eee5f648e0829b1f9e3e6411f90b6807f002c1aa85290c5205b415783d50f7a1d542a980210f0e24e44c384a70d060b7c7498f551bfa0e7401f812c894f1c2c15396310c3a3ae407344a390c6180485e8da680b34dfc67e84850a86016209dc6c30a521a0c09d4485826623844dc8d5b188d01f62f7807c890709d4623447b8dea41f4773839f18a511d612f8c9f01ee0212227c4550ac2356c46c83068847056c3398c1e80bb4b5ca34805d25be0c6c1098cb887671bd4117887b04be40ac1d98bdf179a5ae45f4442184be0e7c1d98b8a880733f44654363835621bc23c88e0844f2eb431482270dd908be37a8865107a4c4c07b8c5282230944117811083a706ac29f85ad10a6188c0e9422f8dea219441e8251262608bc5db8445175d0b7e49c82dd887a0942159c25f03fb))) (q (ReplayFast.packedGroup 6 0x6e4b0640a78192029c140828f08fe3b12182c013013e029c00586f5060a1034147870d10c620ec1a18347804218a434183470edd0d0e0108110866f35541c143058c52004c04f80a70042002c18281351c46107411e80ed066e0e2c98d92af0d0629fc171433780260084207828106150c1631480a708810a3e314828e848f091c1dd428f8b6e18da053c5412c620a0426b409f8026002c314809f014e10342088413066e10641a183eb0e1a14fc14784a7060a0eb498c813710050fae20684110826106423583438e160a9c30e87e52fe64394377838d1ab6324c0f483dd0b462aa423b8a94866f002c00980a70826027c19b86f5001620cc44684050026008415786290a520d54341871902220c3c1ba84191f7a3ccc1a1913b0f561efc1ea817b02fe08bc6dd825f21750ed61c68482866f1c2c153861d0fca5fcc1c683af0a520a1c12c85f50a0e53b42859768850f17bc66b852906aa16dc80740a78c520a1c05380c7019203cc1ba83370d9652dc1da81691bd10ed6079837508d60cde15396312bc20cda053c2870c520dec1da870d0a7e129c341828f05460c141ba93d91396029c20e43b5850e0dec314846a86f71c2c153861d07325784ace80c508062aca143c09f02d61bd4431883b004218a4341811106ea107411c912105c6097c3f88117045d091eba2872e82d71c2c1539631073256740e2816b016a08c407981eb06ea02620b5c61d02d6058420e82391c9a23a20f1c61d0be216a44a941618c3a0dec7118e4d2d89027e2a0809f048e135c3e9855f0806078a04fc3eb0822150437a862910f61f141da84410e1a04d437084a7242a027c3eb81b50cb5027e2a0870d094e203404f8287121e058423743b58826101440685410e160a9c30e97f3246e0dfc1da840913b60f961d48044876b00840aa844f03461abc1da83e51f1e31aa1f5c54107d612b4aec82f7048d0fae1f580f306ea3bca1f5c80d0dea218c41d80210c520bdc22081350a520d543418e2302223f4424f841d13b61c5410e825f0fe2045c25142f78a821c2c15383810fa60e64ace81351c46102420e88c50472476417b8334811f0a9cb0c83eb0731013e778940b011e0334208804e811f008485c8239011e06d42e6404f854e293ca05841d002e08e4297804f23c20784270444f854e12ac385844f0cfd12ae375979129020202227d075089e12aa25cd7c10a1e1424255c5cf2af605ac3a54381854e1c2c1cc8a312bc252042e8433d84ba10741668683014d0b3612e82a72c620e6400b97d70b1e579a02dc53f0c52066c1c08629054e14fc3868021113e161c02d419b854e14fc01083730fa6221c02dc53f0fa6016c2c887411bce11e421d959f2bcd016e386855f0336016a05cc375004225f44cb80451e1a0ba4206960d083a0b3405c82e281f303e42db8a250636083489081588313150440684ab0e1a293c19e809306a24f64c1d82751ab6062219eca4f0e1a20340e3854100420abc5c68e8709721b0c39586831f920b8c7af8fa3067a47bc8d28e388973293c3868541101a0a9c3e982db110e47bc833912103d607bc20e80b7036a1d0491b8130895715042db88870fa61b0c39584a98d064072223c44725f2486c2148dae86b31c340108e87111604ec153835905b64484999848a86b30a9c778837b06e6105c71187ef002e226a1a2c6831d3108fe526823e848f101c123805c847f203421a8461047d0c1629f870d06b200ac1c78167021658dc09b8a1f068a4bac2d58305297248ec354435986b2599c1ee428f8e1a14fc25380210cb20a3c554819b1565129e1c682a120ee4df45f9449f8a520d543419017084e3eb4365446f9de204d4711853f0e1a227c04f846f05c511d66208d2118da2f5c304873488d71a0c2db888715221894373805d0bde335c80c444f8a1617da220c6830b6e14a4210c3552021100e30e84790956100a204c61d2c621c2c2f884b509ad101e2f98247a5be06d4123440388aa10ea07cd48101f205521fac939026e1b021d9c939026e19b439343858a4246a21c0c7d3110d0d8e1d084070812099c97e41798d6a5aca081c5411c5e03ac4ee805c809f12a46cf4025871e040c18340138042004c01283f5120e009e1ba89c6804b004c03c960d0016255c01389cd004200944a34027802602ec010800b128e25cc027831d131e11240a9402582f2009c011802512e650b4437912b131d05e64ce87070c121bd41c08179134e235c113898e82f31c1c3d1404f933a26dc05f80b1004e1bd431489730a5e14842ed89a711ae263c23085af0892013a01acc9b2a5e32ca009c03502f2004a16fc39b0802201c57f42c7b02630aa0bcc2d3001618a40bc82c72a1e1a4c3418f6e858f008416341959b2a2ffc2008ac082f30b4c010800b0c520a6c3498179032a0ffc6088c370e92314a0cacbe9175e2f7c0ca8bcc85a700840059631058f0acc021c02105360c3c15782c707f22514624804318210b1e6398c5b12aa010a159cc2b07f231a2021c44900850a6e1388b8b07f62ffa138c3ff07f22e72135ccf718562f0c30484d28433304462d8baf1596099c09483a0832b11240ca4013801605b415783d50f761f7401a802104d615bc00982190dea21ec412803f2256110465881fd0c1211aca42421999ee32441058cee802709ac005869302c6) (q (ReplayFast.packedGroup 6 0xf04165811501d9066e0c4950f06ea0084090854702961c340ba841d211a467c2dc83551d1d06260108121029618a40c4963101e9062601081210a8e052c3868135095a4b5c0ba961b2f7e22c20bad2df25ae49fc1098d57077d05861c7975a802f011401080130296038c0058121002e04d62dc813186aa14a47474017804204843868df90296005c088861d0b72395cb1b8105023e0dd41da841d0c6a174c1ab83af04b1047e37a88630bd242f4224821882230084090814b0c5203d2038c6f5110220444948474802f0084090814b0ade1a3c157908d002e1914153861d0b7256847478e632c6e01c41878e0f109e1d3c4dc8e6d1ac2107c23c832d0066164c74440718e1a37e430e9637134a392c03882a71cc64234ad08e8f0c8a0bb410e8021055e1bd421a8863217a04449df85d903fe13b40988399023e41a4c7182e08263104c20a823d1cf2033ca4a411f8e1a5784b0585f12f5a52fc99e4017a11a0bb401081210e1a37e40a586cb296e047c1ba8017022a0b8c199859b0261005e84682ed0e1a005c209823d2662437c16589b91ab6152c0b383c4802f0ed409882cb1ab6005c13b4131a1be47646f4411f8dea218c85e8881104611d4135811104b614dc4a440f58b720d12071c00b008a18a401b8013008a03d407180210c5208fa07ac00b002601142d980210242052c07a8e57020a013489a4105949633bc1118ade81eb004c84682ed008a002c0718629041a00dc3f1841b08322abc36540e3808a004c2d9800b0dea038c2f78cd701ea3cdc18b8881102220644118105149633840ba87050af504162e0831902f6297a07accd70dea087420d8419155e04d2071c5b30042052c09080b98bde027e66b8e9681333bec77b84891ae90116005809f008a4c6cb1882e50e56485c6978d35041632ca02dc2eb0abd011604f80130016016c02280f50042011431486f5110220c4786809901722eb421e81431af102e66978a6f2ad2038a04cc629008a1cac04c86830d863c3437a8833111a0084207853f0e1a227405c893b2c362e349fc84970ea63e8c2ec8adb1e0a1c741ef8c7881eb004c00586f50e5622044198831111a05842a08e2f2996125c56d8d2f14de0bc4071d0dd15fd011604c80e3054e1c2c0228105082203d4b0c9791071a0e3c09840f581ea038a082c2a70042005c0fd40e38e162a442db8311136600bc01285668133041404c80e3008b00841ba85f904be011416b8c9f025a0214537811f15fd038e04c80e30a7e00842b5802502850266143802109a2446c93f808f0209016e0058629013e004c37a886310662114446809900b606240b0870d0a7e3c340cd81c52e1643941208de93226115426e419b8c521a0c361872b21723c14890819b06ea41cc9ec419b8e561b0c01082af0c522e3444f87191f463d7c1ef878b262a1af463c41618e560a2a02dc62902c2066c02d93d9139609d4166888682c31c2c54885b7110d026604f800b01320416314813a81d70cd419c824d04b9029e1dd841d2a6e078419a40998026002c04c841301e60e641ba81691de60a1a04cc09f00161bd4431883b0026029c143835501320dd42fc804504be0b5c64f812d1a5e29bc0bd934081330a9c38580eb01ea0f04bc8838d071e095420c81eb04b2423c04c40f58a7e059c1d7911481d714fc153870b0732005cace81c52b36379c08b847909164ccc8908099018204b2053c629014e111c1ac85f904be327c3198cd5088a32ca053c2a7089e12e41c0409f80260084005809f014e03ac07a838b081a5834b1892af2b4e0904ba286a505ba140c35040f581ea041420980c902c21c3429f8169094e5d14b1b80211a2a1a820b0c0f501d6041431480a599ae17bc052413590664efc44695871a5904466248bdf04ce369a052c6830149041620980210e160a9c1cc95e12b3a05a451e40f581d6008431480f5080a106420b811102c20ed409a853f0d06041484784270122437ca5b98452ad626e209ac6f522b204d20b0c0210dea18a416e8833111a04d46bc8683022e08bc12f82e323de160a09accd70609044638582a70c3a1f94bf986ef071a0f745208403137217e207ac11106ea1074176908d047a331407a90df09ca097c70e4111822203ac010843505ba04d4123870d0a7e129c0b3802e826b335c147411180421c2c30e839903f60312075c62900c2150496b92df042612b431480eb05023b3c93f8d571c5e0c1c18589911b3e04d420c8dd12f2203b6202921504b6437c12f8011066d029e04f80130016029c07680c908260444b0696312b4e5d1412086a08223044420980c9018e0084365816106ea18d410482572e8a1a9414284b705d615aa0b0c0c9018e1b2c12d84b7005a0c82088c413073205a414340ed814e027c31480ed09d25832076c0a7013e004c00580ed022210141a186f510c620ec31486830ede097c98983831a5a31dc658912915f90446143853f0e1a129c314861d246e04442fc86610089044630e92370e1a078c2f894ed0b524bba076c00b0026027c053828701da1c3401086f510c6044441d834681db14fc38682a7042a058420e823d01da0b6c12f909d1c3a15aa182d31f0e350a3e010828f0e5e57841dd813f0ad50a3e37a8833111a218c41d86eb0c0e5d1409f856b087a18c4ac39314814f027c0098305014e) (ReplayFast.packedGroup 6 0x2d6c2f0868d167a4064290831b20c640420c0c00300162c34133862902ef0a4403980030c5205ae3468f5880e701cc2dc40ed801604b437a83c704ca292c0768a0b024a289c1fc8437193e0d3407b8881087a113453786dd022e04844118a3f012617149f48a5e824b4c6ca8782e514de167c40340ed84ca1bd41b483ff207610dcbbb8a6f087a113442b8a3f0da61b5c3578513216215a452f928f0a6e177424b904481bf0e2c2c6931b081a1c2c9c3866a80fb1004b3a40738006002c314868d0b6e03b40968135024a015e001853f0e1a002c31480731442015c04d8c5300fa037c55a880d02ee276c04283510c161ed461040df8a421bd4894822317fe181498d950f10560b94042884b2d8d01f629f8c410bba074c35786b3063e135c0424073861e148400586f5078e099445f807d013629bc536950f042a289c1bf83f923521c449a093a713560d342f285e30f92037c35d87150c1e01ca092c00b01da049409acc11078e28da092c00b000618a434680ed024a04b662483c714c9049631482910dea048c5108b8b00ae14841318d8929b23d52091c3c72bae282a076c00300161bd45918b3d11f623fc5b5852101da0c3c0888b650232047e20083f9150e20345954119a3524e9c4d593410bca178c33341118a421bd42ee81d323521acc1fc8b752a1e2caa076cb6b167a14844fb8b230b6e18a43468291161a099c7aa94d90422362441593da81cb0b94b7a86d281c71acc403409b8e061ad446988590da60af4484406d88924fbc29087e926461252027c3f90bd1011604880cc808714fc3e98b20804f16142944013882605a41dd40038016000c03c80132c1a255c4db80270042251c46186292f8e245c1fc889700da1bd42e4966b11ee03dc1a68041105604640bd860d0c1e1264aca871e806722f44d7895112de44a44734009ad022ad2001c021055e002c021800318920f4404287bd0fe6304430586b30a420dac0e986ad2466178c2ee849a80070024022804300160e6c1fc8003081a013a001c401073a0fe41cd8375061e004c157800b083a013c1c5931b2c1a58c417282070e561b0c16f81b303be07841e18e7b1cfa39840018341002244fc0198d62809f31cc04d8c788087013c20280210012002c071801318920114a8781950c52010c60882b30a420f8c61b853f04f6314c30e85f9246e0f92027c04506ea107410e80210012002c07180131892543c0ca80f30086304415985210c0a20bc39886d10d6a013c62940e380120fe4022950f00160e6c071840522ae31dc30e82a70e16004c6398021032a18a462d82d31c1e1484bf983e3075e356c63583a90cf5038e0228375083a0874009800b2a1e00241fc8c73073600840ca80f30086316c15985210c0a20ac41c931318ee013e17b837b02d5011600480130042002c6fe829b07161034b069631034600fc6248ab51716314c0d9880d035e1ad41e18c41052654ec9878855264900feb0681a300160ffc1cd8bdf153e2fa440693130d6a2f5ca9d8836802f005c5eb4025ac221c3423e4017953e2e742f38bcc8013005c0048045002600840058629009e0dd4079803f2c62038c12f802501ca1bd4431883b27da045c01084372c7e10f40769823024a28fa076c0931316574409681ed01962952072c6f510f6209c431883b110220c45258cef185633e4359817b0246182c9a886950c0a259caca8450804b097c37a8863217a008401280e50dea218c85e8881102200842f489292a3a10f4c11812d1881039661583a118d1038e1ba89cb00e100fe004800b002e1bd4431883b009e0dd4022801300421cac01f843d01ca0444206931b2c1a0bd4406841d03be262c07140e5887a008408b811f300a0394076812da7b2024c4e595d1049a389c0f6411f9856605c67b41118dea218c85e883310ae223408f8021055e00fc226822f04be272ca6d9823130225fc0888c62823f008415786f5185626244c68c6919ee04460fe95870da60d8c9b2404f802e002402280130042002c37a801b10f6209c08f804f022204b4092808517fe393c5c5412d94de289c7278a0a8223114cb638cf8809f006c37a8863217a2204408802102224c440274025804200940a3404f8c5201c42ad8929089232840278c9a823f18a439586c3022b16e42544111985631a47128bc2802f011401080130296002400586f50242005c187837511021ccc08885b9025a014c1538645055e398c73c833f053a1e348b287c10f560f5489d81811cae053420c8398802f002402280130016005cb1880210b7204840a5811f08a608b473640178016004c0884009808a004c0058629002e00240388021047d00260228013001618a4004807081db605cc1140e38dea20cc4468881102200fc31394db0eea133c67340718b720e5c23183550a523f8a004c017008a038c005801300421bd43148a4d110220c4004807101ca292c67383fd19dd0396c0286090dea2204418847b0aaa03946248a2107fa3102004d6310c3a10d42dc80ed08261ec487290b91c9a1a9c0048ccc81db0a9c3868d5b077901c602280e3002e002c314802100262934038870d021603d4010814680e301c4135401781c601140098021001618a40a58017024206240cd8135011f104c20883752a1e151c010814b0e1a12b4a0592df019a49fc6ab90df011e)))) (q (q (ReplayFast.packedGroup 6 0x9944b989b7017e02c4346852f0a423d5200ccc8b0cf9005e00580190c52000c00e801718922c8c04d8c53007a01cc01fd0c303861a341ad403d8016006462480031646005c04d8c530e1600740b683d30f7a1fcc01e86932636543c6fc8c3705ca02142dd87050bc2182c3598ec727e65304ae9403d801600640018b230dea065401e8c2b007e0af4adf907c807f0444624403d8016006455a8c4917fe06540018b23002e026c629870b003a1bd40888365057a19f41a681250c0e16b461b80e70bce310200cc0170032071c187801d02da000c0058629046e00fc1c586932c1a4c6c206880d036617bc17c937b19ae0d94194832b03de045c6d6803d04ca0e6c02b8b6a807b3d347ae8f071c061a140fb87470e1600f48d88f4e80af1bd44d580f70a26147c13290e9168d00fe00e8017003200fc005801d046e000c02b806107f20acc639806d18b501860058003046e015c132862920fa03dc08b9319072d015e37a8b5116560fe447b871102a6215c3dc843d089a2d1c1fb8e73263100fe11b90c5307e00fc4d98095003d00fe09e8003001618a42b5868d24360d54294977f1d260e7c7aa401fa0665cd200cc01f0016005c00e800300321a4c206950f00c200fc132805708020e741638af515ca420c57f4057869a327c36e8aff1e1e33e201fca87023e2d445ad812900990066005801f0dea0654431876510ca20f400e801915be19c4565401980161bd40ca8865107a20cc446816d000618a401f85bb00ae0994ac2950901ee41f498986070db21b74306860f0252049c08d8cef1312263467c80190e461ae43f387f90eb612840338ce1303e058c3468397095a3b52033c88d102a178445d91770d5e49dca34857f071211b202bc00b0dea0654431876510ca20f40018b510ce22cf201fc6f51102208c432883d007e0994a8480f70dba04a46778c6901da339a01fcb6b16a22d940338b2a803f005c00e8003001600fc00f8401032a4c6ca8782e501c62bfa00fc6f5193e5ddc07b834d20fa220440a888d022e181c36c86dd087a208c4298939003e015c03fc40d00c306a43858df8803f2bd45728aff15da007c3c2902480af214c49c8cd722ba10140308057135614842b5879b1935018663985c71a31015e1b2801f22ba1b3c202953d0c0100fe0b6800300161bd4132839b073e0f5454388650f7a1efc42391550fe61d0c01f8b2b2636543c17296c716e900fe3d586f51102208c38887c90ef22194423883310ae09945b588ff11f609a4187803f13561b4c5b085190a4a1aec8a98089043e06940ec403f84ca0d9433e803f0b76015c5ba90ef1759015e1b2825f061e1a3c9978339245201fc8f381dc807f2dac5b2865d2f6a2d6a00bc017007e071c0058c491716000c591801d02da026c629870b00ae0a6c1c586932c1a10344068c37185a068c1df80e51881015e13186f52eee219483e87a501ad00fe00b800b00062c8c00e816d07a61eec3e0809b223e1cec0304017802e00740058057038e034414d83ff007e0e2c349960d081a20343858bcd03460efc5eb917501cb1c148b340d18016000c982816d01a25ddc0e386f501ee21941a6907d00821e94306860f0c12039406bc8570f260da47e986d7064e035c8e8874505de0b12072c3d511f623fc5a887bd023a1c8a068c00b0c52034202bc017003a002c0b5800302da015c98d82e501c905ae6fe968081cb4c1407286f501ee21943d28fd3150e04a45a840e582d603da02bd3050dea0a6c07b8057193e21941a687a50c0e05ac7e980e52a7e114a072c8650e621e947e9836901c905ae5e18129153d03463ab8bae802f002c001801716462e2c1318c4906d218a4148801d02da0f4c3dd87c10136447c39d8061218604f4b158237186e07a42f0868d23f63d747a5820f074e17da030cb8b04c60da437a8ab51bfa60cc83e89ab206e1e4cc078eeb0589005e0058003260a18a4148801d002e4c6c20680d100c258ac442937a81a3584438586850d861cac7af4061881a034434281a900c20d542948f5481a30e2c385861d1d8237e200bc00b0006007414d816b002e04f4b15823703d247ec0cb81c501a224e20b5c00b00064c143148291003a005c861813d2c5608dc0f4868d23f6065c3f0820f038a5cd449c91c90cda3d5402e8354802f002c14d80030c520a4400e8017260a18a434682fd2cd6045c21e893910a617bc66b8f5c802f4c1437a80f720fa045c21e88531272005a02bd30507aa23ec47f8b0d150e1ef4b3580f7069a010408d860d0c1e1c8a00ec00b003a000c591812d00ae01ce615806d1821015e005801d00062c8c314807300ae0b0c346806b1b7d049637a834d20fa327c36e843d010a4be4a878c4117fe03b62ee85c680af002c00e8003164604b407686290d1a04d402b96ef1fe104465c489aa81db0074005800316462e2c314826302ed007608880ed0016044413283c700e606040928a2707f20074127907c803b002c08883c7025a000c0398181013629b43858265024a289c1fc862914ae1c142f0969114de18740c4868d026a05ac70687a900d6007415f41898dea278c43285e7107a1dac52f4181878e002c50583ff05a904460c080730312000c0058b6b13ee18a43468b3d0a4204448088b650a52502c03595a11b7e05fc79c41898006002c5b580730c52) (q (ReplayFast.packedGroup 6 0xb9442b8ba10d5e1acc4598d2e8013005c0268043004a000c290811d015e0a6c6fe880d001102beaa787fb0a42541c9a093a702362f3410e86af0d661c2c349854712162faa012c5212a9e00941b486d710ae217c4188605043a1fec07b983305362ad420683928087013400b81130a42553c02183690ff61b5c14d83ff10be1a4c61b95791855010e5c58bc317ae14dc2ee8f0f0bfa2a7c415823710162074114402597160f1c5054017809a0094157812d000634a462486f917be0da41ff80af0a82006400b89ab00861f4cb5383551e560fd41c58056815f006468c865d135621ec66b8d050a260d5440d90b3092e408a00bc01701c1009602680af004a025402682af015e009400c85410006148408e8155023e1f4cb538f2b071e0e2c81881bc823f1484157868b002e14a46a1811b053637f4488800882371fec1288be8802f0abc345845b002e4432012c5410a420abc00180d701e21c34672873d004a2e3407b829b17165b2c1b487fb1a76055c69e40f18a8216dc97c97ed11a201ac294868b0bd502be02682af0236006432e8003009a148408e82af0236006466b85ef01e21c2c08f812b015e0eac2948db905863fc208fcdf903820a6c1c286f90f1234e45ff81a7156903c634590150a525f4c22d80f11fd90476a338c4f2ade2f9208dc04d022703dc5c58c4106d217747f840f78df2048a00bd255232a005a06bcc4f078e29aa04ac04326fd01b62ec8698809b01b40268b6b16365904584404d80da013407b870d012a038c0898c450dfe035c86c92e510d621c4055895912b6202c4208731101a57e4b9282932a2a1ad4243865281af4dfc97280d70155044e07b83cb2c82281434980ab25c903de04a80e3022603dc62290d910d240ac8bf80ab12b2256c40681c92b0d03de04a964101ed044e38086ff1a0503de3798bc70e021c3c435887110d223dc42087312056204c5ca963117b611a448a81f125ca51dc2bc861712b2256c5d981b7179d02560018c432c822f62026c06d18922f7c1ff86f9000634a40268bdf136a26c4071883310f634b442b888d104e07f435a86d32b0e55341aa85230a2e0d9c2ec8405040a1d443e8840b07b2166469786171dba10d43978279062a578439e95fc809b000c6948d05012a33bc29a86f9136a26c40018d2901c61c14696938928860134113844b087e0f5408e86130e51025637c80951a0a150437c80e31a5a20cc43181fd08d2210c85e83550226521204acd0501c6335c38281791a5901b604a806d023e000c04a806d01ee046c38681270a7e049405490eb2e1237c2093d2e514360e2c3498309162a0ffc967979f1631049629f845b0c8643acb8492e51bba0b2450d411b812a01b4290811b023f4b9450d880d20e1046e5a9853082233b0c29840f792064b92036c09516462c341ff86f90a42541c5ad87110f92000c5b7825116e618540368b51235217642ee8b650a8e50041c58b2b01ee2d1cb2d87f481ef151c96b93031f262dd2036c00316de2c341ff86f904a22dcc30a85212a0e2d6c43190bd0e1a599c59580f702220064861886f0cba17b403695f28223000c5b786f910c642f41288b730c2a599c59580f7168e20cc42b89f72b2a05ec1d0825f062639545ba40f7a5ea39cc3b340e78e161a047c6404ba59e21cc41883912d62012a06bc0250c2e599a04ac09501c6035c073852125ca4d2429885dd170e30f484383fb101a2fea073c52118a625141e886b504f61c0c3dd86d1080a42bc42c885f0bb217742f285e10fd620c46208c370a8e4fec51093db0c0a124c10e8223044a11942338e81156a55acafe833b0ba9038e38586810c2a587415397370a1a038c1b98e230d92004c7d2925481c70a9c30a870b0d021f94b9b8f87059d035e07180d681cb4b3c438873101ca56aa071c52125ca4d24298840107fe0fe42ee8a9b173220345e940d7812a035c37c852101c6176407385dd0d2609c412893fb1a41039e2ec85dd01ce0a6c0b583ff101a2f5a073c6f90a42218c9a08711217a1f241288be914da3484111817b0a8e2bf42e7880d259a31dc98195fd0742068c12f83e70e7a34d2071c6f900e646a41ff8be881af148406b86fd215a1c3c435887110e61cc44188605043a038a072c6b50da9038e37c88f70dae0d9420e840d10660ffcb7540d78df2148407183ff01ad038e5f480891799035e8d481fd06a503461888c291f225fb204ac521000602546279349189658c47df92e4812b02542b7946700060344b1882a71f7e004c06b816d02c6436cb07831d206a0dfc20280030a424b9444091a917ca31d41ea8cf3106217642ee92210f76347c699875925ae05ba06bc52125ca22044328711137a29ac63a88310e621ee43e485fd0c0a17642ee85e50bc605ec1128d1f07424c0c0d18ce31ee253f4ac940d18006148406883ff25ca07f4698409580060252068cbe126922f9204ad4670a42025406896311f7e541a068c0950a4203441ff950681a302245f0409b918e333a04acbc92c82342a044c5e100e717f4984958680db185c76082811ab5019e37c971a80c31be42f340578dde2432023c4571ab500f637b86f91849005e361872b1f06354415b8dc520c2005a00ec68900d20f8200bc6c30e563f22001c0210005002e25a86470a79000e0058003002e18a402389471202) (ReplayFast.packedGroup 6 0x45dcaa692ff1a55007e00f8043000614a401b85af00aa118c6808cdb192e559c6604055a59e21ac405804b19463324aae8ce88097259401cc74d0a3e320200fc0430012002c01c813d046a000c1ba823726f64314206801f037e1884aa0921b08be368cb85842f0f9e4adc5c8865b00961c2c153867e8073000c01c8d0b186226845714039801600241ba867d0006010ca3380550e160a9cb188e7f145206f40aa870519f600e442686af2d6501561ba8683132e000c02d85ef0d0614a467d82a500a9016e341867d0a52000c0aa805b00961b0c8a3405baa1e3aa4140845f1bc901562f78cfb298a0152021c00b0012010c02cc09306ea08dc9bd95cb263207ac2068275025e1e72021c0090016000c1ba867d28ce010c02d80592c6200e4b18870b054e39fc0de808100ae40d4af088990822496425297171d4501662d786830d86016480e88010e5603dc200876080b70dd433e80032a1e28a402c870b054e39fc2c4823b00c62b2202cd2e51a52342c6568cf315f234c42f0812b2d71010e004800b28ce0dd402180590e160a9cb188e7f155600e6001805b0dfa33ec03e8039194501f637e90ad2ac2349a02dcd0b15f231d42f38d1e80b3000c1ba8683132e3ab4025c0590d861a0c0b695f10e1e21c443487312056012cad59587080a33ec20e85bb0246062c0c8805a809734946838ca90bc2012a02dc6b52b0e40147728e9f09ee15dc1018c9721ce342202ccd291a1632b469880db1a65010e1ba867d2a1e010c38582a71cfe2b12021c3b51366000c02c855f090200bc0ad8c1f038223c496b9745245a17dc28784050bae34a46858cad2a6634c200bc73f02160c32005c0090086016c00b8283015200541ba873f1c1e0a1c07982a1054620346e98081061a06d430b800b005d016e00480431f12005a024cc4314c20f2c6944043802e0024001837501e6010c0248aaf080a016c87883910d5e113c761405b9a52342c1aa83e2809314a42db8683088240443a68dfa808700241ba85b7002e071c157830f01264f644e5824d110e2934b97848f0d861d3c34181150fbe012439540178012010c00b85b30296016c14180a9024204c202dc00328ce016c6948d0b15f2313c53585e100f9016e0018a51259e21cc41892e5100228d426540178086002400b82832b1602a42db8287144a0c6c04b40178086002400b83490b6e09d44d9875c802f000c00b82868087010c00485b306ea0c3c02d82830e7e005486f8e0f04a60a8c05c92cf10d240ac0678dd3222e029412e830d0ee210740dc823c819f052c76185ef1d2e561c2d240b9829616cc09080b9020a374c052c6170649016e0a585b3055e000c4ef80f51cf219141538aaf1cc6104c19f829d22ca1eac1b6913b019e5152021c04300b60024520848106ea000c05286fd1bf6294496785b70d0621c47fe884108d204b4692950f020600e2052c0091482000c00b80a4825b1bf409683cb112a312a096ca692ac6299a095c535111a223c40588170ab23574c0341278832095a092c02f2e2a115c16b864082474ca49ea84810866173a08dc6af0d6630fc69941058e561b0c74d40e38b66052c0908e97262208340828e5681af04b45b5409b852a295a00dc0d716dd002607180090136006c08f811b0239047e1e6835c823b23944f440e38012026c00d8b3d026a1a4c62d8baf18220ffc13086f9000632b41b48865206e1cc417282e7196622cc3578ba081ab443422d878109c9006e06a8009013602ac380870f10d2204c00180e10036444449f8a8d0716103440696a70f9a1e6a055cb310792301200dc09b0012035400180e10d164b9449f8a8d2c1a4c6c00d81b3060602ac8cc40e19f6a2cda06ac009175e30441ff809b167a098437c8c9b000632b46538369106640dc432888d05ca1e9498d8c5b2e3e32cc60788b28137026c06a8009181259045d3409b81c6038406a800925ca24fc04d8a8c82371a4c49f92e481c7038406a800901c6046c972893f151a0ffcb06840d0e5a301460681a30486301a08dcba32a5a2eaa089c6fd0e1e21a4815811307963014b5c8c0c822728b4b5c8a3281ef30c4a968c4a81c3000c00480d518161bf45d483ff22fd03560048ca70012304400480d501c600245d783ff01c2035437c870d196203dc65981132c22316a089c6110d6a0ffc37c93a081ef185c65887030d6a5acc0fe85dd06aa17cc65040e180123044070800901ed01b637c887b0f8a21944238833111a1cac98f88bb0e2e0a2c5e68d1100da31aa07bc6f9175e326c07183ff139e32c2070c00901ab000c65640d186fa0f241e589ee815f2d341e48c248157368c92a409b8716006c98d83030c2e3782024c3cb0091021604d8c1a809b16f41e48200808716dc068403999f606ea012c1210296027a00cc1292735005e07c8a6a8013000c02682af00120f2400b837d188600641e792e5101a02aa00ccc390032308c97292cf01560e2c34980d48033006432e81c92ac20e441e78085080a04acb15803920a24dea00bc0090a4201341e483cd0006005c01280430a421ddc2908531259e17642f0887316fe20c438681630a8e181410e80e5170e18543e9963704b1010e3bb8b84804b0fcc4068300802f14841e48777170217742984009809a000c00b954f001234a46248bdf04c20ffc1b490371066))) (q (q (ReplayFast.packedGroup 6 0x53a4a2e91fb031a01d202cd74f2e66185c92a8f1d050a1574211907e80ab5cccba788e100fe08cc0e089b3183e00ba024c00b000e012402a85b711a10156078804301f2044c51b40498012002c2f7801b009216dc80c80550ece02a414340558c2a18e413e8ebd05d650ba024c007003616dc2f7868b2031010e06880d6807b40b478b401b9d86335a00bc5dd219624a2005c00b000e000c01c8017003600f400a801f0d26000c51492e510662be4656885704a225acac68d310236333a00dc0070006025400a40178006001c01c8017003500e677a8d28803701fc001803d1452006a00fc0af19e5006e9728d1f18ea2be4679853701d9005e00580070006005432e85ad016a08cc125401582e2006a005c0070006002c77a8b550bc2578c070400b8006342c0018d290bc22be4627840128ce0e1465640078012002c00a828301523e240058009000e005414180a905060dd400b8e0f00320b6c0d58ddd0249005e39f870d05420a8c02c8017061a37741c594011bf100560058003000e005400f8043038e0abc00483750d264dec20286f3259e21ac01c8c4311ee31ba01cc039061e4b3c29890f110e6178c2f286bb1062181496788710e62000436b897512ee440a021c007002a002400f809303560dd43498054803f000c0058007002a1a4c02140158016000c37e801f0006005400482af061e543c02440018a3e1bf4387853110d621c443985e30001012602480850dfa37ec38780430a2a21ac4388873038e00063fe873110620002021ca2925c9005600186fd002a007e00f86b3009237ec29094890e1d007e0598a68802b00241ba8007002a007c52640158006012437e8dfb0a4242b438785dd10e620c4302821d083a10142eb8ae90446296a005c009000e002c00a870d0e7e010c02d81630356149c349937f061a185c76e8da90b6a11746d185490c8e16aa02dc04306ea0a0c39f80150a520d5470782a10546016c0799565021201742dc8623093a37741d88de080bb1cf44f3830c80b70a0c70782a30542016c09085b902963a3a02dd58b0e7e0dd4141870d0e7a005c186825d042e37e420e883f1271010e39f80430356149c34980590619010e14183751396005470782a10546010c090924d0b72041402cc6171e8e36a2021c28306ea272c38692f50e7a005c0a1400b800e15bc1578003001634a46278ccf0a3e010c02c8af900e205b40b1823707aa14a41cb84630f763b2478f87591c7901666798d29080225ac65640438006002c6948ccf0a3e00246279467000e025402180591a662f143598d1f101a31d41fc93a680b3000ca878c7507f2000c6948ccf0a3e26f44e082af061e0462021d467189e2be42008881106229ac111860480331c340b0400b800600241ba800728ce34a4627800b008619f40d585270d2600640498055846e4dec9ec81f914e25c042a38406803331d46798af90032347ca05889d019a024499888b50619010e0018009000e519c6948c4f001633cc1ba8a6b0086024c4e58a4d04be5cbc699821d0b921acc1fc8c752c622034af880828087000c694800b14d633cc1ba8af90802010c6998f0f0b921acc36e825f2f164e7a021c0031a5229ac57c82230e1a543c1c3808f0a8e05d2005c00b0356409a005c003195a0dd4535800b15f2272c9ec8275110e0cf400fc375139609d44438aa9156629f46ad8d8b02ce4bac20c9318801710041119594800f016400380550b5e002400f80150506002c157830f00861b0c02d92cf10d240ac43887311a1a07544c98bd480b74b3c434902b00fa56aa021d2cf10d240ac435880b050602a41da86171b524ac421e8457005e056c02185570ab614cc08b805d033a23bc16c82d10845010e14180a9002a337435a95871d6e17640214059800e01542d7954f0012007c1418ce1193630dc682852100b214a46618f5108860e7c1cd85e880b3341429080151a1e0a0c03986b50bb2335c02186c31eb60e6c1284043876a374c96b400780aa002400f80070b5e0a0c05483550a520054021872b0d86404a021c5af050602a41aa8529002a0f6c6d48ff3087a018c0448469194d001e02d8009003e005498f80550b5e0a0c00580070e1e21ac43488730ee640ac4188043080a027400a8283055e0dd439f8059083a09fc10e82a1054650e40d1955f19d631140eb8322813b1c3c434902b00861b0c03ec6b52b0e40742ec8f5b080a05b4187837504fe3f141688341157e079a003c009003e005402d86c30e5601542d78009003e0a0c7ad800b02da0abc187800306ea01641ea8fc50f7a1eec3e087830eb21cec00398db073e370474d818521160524a9a8ee11aca03ec0a8405b8012007c6d4843d002a4c7c02a805b00c61c3c435880b215633ac1378c8c80c732c467b83a51a59016e004801f00aa002c35a8617002a4c7caa782af00b2543c478805b0e1e54aca62886b064629640e4880b2109016e0ca8cd72d6501560058009003e0a0c88680a902da0abc1ea87bf0efe0a0c886837501520d5400a8055186e343c37c81fd04f61004202937b15c9015600a931f0506443405483550a520154361872b215e335c2f0835302463fe46534055ab160dd4141910d015205b41da8da908b226cc01784851ab6056c60f85cb032e1074a698405038e0dbc2f78cd707c6027479840438e0a) (ReplayFast.packedGroup 6 0xd2a02ec615008e0d2a02bc00900161c34003814b0b72010c02b827d071a0aa414c87d32c322ff41de82f30b2e1654b3284050d5e344cbe0908d2a6243c409040578c2a58dc1a5802f0dde445c023847900621c94adc81690be90106020868b2e665c546ad96f280831a2c2dc97150c4601ba012c0290012002c012804100a75ab40314041804a002400580530c2a1c2c01480070b5e14a4020805714ba020c321863b1e22053404795f9302a01748fd906900d241846f780b7066a10741868405109a5e5403e405d80a61c2c014800b0b5e18540128009000e010402b8a5d0106190c78885290c76023cc0a95f902be05b4aa781a1043a08ec04b8589012201742a6808080bb14a418785ef083600f4beb867f20ea01746de8fe9201e123448940918a520d540ca8e8f1dfa38a49a081cd15e9023e0af870b05560ec432f80110cca37540d085ef047650540a240838e1610a4788807f0c7207cca23407f8a5251ec054910100fd015e115800700ad01fe1aa8e8f1ea236dc1cf82c11645015e017815b1e2101062d7814b0086015c58a92cf10e221cc398883100820f341e5811f2af22c5a020c5290146074435581291d1d009600580530e1600a400480070b5e009402a8149008209f4b99838d05520ef4880841903410106004800b00a6185401480070b5e009402a81490e161914017841f2e2a115c31f81391e2201fcafc981505d2010419697d7031e19fa020c5ef0b5e4cc4034808300ba010474b40838bde335c04f80419dfe36f47f48f9d1ef6010407f82bb048901fe0148053004a002c2d780090c2a001c02a8149005e115cb8a863f1e22057c0a6813909821c2c00182ab0762197c33280111baa068403f85ef04764cdca0a9537019a14cc2738083011207241e486fd14b22d4c4608322811336f47f48ffb0ed2122405540838bde335c04f8dbd1fd23e747fd901b2012010424486910fb5015630a870b02b639fc78d8011220251ea012c00b0b5e1854385800701be01ac0128d5b10ea020a012c04302961304001841f113a17bc00d8055004a3a5c6de8111091a05f406e87d88107002c2d786151bce00bc2a7810f04ae17bc00d84050722009203ecaf515be348c5724075882a00f2038d387055a02dc1b88f1680a7014c01480090016001c18780710c3229742d7868b2e2a18ec31e8f1125c624c403a8aeb20c248dc20e40758a521a2c0b683b90746131c7198dbf20221314805407180a600a4004800b000e1a2cb9985af090201bc0ad815d1e2254d46e3807100ea414c0349061084e451a03ac419033d01c634583bb055a4e0c00880c70196107404095a1039d01beb99802e80b7356c22e806300b300bc0ad8e7f2de20efa029c0290016001c2d8868b00d60f5c02980578086553c06f809b032a17844bc80e280ab16cc2f782b10049014e345804307d2044ca718521322646cc07240298012002c0038029012a00d430a853f1bce0bacb8e40498e1a356c792802e806b1a2cb99974f005e059c00c8991055900a60058007009200a42a080350c2a5a9c6f3838b222e0a0402b84130cfa5d9c1b2805300b201542e140598a5206541aa89ab1a7e1c546a2405380a61bcc02a853111f226aa02ac6f300aa01bc1e492cf10d620cc4f6851f11f101563798971259e11cc43589431065014e0ca83550a5a3fc46248ccb0df2565a01ac0290a8200240058049000e0c3c34597332e9e0fbc39b88e10a5210f46ad802f02b60d7c37d80352a72065c18d805323f601d402c870f00aa21c43f6805b12e21784055405b80de12441e4842508d2178446440598a521a2c1aa805581fa3b6a01ac41908360eec9c3803c80530124004800b000e0154014803500b222e44d9856104fa5ccc88081a0806b002c0048055009200a487f823b012e00d402cc063112100d630a84591bce26cc13e95ea8053002c00480550e1600d4014838d00c6157467f40358016012402a805900b6185400486450bde001c03f816d136601c408b8563030e064c4708e850c8618ec12f807d01060d941b88089082e086c1dd8dcb2856139c01a408999ae07243e686f306ee0f2403789aa806b14a42f78035011236e47988fe51d763fd2044c5290bde02244b880ab0a3e54ac3598c848113026412485a10a46148408040838bde01fc20e84052d4e0dfc1d6808319ae072437983770f65020e2948083010b0e441aa40839b723ddc7988fbb10ce3b6203ec615006201141b881ad01a9011631a841d01d61044022403188ee00c2038c6152e3a3af202dc00900b609f41f6405b8d1e002430a870b0c8a17bc0b68007061e26cc75e8f2b2d4e5d3c31f87af027210ec29484b11bca061c0c9805f1d7219fc02d8dcb10c2335c0e487cd0792030c110806f109e1ce46cb405f8cbe0eb41f8405b8a52191402d843106a9016e6dc8f771fca3fd402f8ed880b3002c00480550c2a0124119823b0322016425f809700e2016c27f407180920644b8e800a806b14a40ca83551a8236e47f28ff5091200d202cc70b0b12393415482ab251e034c75e4055800e0024024800b00aa0162031c61b04fa190202dc41501d5016634597332e9e238417f4055800e00242f7807f0092002c187868b2e665d3c1f783d711c2015402c805b19ae01760e486fd06ee45fa02dc5290d161b0c80f90152002)) (q (ReplayFast.packedGroup 6 0x14000800b0d161854007806328ea01ac00a8529002e004c2dc96371b6e051c0178e8f08f205f40ed8036802700240058001000a001c0079475002a018c34586150e1a599c6f28137005e11e4b94834b00263bc41d9801f1b96006c33f88612f820cd40f2841c80370aaca9b93690211004e386801b002619fc87285090fae393425d401b85561ba425e908f053e017a00bc043014600741aa401581265194ae8802709fa02dc1bc823913160114b97813715522aca007c001000e002c004868b0c2a001431c800f2c6e085c0a396ad0091003e3b38a8b0836272a006c5492e5216ac28385f4800b0024000800b000e003c3858615002a16bc0028237001a005ca3d863b25c611747d284290022539c0cf83b10b39005e002800f0002002c0048007002e47ec00d9185081a08dc30a833901d607bc13e905f0c72072c09787272821006e9bd837900d1005e000800b0012001c00780150b5e00140068529046e185438582b90332067c0a6815f002e48dc1d7853324d6018c44185fb0bde076c3e6900f01120d5200bc2370e164dec6e58017101a007c22e801b085610b4139401f80c600bc4418477095e09b200dc6392d5a1f1cb28976a802f14a42d7870b0bde005c0f5832f01520d5466b900e802f0954752926b065251d2006c09300aa003403480ef20a64da49bd80eb05f643a2006c093031e08dc00b870b033e057c006937b13965824075840d14e218e4045400d81261854385837106f2372c54280a128a600a400f4005802a16bc000800f0c2a1c2c0058009000e00ac2948031000a18ec03592e31f4a5a9c1d183b102b200da002c00700d600240058001002a003c3858615005600c429485af038e00342098417018a05640518f2f1f723b5c6db82c3231200140b9400d800e0024000800b002a003c38586150056006c01885af038e10741bc800d019206c40b28b5c801b1074294870b018a372c0ac83bb09ce028c332865f1e5e3f3476b8db720265fac06c9189069e0034887401b8a5216bc00d85ef005a36f4807817f014500c6000800b0012001c007870b0c2a005401585290b5e08c411c911d018a00c431d90a9028e0e8c7218037823a28da018c001001e1854385800b046200540038239018a0874004802b01be00b420c841b024e0eec04082ab0cbe029c0f080cd0966375a016c04300361edc143402b81265cbc04982310472106420d80c513960efc13e838f008e007e01390e8802b00040078615001600240038015046e04f4b1590c52e3a47ecb478de71d7a15740314015801e00040058009000e010c2db88d1003617bc00a8529050e403c051801d8a42047a00ad835110d003e000800b0012001c345800f0b5e005411b80170a5208dc3459733003a47ec03480ef03de07ac9b4842726f603ac097865b0ebd00763458237002e4b8cba3816d038e0c3c0cc819f0746377491b887f065e4dea00bd715021a01ba00ac5af0d16010c03580150a520e8c0898420802b024cb9780930462106420d93d9270e0eeca40813f03d9003e34597332e9e35c401785b70266056c11b82352a710006000800b000e00240018039002a003c86182370d1a148400b801d08c614a47f3804d0711007611b869302c61c340499319056a236c09789cb05521b8c19840178006003c290868d002a430c00f801d0bb2005c23185291fce110c1c493491905005e98c8117002e4fec68f8c3b07922d7a00ed5f10a4242b40398d308003002c00380090006000400a800f0b5e007c01c816d046e1a3400e8feb088600ac01b804b198100ae049931928ca063c77780652ec10006000800b000e0024001803f0029000600581c7000e00241878003002a1a240b68237001e00042d7801f1e7200742778feb23f6112c71987470e4207d40fb8d0b1a4634a200ec1c7061e118c04984610f5200ec4e540018006001c004800b001e1a2400a983f2c56000429491fb005a486c6fa400f81c232b2000c003000e0054005823700124314b1591fb027a065c3f0820f046a60fc0e3830f051a379401783b7085e0dc444282ad001e007409d8b6700022d0a014c457005e056c0838f10804b356c02c401988ae011c02c400b8012002c014803100a6010401880250052002c00380090056058c30a870d007a190c02b91fb002201a483083350032583c12e802f04b211e41ca908e80af185403e854908f2297421d95fd2fca0ee428382330476372c78b885d1abd00f64d690a90d261c3422e8da30a9211e4afe803d0c72236c18f8361055600442879093077219f411d8dd0807b42a46d1861528f603a488083b9046608ec2638cb9015900ae014814b0016010430a8031004a1c3400485b9009239ac015854908f24f8c2d3843b0a0e05a491b86c51b9619fc20e8861007901262dc870d0012001c854807f0c7249ac01792e308f219ec1d885a6808300c4014800b0012014c01880250e1a00a4004800b000e01c400c804102c6583c34587090e965d1c4c2805b029218ec21492f10c8e097403a981b032d01060128007001600c401480490082229a024c52900d611742a48619085210ac34585b92bfa0e8c323847080831bac30c80488063009401480090016001c02080570306010402e86930082185403e854908f2297444e803111ba57f403485f504660ee203ec6151ab6) (ReplayFast.packedGroup 5 0x8400280090016058c0008079016201dc00182372b325a22001c009000202c403480072a9e01e4b0680033072008c0a483b9043a003c0ca89b72b2a25ca003c0070001002e002800100ee01e49c9800500060004005954f00f25834c1c800d001f4b3c435869f25ca271ca4b83651a3500364a3899d11d60a5c4c7400b800201e4b0680033072002403b88d72c56002c0438701123645fca6286b3292d002e4ab8947133a23ac03089a6800700240008003126e23d41e489c2801300241538001017e002cc1c961d001a5f04b07400d8016039c004400b800201e4b068003126e25344e183f925c900260008009001601ec39f983900f2583400389072a9e4b944e6895713a2245c39586112741002e000800900f25834c1c807b0e7e241c005877b22fd002e483894700da26da004c00100f258340018937129a0fe4000800313861ffc4dd40078176235c32e40058002001c0028021001100160008005307202fc05e8924800f008400080070013002400583cd079222a2005c8c3078e251a004c8ed11420f2c48040078002001403d873f00f258344838023000e051c0a18d5927220874972894712e626dc0338982800f0014000807b0e7e60e405f80bd0d9a001c2dc938d017602c403b8079047a22bc6f78e5d1d35001e01180792c1a60e46ac88d709aa25ec48380bb016208f446686f9106600cc42b886b029e4b3c1aa40058042000c00089370002000c45b83cb138500060108013000a0004004800d000e003c0b18289001618f446d80112e66430c38682b91cd615d423c95fd06c2005c02889fd075a4dea009c005001e0024000800d2e66001cb7986ef0016430c0b182890c761c3431e8025085257f400c8985071610f411b80170c8e004c94191e11b96029c0758411011a0422009d5fd0bb2058c46e85f500d2032c0cb88cf022e10140098015072234b468c8889148a34ba00ac8d51995004e04285fd105620bc40587310ab610e4368400d800e004c00a94750012002c0008005001e1854031816321861c34735854908f25ca4afe80170a0e00346e584b502824dea00bc67d04260cbc06040158002004c002800b001e00240038639220218e421e90c30e1a0ae43498117002a4dd422e80a908f20d5427985d9002e31cc677804f1891005eaa785fd1056202c2ad82b3278632ea00ac4571396105c27f4013800e1a2a007c0090002003cb9980050e1a002c00986150c760054b1b8217100a012200ac61520525c5454585b900de367c27d4013801e001c00080092e66001401a85b90c4600bcb8a8529002e4042007c009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44393 : (runProg 6 (evenMask 217) (s44393,get4 s44393 0) p44393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h52 h54 h56 h63 h64 h66 h91 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s44393 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R Z7830 u52 52),(R u1 Z3 1)⟩,⟨(R u7 Z722 7),Z4774,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1519 62),(R Z5352 u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6955 u44 44),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z263,Z3876,Z263,Z263⟩,⟨Z901,Z4915,Z901,Z901⟩,⟨(R Z1815 u100 100),(R Z5657 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2696,Z7147,Z2696,Z2696⟩⟩,⟨⟨(R u1 Z398 1),(R Z4184 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1064,Z5057,Z1064,Z1064⟩,⟨(R u71 Z2012 71),(R Z5796 u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3021 57),(R (R Z7393 u44 44) u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z568 u44 44),(R Z4547 u124 124),(R Z568 u44 44),(R Z568 u44 44)⟩,⟨(R u57 Z1242 57),Z5200,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2216,Z6795,Z2216,Z2216⟩,⟨Z3472,(R Z7630 u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z769,(R Z4797 u124 124),Z769,Z769⟩,⟨(R u1 Z1663 1),(R Z5371 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z7018 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3980,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z945 91),Z4938,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1897,(R (R Z5685 u100 100) u124 124),Z1897,Z1897⟩,⟨Z2761,Z7179,Z2761,Z2761⟩⟩,⟨⟨Z453,Z4269,Z453,Z453⟩,⟨Z1090,Z5084,Z1090,Z1090⟩,⟨(R u56 Z2047 56),(R Z5830 u124 124),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3318,(R Z7464 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R Z598 u92 92),Z4631,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1313,(R Z5248 u100 100),Z1313,Z1313⟩,⟨Z2236,(R Z6835 u44 44),Z2236,Z2236⟩,⟨Z3528,(R Z7684 u44 44),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z814 1),Z4860,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1720,(R Z5395 u124 124),Z1720,Z1720⟩,⟨(R (R Z2611 u118 118) u122 122),Z7048,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4042 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z984 28),(R Z4977 u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1924,Z5719,Z1924,Z1924⟩,⟨Z2864,(R Z7244 u44 44),Z2864,Z2864⟩⟩,⟨⟨Z485,Z4300,Z485,Z485⟩,⟨(R u7 Z1137 7),(R Z5141 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z6677,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3372,(R Z7497 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z649,(R Z4687 u124 124),Z649,Z649⟩,⟨(R (R u91 Z1391 91) u92 92),Z5273,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6880 u44 44),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3585,(R Z7727 u44 44),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z166,Z3833,Z166,Z166⟩,⟨Z875,(R Z4883 u112 112),Z875,Z875⟩,⟨(R (R Z1762 u66 66) u100 100),Z5538,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨Z2647,Z7094,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z343 7),Z4102,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1021 u92 92),(R Z5022 u112 112),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5759 u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2947 57),(R Z7289 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z526,(R Z4484 u100 100),Z526,Z526⟩,⟨(R u71 Z1174 71),Z5167,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,(R Z6744 u44 44),Z2171,Z2171⟩,⟨Z3428,(R Z7576 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z680,Z4746,Z680,Z680⟩,⟨Z1464,Z5298,Z1464,Z1464⟩,⟨(R u63 Z2407 63),Z6898,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3645,(R Z7806 u52 52),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3707,(R Z7837 u44 44),(R u1 Z7 1)⟩,⟨(R u71 Z736 71),Z4780,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u63 Z1569 63),(R (R Z5356 u100 100) u112 112),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u57 Z2509 57),(R Z6978 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z270,Z3880,Z270,Z270⟩,⟨(R Z911 u66 66),Z4921,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1822,(R (R Z5665 u100 100) u112 112),Z1822,Z1822⟩,⟨(R (R Z2716 u100 100) u124 124),(R Z7154 u44 44),(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z422 65),Z4200,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1073,(R Z5066 u112 112),Z1073,Z1073⟩,⟨(R u71 Z2019 71),Z5803,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3058 121),Z7423,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z577,(R Z4581 u124 124),Z577,Z577⟩,⟨(R u121 Z1271 121),Z5204,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,(R Z6804 u52 52),Z2221,Z2221⟩,⟨Z3500,Z7636,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z781 u32 32),(R Z4838 u100 100),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u65 Z1689 65),Z5378,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z7027 u44 44),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z314 7),Z3988,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 Z958 91),Z4943,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1902,(R Z5693 u100 100),Z1902,Z1902⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7198 u44 44),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z459,Z4276,Z459,Z459⟩,⟨Z1103,Z5111,Z1103,Z1103⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R Z5841 u112 112) u124 124),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3325,(R Z7470 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z615,(R Z4654 u112 112),Z615,Z615⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5252 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2240,(R Z6859 u44 44),Z2240,Z2240⟩,⟨Z3546,Z7707,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z827 1),Z4864,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1726,(R (R Z5401 u112 112) u124 124),Z1726,Z1726⟩,⟨Z2632,Z7062,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z331 71),Z4055,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z999,(R Z4998 u100 100),Z999,Z999⟩,⟨Z1937,(R Z5732 u112 112),Z1937,Z1937⟩,⟨(R (R Z2875 u120 120) u127 127),Z7267,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R Z491 u66 66),(R Z4376 u100 100),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u7 Z1145 7),Z5148,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),Z6717,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3382,(R Z7518 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z653,(R Z4702 u124 124),Z653,Z653⟩,⟨(R u28 Z1409 28),Z5279,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2334,Z6885,Z2334,Z2334⟩,⟨Z3596,(R Z7732 u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3858,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z884,Z4890,Z884,Z884⟩,⟨Z1773,(R Z5549 u124 124),Z1773,Z1773⟩,⟨Z2652,Z7107,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z363 71),(R Z4114 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1038,Z5030,Z1038,Z1038⟩,⟨(R u7 Z1981 7),(R Z5768 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),Z7301,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4496 u100 100),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u56 Z1195 56),(R Z5173 u112 112),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2186 u122 122),Z6757,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3445,Z7605,Z3445,Z3445⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4756 u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1473 u61 61),(R Z5305 u124 124),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2423,Z6910,Z2423,Z2423⟩,⟨Z3653,(R Z7812 u44 44),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,(R (R Z7844 u44 44) u52 52),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),Z4788,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5361 u100 100) u124 124),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u57 Z2518 57),Z6985,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z289,Z3884,Z289,Z289⟩,⟨(R Z916 u66 66),Z4927,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5670 u100 100) u124 124),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2735,Z7164,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z430 65),Z4238,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1077,(R Z5076 u100 100),Z1077,Z1077⟩,⟨Z2024,(R Z5812 u124 124),Z2024,Z2024⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7437,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z585,Z4590,Z585,Z585⟩,⟨(R u121 Z1279 121),Z5225,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,Z6813,Z2225,Z2225⟩,⟨Z3506,Z7668,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z787 96),(R Z4843 u100 100),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u65 Z1698 65),Z5384,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u54 54),(R Z7031 u44 44),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 Z318 71),Z4014,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z971,Z4947,Z971,Z971⟩,⟨Z1909,(R (R Z5700 u100 100) u124 124),Z1909,Z1909⟩,⟨(R u56 Z2826 56),Z7220,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z469,Z4284,Z469,Z469⟩,⟨(R Z1123 u94 94),(R Z5129 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z5855 u124 124),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3335,Z7480,Z3335,Z3335⟩⟩,⟨⟨Z629,(R (R Z4665 u112 112) u124 124),Z629,Z629⟩,⟨(R u91 Z1381 91),Z5260,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2290 u100 100) u112 112),Z6866,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3564,(R Z7716 u52 52),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3808,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z847 65),Z4870,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1734,Z5408,Z1734,Z1734⟩,⟨(R Z2637 u52 52),Z7075,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4076 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1006,(R Z5005 u112 112),Z1006,Z1006⟩,⟨(R (R Z1949 u46 46) u54 54),Z5743,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7275,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z514 u27 27),Z4408,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u71 Z1158 71),(R Z5155 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2131,Z6726,Z2131,Z2131⟩,⟨Z3388,(R Z7557 u44 44),Z3388,Z3388⟩⟩,⟨⟨Z664,(R Z4716 u124 124),Z664,Z664⟩,⟨(R (R u28 (R Z1416 u27 27) 28) u32 32),Z5286,(R (R u28 (R Z1416 u27 27) 28) u32 32),(R (R u28 (R Z1416 u27 27) 28) u32 32)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6889,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3611,(R Z7789 u52 52),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3862,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z888,Z4904,Z888,Z888⟩,⟨Z1790,(R Z5567 u112 112),Z1790,Z1790⟩,⟨Z2658,Z7119,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z367 71),(R Z4144 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1049,(R Z5037 u112 112),Z1049,Z1049⟩,⟨(R u7 Z1990 7),Z5775,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7332,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4506 u100 100) u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u96 Z1210 96),Z5183,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2200,(R Z6762 u52 52),Z2200,Z2200⟩,⟨Z3451,Z7615,Z3451,Z3451⟩⟩,⟨⟨Z705,Z4762,Z705,Z705⟩,⟨(R (R Z1496 u94 94) u125 125),Z5330,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2449 u112 112),Z6927,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3661,(R Z7821 u52 52),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R (R Z7849 u44 44) u52 52),(R u1 Z18 1)⟩,⟨(R u71 Z751 71),(R Z4792 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5366 u112 112),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u121 Z2541 121),Z7011,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z296 u66 66),Z3973,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z940,Z4931,Z940,Z940⟩,⟨Z1879,(R Z5676 u100 100),Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7168 u44 44) u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z443,Z4257,Z443,Z443⟩,⟨Z1082,Z5080,Z1082,Z1082⟩,⟨(R u56 Z2038 56),(R (R Z5821 u112 112) u124 124),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7454,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z594,Z4604,Z594,Z594⟩,⟨(R u28 Z1291 28),Z5230,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2232,(R Z6827 u52 52),Z2232,Z2232⟩,⟨Z3519,Z7679,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z798 96),Z4849,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u65 Z1704 65),(R Z5390 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2602,(R Z7036 u52 52),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z322 71),Z4031,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z976,(R Z4972 u112 112),Z976,Z976⟩,⟨Z1920,Z5712,Z1920,Z1920⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7239,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z476,Z4295,Z476,Z476⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5133 u100 100),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),Z6281,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,(R (R Z7484 u44 44) u52 52),Z3353,Z3353⟩⟩,⟨⟨Z641,Z4675,Z641,Z641⟩,⟨(R u91 Z1387 91),Z5268,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z6875,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3570,(R Z7723 u44 44),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z162,Z3828,Z162,Z162⟩,⟨(R u65 Z854 65),(R Z4876 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,(R Z5528 u100 100),Z1746,Z1746⟩,⟨Z2643,Z7081,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z339 7),Z4086,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1015,(R Z5014 u112 112),Z1015,Z1015⟩,⟨Z1957,(R Z5754 u112 112),Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z7284,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4472 u100 100),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u71 Z1167 71),Z5161,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6736,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3422,(R (R Z7562 u44 44) u52 52),Z3422,Z3422⟩⟩,⟨⟨(R Z676 u46 46),(R Z4739 u100 100),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1447,(R Z5292 u112 112),Z1447,Z1447⟩,⟨Z2401,Z6894,Z2401,Z2401⟩,⟨Z3633,(R Z7794 u52 52),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3868,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z894,Z4910,Z894,Z894⟩,⟨Z1805,(R Z5582 u124 124),Z1805,Z1805⟩,⟨Z2662,(R Z7124 u44 44),Z2662,Z2662⟩⟩,⟨⟨Z386,Z4176,Z386,Z386⟩,⟨Z1054,(R Z5045 u124 124),Z1054,Z1054⟩,⟨(R u7 Z1996 7),(R Z5784 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7379 u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z557,Z4535,Z557,Z557⟩,⟨(R u96 Z1222 96),(R Z5196 u100 100),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2210 u44 44),Z6786,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3458,(R Z7625 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z714 7),Z4768,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1507 62),Z5334,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2453 u127 127),Z6940,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3670,Z7826,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,Z7831,(R u1 Z4 1)⟩,⟨(R u7 Z723 7),Z4776,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1520 62),(R Z5353 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6956,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨Z267,Z3877,Z267,Z267⟩,⟨Z903,Z4916,Z903,Z903⟩,⟨(R Z1816 u100 100),(R Z5658 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z7149,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z415 65),Z4189,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1067,Z5059,Z1067,Z1067⟩,⟨(R u71 Z2013 71),(R Z5797 u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7395 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z573,(R Z4548 u124 124),Z573,Z573⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5201 u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2217,Z6801,Z2217,Z2217⟩,⟨Z3489,(R Z7632 u52 52),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z771,Z4815,Z771,Z771⟩,⟨(R u1 Z1666 1),(R Z5375 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),Z7021,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3981,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u91 Z948 91),(R Z4940 u100 100),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1898,(R (R Z5687 u100 100) u112 112),Z1898,Z1898⟩,⟨Z2764,Z7185,Z2764,Z2764⟩⟩,⟨⟨Z454,Z4271,Z454,Z454⟩,⟨(R Z1098 u54 54),(R Z5086 u124 124),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u56 Z2049 56),(R Z5833 u124 124),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3319,Z7465,Z3319,Z3319⟩⟩,⟨⟨Z599,Z4632,Z599,Z599⟩,⟨Z1322,(R Z5249 u100 100),Z1322,Z1322⟩,⟨Z2237,(R Z6837 u52 52),Z2237,Z2237⟩,⟨Z3530,(R Z7687 u52 52),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3786,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z817 1),(R Z4861 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,(R Z5397 u112 112),Z1723,Z1723⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7049 u44 44),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4044 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z987 28),(R Z4993 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1925,(R Z5723 u124 124),Z1925,Z1925⟩,⟨(R (R Z2872 u120 120) u127 127),Z7247,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R Z487 u66 66),(R Z4306 u124 124),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u7 Z1139 7),Z5142,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z6681 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,Z7498,Z3373,Z3373⟩⟩,⟨⟨Z650,(R Z4688 u124 124),Z650,Z650⟩,⟨(R (R u91 Z1392 91) u92 92),(R Z5275 u124 124),(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6881 u52 52),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3586,(R (R Z7728 u44 44) u52 52),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z184,Z3839,Z184,Z184⟩,⟨Z877,(R Z4885 u112 112),Z877,Z877⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z5540 u124 124),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2648,(R Z7103 u44 44),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z344 7),Z4103,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1022 u92 92),Z5023,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5761 u112 112),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7290 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4488 u100 100) u112 112),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u71 Z1175 71),Z5168,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,Z6747,Z2177,Z2177⟩,⟨Z3430,Z7583,Z3430,Z3430⟩⟩,⟨⟨Z683,(R Z4749 u124 124),Z683,Z683⟩,⟨(R Z1469 u61 61),Z5299,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 Z2409 63),(R Z6899 u52 52),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3647,(R Z7808 u44 44),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3708,(R (R Z7838 u44 44) u52 52),(R u1 Z11 1)⟩,⟨(R u71 Z739 71),(R Z4782 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5357 u100 100),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u57 Z2512 57),Z6981,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z271,Z3881,Z271,Z271⟩,⟨(R Z913 u66 66),Z4923,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1825,(R Z5666 u100 100),Z1825,Z1825⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),Z7157,(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4208 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1074,Z5067,Z1074,Z1074⟩,⟨(R u71 Z2021 71),(R Z5805 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7433,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z579,(R Z4582 u124 124),Z579,Z579⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5206 u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2222,Z6805,Z2222,Z2222⟩,⟨Z3501,Z7638,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z783 u32 32),(R Z4839 u100 100),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1692 65),(R Z5380 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2570,Z7028,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z315 7),(R Z4002 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z961 91),Z4944,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1903,(R Z5694 u100 100),Z1903,Z1903⟩,⟨(R (R Z2770 u118 118) u125 125),Z7199,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z461,Z4278,Z461,Z461⟩,⟨Z1105,(R Z5113 u124 124),Z1105,Z1105⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z5843 u112 112),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3326,Z7471,Z3326,Z3326⟩⟩,⟨⟨Z620,(R Z4655 u112 112),Z620,Z620⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5253 u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2241,Z6860,Z2241,Z2241⟩,⟨Z3547,(R Z7708 u44 44),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z840 65),(R Z4866 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1727,Z5403,Z1727,Z1727⟩,⟨Z2633,(R Z7064 u44 44),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z332 71),Z4058,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1000,(R (R Z5000 u100 100) u124 124),Z1000,Z1000⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5736 u112 112) u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7269,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z492 u66 66),Z4386,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u7 Z1146 7),(R Z5150 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),Z6720,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3384,(R Z7520 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z654,(R Z4703 u124 124),Z654,Z654⟩,⟨(R u28 Z1410 28),Z5281,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2336,Z6886,Z2336,Z2336⟩,⟨Z3606,(R Z7778 u44 44),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3859,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z885,(R Z4892 u124 124),Z885,Z885⟩,⟨Z1787,(R Z5557 u124 124),Z1787,Z1787⟩,⟨Z2655,Z7111,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z364 71),(R Z4116 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1044,Z5031,Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R Z5769 u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R Z7303 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z541,(R Z4497 u100 100),Z541,Z541⟩,⟨(R u56 Z1198 56),(R (R Z5176 u112 112) u124 124),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6759,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3446,Z7607,Z3446,Z3446⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4758,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1485,(R Z5308 u124 124),Z1485,Z1485⟩,⟨Z2438,Z6916,Z2438,Z2438⟩,⟨Z3654,(R (R Z7813 u44 44) u52 52),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R Z7845 u44 44),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),Z4789,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u96 (R u91 Z1585 91) 96),Z5363,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨(R u57 Z2522 57),Z6987,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z293,Z3885,Z293,Z293⟩,⟨Z917,Z4928,Z917,Z917⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5672 u100 100),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2738,(R Z7165 u52 52),Z2738,Z2738⟩⟩,⟨⟨(R u65 Z431 65),Z4239,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1078,Z5077,Z1078,Z1078⟩,⟨Z2030,(R Z5817 u112 112),Z2030,Z2030⟩,⟨(R u63 Z3228 63),(R Z7440 u44 44),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z587,Z4601,Z587,Z587⟩,⟨(R u121 Z1280 121),Z5226,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,(R Z6814 u44 44),Z2226,Z2226⟩,⟨Z3509,(R Z7669 u44 44),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z790 96),(R Z4844 u100 100),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u65 Z1700 65),Z5385,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z7032 u44 44) u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z319 71),Z4018,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z972 28),Z4948,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1911,(R (R Z5703 u100 100) u124 124),Z1911,Z1911⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7227,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z470,Z4289,Z470,Z470⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5130 u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2083,(R Z5858 u124 124),Z2083,Z2083⟩,⟨Z3337,(R Z7481 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z631,(R (R Z4666 u112 112) u124 124),Z631,Z631⟩,⟨(R u91 Z1384 91),(R Z5261 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6867 u52 52),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3566,Z7717,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R u65 Z849 65),Z4871,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,(R Z5410 u124 124),Z1735,Z1735⟩,⟨(R Z2638 u52 52),Z7076,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4077,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1008,Z5006,Z1008,Z1008⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5745 u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7277,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z515,(R Z4414 u124 124),Z515,Z515⟩,⟨(R u71 Z1161 71),Z5157,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z6730,Z2136,Z2136⟩,⟨Z3390,Z7558,Z3390,Z3390⟩⟩,⟨⟨Z669,Z4733,Z669,Z669⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u32 32),Z5287,(R (R u28 (R Z1417 u27 27) 28) u32 32),(R (R u28 (R Z1417 u27 27) 28) u32 32)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6890,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3613,(R Z7791 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3863,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z890,Z4905,Z890,Z890⟩,⟨Z1791,(R (R Z5570 u112 112) u124 124),Z1791,Z1791⟩,⟨Z2659,Z7120,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z368 71),Z4156,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1050,(R Z5038 u112 112),Z1050,Z1050⟩,⟨(R u7 Z1992 7),(R Z5777 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7349 u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z551,(R (R Z4508 u100 100) u124 124),Z551,Z551⟩,⟨(R u96 Z1213 96),(R Z5185 u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2204,Z6774,Z2204,Z2204⟩,⟨Z3452,(R Z7621 u52 52),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z707 7),Z4763,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5331,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6928 u44 44),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3663,(R Z7823 u44 44),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R Z7850 u44 44),(R u65 Z24 65)⟩,⟨Z754,Z4793,Z754,Z754⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5367,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u121 Z2542 121),(R Z7012 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z298 u66 66),Z3975,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z941 u27 27),Z4932,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1893,(R (R Z5678 u100 100) u124 124),Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7169 u44 44),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z446,Z4258,Z446,Z446⟩,⟨Z1084,(R Z5081 u112 112),Z1084,Z1084⟩,⟨Z2041,Z5823,Z2041,Z2041⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7456,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4614 u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1299 28),Z5231,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2233,Z6831,Z2233,Z2233⟩,⟨Z3521,Z7681,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z801 96),(R Z4852 u112 112),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1706,Z5391,Z1706,Z1706⟩,⟨(R (R Z2607 u118 118) u122 122),Z7038,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z324 71),Z4032,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z978 28),Z4973,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1921,(R Z5715 u124 124),Z1921,Z1921⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7240,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z478,Z4297,Z478,Z478⟩,⟨Z1129,(R Z5134 u100 100),Z1129,Z1129⟩,⟨(R u57 Z2099 57),Z6449,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3355,(R Z7485 u44 44),Z3355,Z3355⟩⟩,⟨⟨Z644,Z4676,Z644,Z644⟩,⟨(R (R u91 Z1388 91) u92 92),Z5269,(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2295,(R Z6876 u52 52),Z2295,Z2295⟩,⟨Z3581,Z7724,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z163,Z3829,Z163,Z163⟩,⟨(R u65 Z856 65),Z4877,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,(R (R Z5530 u100 100) u124 124),Z1755,Z1755⟩,⟨Z2644,Z7083,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z340 7),(R Z4093 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1017 u92 92),Z5015,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1963,Z5755,Z1963,Z1963⟩,⟨(R u57 Z2940 57),(R Z7285 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4474 u100 100),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u71 Z1169 71),(R Z5163 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6740,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3424,(R Z7563 u44 44),Z3424,Z3424⟩⟩,⟨⟨(R Z677 u46 46),Z4740,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1455,(R Z5293 u112 112),Z1455,Z1455⟩,⟨Z2402,Z6895,Z2402,Z2402⟩,⟨Z3635,(R Z7799 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3873,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z895,Z4911,Z895,Z895⟩,⟨Z1808,(R Z5653 u100 100),Z1808,Z1808⟩,⟨Z2663,Z7127,Z2663,Z2663⟩⟩,⟨⟨Z387,(R Z4181 u124 124),Z387,Z387⟩,⟨Z1056,Z5047,Z1056,Z1056⟩,⟨(R u7 Z1997 7),Z5790,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z7380,Z3018,Z3018⟩⟩,⟨⟨(R u28 Z558 28),Z4536,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u96 Z1225 96),Z5197,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R Z2212 u44 44),Z6788,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3469,(R Z7627 u44 44),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z716 7),Z4770,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1509 62),Z5335,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2463,Z6941,Z2463,Z2463⟩,⟨Z3671,(R Z7827 u44 44),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R Z7832 u52 52),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),(R Z4777 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,(R Z5354 u100 100),Z1553,Z1553⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6971,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z268,Z3878,Z268,Z268⟩,⟨Z905,Z4917,Z905,Z905⟩,⟨Z1817,(R Z5659 u100 100),Z1817,Z1817⟩,⟨(R (R Z2714 u120 120) u124 124),Z7151,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z418 65),Z4191,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1070,(R Z5061 u100 100),Z1070,Z1070⟩,⟨(R u71 Z2016 71),(R (R Z5800 u112 112) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7397 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z574,Z4571,Z574,Z574⟩,⟨(R u121 Z1268 121),Z5202,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,(R Z6802 u44 44),Z2219,Z2219⟩,⟨Z3495,Z7634,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z776,(R Z4819 u112 112),Z776,Z776⟩,⟨(R u1 Z1672 1),Z5376,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),Z7022,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3983,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z950,Z4941,Z950,Z950⟩,⟨Z1899,(R (R Z5689 u100 100) u112 112),Z1899,Z1899⟩,⟨(R (R Z2766 u118 118) u125 125),Z7187,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z456,Z4272,Z456,Z456⟩,⟨(R Z1099 u54 54),(R Z5103 u100 100),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u56 Z2050 56),(R Z5838 u112 112),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3321,Z7467,Z3321,Z3321⟩⟩,⟨⟨Z602,(R Z4642 u124 124),Z602,Z602⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5250 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2238,Z6838,Z2238,Z2238⟩,⟨Z3531,(R Z7701 u44 44),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3787,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z823 1),Z4862,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,(R Z5398 u112 112),Z1724,Z1724⟩,⟨Z2613,Z7052,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z329 71),Z4050,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z993 u52 52),(R (R Z4995 u100 100) u112 112),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1928,(R Z5725 u112 112),Z1928,Z1928⟩,⟨(R (R Z2873 u120 120) u127 127),Z7262,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R Z488 u66 66),(R Z4307 u124 124),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u7 Z1141 7),Z5144,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z6685,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,(R Z7499 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z651,Z4695,Z651,Z651⟩,⟨(R u91 Z1393 91),Z5277,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6883 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3589,(R Z7729 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3840,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z879,(R (R Z4887 u112 112) u124 124),Z879,Z879⟩,⟨Z1765,Z5542,Z1765,Z1765⟩,⟨Z2649,Z7104,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z361 71),Z4105,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1023,(R Z5027 u124 124),Z1023,Z1023⟩,⟨(R (R Z1976 u110 110) u118 118),Z5764,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2955 121),(R Z7292 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4492 u100 100),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1182,(R Z5170 u124 124),Z1182,Z1182⟩,⟨(R (R Z2183 u110 110) u122 122),Z6749,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3437,(R Z7584 u44 44),Z3437,Z3437⟩⟩,⟨⟨Z689,Z4751,Z689,Z689⟩,⟨(R Z1470 u61 61),(R Z5301 u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 Z2411 63),Z6900,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3649,Z7809,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R Z7842 u52 52),(R u1 Z12 1)⟩,⟨(R u71 Z740 71),Z4785,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5358 u100 100),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u57 Z2515 57),Z6983,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z287,Z3882,Z287,Z287⟩,⟨(R Z914 u66 66),(R Z4925 u100 100),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1831,(R Z5667 u100 100),Z1831,Z1831⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),Z7158,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4232,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1075,(R Z5071 u124 124),Z1075,Z1075⟩,⟨(R u71 Z2022 71),Z5807,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7435,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨Z581,(R Z4583 u124 124),Z581,Z581⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5223 u100 100),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2223,Z6810,Z2223,Z2223⟩,⟨Z3503,(R Z7639 u44 44),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z784 u32 32),(R Z4840 u100 100),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1694 65),Z5382,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7029 u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4004 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z966,(R Z4945 u112 112),Z966,Z966⟩,⟨Z1905,(R (R Z5696 u100 100) u124 124),Z1905,Z1905⟩,⟨(R Z2771 u125 125),(R Z7200 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z466,Z4280,Z466,Z466⟩,⟨Z1108,(R Z5127 u100 100),Z1108,Z1108⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5845 u112 112) u124 124),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3327,Z7473,Z3327,Z3327⟩⟩,⟨⟨Z625,(R Z4656 u112 112),Z625,Z625⟩,⟨(R u91 Z1378 91),(R Z5254 u100 100),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2272,(R Z6861 u52 52),Z2272,Z2272⟩,⟨Z3550,Z7713,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z843 65),Z4868,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,Z5404,Z1729,Z1729⟩,⟨(R Z2634 u52 52),Z7070,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z333 71),Z4060,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1002,Z5003,Z1002,Z1002⟩,⟨(R Z1946 u46 46),Z5738,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2877 u127 127),Z7273,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z493,Z4400,Z493,Z493⟩,⟨(R u7 Z1148 7),Z5151,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z6723,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,Z7536,Z3385,Z3385⟩⟩,⟨⟨Z657,(R Z4704 u124 124),Z657,Z657⟩,⟨(R u28 Z1414 28),(R Z5283 u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2339,Z6887,Z2339,Z2339⟩,⟨Z3609,(R Z7787 u44 44),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z194,Z3860,Z194,Z194⟩,⟨Z886,(R Z4896 u124 124),Z886,Z886⟩,⟨Z1788,(R Z5564 u124 124),Z1788,Z1788⟩,⟨Z2656,(R Z7114 u44 44),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z365 71),Z4128,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1046,(R Z5034 u124 124),Z1046,Z1046⟩,⟨(R u7 Z1986 7),(R Z5770 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),Z7304,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z546,(R Z4499 u100 100),Z546,Z546⟩,⟨(R Z1203 u32 32),Z5179,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6760 u44 44),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3447,(R Z7610 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4759,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1487,(R Z5328 u100 100),Z1487,Z1487⟩,⟨Z2440,Z6920,Z2440,Z2440⟩,⟨Z3656,(R Z7815 u52 52),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R Z7846 u52 52),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),Z4790,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u96 Z1640 96),Z5364,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 Z2535 121),(R Z6988 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z294 u66 66),(R Z3927 u100 100),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z924,Z4929,Z924,Z924⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5673 u100 100) u112 112),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7166,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z436,Z4240,Z436,Z436⟩,⟨Z1079,Z5078,Z1079,Z1079⟩,⟨Z2035,(R Z5818 u112 112),Z2035,Z2035⟩,⟨(R u63 Z3231 63),Z7443,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z590,Z4602,Z590,Z590⟩,⟨Z1288,(R Z5228 u112 112),Z1288,Z1288⟩,⟨Z2228,(R Z6816 u52 52),Z2228,Z2228⟩,⟨Z3515,(R Z7671 u52 52),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z795,(R Z4845 u100 100),Z795,Z795⟩,⟨(R u65 Z1701 65),Z5386,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2589,(R Z7033 u44 44),Z2589,Z2589⟩⟩,⟨⟨(R u71 Z320 71),(R Z4022 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z973,(R Z4950 u124 124),Z973,Z973⟩,⟨Z1914,Z5709,Z1914,Z1914⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7231,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z472,Z4291,Z472,Z472⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5131 u100 100) u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),(R Z5864 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,Z7482,Z3351,Z3351⟩⟩,⟨⟨Z632,(R (R Z4667 u112 112) u124 124),Z632,Z632⟩,⟨(R u91 Z1385 91),Z5264,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6872 u52 52),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3568,(R Z7719 u44 44),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z160,Z3826,Z160,Z160⟩,⟨(R u65 Z851 65),Z4872,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,(R Z5413 u124 124),Z1743,Z1743⟩,⟨Z2640,Z7077,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z337 7),Z4079,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1009,Z5007,Z1009,Z1009⟩,⟨Z1951,(R Z5748 u124 124),Z1951,Z1951⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7281 u52 52),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4415 u124 124),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u71 Z1163 71),Z5159,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2145,Z6731,Z2145,Z2145⟩,⟨Z3413,(R Z7559 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R Z674 u46 46),Z4734,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u32 32),Z5288,(R (R u28 (R Z1419 u27 27) 28) u32 32),(R (R u28 (R Z1419 u27 27) 28) u32 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6892,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3620,(R (R Z7792 u44 44) u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3864,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z891,Z4907,Z891,Z891⟩,⟨Z1802,(R Z5575 u124 124),Z1802,Z1802⟩,⟨Z2660,Z7121,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z369 71),Z4168,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1051,(R (R Z5040 u112 112) u124 124),Z1051,Z1051⟩,⟨(R u7 Z1993 7),Z5779,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7367,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u28 Z552 28),Z4529,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 Z1219 96),(R Z5188 u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2206,Z6776,Z2206,Z2206⟩,⟨Z3454,(R Z7623 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z710 7),Z4764,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5332,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6934,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3665,Z7824,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R (R Z7851 u44 44) u52 52),(R u65 Z25 65)⟩,⟨Z758,Z4794,Z758,Z758⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5368,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u121 Z2544 121),Z7015,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3976,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z942 u27 27),Z4933,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1894,(R (R Z5680 u100 100) u112 112),Z1894,Z1894⟩,⟨Z2757,(R Z7170 u52 52),Z2757,Z2757⟩⟩,⟨⟨Z450,Z4259,Z450,Z450⟩,⟨Z1087,Z5082,Z1087,Z1087⟩,⟨(R u56 Z2042 56),Z5824,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7461,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4616 u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1300 28),(R Z5233 u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2234,Z6832,Z2234,Z2234⟩,⟨Z3522,(R Z7682 u44 44),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z806 u112 112),Z4853,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1712,Z5392,Z1712,Z1712⟩,⟨(R (R Z2608 u118 118) u122 122),Z7041,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),Z4036,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z981 28),Z4974,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1922,Z5717,Z1922,Z1922⟩,⟨(R u63 Z2836 63),Z7241,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z479,Z4298,Z479,Z479⟩,⟨(R u7 Z1132 7),(R (R Z5136 u100 100) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2102 57),Z6473,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3357,(R Z7486 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z646,(R Z4685 u124 124),Z646,Z646⟩,⟨(R (R u91 Z1389 91) u92 92),(R Z5270 u112 112),(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2310,(R Z6878 u44 44),Z2310,Z2310⟩,⟨Z3582,(R Z7725 u52 52),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z164,Z3830,Z164,Z164⟩,⟨Z859,Z4878,Z859,Z859⟩,⟨(R (R Z1760 u66 66) u100 100),Z5533,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2645,Z7084,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z341 7),(R Z4095 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1018 u92 92),Z5016,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5756,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2945 57),(R Z7287 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z523,(R Z4476 u100 100),Z523,Z523⟩,⟨(R u71 Z1171 71),(R Z5165 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2164,Z6741,Z2164,Z2164⟩,⟨Z3425,(R Z7564 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R Z678 u46 46),(R Z4744 u112 112),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1458,(R Z5294 u112 112),Z1458,Z1458⟩,⟨(R u63 Z2404 63),Z6896,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3642,(R Z7801 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3874,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z897,Z4913,Z897,Z897⟩,⟨(R Z1813 u100 100),(R Z5655 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2664,Z7144,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z389 1),(R Z4182 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1058,(R Z5049 u124 124),Z1058,Z1058⟩,⟨(R u71 Z2007 71),Z5791,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7388 u44 44),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u28 Z560 28),Z4540,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1231 u120 120),Z5198,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2213 u44 44),(R Z6789 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3470,(R (R Z7628 u44 44) u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z719 7),(R Z4772 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1510 62),Z5336,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6942 u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3672,(R (R Z7828 u44 44) u52 52),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R Z7835 u52 52),(R u1 Z6 1)⟩,⟨(R u71 Z733 71),Z4779,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 Z1568 63),(R Z5355 u100 100),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2507,Z6976,Z2507,Z2507⟩⟩,⟨⟨Z269,Z3879,Z269,Z269⟩,⟨Z908,(R Z4919 u124 124),Z908,Z908⟩,⟨Z1819,(R (R Z5661 u100 100) u124 124),Z1819,Z1819⟩,⟨(R (R Z2715 u100 100) u120 120),Z7153,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4192,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1072,Z5063,Z1072,Z1072⟩,⟨(R u71 Z2018 71),Z5802,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),Z7408,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z576,Z4574,Z576,Z576⟩,⟨(R u121 Z1270 121),Z5203,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,Z6803,Z2220,Z2220⟩,⟨Z3498,Z7635,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z779 u32 32),(R Z4824 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u1 Z1675 1),Z5377,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2556,(R Z7023 u44 44),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z312 7),Z3986,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u91 Z952 91),Z4942,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1900,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1900,Z1900⟩,⟨(R (R Z2767 u118 118) u125 125),Z7191,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z457,Z4273,Z457,Z457⟩,⟨(R Z1102 u54 54),Z5110,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2052,(R Z5839 u112 112),Z2052,Z2052⟩,⟨Z3322,Z7469,Z3322,Z3322⟩⟩,⟨⟨Z609,(R Z4644 u124 124),Z609,Z609⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5251 u100 100) u112 112),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2239,(R Z6852 u44 44),Z2239,Z2239⟩,⟨Z3545,Z7705,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3789,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z825 1),Z4863,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1725,(R Z5399 u112 112),Z1725,Z1725⟩,⟨Z2629,Z7056,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z330 71),Z4053,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z997,(R Z4997 u100 100),Z997,Z997⟩,⟨Z1931,(R Z5730 u124 124),Z1931,Z1931⟩,⟨(R Z2874 u120 120),Z7265,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z490 u66 66),(R Z4308 u124 124),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u7 Z1143 7),(R Z5146 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),Z6713,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3376,(R Z7508 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z652,Z4696,Z652,Z652⟩,⟨(R u28 Z1408 28),(R Z5278 u112 112),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R Z2321 u61 61),Z6884,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3591,(R Z7730 u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3854,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z882,Z4889,Z882,Z882⟩,⟨Z1771,Z5546,Z1771,Z1771⟩,⟨Z2651,Z7106,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z362 71),Z4108,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1032,(R Z5029 u112 112),Z1032,Z1032⟩,⟨Z1977,(R Z5766 u124 124),Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z7295,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4495 u100 100),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u56 Z1186 56),(R Z5172 u112 112),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6756,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3443,(R Z7586 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R Z699 u94 94),Z4754,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1472 u61 61),Z5303,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2413 63),Z6906,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3651,(R Z7810 u52 52),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3712,(R Z7843 u44 44),(R u1 Z13 1)⟩,⟨(R u71 Z742 71),(R Z4787 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 Z1582 96),(R Z5359 u100 100),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 Z2516 57),Z6984,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z288,Z3883,Z288,Z288⟩,⟨(R Z915 u66 66),Z4926,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5668 u100 100),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2719,(R Z7163 u44 44),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z428 65),Z4235,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1076,Z5074,Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z5809 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7436,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z583,(R Z4584 u124 124),Z583,Z583⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5224,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2224,Z6811,Z2224,Z2224⟩,⟨Z3505,(R Z7665 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3761,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z785,(R (R Z4842 u100 100) u112 112),Z785,Z785⟩,⟨(R u65 Z1695 65),(R Z5383 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2582 u52 52) u54 54),Z7030,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z317 7),Z4012,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z970,Z4946,Z970,Z970⟩,⟨Z1908,(R Z5698 u100 100),Z1908,Z1908⟩,⟨Z2825,Z7201,Z2825,Z2825⟩⟩,⟨⟨Z467,Z4282,Z467,Z467⟩,⟨Z1114,(R Z5128 u100 100),Z1114,Z1114⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R Z5848 u112 112) u124 124),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3328,(R Z7479 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z628,(R Z4660 u112 112),Z628,Z628⟩,⟨(R u91 Z1379 91),(R (R Z5256 u100 100) u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z6865 u44 44),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3563,(R Z7714 u44 44),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z845 65),(R Z4869 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1732,(R Z5406 u124 124),Z1732,Z1732⟩,⟨(R Z2635 u52 52),Z7074,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z334,Z4065,Z334,Z334⟩,⟨Z1003,Z5004,Z1003,Z1003⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5741 u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u56 Z2888 56),(R Z7274 u44 44),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z500,Z4403,Z500,Z500⟩,⟨(R u7 Z1149 7),Z5153,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z6724,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,Z7543,Z3386,Z3386⟩⟩,⟨⟨Z663,(R Z4713 u124 124),Z663,Z663⟩,⟨(R (R u28 (R Z1415 u27 27) 28) u32 32),(R Z5285 u112 112),(R (R u28 (R Z1415 u27 27) 28) u32 32),(R (R u28 (R Z1415 u27 27) 28) u32 32)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6888,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3610,Z7788,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z887,(R Z4899 u124 124),Z887,Z887⟩,⟨Z1789,(R Z5566 u112 112),Z1789,Z1789⟩,⟨Z2657,Z7117,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z366 71),(R Z4143 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1047,(R Z5036 u112 112),Z1047,Z1047⟩,⟨(R u7 Z1987 7),(R (R Z5772 u112 112) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z7306,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z547,(R Z4500 u100 100),Z547,Z547⟩,⟨Z1209,(R Z5181 u124 124),Z1209,Z1209⟩,⟨Z2189,Z6761,Z2189,Z2189⟩,⟨Z3449,Z7613,Z3449,Z3449⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4761 u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5329,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6926,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3658,(R Z7817 u52 52),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R Z7848 u52 52),(R u1 Z17 1)⟩,⟨(R u71 Z749 71),Z4791,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5365,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 Z2538 121),Z6991,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z295 u66 66),(R Z3966 u124 124),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z938 u27 27),(R Z4930 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1871,(R Z5674 u100 100),Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7167 u44 44),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z440,(R Z4248 u124 124),Z440,Z440⟩,⟨Z1081,Z5079,Z1081,Z1081⟩,⟨(R u56 Z2036 56),(R Z5819 u112 112),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7453,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z593 u92 92),Z4603,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1289 28),Z5229,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2230,Z6824,Z2230,Z2230⟩,⟨Z3517,Z7672,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z796 96),(R (R Z4847 u100 100) u124 124),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u65 Z1703 65),(R Z5388 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2590,(R Z7034 u52 52),Z2590,Z2590⟩⟩,⟨⟨(R u71 Z321 71),Z4028,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z975 28),Z4968,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1919,(R Z5710 u112 112),Z1919,Z1919⟩,⟨(R u56 Z2832 56),Z7237,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z473,Z4292,Z473,Z473⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5132 u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z6029,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,(R Z7483 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z635,(R (R Z4668 u112 112) u124 124),Z635,Z635⟩,⟨(R u91 Z1386 91),(R Z5266 u124 124),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z6874 u44 44),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3569,(R Z7721 u52 52),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z161,Z3827,Z161,Z161⟩,⟨(R u65 Z853 65),(R Z4874 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,(R Z5521 u100 100),Z1744,Z1744⟩,⟨Z2642,(R Z7078 u44 44),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z338 7),Z4084,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1012,Z5008,Z1012,Z1012⟩,⟨Z1954,Z5753,Z1954,Z1954⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7283 u44 44),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4416 u124 124),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u71 Z1165 71),Z5160,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6733,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3415,(R Z7561 u44 44),Z3415,Z3415⟩⟩,⟨⟨(R Z675 u46 46),Z4735,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R u28 Z1420 28) u32 32),(R Z5290 u124 124),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨(R Z2347 u125 125),Z6893,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3632,(R Z7793 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3866,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z892,(R Z4909 u100 100),Z892,Z892⟩,⟨Z1803,(R Z5579 u124 124),Z1803,Z1803⟩,⟨Z2661,Z7123,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z370 71),Z4172,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1053,Z5043,Z1053,Z1053⟩,⟨(R u7 Z1995 7),(R Z5781 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7374,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u28 Z554 28),Z4531,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1220,Z5194,Z1220,Z1220⟩,⟨Z2207,Z6785,Z2207,Z2207⟩,⟨Z3456,Z7624,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z713 7),(R Z4766 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1499 u125 125),(R Z5333 u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6935,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3668,(R Z7825 u52 52),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R Z7852 u52 52),(R u65 Z26 65)⟩,⟨Z762,Z4795,Z762,Z762⟩,⟨Z1659,Z5369,Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z7017,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3978,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z943 u27 27),(R Z4935 u124 124),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1895,(R Z5683 u100 100),Z1895,Z1895⟩,⟨Z2758,(R Z7172 u52 52),Z2758,Z2758⟩⟩,⟨⟨Z452,Z4260,Z452,Z452⟩,⟨Z1088,Z5083,Z1088,Z1088⟩,⟨(R u56 Z2044 56),(R Z5826 u124 124),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3317,Z7463,Z3317,Z3317⟩⟩,⟨⟨(R Z597 u92 92),(R Z4624 u112 112),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1302 28),(R Z5247 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2235,Z6834,Z2235,Z2235⟩,⟨Z3524,(R (R Z7683 u44 44) u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3782,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z811,(R Z4857 u124 124),Z811,Z811⟩,⟨Z1714,Z5393,Z1714,Z1714⟩,⟨(R Z2610 u122 122),Z7042,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4041 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z982,Z4975,Z982,Z982⟩,⟨Z1923,(R Z5718 u112 112),Z1923,Z1923⟩,⟨Z2863,Z7243,Z2863,Z2863⟩⟩,⟨⟨Z482,Z4299,Z482,Z482⟩,⟨(R u7 Z1135 7),Z5138,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z6581,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3359,(R Z7488 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z647,(R Z4686 u124 124),Z647,Z647⟩,⟨(R (R u91 Z1390 91) u92 92),Z5271,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6879 u44 44) u52 52),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3583,Z7726,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z165,Z3831,Z165,Z165⟩,⟨Z864,(R Z4881 u124 124),Z864,Z864⟩,⟨(R (R Z1761 u66 66) u100 100),Z5537,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2646,(R Z7091 u44 44),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z342 7),(R Z4096 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1020 u92 92),(R Z5019 u124 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z1973 u118 118),Z5757,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2946 57),(R (R Z7288 u44 44) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4478 u100 100),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u71 Z1172 71),Z5166,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2166,Z6743,Z2166,Z2166⟩,⟨Z3427,(R Z7566 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z679,Z4745,Z679,Z679⟩,⟨Z1461,(R (R Z5296 u112 112) u124 124),Z1461,Z1461⟩,⟨Z2406,(R Z6897 u44 44),Z2406,Z2406⟩,⟨Z3644,Z7802,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z899,(R Z4914 u112 112),Z899,Z899⟩,⟨(R Z1814 u100 100),(R (R Z5656 u100 100) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2665,Z7145,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z392 1),(R Z4183 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1060,(R Z5052 u124 124),Z1060,Z1060⟩,⟨(R u71 Z2010 71),(R Z5794 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3020 57),(R Z7392 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4545 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1235,Z5199,Z1235,Z1235⟩,⟨Z2215,(R Z6791 u52 52),Z2215,Z2215⟩,⟨Z3471,(R Z7629 u44 44),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z720 7),Z4773,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1518 62),(R Z5338 u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6945,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3674,(R Z7829 u44 44),Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44393 ok44393)
