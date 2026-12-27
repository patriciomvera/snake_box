import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s25393 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987274916986924) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 954868679756480564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1810635) (lf 7231817308207136849932) (lf 1810635) (lf 1810635)) (lf 16577781943)) (node (node (lf 9195012228) (lf 136348770959446) (lf 9195012228) (lf 9195012228)) (node (lf 846773498580074636) (lf 105558888218688) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12765570287955625001034) (lf 8191246163922941165590) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3277083)) (node (node (lf 954848892909928580) (lf 1116978477548503068) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107859607) (lf 1117012562409111638) (lf 101717107859607) (lf 101717107859607)) (node (lf 107598678076773038304034852) (lf 8560289139485441769508) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3195211)) (node (node (lf 4228112411) (lf 119852807929896) (lf 4228112411) (lf 4228112411)) (node (lf 869299194305052832) (lf 6493947543058389352456) (lf 869299194305052832) (lf 869299194305052832)) (lf 131407411765419) (lf 3473789))) (node (node (node (lf 1597573) (lf 136347495333899) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 1053958868151468084) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839167571) (lf 828755799320117260) (lf 5839167571) (lf 5839167571)) (lf 210014640652382)) (node (node (lf 11610988677) (lf 864776894657396764) (lf 11610988677) (lf 11610988677)) (node (lf 11745452199) (lf 1116998268757917760) (lf 11745452199) (lf 11745452199)) (node (lf 6241869853) (lf 7305793443383040573466) (lf 6241869853) (lf 6241869853)) (lf 3408169)) (node (node (lf 12416458901) (lf 9150611967044938924060) (lf 12416458901) (lf 12416458901)) (node (lf 136902151184567) (lf 134702523547656) (lf 136902151184567) (lf 136902151184567)) (node (lf 108203214755541699262988326) (lf 8191246172719034187814) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490139)) (node (node (lf 1318945) (lf 1026915279751774252) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 7010510420318724866056) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16040943847) (lf 819740903148535836))) (node (node (node (lf 1409392645) (lf 105562176667712) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 7822284278442500816950) (lf 11745468587) (lf 11745468587)) (node (lf 5704818709) (lf 7305631310497920057364) (lf 5704818709) (lf 5704818709)) (lf 3383707)) (node (node (lf 2214731789) (lf 8633850931400998748188) (lf 2214731789) (lf 2214731789)) (node (lf 12953460911) (lf 1117009263874179144) (lf 12953460911) (lf 12953460911)) (node (lf 1827034) (lf 999900283084193824) (lf 1827034) (lf 1827034)) (lf 3424565)) (node (node (lf 14698127515) (lf 116553870114856) (lf 14698127515) (lf 14698127515)) (node (lf 1581245) (lf 1103490771094913056) (lf 1581245) (lf 1581245)) (node (lf 135805189808295) (lf 1044942878038360132) (lf 135805189808295) (lf 135805189808295)) (lf 3211625)) (node (node (lf 15235063971) (lf 8043645201829859950636) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 999900281473581064) (lf 1630279) (lf 1630279)) (lf 679987) (lf 100064618266664))) (node (node (node (lf 1105927) (lf 136348502523976) (lf 1105927) (lf 1105927)) (node (lf 11068262641749675245580) (lf 8486457137089800208438) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 712789) (lf 7305631311597431685142) (lf 712789) (lf 712789)) (lf 3293455)) (node (node (lf 12013723795) (lf 8486322014807327686684) (lf 12013723795) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 1026937269984608340) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15369789635) (lf 7305676355290286866468) (lf 15369789635) (lf 15369789635)) (lf 3506497)) (node (node (lf 103914654638235) (lf 981890277923356712) (lf 103914654638235) (lf 103914654638235)) (node (lf 864796144030826654) (lf 6124985639985762959368) (lf 864796144030826654) (lf 864796144030826654)) (lf 66527500509225) (lf 3473779)) (node (node (lf 55528894275589) (lf 1035922479141011500) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259986953) (lf 6124985642184786214924) (lf 57729259986953) (lf 57729259986953)) (lf 958517) (lf 126453166161960)))) (node (node (node (node (lf 155655) (lf 4832264203) (lf 155655) (lf 155655)) (node (lf 100617059360931) (lf 1035933474257109044) (lf 100617059360931) (lf 100617059360931)) (node (lf 14832722061) (lf 7231844329804901122060) (lf 14832722061) (lf 14832722061)) (lf 136905708437736)) (node (node (lf 352267) (lf 1117012562409111563) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 1053947873035092032) (lf 4228259887) (lf 4228259887)) (node (lf 12765570287405265141786) (lf 7231844337501482516506) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3440925)) (node (node (lf 10256777044239291965446) (lf 8486457122796149047324) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642841239) (lf 1053968763756265558) (lf 105015642841239) (lf 105015642841239)) (node (lf 1099005867797004452) (lf 855785095410728998) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3342667)) (node (node (lf 6375858207) (lf 1117012562409111592) (lf 6375858207) (lf 6375858207)) (node (lf 5570601027) (lf 8191047997842755108872) (lf 5570601027) (lf 5570601027)) (lf 129207784521898) (lf 3383707))) (node (node (node (lf 1597575) (lf 100064886849590) (lf 1597575) (lf 1597575)) (node (lf 57727649128485) (lf 126450683002932) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107619411) (lf 7305703363693911605260) (lf 6107619411) (lf 6107619411)) (lf 3162371)) (node (node (lf 385041) (lf 981870486713860124) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 9150566950839874437184) (lf 16040452263) (lf 16040452263)) (node (lf 14832853205) (lf 828752502127362080) (lf 14832853205) (lf 14832853205)) (lf 3195179)) (node (node (lf 87970997764232) (lf 94561490010152) (lf 87970997764232) (lf 87970997764232)) (node (lf 12819341483) (lf 1103490769484300296) (lf 12819341483) (lf 12819341483)) (node (lf 128108608643239) (lf 828759099868315690) (lf 128108608643239) (lf 128108608643239)) (lf 3490145)) (node (node (lf 10625612834976808796176) (lf 7084369473998944649260) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042054213) (lf 8191102041038283653128) (lf 55531042054213) (lf 55531042054213)) (lf 1958121) (lf 954848888546885643))) (node (node (node (lf 4630683653) (lf 1026926277485690944) (lf 4630683653) (lf 4630683653)) (node (lf 11745452195) (lf 8486367065097252634678) (lf 11745452195) (lf 11745452195)) (node (lf 1098999269653364884) (lf 7305658332095684329492) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260681)) (node (node (lf 3288604689) (lf 85766739230748) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 128649974693960) (lf 3691421747) (lf 3691421747)) (node (lf 14967062686) (lf 7453376406470775062560) (lf 14967062686) (lf 14967062686)) (lf 3359031)) (node (node (lf 8043492070650799079562) (lf 136347495333928) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559197) (lf 134702523793446) (lf 12953559197) (lf 12953559197)) (node (lf 9076870068535266164902) (lf 1071978769453793374) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391851)) (node (node (lf 12013887651) (lf 94563771940908) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821732469624815622) (lf 8191210127429340741640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2007251) (lf 105562444922920))) (node (node (node (lf 581639) (lf 1026937269984591883) (lf 581639) (lf 581639)) (node (lf 11068532859376786243596) (lf 1035927976699150390) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 991319) (lf 7010501420816051503126) (lf 991319) (lf 991319)) (lf 3227925)) (node (node (lf 1220629) (lf 7822284264148849655836) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 8412697198885266473044) (lf 30239992635415) (lf 30239992635415)) (node (lf 15504007331) (lf 7305703376888051138596) (lf 15504007331) (lf 15504007331)) (lf 3195205)) (node (node (lf 6936696433977169445004) (lf 1116998268757737512) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 175926223028256) (lf 8559955857719852957704) (lf 175926223028256) (lf 175926223028256)) (lf 136904835916005) (lf 3408249)) (node (node (lf 125355869642914) (lf 8634103141776224976940) (lf 125355869642914) (lf 125355869642914)) (node (lf 7047028745) (lf 7010429357724455305228) (lf 7047028745) (lf 7047028745)) (lf 2023543) (lf 94561490010123)))) (node (node (node (node (lf 286739) (lf 5771788299) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 125351037042740) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120959836651660) (lf 828752500785184780) (lf 120959836651660) (lf 120959836651660)) (lf 136905574121656)) (node (node (lf 1400971) (lf 1117018059967332363) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 8412670166292385923136) (lf 7449468971) (lf 7449468971)) (node (lf 999920078253867210) (lf 828752501724708890) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178785)) (node (node (lf 100615985488019) (lf 1026906483659030556) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322647) (lf 9150639022727563657306) (lf 135802505322647) (lf 135802505322647)) (node (lf 1892455) (lf 999900283486847014) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 14966595743) (lf 1053968763756265512) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 8560009900915381501960) (lf 13624713411) (lf 13624713411)) (lf 1639370194860933164) (lf 3506559))) (node (node (node (lf 1335443) (lf 981884780365135883) (lf 1335443) (lf 1335443)) (node (lf 10920940892388331929636) (lf 1053962166686400564) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 102157552558725185994768402) (lf 8560181039900245147660) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3252619)) (node (node (lf 81605370723245044590002182) (lf 1116978477548240924) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 8634112159970596012096) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832803997) (lf 828753601639006240) (lf 14832803997) (lf 14832803997)) (lf 3391789)) (node (node (lf 101165808386184) (lf 954857684640038952) (lf 101165808386184) (lf 101165808386184)) (node (lf 12684976283) (lf 1103486371706159116) (lf 12684976283) (lf 12684976283)) (node (lf 135805324288199) (lf 1044936280431722544) (lf 135805324288199) (lf 135805324288199)) (lf 3424613)) (node (node (lf 105563922088092) (lf 8043600165833586163756) (lf 105563922088092) (lf 105563922088092)) (node (lf 11953940565910645915652) (lf 7453250292487068925960) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15973810352) (lf 1053928081825431563))) (node (node (node (lf 13221568645) (lf 116557292929096) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 981884780365283382) (lf 1417261) (lf 1417261)) (node (lf 5839151127) (lf 8560181044298291658772) (lf 5839151127) (lf 5839151127)) (lf 3195149)) (node (node (lf 5570207763) (lf 1026906483658752028) (lf 5570207763) (lf 5570207763)) (node (lf 1499315) (lf 1053962166686400584) (lf 1499315) (lf 1499315)) (node (lf 761889) (lf 6494001601647080685604) (lf 761889) (lf 761889)) (lf 3522871)) (node (node (lf 15944730714125) (lf 981884780365135912) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309039) (lf 1103490773510832196) (lf 4228309039) (lf 4228309039)) (node (lf 57731273498697) (lf 8191246189211708604484) (lf 57731273498697) (lf 57731273498697)) (lf 3195245)) (node (node (lf 29139809902627) (lf 1116987273641525292) (lf 29139809902627) (lf 29139809902627)) (node (lf 126457193447558) (lf 8560181037701221892104) (lf 126457193447558) (lf 126457193447558)) (lf 2023603) (lf 5771689991))) (node (node (node (lf 1630343) (lf 1117009265149542484) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 8634058111277509328950) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120868937) (lf 7305658333195195957270) (lf 8120868937) (lf 8120868937)) (lf 3211543)) (node (node (lf 10182981059645083369476) (lf 8633941003393546321948) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11437512784544503578646) (lf 8486529211176512684116) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 59930162520101) (lf 909828290805055524) (lf 59930162520101) (lf 59930162520101)) (lf 3162439)) (node (node (lf 8117414155484147122316) (lf 126450682888232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691421857) (lf 7010438362724686807048) (lf 106115691421857) (lf 106115691421857)) (lf 1925227) (lf 3506553)) (node (node (lf 125355869642884) (lf 100060390408244) (lf 125355869642884) (lf 125355869642884)) (node (lf 12175328513094792527882) (lf 8191020978444014092300) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8121147447) (lf 94562832187403)))) (node (node (node (node (lf 1106053) (lf 125353654517812) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 116554004594740) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 8781388846397831544844) (lf 6375989319) (lf 6375989319)) (lf 2007229)) (node (node (lf 80999653353768227677749252) (lf 1117021359777448042) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 981890277923536960) (lf 11879702699) (lf 11879702699)) (node (lf 999919527894007962) (lf 828753601236353050) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227943)) (node (node (lf 10805764233) (lf 8634058096983858167836) (lf 10805764233) (lf 10805764233)) (node (lf 9076626847213796245654) (lf 1103463281693196296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61029808365607) (lf 8191210143922015158310) (lf 61029808365607) (lf 61029808365607)) (lf 3359067)) (node (node (lf 12819095703) (lf 864785690750517292) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 7305649318299359805448) (lf 14161600707) (lf 14161600707)) (lf 7449960495) (lf 85770966990876))) (node (node (node (lf 872488965) (lf 1116992772475125814) (lf 872488965) (lf 872488965)) (node (lf 58826892337187) (lf 1117018059967332404) (lf 58826892337187) (lf 58826892337187)) (node (lf 14698569923) (lf 7305604288900155785236) (lf 14698569923) (lf 14698569923)) (lf 3318163)) (node (node (lf 1433735) (lf 774704902646890524) (lf 1433735) (lf 1433735)) (node (lf 11215841098488869093392) (lf 981901273039798344) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 778331) (lf 828759099197227040) (lf 778331) (lf 778331)) (lf 3244337)) (node (node (lf 10404368998033204142090) (lf 1116987273641295912) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 104466222563482) (lf 1103489670777962516) (lf 104466222563482) (lf 104466222563482)) (node (lf 127008828350631) (lf 8560181059691454447664) (lf 127008828350631) (lf 127008828350631)) (lf 3408231)) (node (node (lf 2886000675) (lf 9150404810258172526636) (lf 2886000675) (lf 2886000675)) (node (lf 15369674949) (lf 855785093397463048) (lf 15369674949) (lf 15369674949)) (lf 974931) (lf 94560953106443))) (node (node (node (lf 11074183301) (lf 9328836680) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 1116992771199664182) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641470487) (lf 7305604289999667413014) (lf 52232641470487) (lf 52232641470487)) (lf 3162383)) (node (node (lf 10403094675) (lf 7822239228152575868956) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 1117018059967332424) (lf 1466515) (lf 1466515)) (node (lf 7181475939) (lf 8560036937906308562980) (lf 7181475939) (lf 7181475939)) (lf 3375425)) (node (node (lf 10478164982626875817996) (lf 1116992771199516712) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953575599) (lf 5682227753418909384712) (lf 12953575599) (lf 12953575599)) (node (lf 57731273269289) (lf 8781650087062056714310) (lf 57731273269289) (lf 57731273269289)) (lf 3482023)) (node (node (lf 55528357437477) (lf 8486457131592242069548) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259987013) (lf 5534689831825006821388) (lf 57729259987013) (lf 57729259987013)) (lf 1108019663920054450) (lf 125351036780551))) (node (node (node (lf 9740205138888510980100) (lf 126452897726550) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846773498580123812) (lf 9150611981338590085174) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52233044189267) (lf 999900282413105174) (lf 52233044189267) (lf 52233044189267)) (lf 3326231)) (node (node (lf 10537312389) (lf 981870486714122268) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957911) (lf 9150621005030519259220) (lf 101717107957911) (lf 101717107957911)) (node (lf 107598678076773038304280644) (lf 7305766427282834440228) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293511)) (node (node (lf 2214846487) (lf 1026937269984591912) (lf 2214846487) (lf 2214846487)) (node (lf 106115557105825) (lf 8559964864919107715080) (lf 106115557105825) (lf 106115557105825)) (lf 13355938164705535475786) (lf 3375485)) (node (node (lf 56628003282983) (lf 1026920777309929524) (lf 56628003282983) (lf 56628003282983)) (node (lf 15772377291) (lf 7305586270103599759372) (lf 15772377291) (lf 15772377291)) (lf 7986798679) (lf 1026915279751708683))))) (node (node (node (node (node (lf 155653) (lf 105557411659787) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 105558888153140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663117) (lf 7305604284502109274124) (lf 1663117) (lf 1663117)) (lf 2039929)) (node (node (lf 1138699) (lf 1026940568519524363) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 981890277923422272) (lf 1433647) (lf 1433647)) (node (lf 12765570287955625000986) (lf 8560181045397803286550) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3293467)) (node (node (lf 1237015) (lf 954848888681562140) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 1035953265466703958) (lf 135802102669479) (lf 135802102669479)) (node (lf 128108474425509) (lf 828755801064947750) (lf 128108474425509) (lf 128108474425509)) (lf 3244363)) (node (node (lf 6375596059) (lf 125351037157416) (lf 6375596059) (lf 6375596059)) (node (lf 869298094524989600) (lf 7010456377123196321800) (lf 869298094524989600) (lf 869298094524989600)) (lf 130857656139978) (lf 3506557))) (node (node (node (lf 1138823) (lf 136348770959412) (lf 1138823) (lf 1138823)) (node (lf 57727649128487) (lf 1117009263874179124) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107603027) (lf 7453250294686092181516) (lf 6107603027) (lf 6107603027)) (lf 210014640652350)) (node (node (lf 11611119757) (lf 85766739132444) (lf 11611119757) (lf 11611119757)) (node (lf 12819226795) (lf 8412697187890150195264) (lf 12819226795) (lf 12819226795)) (node (lf 761941) (lf 6125057710773940551712) (lf 761941) (lf 761941)) (lf 3457321)) (node (node (lf 12416360585) (lf 8634112140179386712092) (lf 12416360585) (lf 12416360585)) (node (lf 16711622839) (lf 1103486371437723656) (lf 16711622839) (lf 16711622839)) (node (lf 108203214782563847118569510) (lf 8560181054193896308774) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3539291)) (node (node (lf 35736342749213) (lf 1035922479140732972) (lf 35736342749213) (lf 35736342749213)) (node (lf 1613893) (lf 7231871349203642138632) (lf 1613893) (lf 1613893)) (lf 16040943791) (lf 819740897712504843))) (node (node (node (lf 2483134469) (lf 105562445103168) (lf 2483134469) (lf 2483134469)) (node (lf 11611234467) (lf 864791189785149494) (lf 11611234467) (lf 11611234467)) (node (lf 102762974726246480931749908) (lf 828752501322055700) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3178761)) (node (node (lf 3288473613) (lf 9150359765465805717532) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 119852807929928) (lf 12953460909) (lf 12953460909)) (node (lf 14967062686) (lf 1071957877122252832) (lf 14967062686) (lf 14967062686)) (lf 3473717)) (node (node (lf 10671579283) (lf 5771788328) (lf 10671579283) (lf 10671579283)) (node (lf 1548461) (lf 1103473179177041956) (lf 1548461) (lf 1548461)) (node (lf 9076870068535266394310) (lf 999907981276201030) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309929)) (node (node (lf 11476983971) (lf 8412580083304722071596) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 1044936277747367944) (lf 56630687899719) (lf 56630687899719)) (lf 13651122103079349665842) (lf 100059182333963))) (node (node (node (lf 73735) (lf 136348770959432) (lf 73735) (lf 73735)) (node (lf 11068532859376786292772) (lf 8634031089679745056822) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839167561) (lf 6272631657866327261206) (lf 5839167561) (lf 5839167561)) (lf 3326223)) (node (node (lf 14161207443) (lf 8633895967397272535068) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461588500) (lf 1035944469373567060) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15369789603) (lf 7453250307880231714852) (lf 15369789603) (lf 15369789603)) (lf 3522881)) (node (node (lf 121506572230805) (lf 1026926274868150312) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 828743704423596040) (lf 1581121) (lf 1581121)) (lf 13282128667113555558440) (lf 3539315)) (node (node (lf 125905692565667) (lf 1053936877918928940) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028805) (lf 6272559594774731063308) (lf 7047028805) (lf 7047028805)) (lf 2040053) (lf 128652189450280)))) (node (node (node (node (lf 155659) (lf 116557292929076) (lf 155659) (lf 155659)) (node (lf 127005338427555) (lf 116553870278708) (lf 127005338427555) (lf 127005338427555)) (node (lf 1810629) (lf 7305631306099873546252) (lf 1810629) (lf 1810629)) (lf 1121531563521933496)) (node (node (lf 614411) (lf 1117012563684425818) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 1116998268757803072) (lf 7449485359) (lf 7449485359)) (node (lf 122610245066955) (lf 7305631313796454940698) (lf 122610245066955) (lf 122610245066955)) (lf 3473693)) (node (node (lf 84023517546408279781031942) (lf 8634031075386093895708) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 1117019159478976598) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003056068993060733092) (lf 882806693175001126) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277139)) (node (node (lf 10805829787) (lf 1035953265466703912) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 6125039683181291503624) (lf 5033746499) (lf 5033746499)) (lf 7315742821) (lf 3408255))) (node (node (node (lf 1204363) (lf 954863182198259723) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 128649974693940) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839151171) (lf 891813890684928012) (lf 5839151171) (lf 5839151171)) (lf 3187075)) (node (node (lf 647185) (lf 1026906483658653724) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 8486529200181396406336) (lf 16040583343) (lf 16040583343)) (node (lf 1810651) (lf 7010501426313609642016) (lf 1810651) (lf 1810651)) (lf 3244331)) (node (node (lf 101165808402580) (lf 819749693805658152) (lf 101165808402580) (lf 101165808402580)) (node (lf 12819341467) (lf 1103463281961631756) (lf 12819341467) (lf 12819341467)) (node (lf 135805726957799) (lf 7305703380186586021930) (lf 135805726957799) (lf 135805726957799)) (lf 3514795)) (node (node (lf 10805829789) (lf 819749695013699628) (lf 10805829789) (lf 10805829789)) (node (lf 55531042021381) (lf 8560036922513145774088) (lf 55531042021381) (lf 55531042021381)) (lf 16040927409) (lf 981870486713761803))) (node (node (node (lf 9463472261) (lf 1035933476740448320) (lf 9463472261) (lf 9463472261)) (node (lf 15772016811) (lf 9150449851752004452406) (lf 15772016811) (lf 15772016811)) (node (lf 1098995421161226388) (lf 7231889370199221420052) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293449)) (node (node (lf 1204243) (lf 954848888547082268) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 136347495612488) (lf 3557187619) (lf 3557187619)) (node (lf 778333) (lf 8560181050895361425440) (lf 778333) (lf 778333)) (lf 3408183)) (node (node (lf 1286173) (lf 100060390408232) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 1103490771497566246) (lf 12684992669) (lf 12684992669)) (node (lf 9076870067985174806694) (lf 7305793463174249873470) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441003)) (node (node (lf 15235113123) (lf 1026915279751938092) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 7305793433487435923464) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2007219) (lf 9060286504))) (node (node (node (lf 1122439) (lf 1053958868151468043) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 1053942375477067830) (lf 97318390292645) (lf 97318390292645)) (node (lf 8120885321) (lf 7305649325995941199894) (lf 8120885321) (lf 8120885321)) (lf 3277077)) (node (node (lf 29139004465171) (lf 8043645193033766928412) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307581975) (lf 8486484175180238897236) (lf 34638307581975) (lf 34638307581975)) (node (lf 15772442819) (lf 855785095276511268) (lf 15772442819) (lf 15772442819)) (lf 3260741)) (node (node (lf 8117288054694580748428) (lf 116553870278696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1441187619047604256) (lf 5682272789415183171592) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 16712016103) (lf 3424633)) (node (node (lf 1026915284114751620) (lf 9150611975841031946284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532526851584983048) (lf 7231790286609372577804) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 991351) (lf 819749693805658123)))) (node (node (node (node (lf 548883) (lf 9328836660) (lf 548883) (lf 548883)) (node (lf 1035923583015338118) (lf 126450682888244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 7010501415318493364236) (lf 5302214727) (lf 5302214727)) (lf 893021)) (node (node (lf 1663115) (lf 1053968765970890854) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 8486457142587358347328) (lf 4228243495) (lf 4228243495)) (node (lf 999920078253867162) (lf 7010501423015074758682) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277089)) (node (node (lf 819742003734659206) (lf 1035913683047989276) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 8634112179761805312100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 61029942616135) (lf 1044936279760633894) (lf 61029942616135) (lf 61029942616135)) (lf 3539285)) (node (node (lf 10671579287) (lf 1117019159478976552) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 6125057697579801018376) (lf 14161584323) (lf 14161584323)) (lf 1957999) (lf 3539327))) (node (node (node (lf 1597587) (lf 1026920777309929483) (lf 1597587) (lf 1597587)) (node (lf 10920940888539839889416) (lf 1117012562409111604) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14698586323) (lf 8560199054298754662412) (lf 14698586323) (lf 14698586323)) (lf 3260675)) (node (node (lf 1302667) (lf 774704901304713244) (lf 1302667) (lf 1302667)) (node (lf 35737416605713) (lf 9150620994035402981440) (lf 35737416605713) (lf 35737416605713)) (node (lf 1810589) (lf 7305658338692754096160) (lf 1810589) (lf 1810589)) (lf 3457325)) (node (node (lf 1269787) (lf 94563771711528) (lf 1269787) (lf 1269787)) (node (lf 12819194011) (lf 1103490769752735756) (lf 12819194011) (lf 12819194011)) (node (lf 135805324288167) (lf 7305766433879904206896) (lf 135805324288167) (lf 135805324288167)) (lf 3457381)) (node (node (lf 1335331) (lf 8412535047308448284716) (lf 1335331) (lf 1335331)) (node (lf 14295802051) (lf 8191120055436793167880) (lf 14295802051) (lf 14295802051)) (lf 958563) (lf 1116978478555529244))) (node (node (node (lf 10000375941) (lf 5771952135) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 1026920777310076982) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376054855) (lf 8781695095570539806740) (lf 6376054855) (lf 6376054855)) (lf 3244301)) (node (node (lf 1812127763) (lf 1053928081825628188) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 1117012562409111624) (lf 12282388643) (lf 12282388643)) (node (lf 193520355475488) (lf 828753601907441700) (lf 193520355475488) (lf 193520355475488)) (lf 3244351)) (node (node (lf 18143888187405) (lf 1026920777309929512) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228309023) (lf 1103509465343000646) (lf 4228309023) (lf 4228309023)) (node (lf 57731273498665) (lf 8560181070686570725444) (lf 57731273498665) (lf 57731273498665)) (lf 3285391)) (node (node (lf 55528088969251) (lf 954857684774584364) (lf 55528088969251) (lf 55528088969251)) (node (lf 15436669062) (lf 8781541966586139164680) (lf 15436669062) (lf 15436669062)) (lf 1859795) (lf 9060401192))) (node (node (node (lf 1122313) (lf 119856096297046) (lf 1122313) (lf 1122313)) (node (lf 103915728511141) (lf 9150566945342316298294) (lf 103915728511141) (lf 103915728511141)) (node (lf 991305) (lf 8191102048734865047574) (lf 991305) (lf 991305)) (lf 3227927)) (node (node (lf 10537312403) (lf 9150449837458353291292) (lf 10537312403) (lf 10537312403)) (node (lf 11437512780695877238806) (lf 8634103163766457532500) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 59930430971941) (lf 999900283352629284) (lf 59930430971941) (lf 59930430971941)) (lf 3211591)) (node (node (lf 8117414157133615890572) (lf 136347495497768) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691389105) (lf 7305586267904576503816) (lf 106115691389105) (lf 106115691389105)) (lf 61030211084387) (lf 3539321)) (node (node (lf 1368103) (lf 954863182198259764) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 8559955859918876213260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 974951) (lf 954857684640038923)))) (node (node (node (node (lf 1138821) (lf 126450682724359) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 981901273039798324) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 828753600296828940) (lf 7449731143) (lf 7449731143)) (lf 1810621)) (node (node (lf 9887580933094851559428) (lf 774704900767809564) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879702695) (lf 1026926274868330560) (lf 11879702695) (lf 11879702695)) (node (lf 1810525) (lf 7453250302382673575962) (lf 1810525) (lf 1810525)) (lf 3260711)) (node (node (lf 12416458903) (lf 9150566931048665137180) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651826838) (lf 1103464381204840456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 61029808136231) (lf 8560145025396877279270) (lf 61029808136231) (lf 61029808136231)) (lf 3391835)) (node (node (lf 14966579351) (lf 94562832252972) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 8191093033839028895752) (lf 15235342531) (lf 15235342531)) (lf 7449927759) (lf 85764591550475))) (node (node (node (lf 1409359877) (lf 105557948629003) (lf 1409359877) (lf 1409359877)) (node (lf 10994466657705893576714) (lf 1117019159478976564) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698569875) (lf 7453178241490100633620) (lf 14698569875) (lf 14698569875)) (lf 3326211)) (node (node (lf 1433759) (lf 7822194192156302082076) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 1026937269984591944) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 778327) (lf 7305703374689027883040) (lf 778327) (lf 778327)) (lf 3309873)) (node (node (lf 10404368998033136959498) (lf 100059182432296) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 104466222497946) (lf 1103490770289606676) (lf 104466222497946) (lf 104466222497946)) (node (lf 135805726941383) (lf 882809992917844030) (lf 135805726941383) (lf 135805726941383)) (lf 3424615)) (node (node (lf 11208532131) (lf 864785691287486508) (lf 11208532131) (lf 11208532131)) (node (lf 14295801989) (lf 882806691161735176) (lf 14295801989) (lf 14295801989)) (lf 974899) (lf 94567328481320))) (node (node (node (lf 13221666949) (lf 125353654517832) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 954863182332723254) (lf 59926672416805) (lf 59926672416805)) (node (lf 47834326425623) (lf 8191048005539336503318) (lf 47834326425623) (lf 47834326425623)) (lf 3211535)) (node (node (lf 12013707411) (lf 819740899860201500) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 1117019159478976584) (lf 29140480991253) (lf 29140480991253)) (node (lf 7181492323) (lf 6494019616045590200356) (lf 7181492323) (lf 7181492323)) (lf 3408193)) (node (node (lf 10478164980977407000588) (lf 105557948629032) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 7305541231908302716936) (lf 12953575583) (lf 12953575583)) (node (lf 66527500738633) (lf 8781695123058330501190) (lf 66527500738633) (lf 66527500738633)) (lf 3359091)) (node (node (lf 55528894308389) (lf 8634031084182186917932) (lf 55528894308389) (lf 55528894308389)) (node (lf 40136939708425) (lf 5682263784414951669772) (lf 40136939708425) (lf 40136939708425)) (lf 991349) (lf 125351036780555))) (node (node (node (lf 79791760605864921497911300) (lf 126450683002891) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 792728653582860428) (lf 8634112154473037873206) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51133398212635) (lf 7305766419586253045782) (lf 51133398212635) (lf 51133398212635)) (lf 3162395)) (node (node (lf 14295474325) (lf 1026906483658915868) (lf 14295474325) (lf 14295474325)) (node (lf 105015777091751) (lf 9150639019429028773972) (lf 105015777091751) (lf 105015777091751)) (node (lf 107598678076773038304280612) (lf 8560145024297365651492) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342663)) (node (node (lf 4228128799) (lf 1035944469373550632) (lf 4228128799) (lf 4228128799)) (node (lf 106115288670369) (lf 6051225685288554807304) (lf 106115288670369) (lf 106115288670369)) (lf 13355938164705535475754) (lf 3391869)) (node (node (lf 56628540153895) (lf 1035927976698888244) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314768067) (lf 6051225687487578062860) (lf 129207314768067) (lf 129207314768067)) (lf 7986798647) (lf 1026915282369413164))))) (node (node (node (node (node (lf 286725) (lf 105562444922932) (lf 286725) (lf 286725)) (node (lf 88859811120685952419553286) (lf 981890277923356724) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14832722117) (lf 6051252709085342334988) (lf 14832722117) (lf 14832722117)) (lf 1693419988264583272)) (node (node (lf 106507) (lf 1035947770391609434) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 1026926274868215872) (lf 3288719403) (lf 3288719403)) (node (lf 12765570287955624935450) (lf 6051252716781923729434) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3375389)) (node (node (lf 10256632915856606773254) (lf 8043735265026314502172) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802102669463) (lf 1053967664244621398) (lf 135802102669463) (lf 135802102669463)) (node (lf 128108474179749) (lf 828759099599880230) (lf 128108474179749) (lf 128108474179749)) (lf 3260747)) (node (node (lf 4228112407) (lf 126450683002920) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 7305604282303086018568) (lf 4765294659) (lf 4765294659)) (lf 130857656139946) (lf 3539325))) (node (node (node (lf 1204359) (lf 864791188308672523) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 119852807929908) (lf 57727112241161) (lf 57727112241161)) (node (lf 5704933443) (lf 8191120057635816423436) (lf 5704933443) (lf 5704933443)) (lf 210014640521278)) (node (node (lf 774704907278172292) (lf 954848888546983964) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040452267) (lf 8486484164185122619456) (lf 16040452267) (lf 16040452267)) (node (lf 761885) (lf 6272631663363885400096) (lf 761885) (lf 761885)) (lf 3522857)) (node (node (lf 12416458889) (lf 9150620974244193681436) (lf 12416458889) (lf 12416458889)) (node (lf 16711688377) (lf 1103489669972656136) (lf 16711688377) (lf 16711688377)) (node (lf 131407277777123) (lf 8560289140584953397286) (lf 131407277777123) (lf 131407277777123)) (lf 3318163)) (node (node (lf 35736342732817) (lf 1053936877918650412) (lf 35736342732817) (lf 35736342732817)) (node (lf 46734143692867) (lf 7305658325498614562824) (lf 46734143692867) (lf 46734143692867)) (lf 16040911023) (lf 864776894657298443))) (node (node (node (lf 4630618117) (lf 981890277923356683) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 8043645207327418089526) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510330671253) (lf 7231862348601457147924) (lf 121510330671253) (lf 121510330671253)) (lf 3211529)) (node (node (lf 2214731785) (lf 819740897712701468) (lf 2214731785) (lf 2214731785)) (node (lf 105564995961004) (lf 125351037157448) (lf 105564995961004) (lf 105564995961004)) (node (lf 14967062686) (lf 7305766425083811184672) (lf 14967062686) (lf 14967062686)) (lf 3506485)) (node (node (lf 14698143899) (lf 125351036878888) (lf 14698143899) (lf 14698143899)) (node (lf 1548445) (lf 134702523777060) (lf 1548445) (lf 1548445)) (node (lf 8781695141208057757862) (lf 1044943977549987910) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342697)) (node (node (lf 12013854883) (lf 8486367059599694495788) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 7305766411889671651336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023669) (lf 100064886702120))) (node (node (node (lf 188423) (lf 116557292945492) (lf 188423) (lf 188423)) (node (lf 11068532859376786292748) (lf 9150539923744552026166) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8120885333) (lf 6493992586751244533782) (lf 8120885333) (lf 8120885333)) (lf 3178773)) (node (node (lf 14161240211) (lf 9150404801462079504412) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 1053958868151484500) (lf 1499191) (lf 1499191)) (node (lf 15772475619) (lf 828759099465662500) (lf 15772475619) (lf 15772475619)) (lf 3547567)) (node (node (lf 103914654638229) (lf 1035933474257109032) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356162593) (lf 7305577260705321746440) (lf 35738356162593) (lf 35738356162593)) (lf 13282196222757367775272) (lf 3252619)) (node (node (lf 125905692565637) (lf 1116987273641639980) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899512329) (lf 6493920523659648335884) (lf 4899512329) (lf 4899512329)) (lf 2007269) (lf 136347495235595)))) (node (node (node (node (lf 286731) (lf 116553870114827) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 5771952180) (lf 127005875298467) (lf 127005875298467)) (node (lf 1613965) (lf 6272631652368769122316) (lf 1613965) (lf 1613965)) (lf 136905708437688)) (node (node (lf 1155211) (lf 1035953267949748324) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 954868679890862144) (lf 3154468903) (lf 3154468903)) (node (lf 122610245066907) (lf 6125057707475405668378) (lf 122610245066907) (lf 122610245066907)) (lf 3490077)) (node (node (lf 12282159251) (lf 9150539909450900865052) (lf 12282159251) (lf 12282159251)) (node (lf 105015642742935) (lf 1117021358502264918) (lf 105015642742935) (lf 105015642742935)) (node (lf 1099004218327990436) (lf 891813892429758502) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391829)) (node (node (lf 10805829783) (lf 1053967664244621352) (lf 10805829783) (lf 10805829783)) (node (lf 5570617411) (lf 7305631303900850290696) (lf 5570617411) (lf 5570617411)) (lf 7315742765) (lf 3441023))) (node (node (node (lf 1335435) (lf 954863185889493046) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 136347495612468) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107586627) (lf 7305766414088694906892) (lf 6107586627) (lf 6107586627)) (lf 3195139)) (node (node (lf 647199) (lf 1035913683047612444) (lf 647199) (lf 647199)) (node (lf 8781505959783715651750) (lf 8634103152771341254720) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832853149) (lf 7305649331493499338784) (lf 14832853149) (lf 14832853149)) (lf 3309867)) (node (node (lf 101165137297544) (lf 864785690750451752) (lf 101165137297544) (lf 101165137297544)) (node (lf 12685041835) (lf 1103464381473275916) (lf 12685041835) (lf 12685041835)) (node (lf 131407277777095) (lf 999900283755282474) (lf 131407277777095) (lf 131407277777095)) (lf 3375461)) (node (node (lf 12953329823) (lf 7822239236948668891180) (lf 12953329823) (lf 12953329823)) (node (lf 11953868501719538221060) (lf 8781397851398063046664) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1958065) (lf 1026906486007955484))) (node (node (node (lf 10000343173) (lf 1116998268757737483) (lf 10000343173) (lf 10000343173)) (node (lf 15771984035) (lf 954863182198407222) (lf 15771984035) (lf 15771984035)) (node (lf 9003002017000365523092) (lf 7453250299084138692628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326217)) (node (node (lf 1543675923) (lf 85767678754844) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 1026940568519524424) (lf 3557187603) (lf 3557187603)) (node (lf 6376103969) (lf 8781695102167609573408) (lf 6376103969) (lf 6376103969)) (lf 3424567)) (node (node (lf 18143888236565) (lf 954863182198259752) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 134703463465030) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 8191246185913173721150) (lf 1908841) (lf 1908841)) (lf 3457387)) (node (node (lf 8338730055520019054755) (lf 1035922479140896812) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 7453367386077380771848) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023651) (lf 9328721960))) (node (node (node (lf 1237127) (lf 1117009264881107028) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 8412697182392592056374) (lf 97318390292621) (lf 97318390292621)) (node (lf 696393) (lf 8560027923010472411158) (lf 696393) (lf 696393)) (lf 3293461)) (node (node (lf 46732801187861) (lf 8412580074508629049372) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437260579116744491030) (lf 8634058127770183745620) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15772442787) (lf 882806693040783396) (lf 15772442787) (lf 15772442787)) (lf 3293509)) (node (node (lf 8117414157133615939732) (lf 5771952168) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 175926222913568) (lf 6124994647185017716744) (lf 175926222913568) (lf 175926222913568)) (lf 16712016101) (lf 3449251)) (node (node (lf 125355399856260) (lf 9150620983040286703660) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 7305577262904345001996) (lf 1663051) (lf 1663051)) (lf 8121147495) (lf 864785690750451723)))) (node (node (node (node (lf 548899) (lf 119852807651339) (lf 548899) (lf 548899)) (node (lf 1035927981061849222) (lf 128649974579252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 7305649320498383061004) (lf 6375989323) (lf 6375989323)) (lf 208914994790492)) (node (node (lf 1155085) (lf 1117019160754192486) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 8634031095177303195712) (lf 7449468967) (lf 7449468967)) (node (lf 999920078253801626) (lf 7305649328194964455450) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162407)) (node (node (lf 10805764245) (lf 1116978477548617756) (lf 10805764245) (lf 10805764245)) (node (lf 9076653869361651925158) (lf 9150621013826612281444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 61029942616103) (lf 1071957877524906022) (lf 61029942616103) (lf 61029942616103)) (lf 3408215)) (node (node (lf 12819095707) (lf 1117021358502264872) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 6493992579054663139336) (lf 15235326147) (lf 15235326147)) (lf 7449960551) (lf 85771235328007))) (node (node (node (lf 1597603) (lf 1035927979182309430) (lf 1597603) (lf 1597603)) (node (lf 10920940892388331913224) (lf 1035953265466703924) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14295916739) (lf 828747003763834900) (lf 14295916739) (lf 14295916739)) (lf 3285391)) (node (node (lf 1433739) (lf 6715389547731715719196) (lf 1433739) (lf 1433739)) (node (lf 35737416572945) (lf 9150639008433912496192) (lf 35737416572945) (lf 35737416572945)) (node (lf 1826911) (lf 828755800662294560) (lf 1826911) (lf 1826911)) (lf 3522861)) (node (node (lf 10404098780955983101962) (lf 1035922479140667432) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12013887643) (lf 1103473178103300116) (lf 12013887643) (lf 12013887643)) (node (lf 128108608413863) (lf 7305793455477668479024) (lf 128108608413863) (lf 128108608413863)) (lf 3539301)) (node (node (lf 2617548835) (lf 8486322023603420708908) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 828759097586614280) (lf 15369543875) (lf 15369543875)) (lf 958547) (lf 1116978477548142603))) (node (node (node (lf 11074117765) (lf 9060401224) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 1035927976699035702) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376054807) (lf 6051225692985136201750) (lf 6376054807) (lf 6376054807)) (lf 3260685)) (node (node (lf 5570224147) (lf 1116978477548339228) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 1035953265466703944) (lf 12282388627) (lf 12282388627)) (node (lf 1859683) (lf 7231871364596804927524) (lf 1859683) (lf 1859683)) (lf 3309887)) (node (node (lf 51129505521677) (lf 1035927976698888232) (lf 51129505521677) (lf 51129505521677)) (node (lf 11732417495893667069982) (lf 5460866824533992112136) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66527500755017) (lf 8560199086184591867974) (lf 66527500755017) (lf 66527500755017)) (lf 3309935)) (node (node (lf 55528894275619) (lf 8043735273822407524396) (lf 55528894275619) (lf 55528894275619)) (node (lf 126457193447558) (lf 8191264170624869285896) (lf 126457193447558) (lf 126457193447558)) (lf 1859763) (lf 5771689995))) (node (node (node (lf 40134926016521) (lf 125353386082390) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915728511117) (lf 8486529194683838267446) (lf 103915728511117) (lf 103915728511117)) (node (lf 1549304248285167688) (lf 7305703369191469744150) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 3277079)) (node (node (lf 14295408787) (lf 954848888547246108) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503480342) (lf 9150611997831264501844) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 57731139018789) (lf 1071957877390688292) (lf 57731139018789) (lf 57731139018789)) (lf 3227975)) (node (node (lf 1302559) (lf 116554004594728) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 7453160220494521352200) (lf 106115691389089) (lf 106115691389089)) (lf 61030076801099) (lf 3187075)) (node (node (lf 30239321546787) (lf 100061329932340) (lf 30239321546787) (lf 30239321546787)) (node (lf 14698504387) (lf 8781316788803793485836) (lf 14698504387) (lf 14698504387)) (lf 974935) (lf 981879282806915083)))) (node (node (node (node (lf 1204357) (lf 126453166161972) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 1026937269984591924) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 7305658327697637818380) (lf 7449862223) (lf 7449862223)) (lf 16376365244)) (node (node (lf 9887652990688889487364) (lf 85765396955164) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819243183) (lf 1035933474257289280) (lf 12819243183) (lf 12819243183)) (node (lf 761947) (lf 7305703371390492999706) (lf 761947) (lf 761947)) (lf 3309863)) (node (node (lf 12416376969) (lf 8486529180390187106332) (lf 12416376969) (lf 12416376969)) (node (lf 9076653868811560468630) (lf 747672312786239496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 108203214782563847118798918) (lf 7305793449980110340134) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440987)) (node (node (lf 14966841503) (lf 954857684640104492) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 6272640657369000624136) (lf 14161633475) (lf 14161633475)) (lf 7449927727) (lf 774704900767711243))) (node (node (node (lf 2483101701) (lf 954868679756480523) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 1117021358502264884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995625029) (lf 828750302298767380) (lf 51132995625029) (lf 51132995625029)) (lf 3449251)) (node (node (lf 95668115947654) (lf 8043555121041219354652) (lf 95668115947654) (lf 95668115947654)) (node (lf 11215908654132681310224) (lf 1035944469373550664) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 778319) (lf 855785095008075808) (lf 778319) (lf 778319)) (lf 3375413)) (node (node (lf 10671595675) (lf 105557411659816) (lf 10671595675) (lf 10671595675)) (node (lf 103366039781530) (lf 1103503964429336596) (lf 103366039781530) (lf 103366039781530)) (node (lf 135805726941351) (lf 891817192172601406) (lf 135805726941351) (lf 135805726941351)) (lf 3457383)) (node (node (lf 11476967587) (lf 7822284272944942678060) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 891813890416492552) (lf 15369543813) (lf 15369543813)) (lf 811091) (lf 3489988619))) (node (node (node (lf 13221798021) (lf 126452897726536) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 8043735279319965663286) (lf 59926672416781) (lf 59926672416781)) (node (lf 52232641372183) (lf 6051252714582900473878) (lf 52232641372183) (lf 52232641372183)) (lf 3244303)) (node (node (lf 14161191059) (lf 8043600157037493141532) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461703204) (lf 1117021358502264904) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15504023779) (lf 828755800930730020) (lf 15504023779) (lf 15504023779)) (lf 3440961)) (node (node (lf 10478164982626875768844) (lf 954868679756480552) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12819292335) (lf 8190984947447971807240) (lf 12819292335) (lf 12819292335)) (node (lf 66527500738601) (lf 8781695136252470034526) (lf 66527500738601) (lf 66527500738601)) (lf 3391859)) (node (node (lf 29140078338053) (lf 9150539918246993887276) (lf 29140078338053) (lf 29140078338053)) (node (lf 7047028807) (lf 5903624713299868942348) (lf 7047028807) (lf 7047028807)) (lf 958565) (lf 125353654517800))) (node (node (node (lf 9740205152082650513412) (lf 136348502523990) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 846773498580123788) (lf 9150639002936354357302) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52232909840411) (lf 8191210135125922136086) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 14295408773) (lf 1035913683047874588) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 1026940568519524438) (lf 105015777091735) (lf 105015777091735)) (node (lf 107598678058756990325784612) (lf 8191246171619522560036) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3424585)) (node (node (lf 6375612447) (lf 1053958868151468072) (lf 6375612447) (lf 6375612447)) (node (lf 869299194305118384) (lf 6125012661583527231496) (lf 869299194305118384) (lf 869299194305118384)) (lf 13355929156955920744490) (lf 3416479)) (node (node (lf 56628540137507) (lf 1116992771199516724) (lf 56628540137507) (lf 56628540137507)) (node (lf 1053962173196812426) (lf 6272586616372495335436) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16712130791) (lf 1035922481624170540))))) (node (node (node (node (node (lf 548869) (lf 4832264199) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 1026926274868150324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624713357) (lf 828750301761896460) (lf 13624713357) (lf 13624713357)) (lf 136905775456441)) (node (node (lf 221195) (lf 1053962166686400523) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 1035933474257174592) (lf 3288719399) (lf 3288719399)) (node (lf 12765561280206010400794) (lf 828750302701420570) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3391773)) (node (node (lf 10256777031044682629126) (lf 8412670146501176623132) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642841255) (lf 1117018059967332438) (lf 105015642841255) (lf 105015642841255)) (node (lf 1099005867797004484) (lf 7305703377987562766374) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3293515)) (node (node (lf 6375596055) (lf 128649974693928) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 7453178234893030866952) (lf 5033730115) (lf 5033730115)) (lf 130857655943338) (lf 3359103))) (node (node (node (lf 1335431) (lf 100064618414134) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 125351037157428) (lf 26940786647049) (lf 26940786647049)) (node (lf 5704933395) (lf 828759097855049740) (lf 5704933395) (lf 5704933395)) (lf 210014103650366)) (node (node (lf 253969) (lf 85767678656540) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 8634058116775067467840) (lf 12819226791) (lf 12819226791)) (node (lf 6241820701) (lf 6493992592248802672672) (lf 6241820701) (lf 6241820701)) (lf 3162411)) (node (node (lf 828750302433935496) (lf 9150638988642703196188) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 136352328261814) (lf 891787500862357512) (lf 136352328261814) (lf 136352328261814)) (node (lf 128108608643271) (lf 8781650069469870669862) (lf 128108608643271) (lf 128108608643271)) (lf 3408225)) (node (node (lf 4362346525) (lf 1116987273641361452) (lf 4362346525) (lf 4362346525)) (node (lf 55531042021443) (lf 7453232278088559411208) (lf 55531042021443) (lf 55531042021443)) (lf 131407344877742) (lf 954848891969896476))) (node (node (node (lf 2483200005) (lf 1026926274868150283) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 8412580088802280210486) (lf 15772000427) (lf 15772000427)) (node (lf 1098999269653364932) (lf 828753600833699860) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3227913)) (node (node (lf 3288473609) (lf 864776894657495068) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 126450683002952) (lf 1466419) (lf 1466419)) (node (lf 1826974) (lf 7305793446681575456800) (lf 1826974) (lf 1826974)) (lf 3522869)) (node (node (lf 14698111123) (lf 126450682724392) (lf 14698111123) (lf 14698111123)) (node (lf 12953559213) (lf 101166210785318) (lf 12953559213) (lf 12953559213)) (node (lf 9076843046387410583718) (lf 1071965575314260038) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359083)) (node (node (lf 15235080355) (lf 8633941012189639344172) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 7453340364479616499720) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007267) (lf 105557411561483))) (node (node (node (lf 319495) (lf 981901273039798283) (lf 319495) (lf 319495)) (node (lf 11068532857727317475340) (lf 1026920777310191670) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 712777) (lf 828752501456273430) (lf 712777) (lf 712777)) (lf 3195157)) (node (node (lf 7748434236364146507923) (lf 864776895194464284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680279) (lf 1117009263874195540) (lf 34638307680279) (lf 34638307680279)) (node (lf 15504007363) (lf 7010555471708161441828) (lf 15504007363) (lf 15504007363)) (lf 3178821)) (node (node (lf 103914654638221) (lf 1053947873035026472) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028272) (lf 8191020976244990836744) (lf 175926223028272) (lf 175926223028272)) (lf 15638257893) (lf 3375481)) (node (node (lf 94569074278532) (lf 9150566939844758159404) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259970569) (lf 828743704692031500) (lf 57729259970569) (lf 57729259970569)) (lf 2007253) (lf 136348770959400)))) (node (node (node (node (lf 548875) (lf 9060401204) (lf 548875) (lf 548875)) (node (lf 127005875364007) (lf 119852807815220) (lf 127005875364007) (lf 127005875364007)) (node (lf 1810573) (lf 6493992581253686394892) (lf 1810573) (lf 1810573)) (lf 1121531563521933496)) (node (node (lf 1269899) (lf 1117018060974129252) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 8043735284817523802176) (lf 4228243499) (lf 4228243499)) (node (lf 122610245001371) (lf 6493992588950267789338) (lf 122610245001371) (lf 122610245001371)) (lf 3522845)) (node (node (lf 12282224791) (lf 981870486714236956) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 9150612001129799385178) (lf 135802505322663) (lf 135802505322663)) (node (lf 1099005867796758692) (lf 909828290939273254) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3424597)) (node (node (lf 12819112095) (lf 1117018059967332392) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 8191075019440519381000) (lf 13356277955) (lf 13356277955)) (lf 7315693613) (lf 3473791))) (node (node (node (lf 1597579) (lf 100064618528822) (lf 1597579) (lf 1597579)) (node (lf 10920688686960707141640) (lf 1026940568519524404) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 6107586579) (lf 7305793435686459179020) (lf 6107586579) (lf 6107586579)) (lf 3227907)) (node (node (lf 647215) (lf 1053928081825529884) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 9150611986836148224064) (lf 1450033) (lf 1450033)) (node (lf 1810645) (lf 8560027928508030550048) (lf 1810645) (lf 1810645)) (lf 3326251)) (node (node (lf 101165808402568) (lf 94562832187432) (lf 101165808402568) (lf 101165808402568)) (node (lf 12685041819) (lf 1103473177566429196) (lf 12685041819) (lf 12685041819)) (node (lf 131407277777063) (lf 891813893100847152) (lf 131407277777063) (lf 131407277777063)) (lf 3391845)) (node (node (lf 12953329821) (lf 819749695953223724) (lf 12953329821) (lf 12953329821)) (node (lf 97926681115941660810297348) (lf 7305676339897124077576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1908913) (lf 1026906483658555403))) (node (node (node (lf 11074084997) (lf 1116998270033264704) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 100061330079798) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1098999269653250196) (lf 999900282278887444) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178765)) (node (node (lf 1812111379) (lf 981870486713958428) (lf 1812111379) (lf 1812111379)) (node (lf 3691405331) (lf 1035947767908483144) (lf 3691405331) (lf 3691405331)) (node (lf 778273) (lf 6272640672762163413028) (lf 778273) (lf 778273)) (lf 3473719)) (node (node (lf 18143888236557) (lf 100061329932328) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592311) (lf 134705745166440) (lf 4362592311) (lf 4362592311)) (node (lf 66527500755045) (lf 8560181067388035842110) (lf 66527500755045) (lf 66527500755045)) (lf 3506539)) (node (node (lf 1351717) (lf 1053936877918814252) (lf 1351717) (lf 1351717)) (node (lf 13356253318) (lf 8191246156226359771144) (lf 13356253318) (lf 13356253318)) (lf 2023635) (lf 116553870016523))) (node (node (node (lf 1368199) (lf 1117009263874179083) (lf 1368199) (lf 1368199)) (node (lf 103915460059301) (lf 8486484158687564480566) (lf 103915460059301) (lf 103915460059301)) (node (lf 991317) (lf 828753600967917590) (lf 991317) (lf 991317)) (lf 3162391)) (node (node (lf 10182981046450943836164) (lf 8486367050803601473564) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512784544503578662) (lf 9150566961834990714964) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1876069) (lf 891813892295540772) (lf 1876069) (lf 1876069)) (lf 3342661)) (node (node (lf 8117414157133615939724) (lf 125351037042728) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691421873) (lf 6272568599774962565128) (lf 106115691421873) (lf 106115691421873)) (lf 136355080093924) (lf 3473785)) (node (node (lf 1026915284114751620) (lf 9150638997438796218412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175256455500754599946) (lf 7453151215494289850380) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8121147479) (lf 94562832187399)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351036878859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 136347495497780) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 7453223273088327909388) (lf 7449731147) (lf 7449731147)) (lf 2007261)) (node (node (lf 24740957921293) (lf 1117021358502264843) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449600047) (lf 9150539929242110165056) (lf 7449600047) (lf 7449600047)) (node (lf 990912328639266970) (lf 7453223280784909303834) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211559)) (node (node (lf 12416376981) (lf 8412697168098940895260) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925142) (lf 9150639028225121796196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 57731273252903) (lf 7305766428382346068006) (lf 57731273252903) (lf 57731273252903)) (lf 3342681)) (node (node (lf 14966579355) (lf 819749693805723692) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 828752500516749320) (lf 13624729795) (lf 13624729795)) (lf 7449960527) (lf 85770966892555))) (node (node (node (lf 7158066364012550996100) (lf 1116992771199516683) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1053967664244621364) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 7231817312605183361044) (lf 14295916691) (lf 14295916691)) (lf 3293443)) (node (node (lf 1302663) (lf 7084324429206577840156) (lf 1302663) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 116554004594760) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6376087639) (lf 7305676353091263610912) (lf 6376087639) (lf 6376087639)) (lf 3178801)) (node (node (lf 85232590831888008332066826) (lf 1053936877918584872) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466222563498) (lf 1103486372243030036) (lf 104466222563498) (lf 104466222563498)) (node (lf 131407143526599) (lf 8191246178216592326704) (lf 131407143526599) (lf 131407143526599)) (lf 3359079)) (node (node (lf 2885984291) (lf 8633895976193365557292) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 7305703361494888349704) (lf 125908377182403) (lf 125908377182403)) (lf 974947) (lf 1116978478823964700))) (node (node (node (lf 13221601413) (lf 5771952139) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 1053942375476953142) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839052823) (lf 7010456384819777716246) (lf 5839052823) (lf 5839052823)) (lf 3293453)) (node (node (lf 10134659219) (lf 819740898920677404) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 1053967664244621384) (lf 1466531) (lf 1466531)) (node (lf 6913040483) (lf 7305658340891777351716) (lf 6913040483) (lf 6913040483)) (lf 3350935)) (node (node (lf 10478164982626875818004) (lf 1053942375476805672) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953575607) (lf 5534653800828964536328) (lf 12953575607) (lf 12953575607)) (node (lf 66527500754985) (lf 8560289158177139441734) (lf 66527500754985) (lf 66527500754985)) (lf 3342703)) (node (node (lf 29140078370853) (lf 8412670155297269645356) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899528773) (lf 8781695088973470040072) (lf 4899528773) (lf 4899528773)) (lf 1728691) (lf 119852807553035))) (node (node (node (lf 9740061023700435124228) (lf 125351037157387) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103915460010125) (lf 8634103147273783115830) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794139) (lf 891813891356016662) (lf 1794139) (lf 1794139)) (lf 3293463)) (node (node (lf 117108525670547) (lf 85767678918684) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 8634112170965712289876) (lf 101717107957927) (lf 101717107957927)) (node (lf 59930162274341) (lf 7231979450987862016036) (lf 59930162274341) (lf 59930162274341)) (lf 3260743)) (node (node (lf 2214846491) (lf 981901273039798312) (lf 2214846491) (lf 2214846491)) (node (lf 106115557171377) (lf 8191029983444245594120) (lf 106115557171377) (lf 106115557171377)) (lf 61030076604459) (lf 3219847)) (node (node (lf 56627600613411) (lf 981884780365135924) (lf 56627600613411) (lf 56627600613411)) (node (lf 15772246211) (lf 6051207673089068548108) (lf 15772246211) (lf 15772246211)) (lf 974903) (lf 1026915279751708679)))) (node (node (node (node (lf 1335429) (lf 136348502523956) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 1035944469373550644) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 7453232280287582666764) (lf 1728595) (lf 1728595)) (lf 7449862207)) (node (node (lf 10537246853) (lf 819740897712603164) (lf 10537246853) (lf 10537246853)) (node (lf 16040468655) (lf 1053947873035206720) (lf 16040468655) (lf 16040468655)) (node (lf 6241869909) (lf 8191210137324945391642) (lf 6241869909) (lf 6241869909)) (lf 3326247)) (node (node (lf 10805747849) (lf 8634103132980131954716) (lf 10805747849) (lf 10805747849)) (node (lf 12953526455) (lf 1103473177297993736) (lf 12953526455) (lf 12953526455)) (node (lf 108203214782563847118798886) (lf 8560172046994641551398) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473755)) (node (node (lf 8191210140627843104918) (lf 94563771777068) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235375299) (lf 828753600028393480) (lf 15235375299) (lf 15235375299)) (lf 13503516619794991923246) (lf 85765396856843))) (node (node (node (lf 4630585349) (lf 105558888153095) (lf 4630585349) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 864791188845625398) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 46734814781461) (lf 7231844334202947633172) (lf 46734814781461) (lf 46734814781461)) (lf 3547567)) (node (node (lf 1140957193) (lf 8412490002516081475612) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 1053958868151468104) (lf 11879702701) (lf 11879702701)) (node (lf 6376087639) (lf 891813892027105312) (lf 6376087639) (lf 6376087639)) (lf 3391797)) (node (node (lf 10537361555) (lf 4832264232) (lf 10537361555) (lf 10537361555)) (node (lf 104465551409306) (lf 1103490770423824406) (lf 104465551409306) (lf 104465551409306)) (node (lf 131407143297191) (lf 891820490707484740) (lf 131407143297191) (lf 131407143297191)) (lf 3539303)) (node (node (lf 12013838499) (lf 864785692227010604) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276495052932) (lf 909828288926007304) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 811059) (lf 9328558120))) (node (node (node (lf 7231862348606289805445) (lf 126450682888203) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 8412670160794827784246) (lf 59926403915789) (lf 59926403915789)) (node (lf 103367511432038389123694614) (lf 828750302432985110) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3260687)) (node (node (lf 10403111059) (lf 8412535038512355262492) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461703188) (lf 981901273039814740) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15772459235) (lf 7010528450110397169700) (lf 15772459235) (lf 15772459235)) (lf 3473729)) (node (node (lf 88521223397517) (lf 105558888153128) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819292319) (lf 5534689829625983565832) (lf 12819292319) (lf 12819292319)) (lf 57731139051561) (lf 3424627)) (node (node (lf 55528894341157) (lf 1026915279752052780) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528713) (lf 6051198665889813790732) (lf 4899528713) (lf 4899528713)) (lf 958549) (lf 126452897726504))) (node (node (node (lf 9740205152083120300038) (lf 136347495612427) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 846771849111306380) (lf 954868679756546112) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 50033349713947) (lf 7305793441184017317910) (lf 50033349713947) (lf 50033349713947)) (lf 3244315)) (node (node (lf 117108525670533) (lf 1053928081825792028) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505339063) (lf 1035947767908483158) (lf 135802505339063) (lf 135802505339063)) (node (lf 107598678076771388835266596) (lf 8560181053094384680996) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162443)) (node (node (lf 2080595991) (lf 1117009263874179112) (lf 2080595991) (lf 2080595991)) (node (lf 869299194305118368) (lf 6272586614173472079880) (lf 869299194305118368) (lf 869299194305118368)) (lf 13355938164155175485482) (lf 3441021)) (node (node (lf 56628540203047) (lf 105557948629044) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663173) (lf 828747003226963980) (lf 1663173) (lf 1663173)) (lf 16712130743) (lf 1116987273641295883))))))
set_option maxRecDepth 524288 in
private def p25393 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x179c22544478bce111a226c5e70899182e2f1860a8c1b178c3064d6f811e35ba0a4c08f02910f4e03883d29b7b17f46de4ea7872e36726b4c06f1ad13a9604380cf029a04d2751c4eb006d3a8636186b38eb21aca323c6470eca1ae47354e35818e38d20b5c34704f105a60b5861b02d13a7e14480c906ca0ada339c6ab0eca19cc72bc18100ce0bac72b42bb86ca0aea1eac07107a91b4e70d86d29d3b06442634e6386860cea36ac7250da91a76731869c8e131b5c384467b8eea19ea74dc0cd02093a6604781970179197e15285a688f711fc23d8d7e8163197c0584e2d818238b2733c0671ccd39ee013801f0101385670a809c8cd71d4c335465d80c602c4031865d0eca19cc73d81049d2f094415c4e9586ca06a2749c08f01793a4615480bc9d1f12ec57f4e8d804a02f2378c6f10c853a2e33e86f29d13100c13e43f387160fca6b9c5db1ae537e61468df89d0b1bcc380c7770e01386614c8e848deb02c470c81068cb302c432c865d0eea1d9432186f500f2001c1e24e5580de3952701c2eb1c053a1e01c809c9cf3031c20c85171cf13a1604880bc9d07024c740c2ab017939fe04882a50179198e33180b09cfb018c08343f38aee0fca73dc2e5042139e611683e10c63018c3184e778cb202c20f8c1f104051d763be875d0b8539d6031821d007a01da739c2c3070139c671d86b89cdf031411082871c0539b6031803f07ce01e2735c3650579380e0318e210e4a1a741008011000a380a710c0630c9619dc7104e6984a20b12733c0d302fe022417581351cae399670d867e8d5b1c9435646fb8dae1bea731c7250d05385670a80b09cc301541388e5f837a079a32dc65b01613976161827c9c1b06ec7064e5b80c602fc04c80791cb338ec3294e5781a6041225bc49d085212dc2414df180de37c211dc0890475395614d80bc9c8f176c7234e5385620db2728c06b009a02021e7c071071e0f3a727c6ad0e4a195a726c76b0db9392e30286150ed21df43bd4e498d861a8e3ac86a29be30a6c6f84e478bd61812722c78b0e371df438d4e43897e28aa3b5c76d0ed5198633080b08e1b1df43864e418bea12ec3124e3f8a9e35f23c3c7890f0e3782333c6670eee1912703c01b1b251aa611e80b11c0e1aa2353c7750d4d38f60dc851b040d1a663b286989c771d943234e3580ce088471a4e3980ca02c470c810a9c6f178416e8ddf0c0938d601d80768ca31ddc3284df79bee0ae26bfc5c30c2a35fc3ad46418c821892719c5db0c823782718c6971c5f1ddc3544e2580ce3892716c177029e02c404d8e158cb21dd432746958186096415c4639811a012c052462b8d2a1a7431586390c861be470a4e2b8cba02c2318c0b10cb2197431586310c861bd470ace1500f538a63b286f49c4f1a7439286f89c4b06e41014e23871611741e64e2180ee000c082404f809e364a70fc0930179387670c80b08c6b18d40584e1b8eca19ca70cc6730eca197231ac6350cbd385e058866105761aee31c86ba9c2b001c1e34e138b2a268a337c7750cdd3846032803d018a383e03b8df5816237d43214e0d854e01bc17d82108d031d4c340467580d6012c04046358c6a19d40824dff9bfe1a52705c17f020938263ba86948cfb1ddc33e46f18eea1bc2703c7770cb5381633a87530d35380e08280771c0319bc6ffc7750c8537f63bb866687fb024c1fe4dfb8c721a723a4c77d0e9107c634e80b10c7219820f4c1e9003e07c26fcc1b9040137de05886b71beb1dd432c4df38a9a16c26f8c1bb042137be010803503cd37b60288d929bd7188c320c7870c821de63bc86149bd306742644d738bd635ca368c2ab0b4d18fe31f86d09bcf07140e385d89bcb178c192860c9bc7179c30e4de18bd618926efc7690d7f1df435f463d8ed618f436e83669bbb0abc1b34ddb8bc60c8c3064dcb8c2a134c6e5877a9bb317fc2f183210c1936f62f18dbc9baf06742634dd58bee18926e9c6d90d931e243644d83868a360a6e8c3451b9f178c6c14dcd895a18726e5c77d0e4d37260d383689b8f11a44ef46c18d820da431e86dc9b8b1e1c3c486bc9b870b7c6cfc6151b3e1b026e0c4ab0c3936fe16481fb05dd1d7e3af85c28e1f1db438747198f121c626dec56b0c1136ee31e86cd05e136e619c833b05ae093a6dbc76d0d810b0616080bc9b6b072c152824e9b0b171c6c24db38542093a217c423085e0eb400b86e70eea18a2283c5e50a0d36c62fb834f05dd36be0df81bd067936b619c833d012206f4151824e9b57024c1cb83fc9b530ae434a87750d6d369e1a1833c9b4b0d1c30e4da38dee14c63a9867487a30f44293c5270a6217626d0c6150e62367e3b6877e838306fc0e085d89b3b01c41e7460f8bfa183a6cdc4b909a5366605b81b08c23178c3084d97817606c26cac071071e0f426c9c06b010136460c884c49b1f01ac1e84d8d8c2a0d9c3bd877d0db5362e2e48d898966361e1a5861c9b0b0d246c1c4b30c39360630a87191aff1e243bc4d7d8bb6181427d8d7b8ed21cbe3be872e9af3098c30a86b30eb21e026bbc53f1ad135d624e84829ae7181431187671ae31e243c34d6f81ca05226b6c5d30b9e151c2a182a9042135ae21a8437006d35a60e182a10431359e24e84b7085212026b2c46908e62a026b1c46908e6293a6b0caa108ce2a2a6afc1fb0461) (q (ReplayFast.packedGroup 6 0x5fc76f4f8d853a0b127c5c6e30e453e2605f80390362052c04d4eb180923ac27c3c091054602f27c2c3ff17dd3e0e15382108ccf0f94220866700f13e0606680d317b5199e33380ee8deb019437a4e65819a05440bf81351cca041a7bfc255037208ea7bec05d0a0a07b27bdc05d006d3de60db825704753dde30085d89eeb0a140db825304793dce20d8513078d3dc60c980df022538760bc8e1d02113dbe2bd834d046e0cda7b6c5b70c413dae6db86dc9ed30d5c16883369ecf12cc05181729ecb135c27d4f638e6e1cb27b0c7290f213d7e2ff856d0c153d7615183609eb70e5c1ea4d878e621d2a43dc5e31b0d217e43d885e9eb315b47abc6090b9a14227aac56d1e313d4e16486c705b93d462f18f4f868a187243dc46710f53d36254843308913c4e2c58f129bc70d0c6f14f4b8282316a7a4c4bf09113d1e219844c9e8b16a42c14f438956028c0a081709e8310cc1dc844c9e7f0b241a782f09e7b1d6c3a6857c9e770ee42864f39848e369a79bc4df0b053cd62e5861c9e670d3419c4f3189560fe42484f2d895a3cb2797c68d0ec53cb60a084929e57138c01b4f2989721212793c4e309c200da787c4a51e1d3c9621984909e470afc05e4f2186861872784c49f1e11056e076815a9e3f0cac30e4f1d8e9a1d6a78dc2470b093c6626f85089e2f091c19b4f15837a093a789c08b01123c2a788c1a107013c3e04380851e1b069c0ac4f0b89b215f2784c423090d003603386f91c5237ec715800d0405327e00e81e698b712ac24b470b8a3e1cf43854c5798ae05fc7844c5798b6315c0c38c9e98b706140c0818918b53c260c1818118f93c1e1c583e100f70f1c378807a9e0b064405e4f03808201940608f010eca19bc3274f0182a6026277fc28906ca0d5277ec03f018e08b41f3807a9df713942c14ef9807e0f6c1e38ef78de201e269ac3df07ca34d277ac48d1add3bce0c282eb0209384670886969d4713b47514ef188ee130a29bc5370a761762777c39b07321762776c2eb1cae3814100437986f21872775c29d1dd3063c05e4ee78d02195404d4ee5836a39d46ff820086ef0ddc30e4ee389be141a76ac361068a3b52770c4770275195e35686570ead3b7e06981349dbb01b40cc80bc9db7060409a4ed984ea187276bc3611dab0b4419e4ed3853a3b460ce80bc9d9f06747404ecd870a0f12765c0d702250c461ca83be86130c4418485d89d930a1c28a859e9d8f137c2c44ec58cd2194a761c653013539be71d86691c3639bc03c4ec1895e112275fc03503d93af616e86bf0db60d9a75dc1070a6218ca13bc2770c393ae617283269d6f178c30e4da9850e14546d482029d6b041c33786649d6711740854eb1888203ba757c66b0c653ab601381e69d571aec15e4e9b895e18726b0c63b0d791aae6b086aa9d0f368427f4e7d881e187273bc0d302ee39dc3274e798ca638ec03b4e778cf604d2737c0ef08c6041a735c6151cb71b8c1b44395872a0e4c2ec4e3d80ee38047054e2785ba0bbc711c6c90d7938563228e118ca2026a6b0c6991bf11e26259831b82ce1872189c3130ba20c6a3c2ce27078d1976037865c8f07021470a41f180ce07c2217c42d085d0f4603883d08f030a1c73c462b80d218aa3bfc1791c211df61448e6a87e7022c1f9477b80d238f23bbc4151c451dd60428e5a8edb35946b0476582f23a6a040c07101011d8603880bc8ebf05e473e475982f239ba3abc0851d0d1d5602c81e680f7018c03d407780c601da03ec06300f901e6031807880ff018c03f44fd8bba13f227fc5dd09fd04d604381348403019c100409d810a027211ec089047904de04381368277021c09d43c980d20f221e3c069078d0266042809887e3022c1f843c580d20f121e6c06907990f2e03483ca8273021c09c420780ce081a101c06704050816033820482170194085410780ca041a084c06502110416032810487df022c1f7409b810a026a170c5e105c10b7e2f082de85c7178417144438bbe110a16ec5e105b908fe044823e8c0b176c30245018bba140227cc5dd09f113ee2ee84fa8ea71db43af473b8eda1cea37ec76d0df91b363b686cc8e631db4398472b8efa1d82358c77d0d611a1e3be86868c5f1d9431746698eca19a237fc7751ced18a63ba86288dcb1dd437f46e38dca1b8a363c6e50d8d1ad637286b48d4b1b94352468f8dca1a3a394c72b0e511c8639587208e231cac388468d8e561a323a6c7590e991cf63ac873c8e671d64399463b8f1218ea3a3c7890e8d1cde3c487368daf1b5c3ab47458dae1d1238bc6d70e2d1bbe36b86ee8e4b1c943aa47438e4a1d0a218c75308611a4e3a986928b231ddc2c8462d8eee18b2374c7770dd118563c286148ec71e0c30a47618ef618523adc7810c291d463bf86148b871d8c2e1470b8ec2170a31dc75b0b8516463a8859088631c2c21840178c76005a31bc637002d18ce31980168c5f18bc00b462d8c5a005a314c629002d3aa60c0828f06a937e60338df89c17034c0328e0a9d4b05dc7524db5812236d26d9c0911b65183e2f1860e8a1317942844d7780de35da108c06f042108660378218842b01bc10a421380de084a10bc06f042d093e048824e8c13178c30444498bce1122089c06d0225029604680a48a1f1794287450b8bca142a286c5e50a19113e2f3844e8897) (ReplayFast.packedGroup 6 0x5960b28755081601c403587d3177a0f9469f47d387be0f5c5dd475582ca01b403584af09661d5481f8129064a36623aad04102cb40940b287d30ea92d863028ddf05bd2d7e0638221050e1bfc37a8643000601da590c64300ed1f4e03883e907be119c3e984cf18a2048466547d380e201bc59284cf18920484659475582ca1d54038902500de01b41ef8c771a1a405422a87d282cb4094038806f00d62d7c5b08bbd173e2c8422983dd178601b4035861d025e11cc0b2887d1b3237646404b6196be4094037806b02422d842298b91164a133c5c54b6180e201ac82b4b5fa04a01c4037806d00d62d945b18b5f16c211741ee8b69164b11cc43e832319011d56038806b0eaa2c945b283dd0b5e2da2592c75507be01c41f485af18a11d568128b2500e241547bc80270eaa04842d785ad07be01c482983ff07d201c4037806d1ab633fc6918c831996355420e8295043a40e282ac07100d6415409085af1722415e2678b8c972301ac1ee84cf17214156038806b177a0f742d78bc2a0a70f941f48d52964b01c430e904b164a0f7c81ac3e516a13de62d790349cf306e40f84e25851a3de2280c58f03be0b8c7e2850099af0a34712475584e61d523abd051018e01c40378cd7183a00f412c8e790ead4146157822110b9413e0c28e028f0f1e1c7234b2580e201ac59483d71649413610d9010a09700a400c85e70bca0efa824c6f71c5214c4715800b020d411e36186a30465411626c858b09f5410e26e8508a083009400c84af0966040281fc47308da21b281ec4af0bce3fba716c0871c5940ee380869689f3135c27c503981161dfa81bc2931c05152635f82e28a8b15242e68544a04b0ba4812503587d20f7c6a24d419a820f9c1ed8d449a8334fc1f08d40a06701c40378d0d044a40542d78d44a0631414809502f8922052269bc1531a6d322e8178c8b02a2302a817c153029a300a762c4ab1d8940b62f58620a0570fe42c1427584ea0b12813c2eb05263872812c47308ce21f2742ce8507dd3e5e1c583ee9df305fc7cb4ec5816e009475ecd830291355e35f82dc9a9b077c2c785009a6f026c76280ee80f70054002807a87070d1c16183829a3312743204c818ad640a263ec5ff0642182a63cc2c91d7931ce1c28ef890f3076c5c9485d80e201bc0358ba5105f335c1138d06904f118423688548f97119c3e942e9a04e0ba23e0cfc505b90ba6174882f18f201c4037806d0f8231cc64083df06461f2c4138dbd10b9210637483ac8f8331e4192806f00e20ba422b8d21105e31e405c80b7064621043e082eb06c23532420c06f00e2348411282211aae16bc69b482f80e201b40358b7708ae2f3a174cc79017202dc68c82e9064a0c8c1b09025105d0ba663c8d1905d20c843e9882f03f636f443c42e980da31e405c80b710820ba41918361105e0d3c63e42e9908231e468c83230fa620bc4078221043a0bac1748ebc9a3302e405b806f064a0c8c4208361105e0d3c68c4c7980d6409c5e0902700da01c46a18c7907be115c42a502990f220bc0fd87d2a04f02dc263502580da01ac5bb82eb1791349e6ac8d251a42144c6934d59a04a355c28a8d58a04b145c28d8d5ca0470d0c24d861ca0430d3c6ea901f86ce40763718792a0370d2c05182809ecf0d2c7b34b9584462e5280cc221043a339242ec1fb10b9405e26e8546a02b01c40358bbd044234ba809c019004e07b277fc17b1dfd404614381f08c5718ac101500f8ba6175c0e6500d849e402e168900986860ce2803c38507ae0f12802c1b520070a541015001804200a401780351ad6112a7ffc5351f39393e6f382108cab0fc42cf87250e0d04d612a8655026a000c0088e4e8cab1a0c34086ad0caa08ec00280989ffb11f409d4e4f850a393a085c17f01a6042a7fdc065030e19827fcc39f0bb13fde14682069feb1a7c36b859e9f7b3ef42cf4ff38eb61d342bc4ff18e9a1c7a7b4c3411ed13fbe1a0861c9fdb3f1416f4feb8b7e0b827f4c3a91fcf136427c4fe5831e3e1a21fc5bd087e13fa7f1c3f908213f8624e84b909013f7e1a580a304f93f762c781d9056209a27edc34f06d13f665cf8d0b07b634327ebc7350d4a08c27eacd031a1e15dc68a4fd38ea236dc16e4fcd812602447e64c2184b23082439c4b910e53f4605a8fcf805a08427e6c5cd0b1130f62c98622986b30f461a814f17cd3f2e046801b012200b47e4c1ed04fd3f1e27d8fc58e661b0a72ec3471cb93f0e16482de9f83023404784b101f605c27dfc0e902e13ef639286609f77179430e4fb99f72075c0ef87dc9f731efc0ec8818999f136427d4c6399be318c1758cce9f6f024c04784a91f6d1c4e36387129f6f10cc24b4fb5803600b40f34c55991a0bac62a4fb3816600ac08945258a4a1762783c4131e0d3ec600d802d03d93c7678e857a9cbb02340488e5c9b7736ec3c64fa98d8e3ea27d7c4b90905396601c80791cb21d5a7d6c1af06fd3eae3a9878c9f531dcc3024fa78542070c1094fa59cda3e8e70081049f430a6c7ce425f8bc21afc395825f05c53e7e0e481cb0bb13e760dd82129f37019c0da86289f330dec1624f9781a61bd27cac08b082a1bfa7c9c5f30c451e1e3c387669af735ec3024f9189b213fa77bcef707890bd6722848285db0bb42dd82f49c9f095404c8e4f04753e3e2bb83f09dbf))) (q (ReplayFast.packedGroup 6 0x13742a1482780d63a02407c1b5052608023e5c36106820cf23d6c52d07a91e9e0e18db28f3320bc1108b8c8f2f123c262476589d60fdc2c1475f8ebe1d9445981db117d1d960eb81d911a11d7e44d88ab03be22723abca4308c2290232bc19906c1194e12382788c5b0a6c109461788de11a44324167859235fa0b2c51b2005026604c816702ca0f7c036806b00de2db41ee8b7908ce2c920b9c4b302e50e960da904c86eb05e406486f486ab079c286427588021872139c4ab029106a66d183cc82cb05941ef809882cb059404c845702ce03a40d441f58dba07ae3b58e46835301bc0358019004e209c4328473095e21f422783231b7a0ee440781ed0f9640a443c887482cf01ac0b280e900da04b205cc187013b1174083409982ca02dc038806f013200ec0d4809d169a343405c8d410b5240cc2d78d471a5e0a2c0638e350c8a192c32886bb057a0d8c0d883550296187404d8167185502e604c816500e202740378d0d169a06a401d80b91a8a0894205840d185602fc03b86450ca2026c0a58fef1b3102e60b2809d013206a401d8071016e10342d48c2b206616bc6a380bf00ee34bc14586450c96194435d82bd06c63e2204ec1a90132059403880b904e607ac1f48d3900e2103461480bf00de341c04e86451cea40c4674409d817e01c40368c7500de341c01d865101360274818815110ba33a464e825703ea34ac772833305d634ca0f5c2730352059404c840d03d6033405b807100de0e9413a83e91a4638d432186450cde19447798d4f06ea3e221d2c1eb01720e94818885c874b102c06680c7209600ec03880b700ee190c322866f0ca240c43ab8ef3074a30b41ba8f4f03610e96038809b013a05445b48255074a32541998ce083d7031c01d807100de01b400c802718e208841f4807719061914328840d17f20274128825903d631aa1d2c07100da31ac67c80cd1de509ce0d4809902ca02e4139837500e201bc0368d35018e0f9463f8d1d1a960884143904e84e702e40388d35206a031c01d807100de0f9468e8e350c8a19446cc83550296187404d8167185d02e605c85af04e50dde2e9858481730dec1aa80b70c3a06c41a580b91f310d5605b84b3036109ce038904b16a60f9c5a841a98132059403881a9197e09cc65d835500e22d042078b6286ab01c401d8c0b017e0d547618071181602fc0378cb3007638ec03b82250b5e332a1aac071181602fc0368c61019a01bc65980b919160e94662818505260bac7798e030cee087436a8cad06aa0d8c162825104d60ddc65b43a5817201c41b98333196e39a41bbc06f00e232cc0dc828d017e195c11d427382ca01c403681a918c203340378cb3013238d414386430d4e19bc7798cc504e60ddc6058c8b06663dfc65b437782ca02640d4807104e6052c0378cb31c6a192c35d82870442031c00c8e97014909ce038806d18c203340378cb31c6a190c3228dfd0ca2031c01d806101de09cc66383a5013618b46058cb71cc232b47cd808b08063322139c071081a026c60541f580e20a1c149828d1a660ccc69541a980e201b40d4817902ee05ec62c8c7b065606a40bc806d00e205dc62c806d00e22cfc762861c835302640b280c5007602dc0388025035209cc1bb86170c3a12bc25984ab0816052464587970f4e1d7c1f383a503ea194c3328c310b5e30a4110879883eb031401d807100da018471d80771c6a07d464185af18e907d670d80cd0eca07d4317475f80e201b46178c7f194239dc332461781d201c403685e50c2e412c59f8b51166605cc06681531a6e0ea43d6437780e2103420790350c3909ce04c807102ca01bc5a582731cfa3072139c06d00e201bc63880cd018a00ec0a986651cde194a0d4c09902ca01c40378019004e06a413985af06ee341c3ab834303cd0dde2d7807100da0ddc8198221043a21746148c751652404c12883470ada3ae47814377818a00ec03880770c861914325867b0ca21aec3328c290efa30b41958b7284e706a404c8165018a00ec038806f00da09cc6388c1d019a199469b86531c36118c3af4273835202640b2827306ed2dce7528c0284e701c48198221043a08945948d3904e633fa594c61b0c3201c45c28b7319d10dde062803b00e201dc32286510cca09d61f48c30835302640b280c500762ca41bb86490d2606a41b18b2904ea2edc1a28798976f186c30c8d5510b909d605c827490bb4144038885d171b087467443778c36186405c8077206635545c6837704e92e36828807110ba39d46744b8580323ab25b9c0b906ee0b12594c14b00320d0c052409980d601c40b28bbd08ce0262332c1530cc909c613880a48c5b02240dc862c8ccb030404d4099904e01ac03880e91bbe02645ad8b2900321994052840f1e411996035807100da02645ad80e9025201ac0388b290f110266035807100da2dcc0668099170a05fc75a8d5a81330104035807100da2dcc066806f174a02e405b80250292052c07786650cd219bc3298ef3020e2f140538179066602645c68baf04a209547cc8bb69bbf3d344324d5b808205440774d558032009c13b81e6990301040608d3698ef141c628c5d3089931261dc8b64972316b42a24b8b896611323acc2eb0eb12da612c809c96cb13742834b6381720ddc76c82c483d714140f547d3868a05223aac6c705c5) (q (ReplayFast.packedGroup 6 0x384c0d3859513f6284c1a783a906d6094c6014f538b2a28ea772c363094e177c4d089f9069e16347724f4d863e2d3265bc3ed196e11bc2c584a70bbe36943a887311e9218047a6854d1e523d3e2368a169e9b177c6ef8c611336076449f4f498b2a284c630855f128d32de25385df07da26842c6875b0e9a3bb451a8601196e28e47a1c56b1e530c8c3054cb78c0632da491c5df0ea21cc427f84d71b7a248a785c1df1e070b2416e4b79895a0d145bc4f01873a3fe23aac7550c293bde4e189eb1deb0d0475b4ef383be0b8a1aac03500420d52776c4db0b2a15e2772cec5140d3b761a2814109263b5e2e4861c9d973d4c30a4b3986820b441ab833886ab0e7c1c883548033006424d83431d6e2ce476584a5121a11a44814ecb8946006274bc2c91d2d3b160d38e6a9cd339a45724ec3869e39aa75cc58b0c2934ae1a78d2a9d6b1a3c37181a70686369c19b8133069a3c341b58095055e09f2756c5951b493a7e36482ee9d2f073c16e4e8989ba159c2844e778876051c2494e7583b63d92737cc95088539a62358abe99d315ac6744e5b91da0ea44734b8588022e126f0cde11cb61e4a730c1491dad39361a78a5c890b04cc2424e359436287450089f31446288425c858b069e38ca70ec5931b4936ce168835f066d2e165c2834300c236cc0ca8e1c9b670d0c6d98336970b0d0c0308b851c3b0cf46d9c5cb1e412e1600c8b85029110261a182c304f209f4204827707fa172c0198da7066e06540a44019895600642f28f20803301841a18db3080600640138fc89bbf13642c58db59b4213ea6d9c0610686024c2558b73028a3c8c7444da9814209f26d2c4d90b163fca6cdc4af07fe111c21a843307f936662b085551315362e2fa84bf0c812bf625d8afc9ab70d1c75b4d458bb6177451c4d37895e378a430c09910c12e1601983fc963f03a416f480b85920b823a7c0a3069612cc7b3816f01d204cc16f85c1090d0186030880b170a090411b83ed19422c7c69b874f08de35146aac46915c135162f0823718fd1d3e1a584b31d6e17841f6874f18fe2bd23a7c3ed0e9e35142c58f0a9a8b0d2c2598eb708c22c1a69bcca10bc208dc1f68d3708de31fc57445b58b6a00a601483fc9a6f0d2c2598eb70bc20fb463f8b0e963f018440584b30696028c6508eb7170a0fb469b8b1f15f62bcc2598d45185a3f8409985c102e205bc07481a105be1b146a5c7291839351638e876b1c8e35062ae897c963f11bc1a584b31d6e2c7a69bc4b306963adc576846f16211d3e051834b0966024c1f6874f0e423c2409983fd005234da69cc5f7069e188a69bc16f035602f25c2cb85194312cc1a58fba970b0d2c259823707da32842ef8b8518fe34d675b8cb788de28e25c2c34b09663adc2378a3c8b6b12cc0498cb7027a02f22d9cb850b6616d42be8ff1090d2e163bc8f3d0e322e120f5c1eb0f1934ce18b8d2f8326037c0a44d2b8d823f0a691cd0716212d4e2f5874b96a61d2a68ec56909ba33a25b2c56916c9341e6c08cba99f332ec5684ce98bfa150a627c0ed189d338635e82dc999711a42398ab699932c3c211836d1f163f82662c5490ed132ee2118fe0901701844058cc508020ff401480931e4600cc010810119660d0c1208eb70c3a172c6c9900906be3f9476e8cba901701841fe8033004204040a481930316202a663c36d1c9a1812662c06104860d0c2018281198a179413a4cc587fa32fe01081ec99770c9c0934cb38686090404982c307fa00a40198cb3080232de05e8da506b6172c8044cb3866605240c5838080c32ce4030487590ea04ba59cc4ab0282362c249406180c22ce2656c3c30a392cf62b685089677136c2ca857e967312ac24985c91e412cde1de81e50a192cd62df82de9663176c2ef8a22965f062c05e4b2d8e561da47234b2380ca387258fc46116192c6e236846f12012c662f58d7c90a30264428480b9b2604a23d0c46d08c228323c1c2a50b611dd6236846f08c22b2a30bc18b0361018620184ab012609441a18147066a0ccc30e8cad0b8a178c00c806d00de040418e83ff1016185c038806f00d601843d0878301da02643ba4783967a2cdc59c8b3516762c640c480450526106405f87828f4301bc0368b3116562cb459780ed05d61e82405cc7b1015185e30b886c8eeb01bc036806b0eea1e845918b1f05d62c6a656c241028a02f2650ca1d144232762ee8c7f8b1631fa64ac5c105bd31fe26c8f3c98f711b42378a168cab105c32a4135851204d263ac19b022531c61498eec96d3088c6d44b338baa2cca413c08d104d010e0218b6898d7060c7fe4c618b163fa262cc4ab1fc530c60208f00985f10a47a44c2d893a3ca2615c3451e8530a6147823a8efb03243be43f388260fca3bdc2910ef51dde03487768eeb00e43ba4c1d893a366a594c1c51651302e0cb87968ccb01043324c038b163e425fcc34f1ba92f160c881b0976f065c77a4b8d8a3601ea5c2c5bd090d2de60a08b738926175c19e4b6d83be099a5b1c0e905c52d4e3b5860496a306ec1084b4d85a20c525a5c55303b2163c7b24b418536085a59fc031003a07b232cc6590002003c77b4b3386720cfc1a18db496530bdc10a4b258376085243ec5d50a8d21e61c283c890eb3b2c098462b84a63a7a03dc07b0c5521960dc8ff690bb0164080482f8c02) (ReplayFast.packedGroup 6 0x177c00c83ed09462e1403080a31fbe09fc15781cf0722162c68384819312377c2af8ad287232abc5878cc91976068438e8f671b6e2d8a190c01916e632dc5b98a2f00320e4425385df07da12040768a31064228dc772858f03be1d443bc8db70e320b841648cbb14e128de2308b048723052c51784a707da00645b985df090203b41fe8035006600841c881ef020228dc772858f03be1de46228719075233e251bcdf3155928c625389a58bbe0fb423789ef162e163c6914481894e177c1f68a31146e2694211858f0ef21c64721848096e7129c0a58b84966b04cc19d4a2f894e052c5c28019196e11bc253814b170a28bc00c80ed094e177c1f68b350b1636943a885930b2a36dc7798dab1a6a0ff41cf8ce908da273259ac5df1b560fb46ee83fd073e2dcc2c687510ef236dc3a38eed1c7e164c59a85789c7f33a42368ad49bbb177c4f58b0f1a5716346834b7983be377a517c4a7029600642378b85094e177c6d583ed1a561d443bc87310e3232dc5178da50b260ff41cf8f4919d23d3a58dc149163528be2538a2f08462de42404d2b86d632de1aa83fc96f312fc5134b1b9cc20cea57bc45d17e1248e2f08fd28e871d0c37c432185a23da41ab85ff06421e9c18a490389761882479c7370ecd234e26b85ed1c7d231e16485fb0c750dae2c5858d1341006600c836b09563b7447a84671205166626d85951959006646385990956231c2f28fef06d6006445bca9710a311cc53f4019918e0dac00c88d30bc222dc4288afb0b1a12940d386150dc6394c4bf4851803222dc7348093095639dc42885e107ea0fb42c6892315e2073c1ff850709ba12942c685e10c2a1d6c479874d05623bb44bd48f38dc61ad4363836d11e609a2578c50f0a120ef47954927869a3772491c5eb0a9a18143b48921894a1caa469c36b0f65231e1b5801907da234c46348f382a60b8a469c8d30bc212946de88d513b62bcc57b858f0eb61ccc5a5897c91ab178446a858d0eb61ccc3a68eed15e2077c6ef8c0307c62af246ac9d71d5a2762469ca21143a17742528da50b2a36f450f48c780320dac46348d186b202f2463c7b3094a231c7348afa918f178445b858d0eb61ccc6658af503be377c60183e3158122de4ee846913a51ece511849388d228621b5c36b092616662b686090b9a1662249c01906d6124c3d98b1a89270d14255814116f2124c2e985d71b5a0ce428682a3080e093c0b780271fc91ece255836b0bca3fbc23787a10f6622dc46384ab0bca3fbc1f680ed094e1c3c46882c911a6118454f48d38bbe163430a875b0d8e1d3417084611dda073c7448a9c91a3118452148c788da2a2a45bc019095617947f78461137d1ece3d0836b01da00641f681a71a561ecc3ba856d08da18242e885ff196e295a3d9c46d08c22722387c3231ebd16661ff850686d711bc1b584ab0032166438787b31dba234a3d9c4ab1dba12ac387858b0bbe231c45b81df0f66178c7f784a30eb61ccc72d8c028f67177c04983ed0f6623cc7f784a30b9236946ef84930b2615340a282c10b6122de4618ef5116d231e46a8ef5118d1c3e76e88ed1dea24822ccc46f06d6177c25580190b321c3c469834502823adc2498b0d13de175c2fa84bb0b1e128c46848d391a6230449384a303be163c49183a911fd1c3e58b8f51123d1666237836b095600641f685990e1e226a77bce411459226e77b889b09463c4221ec4d90bbe0b242fb8f030d861af4399863b087a300a788c1df0b16177c30a875b1bbe1b1c399854d1e06300c1d4890111ae31862ff8f289137162c2ef84a30eb61ccc45c8c610abe226a77bc58b0bbe128c3ad8733119231842af889c8b33177c2cc834502823adc2498b0713d6175c2fa84bb09461634468c339069a19022ccc5df11a224843d788bf0946163430a875b0ef21b8c363863f0e9a35c4776891d0ad617f4305832311be0b242fb834f1fb634e417882df06ce39042cc8597019a0dd2387cb79046e128c64e436b80320dac387846f01da129c2ef84ab1e223cf477b89ef1dea271a79ecb171dea2ab2788c0ed094e177c6f98ee51def077c2c787549dcb11844f14df393d2069c4c681d71ca63dac171470f80320dac07684a70bbe0fb4237870f1be6162c3a8875b1b6e1d3477980ed1a6a3f0c2c58eed1b7a26d26f9c70f01da129c2ef84ab07da37cc2c687510eb636dc3a68fc314f23bb46de8a749be726cc77b888f834e34aa387c0ed094e177c1f6888f0b1631fc3a882371b6e1cc47b4870f1de624b44dd855f18c11c3e2ef84a70b161d443878db705a203b465b82e305be076c2e0892f0752110a69ac46d13a1223e07684a70bbe12ac0498d351dee16343a886151b6e1a3c6f9834116720d5c75b8133028a223c0ab82c11e2137ce4b181d705c534d616883ed16e632de2ef84a70b1a185434787511b6e03b417182df0b7e3cf411b825704a6056c6c68133069a0cfa5b9c9df08c6272a1b5c36b142a118c515481f83420db21b5c3ed196e0dac69a858b094e177c255809307da11bc63f8da50ea208dc2c987311dca0d0475b8b73103e285c0a28c61058237ca772c9ff08c6280a69ac3ed06d612ac50383411a690dae77284a70bbe31fc6d2846f06d5384e2eb833e86d7177c253858b0c2a1b8c3a887310b260dac7a7856b0b620abc0d3836c86d7)))) (q (q (ReplayFast.packedGroup 6 0x390425b8f6d08f53d0e2fe8f429edb0d340998b35858e0ce22dcc4b9093a0cdc19e834d026619042dc8d748c4f12e42ef872b0c4e1e2c7b646278972127439587790f161c643a386271f5e15ec1a68b3489ff0e8c27f4e3f83be38fa4eac4a313a916d625185b4a06b2fe46e2cdc51e0540ce26c857aa063076c667401980321252814c6b50e693d3e0a083451e5a3d3c2634ae9894612745744a1b8946127450d4ccf9e063f1466750258f82333a80fc1fb0a3d3c0678083fca02b3bbc1ea4ddf8bba377a809c2a91c9d400e283805d03cd3ff636d8e5280af015c0b84f5d867a3d7419c4ff98be62b1a7fbc2b120413fce0dd85469fe31cac7f5c78b0c413fa61648dc29fcf27bc1688339069a18942dd82dd03ae2652285c4dd0a153dde2f284dd1eed3ebe2118fae9fc73f8c2aa855712d53f961da850c9fc72af42b0897a9f9311b452c4fbf85620d9a7cdcf9b142e11b45114f9b98f6124a7a7c0b31b71332e04780231e651dd63ba8ccb1e9d3e4616c83369f17009c0e6824901793e2624e8aee9ef336742a24f6f811e00b463c4f4f95ce119c5604a2d9e9e11cc2338a2c9e9f285c7a6c46914193d262348a249e7b12ec25c8a249e670ce419d809105b13cbe047809106750b6616b82d9006d3cae27181cc9b8717846e14f1187fa1042779c299049d3bb6192861081f712c407d4c95992a120a772c47315853b7626d85951ede3e4a59ac23716692c7e20f85c1163d3af609983389d5b407c3114e6986ae3d32730c1d705b9396e6ce85469b7302ec0ce8db89c8717946c14b31893a1de438c875b0e9a12e46168fe1026616f42dc857d0c8208dc5984b1f963e113271fc5e10ea21d6c6db86b305c2099c04a8fbe9c6b075c7814e1d8db60db26f9c25905c535f67238d7d0ed216fc6ab4ddd8b761f026edc4b90c8103ee07d844e9b5717847974d078b1e341a57ec4b915f936961918b4c9b030d3c7204d7b8bfe376a6b3c56b0b4a15146a0c29b0b6134d64f38f0b14e534ae6db8fea9a4712e45fc4d0783be1d2a67cc60109d21762664c49d161d331e0ef81db127132de257844692371274252891a99671e9c19b4ca18bce360a63cc33d06720a8c1274c45893a12944674b858ab6256a5b9c46908e62b125b1c49d11d52cc61a6833a95db069c6634aeb967e2c6a51bc5d5066d28c60748fc294430ee42234a1f886623562548446903f13742b385068f670eec07e844c8ed73a9c2a2474f9b3600622e2c2d106ba0cda204c0c907490e7e1a784d109960da480e8dd4872303a42244321834e3f6a014c05d00b2113200cc019064200a465b406182663cca014c321003201840148aed093a0e42190c0610052288400c8aed15e610242f18d83121612845c289db03be163c2f083fd073a0e7c19085c4881301840148af30812288457d801913b6163c576849d0bd617843a8876b0e9d1026030802915f60064576849d00c200a42f584090e9f350430244098ee61b8c3b4871b0d7e01840148a210032102454a8aed07da1d3a3a5c5e11d9517167658a628a970d3c6c640298032171465b854b0b8a00a403080191b560ff401a839d073e0c843a5856b0bfa33a42a385a504211d2e2f18d8307da246446a45c5946e00a22a5c0610052178c6c188cb0032286c2508a1d0bba36ac1f683fd073e152c70e8ce88a97018401485e31b06006450d88cb0942287450f85dd07da3ab2190c5e305a217fc2ec40298032207c190806100320fb43d985e100522bbc57a858b146100a600c84090052024c2a583fd006a00cc2e284011662172c7f745c5868202ec1ac82a5066e0cec2e58ebc8b6717442a3454b803210241a08061005236ac04983ed08020ff47f78035073e172c2e28b3106b20cdc19c82370f4e04cc2a5874b15d6163424e85b296630d0405e824f06b60cda4eac49d14b916d624e89d4881316d465984088b6b0b0c2da47b380c21eca3a5c9d70e962762575cae90e962baa48cc49d094a241231ec63d0c090c8600c8321103f179420083fd1e420d523a5c5eb0b16153c3a58eec864301841908019103e162c2f083ed12322bbc518c49d0ec61c846b38ae6934b0b4419f491987da24642c585e1093a1d8c3a887210ed6359c723855b156d26261a78c78923313642c585eb1572156c6be81db12ed23062c58d7b1fcd207e0308d5515e91d3e5c289890e9e1216157881e864300640308a1b093a0c840308019143612e451185eb093a2cc41f68a1d0b16190463f8e350ec60d3411b82d10e42121419f48bf8b1e1caa44dc1df03b624b21b5cda11fcd018600c84a300c20c861c88cb680c300641b5889b0bc60c841f680611b06128c2ef89191182247c65d858f1b01226e1b5801900c232dc25189a480c30d0c00c84a30052024c518898900c22e1479085cb067a04f4791436b86d60c8400c8b63196e178c30183ed1b06226c2ef8917117e128c6954b6386d628de2f18f211463126c2598b8489031cc436e436b80320dac2408cb6945f16343b1448189020daa24fc5950be61882240c4a3072332845c2436b872200641f6836b0902127c2ef846f1bba162c683443f887e35fa240c3ed0946177c23789e71bba077c240436b894628bc1b585df1a0d28be2378a3287230e4416184a3131116d67ef82410b6926265c280611fbd0e4663d846f0686) (q (ReplayFast.packedGroup 6 0x23c04984969b730bfc2ec410d821a0c626c5c5cf0ba2039a665c345011e024405980b51daa332a1dbc4e1076e141a09ac0c302692a265438595151135fe2f585b895eb18042a3486d95ea21b26aac4e303c6142206ec0dd02e134d601b813f1e6534c60c78f5c9a53168c2c24cf1876e10d42264cc98772207a64fc5a10b0931fe0478091067930866948c2119b931ee0ce833898cf02d41624bc3898e1252532c4df0a1229945dac05d0a0d2de62378fe296e702ec1624b5f8baa06fc8014b4d8062327a5a1c0cd020d2cd6161828095eb11cc57a46c18d820b722dcc5f50b712cc61538212962302ec2634b0f8bee3cfa582c71f0d66098257dcf031c463cfa57aca4d08de296256fc60113ce1762557c03b00f11e463c88b972032334a554c1d714f30ac41304a7383ae08c2532c4df0b12397c28449e785a629924eec9d108da27723c8c9e70f21299616a8036947b0aa41094a338176169a4f7c06716bd279e113821b173d278e5e189819a62088468947a18f4228642338a0a92ef12c46b5803701ee1122436cfc914c9214623788508f8312ec25c89808f23341480c8bb48cb301a432c47598d9a1e3206dc0db01ba1762313c6271a0a08945da474186460c5238ecdc51a71193e0fd8db08c4f088c1168b9e83d707ac81645c383be35f22dcc5f31615165e66e8cf50aee33c22bcc4d90af115d65cb8c6719a6339467587591951120e14e836088f3077c2ee85f70e963c2c81a82c90d8e11e42e142f5a05209a20e5c5f5097e10a417a8620803300646e88e4303962c5c2348b048397072c00c8e4316e510f62378d548397072c81e80191ba2390c4f58a390bc21634557843d05a229e42fb834f16862c3c6648dda887b00646e88e4313d628e42f0858d03960d1421e8b0f199212e42418b068033412c00c45659bba13ea241c4290ec6362c390834d1d7a120a21fc3b3089900661a2843f003212742b284690b2e12e44f185eb0bba163c2ba4597887e159400c849d068a12e42cb847308d227222cbc5eb0b1617742bac1df0c821d443b1834d1b6e1c8419c82dd02661704241447b8b1e11ea2b2cdd11459006600c903d087e15d42b2457b894625da2bac7411e9d006600c843d087e11a47724019887e00642b2c46908de2b7a00cc43f068a050419c834d0032132e234846f13a5006600c84a308d213442658de1151900662c784ad028217ac2ee8641096a006227fc7c1180511ee2ee81df0ea21cc46db82e305ba03a42df84ff089910fe65081ca887b10cc7a743ab86c20aac15385448397412c0e58dd11c862bd42ef8b1713d6163425183450e561e2c1d58b0f1662189c2ba847b160d0eae1a2814106720d347208b06874f10f43a541cb9ba2288c43685dd0aca072c4d389ef09b2412c6e889ef09460d141d389e7084612e41d581331f5e1c7438f87210e9a1e4476e89ed087e26e41ab831f0c022d3221fc2c90bee1d4a1d5cb39067226e41a682c90bee3eac6ea43a79ba2128c1a28141167226e47a789e5083e12ec59a41cba096159443684a31ba2288c2ee834503960e9c58884b90e561de43c587191f5e04cc59c833914fa0d346ea43a79ba2288c0a584d907563da411b87a7074e2ce40998f69046e128c5198faf0e3e1d342bd8f530c0239a21d5c4d91ba2288c25185dd068a052c51e81df0c2a1de43ad86c70e321ccc1d382370b7229cc16485f7087e0b821d3c1df0bba128c3ad873318060eac1d387790e8e1c6430a86c70d6a136463f857b16da098c2cb80c30136193c33d86e507de12e47d78dcb1d4a0b8a51ecdd118f5072e1a28141067a1e9c63c8dad1ede05041a2833d03960ce41ad8f8a8e8317246c145659ba2288c2ee834515f615944f789e709b22cc423d89e48acb2bec6e8886d0946288c2ee86150d8e159416382d12082128c69a85dd0ef21c647d7813308460d1426c8d7f09662cc431385f70aee38fc4fe45659ba2288c2ee886d09461de438c86150d8e1cac3c58afb068a159451e8b111e1612e47d78a7d02663f9a2b2c3451ba221b45118afb0bba128c3bc87470e561e2c76e875b0e661c6430a86b5029636e40998faf14662aa40ef8b7918060ea41d58565046e0cdc1a68e41160115960ef8f6d16da098c2b280c3013619443a04db99ba221b457d8a230bba128c1a2833d046e1cac3c58339069a39042598b01097219042dd8e3f1ded2bee57d8b438bae3d3a57dc3451ede050419c833d18f2072c3d38dad15f60d7c7c54afb868a3dbc25681411eba36e43a7849495cf1ac436d4a238b1e162c4f7486d8bba3744721903f13ba2bec5738a2303be21b45328f69167208dc3d3814115de12745bc861503d225fc35a8d8304c6088c5a1486d83be1774164886d1fa62bba436c345028221b419c904b8b96360a436c86d10e223461ad88d095cf374457d84d9207e17741a2904b15de2cc423d8ae6a09737445118a9715f6136443689dd068a05048258a6505a20ce419e835f1f0d412e0ef85dd1e160b242fb90350d7a18ec25a841f1e59410651e8f0b14f934d62c785dd1466367c69a4fd3893a3f4a81fc58f0b16276a6b0c5fd0ad6182a389c713088532ce6b082e0969b0b446598b4c82e7027c0b94b358e561e2c2fb8dd51afe0d3459a5039864a3eb27b6c1df0562098a23dc49d0ef21c64395878b0bea) (ReplayFast.packedGroup 6 0x2d4016821901262e9c0488139175a144c2c3889288fb1744186c0b50166024404783078f960cfa17ec0930122162209ccb9d0aee2eb2090c0b50166024404781210272174430087ca827304e40908b5b016a02cc048808f0a9a0bf42ea87cb1e52115c44042fd824202d4016854d0a8e0c1c2a6854702422ebc30582fd1c4a222c25c8bc085fb0484049808f0a9a3edc84584990b9e174c2eb8547175e182c440846110e104e605984c70242024c048808f0a9a04e45bf8bb116de2ecc23e830c827304e409080b300561a04089809305fa2efa186c0b30056044c049808f0c020bf41868af50ba61264305888a8d032d6c2888681024214445ad80b30056023c38386f91bf61c1408947078716104c28880b300560f3408982fd09762f02382c2e5061a21945be847d17511a061c5841307de1c0c71483dd078d04e62888b5b0126023c5b58b7716ea11f420c838b07de1c0c7148453079904865ad8069012602340418091011e42048438fb316e2422c62b812116d62d5c5b78b7716ea11f420c838b07de0a3c23e87070e0a1c2435686810cc631ac09c8097002230a2090c54d210e42247d98b71030a14440348093011a020c048808f0eee2f545ae8b891766104c14788730de638a433e8e2b1dbe03040a88b8f02422d9a439c09317aa0e2c209845707991dde2888093005e006c20c845d0eee2d641e68385179a0efc7db887296b3023c0498b8701a61bdc29880b88eef1444046808f0eee1bcc33e8bc9178e2d640698c6a979302440478b7f01a63a2a5e3c5110eee38a420c818500d2020c047828f1d0a38ac0618b8117073f445c84b718a22024c0478bc71706422c5b88e851791422e05984c69d0b0e2c209847d1d0a1dda844c5fd0a9a182a843c5fd210b15347945081a102023c04889a4a103420483f8326a103024404789a51072420483f884ea1030d3c5dc507f8122023c8234e638122023c731504786820cea745c091011e2dfc5b78bb30eee3a2c6354b5ba0fe2d6c8424e25816613225d7c0b50166024404782fb0f952d6e2a685fd0c160c8c28880b5005a08445d2801b208e02445d7821f16b638c466b4b5b81222ebc0468e2516b541fe840907f0aa615443e6507f816a006c016907f0fb9421605984c7179e12ec440508397a614545d250818fc202d400d802d20ff084c5d2821f208f07b45cc42e1a08e0b82662c55d03b633147234c51895e0ee462850318b1640c2474c4a511d109b61a1826d053a0cf40ca80bc921b128c486507d8c2641262ae9048a0f71294251890696c712945b1507987660fd420850778122024c763507589c6078c79d40eb859a03ac16f507381da227a838cd570b7e13f26c8c48f1b2141be2f185e70ee941b642086449f5317c47d48f029d7f017475f83bea0d716fc16e46f18de23d4a834c2471ed119963288664a0cf06145a14d298b8e34a2832c74f09210dae2c5836a9e7f012479f5063895e3ada80fc5fb203d41866be905f968216c2724ce4914e5417616485fb03f6398428f87370d79370e2538dc2a0b70764822448b873a122c1fe505981b600da82bc2431b4d0c1e1838210a093076c2b24a21895e288263dc19718f540b601a802d004e007c1a28f90856f412411382b68b8717ac2c785c2993f12e48164c8789ca327a5ffd057190e2ffa15cc6b905713bee2d08efaa0af054c5ff5055852608125c6c41b1719414e8298229043e3412829cce50446334a80ec4af089d322680e8fda98a7177c253872a9813145c28d8c52980330040a8814d181130066008153191130e661c8bec9883367461fc0211b2530de61b814f187d30e6620814f18712ffe603814d17fd321e0a88c86a0a3263c4a481df127128e60eb81d91471413e82789f903ae26ca827c1db03b2265a7e7cfcf0179412601e9048a09b034c083416f869205ba738c1c30a5e084a15bce71056d412e29485d8a093089c03b5041807201e25fec089010e2ff215ec285057940ce0e182a1042140a600683c7204f003c00a81f0a033019403382f28857386c317842b1685400e1fc8c5a9afb0aa410b45659afa16dc2b24e239c463c0a7f3c20d03cd3eae7d586249fc71cf43c74b2f86820cec59783809def1364399874d1dee13ea739c3471ce52606039862713012bee2fb8afa9b7717dc6dd8dd49fa7092c12080189d27062c74946558716144c32a4fc99bce08527d7cb2907aa405401a830304293e2e0c3845516853dbe20c90069edb19c46fe80f09da301ac7684f5d81220a8405e4f5388260e2c1e246678076199a1b8c3710c393ace0c38eb29e7f0e141eb84410759218626f858485d3139478d409981323cfc17488608f0b0d1419c41b5883606d43c24f4f87da160a04cc469013121560768fc28133026442a4f3f813212ec42a4f179a721d646d84f059ec6148277cc58b0e5e1d247b28ef79cd2073c11b82789dcb0b0c2d84edd86863c5a628cc510a193b5678d8247146d3af629f8a3c8af3162c2bc4e698b1640ca48cc4a31231209e0ce88268ca70d0c32940438186010a618c0c1186135162f08d4482cf17840b34e3f80ce409a31ac0650c6937ce03290488f0b146c3c2816484bf021c77c425d9be6097412f8e1c9be71cac3a886db1b6e37cc1b648bf8bba22fa6f0c29f1e09377625c8dd49bb7023404984109b8b))) (q (q (ReplayFast.packedGroup 6 0x2a45ed81970cbb187c5f84659817614fc7ce419f818a05d41f0845d0832196414b828917ea040e2d68be4815302a40ba8b55010e040c5f6851308360f84318865d045606ec5ef41038342040c099819f010e02a42c98b5516562ea401a81c70376070c5ef83d5045615043bf8de7082e2bdc5f74ba981522d5432e8ba7882e223232ec0d3010e05d405d865c815302ec5aa80a905220a5c1458be317d22f940e18199032a2f645ed8b7f17be00f41158e3d172b0b941084b7f86be37c2590c063052a14540f8c1f10dfe0014590488b80e2008c05e8f87054e0a745f18be117ca02240dc8b7f018e222c80847cb831e06745ee87cb17e12bde2c2848a804f00b40138b950a7e2bda5cac035005a009c1ea8af795ee2fb25c7c19902252d3e5a78be297130a6c0378be705f60bdc5f4831f058a16b45fa861f17e23a64804474397d60e143a141a9854e04945ee81791c0e37b46c98ed117d6007c5f883850426117428881a902112e1e1f38b8387aa0e3c5f54b6796ce2f925bfc0230a2a3a045fa420785522fd405d861f1109042e1038e0502152dde5f78f5b17d92dd68028b71809e2f7a5b7c04f17be086c10f8be516d716bc5f94b698a6a0f525b3c5ab17e52d6e03580bc860b02241478e2a80db01b417cc11b17cd01b6087806d05ca2cac2958b5502620c0418282f917c22d6c5f68b5d9dde36725adc0ab015e0f7c209841b17de2fd404980bd054a0a7c5f18be5037208841008dff00fd2d661ca8f7a850b0a0c142828705162f8c5f08e7117e92bde7678af6963b401c58e4b5786022f9a3a1c51317d607bc1ec8f730e86158a5a7d03305f62f9a599cea717d92c9e7058bda963b37b45f549e3811239e2442c4c717e104960928be682cb086c110888517bd005628d841b1c521a641e3801502c926061ff8bea913301ac7678023112b16a45f9488b814e14541118cd70d3e1b5c44a857711162fba44acec91127106c20b8bed111b3a9c5f7488b82ea01c428a82231f0e2f8c0dc8cd716d23824129864317be0ffc5f58efd110b013c5aa488180fe2d5243ece0317b121ce5f38871823a0f7c5aa452b823a2f9a292c52b0a49218e7df8f6b1cc1213e5ff8c348d030d0c34048399072336c1448cde90730a141478ce690473af429f803507a920060bc845702111ff66c9802107a91fee20e86fe8fcf014c08047dd80b604023e6cabb08ca2b123e5c41d0efd1eee2f18327169d1dde37a8df300260f12340cda7032a0cda313c62713c5182e5af81e8845f08bc30445558946129445244c5898a169c05e44f5927a226c4b1422f8b9e13042638197200502d62fa8ff880471534016801b016a008c301877720ee155427a868104a20b1430587e1042608bc0f3832720a5182e340877704a2006c016860a8d0313d434080b5016608641b08e628d03006c01681e70d0113d672e854d0eee006c01684f50931155601185570aaa1f323dbcf6118391dde01187770aba156c3e6477780461f742b0885a8e0f03b46e14705895e0ee46ed46f98bd637aa340c0230f7615742ab87fb1d121ff2305c1e71d1116ce6448bf88b4f02cc049808f1785008e0178d9d004512661a08c7e88fb17442ea854288f312947624023804611f4183c5ff21090486017801b1995008e09087e7045608b411280b500360244016808f0932008c4d28219058a079c66882fb19c9008e09087e7044a08ac24c80b50166008c2a68fcf064e26041628479060e398a24cc823011e2ce483f8839069a0b242fb8e2686df02fc72c422f8122023c4d286d10b6104e628b8bd2824304e42a68c6102410866048808f05a2369a090c7e7024222542ac88628243048400d802d1d12079c0908e89039e04e42a684dd15ea086415781f30122023c72e90870fce213c11786a30dbe0d9c1a689a484333a2410c8fb48273153409c8b83027204842a68499016a006c048802d011e0b1483f836f067a13d60f385d50a11126623c847d88fa15343044479811a024441c88950fce208c2fd81fb0592398c1a1834d04fe0bbc0e78e228273381c09c430d991630e210cc08d012211e209cc30d043202d40598091011e15341b087cb027217443058894861b086405a802d0a9a0844183c0b501660244047830d0f950866090854d1c0e13d410c9077016a12641834219824241dc44c8839016a0244016808f0a9a225410c85a7067e0cec73188230bae175430d83451002371428487b70b1a222c0e784a11d95169e5938517163913d60909077016a153427a85a70b6104e605a812120ee169c01682190272420a27ac0b509e904e628b813889eb13742fe854709332d448214479868609f2186c5d110f90c1e2a28091011e0cfc59985b283df2f7c27a8bea8243381c183812116b602d400d8091005a023c1688da703de0c3428b84790ff63ee41098b9288f32d6c28b801b005a07bc0908553016a00b410987bf0f76077c5c9430d803600b4048808f05a2369c0f78f69016a223440e87fd03be084c3f082c5172a2e4a183c12116b602d4059854d08fa04e428b888d112a20d418384991126162c26c830d0bae11e41b0860b864a182a23cc81d0122023c19d8e6320fe186c3fe884b1b8a11e44424499812602442c34307816a02cc048808f060d04e605a80b30122023c09c83078b4e0bf42ea83068273) (ReplayFast.packedGroup 6 0x45f085af17ca0a1c064800117c201dc5f8800f0022021c0058bdb032606545ec8be9000e0bac009407780ee066c5ec4077832e2f6c0ce8be900022f841758e5700273814009400f8832003c5f6401397d200045f0800516aa013c5ef880f043614f2008c00516aa00045f0806702ea02c4298852b17b200445f8819d032e2fa472b8bda802300145aa812517ba00045f080071f0206545f484551c7d001e0ba8455020d00160008be100ce05d40028bf3000e2fa40c78195033a2f745ed8bf1018a021c0088bed001e16bc1e78be517d60a1c110803f1c1d003e20e841517ea003c5f74011800e2fa40ca8bdb010e06745f8819917b200145f9800117c205d420c845d13de14f2003c00517e6001c29e400f872e1eb2003c00717b206345ee80c503262f6c043819b17e200145f9800117c208840008be10526019c0ba85a90efa2fd43fd86b6800f00045f0800517e6001c110853c800f00045f0800517e605d481b80c70a7900160008be1044a00440628bdd031a062c0c78bd917b62fa4175800718e219dc29880051bf61924007851120a90046008800117c208940ba807717da145c1f0902905262fa40098e0100fd01de7538bef011600045f08225013a2fc4008817516422fd403b8e6d015f0f3c5f5407780022f8403381750c863e541438102802300045f08225015602745f8841517de00441f38980802301dc5fa80ab013a2fc420c8bed0022190c03f409d80022f840ba819b033a2f6481b8be880ef02ac057800117c205d420e8bf10336067443e8be88023382433d80af00022f8403b851119ae080c1028be3002202745ec82eb17d206745f88415111902760ba819303362f6c5f8841517de0e5c2c08ee107f901de055800117c205d404e8be900ee2fc40cd903717b102760ce8bf100ef10547ad8bee804f03240638bdd024a2d52009c175033206540ce8bd91f0202745f8400f80fa0f9c1f08beb1b2a2fb2003c18d03162c9c5ec40018002001c5aa8b570025001e0038001031a2f74062806303362fc40cc8be9001e05d405d80770c9638ec35d8027042240cc0dd8be317be18ac1828be5083a01d62d68bf4804f2d5c0004007800202ec05b80b3165600f401f8bdf17d606ec10982110c020c2c0888b58800301d45ec800117ba063c5f4819117e2003c01380070153187c5fa402797ba063c0c581c503860cfa000cb55001e03140008bf5000e06ec0e18bdf17c600f403b86430c9619bc35d802717d202a43158b66804f05d40ca80271f02041a000cb55018a003c0ba88930b5604240008003007a18d45ef828b033e2dfc5f24109801e16ac0628175021201dc0058fa28213018c0078175018a16ac71e8e0f17b60a5c0ca8be880eb004c0928b2b02560bdc1818b5d024a04ac5ec801305ca2f745f68457100219e437d807517e2106458e407597da004c18182f705f6003c05d819700ea070c7d3900d000e13945fa81090a8501d60cb833e802702ec73d8210801f004c5ec852b001d004e03a8013001d01d605d8211003e364c0074013802601d4297853517ea2fb4084c41b05ca04945ee81a917d206cc064853c80eb2fcc5c48be504522dc2009c0bb1cf6084a007c0bb16aa08ac5f9800f1f3a14fa007c22b17e614bc5fa800f17b206640cd865d17d1003e1158bf30a5e2fd429a8bed08362d5403a800f17e206740c8801280eb08ac5f980bb042206ec5ef8be700ea15ac193407596aa2f9c1138be506f60dcc009c2b717b9003e5f6845d17ea14440ba82e5021219e437d83cb079a01d400780130c6a0a5c1488b4f17d108ae5aa817501762cac1e4822b045a2fc45ef8be717ca2d447ce830105f60bdc172830317b202a45ee818b1f322f6c7c0826b1c16321c338867d18d604ec5f784771e010f260cd819d03222f640548bdc800f02ec109852f17e63af45f6821105ca14440ba83dd021e2f6422b81090cf214c437d8649079221e40038beb00fa37b45aa43cb88ba0f2a2d5c2e50176084481981bb17c62f7c04482910b561f2c73d8b548b570b948198be30522022405d821103762f7c00f82171b262d54054877f17e6106c29a8bec856f02a45f98b5501760adc1728b510a7f2f7c113853d8b5e2f9215bc0a917e62d540628be91656067c5ef822717ca2f9c2d58bf503662fb429a8fae836705d414b841b036611745f8819717b63e040438634836737cc5918089001e2f8c1e685111f4d067e0548bf316aa031405d81bb1ffe3e745f685110a5e2fd420d8c731efa2faa054cb55018a2fa40ba80bb01522fd415b81b304562f7c5a88fa10cb20b942888bed07c2067c5f8819717b63e047058fa50cf214c45f586fb0c9201e400383c708263e120d9c2b701522fd45aa80c517d205d405d80631656208c1728df117be00f46be8211206601dc288853d0a7e06cc5f186431c76379c5f6828f060a1a9c783841917de2fc42458af78ae208fa411c0a917ea2d54062817515ee2f7c01e8e3d00ee2f6c32181970cde2fc4084845d10462fb257bc0a917ea2d540628be90cb22fb41f0819f00fe2fc432181970cde2c9a15bc0a917ea2d540628be902ea02ec5f2828906ca08b415b82e51d56388215bcb55045a2fa41b28289018a2d445ef803d056e09441298be3038635dc6b4824f17da14442c08f0717dd02a65aa80c517d2)) (q (ReplayFast.packedGroup 6 0x2ba03bc3e11ee50056017809300462fbc5f984130f5a2fb2007c001098d002e03b8bed001e2f6c005841908262fc46058bee801702a45f0801517e201dc5f680010016009c0848be502360a7c14c84c317ea2f8c28d886520760272005c00b17b200545f880cb02f23a745ee40cb81522f8403b8bed01962fa4084829d05460aac5f28be317ea02240dc851b02ca4042065c00b17b202a45f082eb002a2fc40078bdb0002032c045879717dd032e005818f17b102c6153820717d102a600a8bf102120a845f182a917ea0224058829b17ca009c0058bd900ca0a9c5f481850cc61c2404e8001098502760078bdb00ee2fb423b848f07e62fba012c98117dd005600a8be1004a0a9c0844025802a2f84012802717ca0a6c084402597d201dc5f680cb00162f64012818708ba02c471c809d0151009600a8be105ca00c41038210802b00545f2807717da00945fa851b021201dc5f6800b17b2032c14c829d17c62fa4175810b1d65009600a802517c902760078bdb0066027200ac00b17b2061c03b8bed08ba02c40658027002a2d540928bdd0dea02240708be2801b146c0b2800c81c3003c5ed807717da002c5ec80cb06662fa41758eb30da63bfa00ac02700162f640c3807717da11740078bdb016200cc110800d0a362fd400a809d8112022c5f18bef0b02051c1fe401580162f64058818700ee2fb422e80cb0de9003600690270799003e00a800f17c9005600a8bf5004b009401580818002004a007c109004e00545fa808117c2002c5ec817f00ee2fb405880cb00020aac1528be917c60bac00781930276106423b8102802b02045f0800b17b205fc043807717da02c428d841b021202745f28027002a03845aa82eb03062fa204ec10900ee2fb40408be100162f640bf80cb00020a6414e8be317d206e4175809d0ef62fc434b867d1de204ea070c07703322fb2040c03101c20204013862d17c9020607080e7006202040c940e780ee2fb4012802b0002106c7488bf481c3039c5f980e1004e14f2070c0e717e614a429780e100ee2fb45fa81998836064e0058bd9010e05fc0c7c0cb016218d2070c07717da2fd420d800b17b205fc04380650162032c019800105ca03845f280272066196c33e813b08ee16141fe8bef18d6040a073c00b00ee04cc2a680e705520422073cd8b08fa150c2e980e683070a741518be517c6009c11089e2823b39545f0411b80162f64012802b00023b4c5f48e5505d62f82085ce0510c9038614d803117290206172821480ef00cc6ce400f8d061b54356867f0d3206e41758c2904020ac4754400b8066003c0c9810900162fd414f8be505522f8403b82ab17d2009c0588be7023a2d54438811b00fe191c5ee4077844201da007c10900162fd41548be1054a2f8c0dc829f17ca009c1558be901be2f6c07180e101622cac28885370a4a2fb45f9822303321a74101400b8212038c0708b2b00162f9414c829b17c62f8408586970102144466b852b16aa08945f9800f0a4e2fb2040c10b0212002c5f2829b17c2019c06f8bdb0306021c058818f0cb614ac5f38b55018a0202085c0df17b604240058be505322f8c14d8be10372060c05880cb006638bc33e823f027615c42bb847707fa2fba005c0e301c200cc595800b17c2067c5f6810b07a9067e0058be1004e14ac5aa841b00620384071819f17ce037c5ed8183010e02c40188301042a14444388630833f2cac1168bf317ce0c0410a85332095002e0b2800a802b009c28d83a516e1002e01980150836002a00ac0270306019c06f8bdb010e02c471580331b3a2fb443980148307042406f8bdb01c603840588033004a00ac05380ad030605dc0c08bf117ba2fa476781251dd60a9c5fa8b5517ca2f84110819f17da0f7c5c6419f80022cac44583d117e506660c080b1019600cc0dc89e319ae04ec209869708ee2fbc7178af707f9064e1ea8bec831f106c20b8b7682234024127410b8a7215042ec4109804a00ac00080bc820713245f840b7a0121e9c19f40b1800200ac1418e8c813b0a5422e851b0215020608d8bdc80eb000414f8b5b00360202009c29f017900460628078801f0f042c985af0a89001e6208bed024a2f740358001000a2fcc01183dd017a001c5f280c9001e226415482a517d22f845f183650022145c66b86990d720af2007cbe517e62fb45fa8ded009e2f7c1148742800f01ac0008bf3004602f45f68e55053e2f846048545002225c2002cc4117da01ac000804f17be00145f28ded1c0e2fac05e8e55070a0f5c14f8be117ea2dbc0da40059bda013c6208bed00d600045f5838507ae001c5f78093017a2f9c142812517ba03241578bdf023a2f640bc8457001e106c5fa82a9054a2f845f1827b04360012007cdf30789001e6208bed17d60f5c142812517ba0324045841317ce04745ec817908ae1dda002c253125d00060008be1000a2d540038bf3001e004610f8b70801f003c5f2800516aa00045f0801300222dd403a4011800e2fcc0028b5500022f8461f801080ef14ac5aa40138d3e001c5f9800516aa00045f08ded1b26004c0108010802700145aa804f0e8a001c5f98beb03de0f8c2b140118a22145c6c78bec801f00045f0800717e6088c0028b551bda364c0278beb03de0084287896f07b2002e6ce8bec800f00145aa812517ba) (ReplayFast.packedGroup 6 0x84080450b8a1615742b08a848a172e144b141578942055c34486851b6e1c6464a43d983b60f62149c4a311d10a3e5498595152903f6149828f1a0503d607a80fd006d0a0e2f98282850f0a1c7bf44d58bea240a264c4a920f1056e253815a830312947864135830204d2261c4131f2d0dee2e3837a887f12bc21f444b817e41020b5c2c302d510662298f6e87e712a479243e7810a2ff21eec3451a690f662c590248797162c66743c98b1e2db21e3c34716690f161698cf88783156c6cc439b89762b0a1cbc3411e6505fe0bf904c8703123c1fe42a5854a160478a437b8b9a175480a4373854e085a19ac6cd05dd0c6625d82f086170cd46d482d8860b15b463e43038b6237c417cc3cf0a890bd617a8a2a85ef163c6d08b4a855317f468e901720860aa45a842f588ce28520b2c34902c90bc60d385b285d32d2c2408e52839b08340e642bd8b7e0bba15bc5db16590a862fe8de48513135c80f40a9868e02a2142c0ed094e055a141c4db0b2a147a138c343050108fe04486a8845724bc4cd8d7b13560b2407487ef0fe208ac36186bd0d461cf4364823f0a9a15b42b589cb139a076c26b81fb0bf60b84118901f0a420bcc1778289018e106c0c2864f1c2d08fe11586bd0d923bb44cd8d7b13560b244dd8dbd0c9e2732116c24d039908ae4cd8d7b146226aa114c4a51171089618b8319054e020210fc1fb0aa6346a103cdd305dd081625288ba840717c4100c5db1c9507c6350823283df076c0da41c58e76407a0dac5e10eb6185439986c70369070e2c781df0e5e1afc0dad06b09f506ce26a85b7187a16120d4c0150ba6400a0cfc7930c49066616080048327137c00a807718b20154138418f8a9e17b471b4003882e000a0c4c09504aa30820c1c05b0621059618f8fac826f15b426f85090a0e017472f40ab8de619141e280ab00f104960678666823b06e43398c288237197c368833682171624203827e8163076c05882e282130114060814f1dce04da082c2f509f5040e123834304fd039e2d082e881c3168c05e40cb8776112a058cfc509f902be3e9833681530b0c1be409f84c23a8416e409d9b3e38d203ac34500e901fe17884551ba901ee1a78fbe80eb3cb4038cc7b098d01be1238588804f00dc276824d002b0fe42c44013894a2432007c4a31f110036258809f07761042005c2ab1dd1001e06480ca800b0d241c04003870e3e3a000c00b001a2fb40388003000e2f84143800516aa088401380630002003c44a8023017a0a945f18089002638ac4f18e3b0a223bf45c14013801e00345f680710002225401180bd0556004a007c00d17da01b40078bef17ea00345f6800100e200540098f8717c615dc0038be10016000c143800516aa08847fa8cd6802b003c5f7808b002a00345f6806d8a220f4a00ac00b0006001c5f08287000a2d54110802700c607c2009cbe900020624442400f801a2cca005c00d17da002c5d38bf48017003c5f88003000e2f841438027000a2d54110800b01522fa40068bed00e20054767400f8006001c5f08287004e00145aa8221001602a45f4800d17da01c4000841d082a2fd47418bee8017002c0008012801b002c000800f015a0034009c06d0225003e0038be1001e00145aa800304420a1c01383df00f5003e28d8517112a2fd2006c003000e2f84143800516aa0884013806f0a2200345fa889500261064007400d8006001c5f08bd9050e009c000841b001a1174442406f8006001c5f08287000a2d54110802700c601bc5fa851b0836217c0f8406f8006001c5f0800516aa225428b885f0f02003e0078bf0800f02c40378003004e00145aa80630002387c5f7808b00ea2fb40038413071608b4113889517be2f9c5fa8f9d1c1a2d44180828b0a222fa45ec81851c5638a41ef83c680eb01bc00080bd005e008c5b48bf2800f01bc00083ed1eba02f45f18023112a2fd42bb8023112a161c3f1400397ca2dac01180e10006008c00085150a2e2fd45f6829f0ec1000e0028b55000601bc5f082250fbe000c038806f0a9a2e42001c023000a2d540008003044a0472001c007004615340028b55000201d40578be10a8a386405e8be30006335c704864300fe001404e8b54815f008c0574075804601d4070c0af17c102066f3821280eb001c5fa8023000a2d5400082951c3202f45f1800319ae3824321807517da106c0094075800a2d545c380051101004e1f0807a800f008c0404005800a2fcc073800717ea008c035800100ea004c5f2407597c200145f9802300d6000405e800517e6088c03a8bed0a2e001c5fa812517ba0a941558be317d2038466b40e7800e2fd40028bf3004601ac0008e9080eb001c5fa807517ca00145f98023024a2f740358001017a0a0c15482a505562f845f18be9044606e43fe85110406038634c86b90ef9001e0028bf3000e144428987fd17d9032e1458e2a800f00145f98c4117da37b45f583d9009e07bc0038bf108a62b1c2858ac4815f000472a40a997b2061443e407d9eb60f541cd858280ef137c2864025871e1eb2001cb55004e2f9414f829b05322fd45f08be30a2a089466b869f0df6000c5f6807707160e14012400396aa03145ee82f917b2009c5f2829b17c20a745f482eb044a0a7c5fa851505322f8c66b8e090c861a6c29880a7020a000c03e809d87ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1da43a485db09b23c4c46081d50eba03441c48eaf1d61272e579897d1243076c781489b9e0622560e78c50910b41bc30e4851913613d40ec899887ab1634490439987aa0e6422341438056050a2a3c35f11290f061e085468d530d0c35444e189c22c8a21fc435087d01fe2fa807e88570354215425d8bc20972411c0631c1d1fee83f87fa874f162c1d34569894a3ad2185c32f061504162c7810484db023413642a98ad20aa20c4c2af0311132e26589dc8f9b3cbc41147b3894a242a097c4a5123d035e09780d7171d1e06237846914b5124e23784928eef128c252890881af04c406b812e8da7051432584950bae31ea325c145092d15863c0826b0d01050e1a18033003a208c3e98241028511f62e5847c8a1712e474744e78a9e15744b244718946129446c43ab875626cc2c589b6875716342c78a7686073fcc3bb4273a07e275c2c68af28417082c44282728417082c5bc427384160f02121c9c903ae25b2105c273041612c46f1847084171534106827308e20c0c1a18023095e139c1d585cf0bae10d421b84331446396c121820b0d022c6a1d5c4af0686008c2a6844708921ecc1d980f505b2090c19b86811b3a0eaa238c54d04e63124239846500320c0c23885db0a160d3c2b0855d08f2228a2b0c9e311f511c61068a530aba2c9a232c6d31396163456b41bb8376079a181d03d04e71f341068e89039e09cc181846514fe2934505896b165e0b24599898888cb158459543038f9a15341398e89039e207c106847108ca0c0c4288a4f0c962832599c2230d6f1af43648db084e71adc1394b2f949a3c0c5054b2d89363fba35bc7cd0d6e207a595c46b12e909ce3e68e89103e0174721854d0bca3fbc1a08b4d1cbe2d7c6d6856306b609ca593c20d1296156c4a94b23876a141a590c4dd202e0e3c72d48cb894612944654b1d8772141a51ec0bb1e29084e1098a3d1a812c5e2ea8b168f97143c1da87ca962f2d7c2844af78c061dd257ac04f025925be1c180230a9a002e772800b0151083610686030eea2216011854d0cb30edc1dc86590a0e138c07a46b7868e102c7dd420d841a0f061e086b7078222144b74af1825639440974adf894a1d7a56ac2af047928c615785b094570d741af80bc841b0b443e6860114561f34011854d14622bd41068a37895e288c2248447076603d2511c4af086a288c3bd4a31804612bc2734a2b8bce2d72511c0f50776113a273c4e909cd28562638197092d139e2e984e701ea11220a1c1430179240e0a280bc847b09e411e827c8f9b2854481855d0f9928562b0855b08e225e24f7c19d01790b5616883571a662ce2086c2d50219279e234898293c711e4542498186863b5247ac4a3094a23d24bbc15504d105c62598170921b12e416485f10bb6377446887870f1613cc6ab490388de25aa474c58b1ded0e6e25c839a91a711a456248d189723462463c4b90b6522ee819876a917303b45b0489984fa070411e489585a2066c0cb80b70639224e5ae8544911b0764469488b868e160a442c55715a91d1e39687471cd12206440893e890b3c0c7e181cf01d21212440c1df125d12167b384852035191e2348ac68bdf17bc100444d83b22d2c15887350d4a191a04cc099089918ae04c862a81eb026407a439781320e5a29ec0990a790c2e04c830a833302640cc40e18132038243ec09916b1002e04c800a84db0264136487581322b7a439c0991e4d131604c84c490e3026473f482381323e42407c0991d25200604c8de08ff7026459743dd81320f723f8c09912ed1f8e04c88d08fbf02644f342d981320b623e9c0991e651f2e04c8af08f5b026470c479781323e1a3c0c0991e451dfe04c8ece8efb026476942c181320b0205ec099017900de04c80368ef702646b54777813235b23b0c739203d1d160998f3882e3026405181708e87076c26b82c9118e3382369c58f0b16273a35cc3491b9d1ade2ae854f12e11a7e2f286ad0b9e1a7a32ec3430cb91ab604c9003028a3cc41fc84ab098a038412585868d5702648018f3107f20ccc76785868d53091c51b806e8d3f0264353907709be370434f81928d4f0d146e6469f802a0ef4126832d0c55009e04c9003028e009a34ec6990bb11a6e2548f408d330264751439d836221d206ec2430966028c06e8393073a104206ec099068a0f7401b833301b90a1e355828682e33d9c74981708d2f2e8c28d8bca8d0712a47a34529859214a233dc4d70161029e05380788ce740ac2e98f308ccf093419e405780b6015a32ecf351e71151e2a3865d162a157c56d465d8ab2154c56c454792e6263c2a8899288fb17542e885d70a8e404c23e4659877212bc63b464b8b261c72323c5531abd06ee27181bb0a1115e66c385788c6b053c09a425384a63042318c2d1015d18b61a18336889b35ac22643af888201241d7462b8bb210ec21c80368b57115c37a428d90ba1f74286423d80aa07b20dcc1b9051a08f2122c4ed048a1612057c0af067d14ce26b81db0a65160e2f38e9a8ac70d0419b45418e9e0fca035c06b009a416229fcd591a4914f64f38db88a73091c43045378b1e0ac40ec81048a6b288c4f5858d162d14ce2a984fc8a5f28842e98f3a8a5717cc25c8624840f081c1b4436b8bba0daa294c5f116c1149e1b782348a4b17b42ab860483eb07d41b441018066) (q (ReplayFast.packedGroup 6 0x15c43b581f306760e7c2f881a309260b241a781a7040d124e3fd88f88347266c4648807188a20242c781a2873f17744d588d714a2249c2c781a70972372a19dc9ff147e26ec5b18d0684db05ac0fa84e70a9e156c0118017142629541a7826d121a2b3a136c6a9139a040e1cf8d0681430d0c123865302061d0c04680a105b209b43e6417782ee0cea0fac4f11a6e124c27885eb0c0a1d9c3b98d7103ea19ca294c1030bb6028416c41f582d617ac30287710e521d9c6b887690d7e14a435681f508de069c60e89c68d5b1d9c6b8846f120a348c46c4529802e14a425c8c9f16ae1e1a339c16b09de1b8c00b8247068619cc35681a70ad20db416b8ad48d5b231469188ce8ce711bc500449382d6005c24984f08b4f34e43398bf88b47091c4e54529951e291442a88ea89e32d440b585eb0c0a1da400b86ad0b4e05ac30287730dc6168c45e82b70ece177443685291f520b2407484f10c76107c760486d88e626aa2d1c9970b4622ca2d3c4af0b4e005a356c4af0b8622fc62285a78b4e10cc35647fb869e24322d1c3211331132e12687cc82d705ac10580230a9a132c1618ee50b461f8c12387fa899740f40b5855b0c0623d47cd84cb1a0e21b2249c4ab0b4e1aa20b5ce470ed21cbc2499045039e243c1a38e5d02d60f1c120840f0c3a1f8c2e58e73101e0ce2249c49305ea267472387690d7e275c42a8921207a25f24ebc46f207a298a4cec49311c60bd472387690d7e275a355cc9f16663f82354c3f900de1aa42e986aa92631f8c76e4927894a249a45ec49d094a22f2493c49d11b9124e48783470b060b0c24987811f52073c3294493868e160c249490f9c8e1da42ee84ef121e1cac4938adf0ac9249e81e88ca921f391c3b486bf09de163c493890f1f5224847e1875f01da40f4498490f921e22d2493c58f207a11bc4ce490f9256265c66280ed207a26b20fac1a703e922ee25d890e8df30fb47f0422d85ae08b231ec2d10bb73b74493865289ef03b417184f71cdd0696157863c8347176c761834f1b1a068c0d286f91c660a2c20e8fbc8d3f250c4cf8b4b145113a683b869e8697135c57b42898aa60a22116c4ed045905c61a58170839b13a40e6474389d622ea215c0650855037604880dc861717843a14177811e0c2a084c17702112d6618f835701512d5e1a685931301279e4f3820096ab3f146a643db972e0f6c6774b518c063e6c2e184ca800b06bc0024b4f838e1612160c34105821f8c1be4b35811e024c24a4b338b263d3a189c0f50d050b4e7b48b391f4e34bc18941cd85a6073237cc5db0df11c4e076871310a92cbe1f68f3682170d0c123810a826304c4096818d02252cae2d483ff1e6d2c9e2a68f1904152c8e2a68382837337e471881b895cf098c5738fbe8e8f1d1c8224b0b8d02052257bc5fb03f6154c7828b4a95e70afc151840f04f91d860ec88f28d37154c26c8ef90ec10a0634d828095af1534771820a956b17747434a239616118457c4a21980230dc0004a0b81c21612017c02f077e376a4eec9dd05f9279e2db88f293c7135c28f49dd8ba637124edc49f0b2a3be43c54673896a164c33949cb866e0d840cac337032a0cf24e3ce4d151d25de55a834f14f9247e0a084ad08720fec24b490b89ae14747b184fa8a2714542898d16866b17dc31183350f1923ce2ee8db491770fdc2c448b9819a3db45a1489b80660efa1c1c5a11df622ec643400b80160e0a411c4af0821145e41185150a2e351a411cd0d0a26345209cc139174a144c5d647d39d4e14b479b400b9cba002a09cc51502711ece1f283df1a7d035e06b837e8af315e482243038ba6173c18147a991e61812140cc510e0a0ee42578cf11e22015404c90750149080e3098e530562075c4bb412f844e208a00bc0171ac5025625187b2802f005c04a812f05ea17c4105860505922d8407487690d7e3c0c0e78019040638d414087a9002e025409782f50be2082c30287690d7e3c0c0e782c916c203a41018e35115d1ea642a897c8503005c17a82c9041617c45b080e9025e18143b486bf1135080e2378c5113b504be00b809505020bd410585f11f5200643d4891f13d204bc576825b04051ea610585c308e6273a140c017155a005c04a89c70416170c17a40958be2005c10588b90c0a1dcc37187690d0e0bd47d481cf13961ea46e48aed069a0abc1a18281012a02840c0813320121f4c2ea8fe48f53005c3d489cb01d611bc48548b9802e0bd43d489cb01d60b242f8820b117223c24e5c01705ea0b243d485f1041618145b087690d7e34dc4ee80ed1395277648f85f1041618143b486bf05ea275e49088ae917322e454a48c18b7a110a3d4c0170be2082c3d486050ed21dcc35f86e3090a0bd244acc51077241d40f280988f53005c2348a9e8ddf136c2ca901e89a30ed41de8036802f005c2398f4c802f005c1058fa9039e14bc57b446b9e1e1ea221ec5f10c0a1da435f8fc301d222547d44017841611ac2498017087911ae6b28d370be2082c30287730dc611ac6e389e70b1a394c268820288d717c42c588c1002e080c1d1849d143e3d22218c4a5119103ae38290751446288200bc5f10c0a1da435f8fc31f52011c3b386c9059240643a485db0b16136478988c103aa275c62982030eba03ac25083890c66005c21886ef08d60eb24ebc0470c0a) (ReplayFast.packedGroup 6 0x32ec46286211a4219546924171826e2a0400589c903ae069447b8045158e14943b486bf05c640f40768ab6801704dc540800b16b2293a005c00b159604dc540896d008a2b1c292876f0e7a155c1618fa90dde073c0b8400b826e2a040ab8ac50ada0c9400541a582ae390c562413782ae2b140228ac7034a164c2ca8ac910c214e411b89c9026e2b2c72188f712da075c29282b10ed21dcc35886bf0dc6098417181531ca504de29c813710c106960d2871d149e011405a8157158a07dc5658e43041a07ac47b86050ed21afc17180e901da2adc14084e9073507de0ab8ac5034a1c743878a4e834b011405a81cf034a188c7568793055e1b8c1b482432036069c47b41a5869a0d3c52781a506ca073c0ab8ac51eb20b440ab8ac51596390c10681eb1c8e23dc3b4868703ee0d0c12141f7896a055c562833902660e6c14284e90a822ada0d2c34f149e011405a8157158a1c3c5658e43041a2bb447b41718ca62b220abc045016a2b1c26b8157159216542c5896d03b6154c27d87470af2242c3968735046e3d4c39b86a50de61bec377851f1c5e193452781f903ee3da411d8a81056214dc225823482af13bc0228ac702ae2b2c2a785c31392091c1a180b5034a2a0430287730dc61da435f885912da076c66289211c6e03a452782c70b8a36cc2ed8171167e171a0abc96d03b6178c0d28a8105f627241a185831b82373c55b8ac3073623dc81a81a701da293c0ab82d10e890bee0228ac70aa6135c2c782e90a6e07bc0aa849b1ea223da122c34d0ff506964b68045158e154c0d28acb02de170c83489c8834b0d0427785e1008a2b1c42c8eb70936037417b89c881bb0d0412382c3047a0b5c4984045834a037456280450b2616845648245159617ac1058a211ae618141a687690e9239a411b82f985a218b2122c2a11502283406e8ac5008a164c4b681db0e3a3d0c52741a581ba2b140228593139228340ef81a5149e1c74540816f05422b2a0d2c1a512d9079610685c2834b272450680dd158a163c8248f43159503762b38a0d034a180426e85e510b209144e485091aaa141c0f28b2109c231243ef88f9156e18ac43a80db01ca402c6d382fb01ba23dc1cd84c1189d09160d2821184a222f20d2ca4f008a16842d28567103e3a240e781a51aaa28341088b210bfa2b2c1058fa8834b01142d08ac913921634744881f00ba159c26e85e510b2006447b83b518920b646ce8ab7094e0c0c2ec85fd13ae2b2a022c0451df6321c75381a50ace1dac4179032834b09140d28044848b01142728efb04733a9c674404592da283411c8ac5159213642c581db048a0114565424584162c62022cf43008908e602281bb8c02137440f8567079e150a022ca0d008a207c2b38e8900ba073c11c8ee503760be211cca4f150228c44c44045941a293c1648ac9158a28842c581db159617dc2b58045150226241a783cb0e9640d41118244808b2b145108acb149e17dc50681db1592162c26c82c90bc2215c4298ee513923c2c36186bd09fe1acc31d83411462098c1348239008a10bc561855d89563ada122c4cd040d06964b68acb158a157456f89c90bd60914573856f1dca2a044c0824706860d340d2823c95cf2b7c07389c895bf15742e18a0c942317742f08a1095ab0d0c1238b1a83c707940f180368c8f0b6419f460b8c160cfa27ac64709ea281c0eb89c2959f15ac1c14a2182de005a50ec20d01e5275e10582b69397390c0f447559e72175403742ab8686137c29c8247166e1d0c3e682d90556168a268c5e10ea9017e268805e938f1da43b3871b1ae21aaa296c52d07a526761588ae684f740cc5a0827a932f34c4804489b803a226a4bec0bf1c210f6e1ed8cec8d3b014c34e490f869a02a2486c4bb12210c3651083d7061924167d38b31066d017e02f850c917712e445d48f99aaa00dc0f287ca91d712ac6ad459989761662462c5950b1a3fc245ec601103e159c7448b2100ba3f9a2ccc5f5093e3f8c2cc437b86f63654283487389722b3202fc05f10e51f7e1da83bd0fbd22ce2ef85e1143921b6263849090a32be4076892485ab129445842d385a6180416a416d8b1e05b22bdc49d0af520260ed8dde900f1184236896c8213034c0844057896203fc02b8b8a8ec3163c3b047fb85a23b723b0c1df11e51ab602a80a48d3b029441140159e6240ac00a9003032e21c20b6c1df02d90816251820482db17740b644cb8946132a339c0f90031191e27788508be311cc32345c78686091c3548b1a8ab7377c17a4493a0de3c820d5d06f1b1103ce0b780170c0613bc079854d07060f02079c16b02de03cc3dd8d8281e705ac0b7801702420d1425985a90c3a171c07981ab092503ce1a284b301e5132e24e8a8e81f312cc1a28ed7099503ce07c80f309cd05b63a88d2b11e503ce09f80f302d905ce07f817283331dec34e416f82d606bc0b58199014612cc0b782c31ce60ccc7ef44f183b60bd20ccc16b03320062273c7650b0a093401b40f981f205ca265c3f91e95124e2c283dd9fa602f20ccc16b035e361417e87e303310d6e1ad80bc833312cc1a4861d0b961e1409e8d8505fa06621cfc035197d0cee26583dc84db163c3b041a39a9e146c68d416b82d6005c13685a11df6039c0d141f58bba163c0ef8d78834705ac00b84e5205607d42a7855b0a9a))) (q (q (ReplayFast.packedGroup 6 0x343c045805b188e0a5c01f8d0b02d2306c02080c100860c7c031c06304d1010e01f8d0b04b2010c5cf425982d2306c02d8c4702a6030401f8d0b0006342414b817b0026343c04583cf1a1a01a432d8651009e096461842699bea00420b4c03f019f1034685403f8006342414b817b0026343c045805b188e110401f8b9f019e0024640811e82a3004c687838700b6311c02483ad0dce1bac372866b07de03bc23b814b029a34bc64c40cf8026343c04580031a1205ec14b803f173e016c623867518360304332865a807f018c1f280c51bea00fa001c0131a1e016c62381511a160124220838700062e7c1f2906d007d000e02d8c4702a2342c2208d1100063454413877f1836023c64080cf1931000e02d8c4702a2342c0248d11033a1e5c68181a10522000c3be808f011a32640b4884f18361e5471640038026343c68185771a1634140278cd31eea000c3574151863e0544021c3df0085054602d8c47081a306c0a983ca823f19d460d4105942a1302056c0b908ba19e437d8ecc8027047c0098cb1099e34440568c0b193102b60098cb106f619a41bf401380b6311c0568b9f017e004c64c8151024a0dba009c0ad07da004c6c88d10815b3a9c1b78d0d023231bc22b805b188e0e141eb8269015a401c689841b0209063e08c8c6e815b34341c2805b188e11040348041010a033422b80791a220644134900710f202b428b8b4311723aec43886710cf20b2c68186e90e2e06dc1d7818f08e909a6220804110821bca03ccf8b1b461062009cb9f017e343c5cf805b188e00ec5a4840308020ffc60d8d0b07ca01e413486450296054c0a886511962326430b837906e2341468480130c3e345212cc3cb19a609646828251169216bc6898d831bda2e7c1f08d0d1b2a3a243af43cb863e016c623804104d10dfe02d8c47029a033c758836e86f7016c623867f1d490dbe1ff8d0a86a3032474a403f807e004218fcded173d0c1668a828b1a090b3654e855315350a962d785a91a0a3454145869484d3112c05f8e14823f100c60d411585921adc7e1405b8526344402d8d0b022a133c6584115823e04545cf8c6f07ca1154005405b80b60f3c68682931a22114c1344293898e3a740cd8af0850b0ffc62d426980160f7c6c98b9e846b0f7c378844a842316b468241058b523452021c3cf1a1900961f283e907be342c68980251a19004e1b7804304a2095466982a51a05003e00782e5020a0944009849b068a19cc1498ae901e60a12007c00f00260414128867313a9003e00783050025003e134800e807312045a5400f8af608d4007821109960414009814b0072286a134cdd1002508d6009820d1ba2003a01cc1d70c260ac416686050a4a16ec73086c30d461acc539823504c609a4432803912f90b3615881d70c261da43b986b10d7e0b3413443079fae2d2a108c01304220c1608282fb84a219ca108c57b020a094410881e90527390c009421180260d2424d8211050b3adc0074211943604140eb8251002608445748b271f5207e44ea420582821972082c205020908463098a1b209215ea102c1ab0025041600986730b6902562ff87408027126c08282fb20f605ac00985e3012a3c841024095820a0bec83d816b00262464108859308e20a14149834f060a169c04a85950eee15ac2d882af06ce1b6c35f8f0b11950a1608282fb20f605ac009849b1d6e0a142aa810505f641ec0b5801311ea11c4490855f0d8640c4399809516962b3c3bb4211820a0bec83d816b0026126c1088ef50525084608284711a720c141028343020a0bec83d816b0422004a182c7930dc60414238807b0aa90bee17d85e516590bee082891905f6004c274801685f704142388293069e232c16482110aaa218c17d421189363ada082c30520f6126c0828eb7002608444654305893604147dd4211a0fa1552082c8cb05f60c1410887770aaa0ac40eb831f20f6135c2a98b4b020a1cd436382cd9cc20b8c1668306863f08443bb855506a21da418f435184221ddc2aa830503ae0ac430986b10d7e09a473082e3059a0c1c3b9831f8a4a1c3c00943078dc6394c2518c8084230844182c3410525084610882fb86860812108c5550c020844465861320f6412400983070562070c35086db14e60d9c0f9834d1b490a161a488ca84bb288c69b82fb124a129451d89ed050a2acc17d8925060a214418f815d84ba0574344868d1b5636dc37082e304b60db218fc2fb124a0a140d38ab2860b264c1428ab305f624944f68305034e394a182c9ed1476075c36d86bf05c603a425788bf162a0ee422742fb85f611b456d4303a0de360a17dcca115f10b4e120827c8287050c05e81490482411a154c4ab1f750a1681e8a2284971c4446042438bba22ca11dc477098107e600c81f786ae05947b482d10496126459c890303d70d5c18f82d283170c7c1a082d109322ce41ab837f03160b020d2d051034a28e466389a6834b263c51c89ea80071c24001417194a620a423086591499042e26f810b00ed055e2fb82ef0eb2375209bcb65079e0aa205ac70d0d7e314c25384f68017002c506404583f6392471a400b92da002c4e481371502055c5628045016a17942f08ac706823fbc24d817115960c142b68a4f06f6418416481fb1c6a1af46b887190d920bbc1a88583156e12ac1cd84c11586) (ReplayFast.packedGroup 6 0x1872061c4ab0156014401780bd01862f0c00c80cf019a16a42d7856f0bc63adc19582ad022208547e4801f086602941888410822312ac5e18eb7065616a40558051005e00640d8811106460c5a088c301098e044407e8cc11986187c65e411199ea0386675861f19e5033602880cf095602f406180cd1456038418a84c707e60c8c3ba40fd8ebe03c60d384f481c3082410940cf8fc6158a066c051005e418425580ab01862f0c00c81b1002e033430483c0819b1eec78f87bb019a32bc67d8cd9202a131c7b88cff1a0231b422e82eb11b6069c52140cd8c120692061c5cf10d9030630e85cb066d00be25583f913ba06a42c3814501c1006e00d8fb7005d02fe0a28e130c95024630c85cb0679014602883f90e9e02441fc848b07fe2352048c09106820cb430c805107f203043a7848b017e02ac3d383f5019a02ec5b9824f1f3e007c1e883bf1b26033c2b783c50185033e3038292819b01441fc80c5898e1d3a061c017064e06943c883db12e50246255805107f202ac060861d0b9631e4124874f18f6024405e40c1891e1d3a05fc0ab00a20fe425583f50e9e122c25a80ad0492072400f87a701220ffc05e89ef18f60e5c30c8f9f0bd202fc2fe86011ef2351400b85930a6a111c0078ff0817f02b412481c90cbe16c463d8341058902b61278ef30f05014625580ad0d4e18747f7832d06520cc424a8c5b0b9e10cc21c80c108222f140c183bf003e014405f40c1895602ac05686a70c3a0cc424a8c5b087610cc194832d1fde18e43f380a5003e2f1405fc0bf10e2066c09440bf98b6174c255849520562c4408840ad8b9212ac50a8490815702b425583430da6131c05540b9861e0202056c0ab068612ac247861d0686172c63d90090f2e0cf2055c4ab166a1aa43a784ab06863b5c24840a78a7e187c0d1409d87fe3b8a04dc91507862402046cb730f5901e62f687a90a3d018e6c9801d009a2e3c095404b880a01ba024d06119b1011e51587fa8087178404e4041895a081201fc2b1069e3ab201dc94303b2267a012c1b50ab5008e6478cd119b6339c7338c6480432dec6468221191d004645882c905aa1c1c7f4839112fd00266ae84cf1999000e0018cb10022002401240118046342c00883e5173d00260048d9d0042016c6238011173e000c6588b4900762abc22580c71836341420787891db2029201dc0131a1e10540118d0b070e190c37284b907dd008e1e78008802337b40018cb1031e342c008804f19a6047c02d8c47019a019422080131a1e0e1c024808b00460ec401d86370c661aec33580f103b60a9201dc0131a1e0e1c02d8c470882012401183b1019a07540e980f10cda1aec152402380b6311c06680650882004c68783870092022c37686e70dd61aec314866b01e2074415240118022016c6238d0b0882004c68783870092000c6588d1300460f8c1d686e70cde3e2c688819105822f12008c013000632c45a484b306361042004c011000632c400480131a1e34341c5805b188e04645cf803b046a0f7c60d80ab081a1ba479f8d0a8023000c6588009031a343422984c71a2100266868c6f08ae00246378d0d0022344402d8c4700f2010a008cd0d0026343c1c5841318de00fc1e680110ce21c041f884db0ae2130c23b86770daa194433e85110012000c658819100c621c46818041008e1b44684804b1932052400e803306821f32025c3630b26004c687805b188e2d1c23f8ea91cca17ec1738c1b0e16012c4b780a48083016c62380cd0296010464c8edb1bd23422020c14b000632c402d8c47011e057c4008c1b1a0a0104061809a80c734340098d0f0716104c637803f079a0044338870107e2165468a404780062f1465840118026343c6868c6f0716104c004805b188e0334034808b017205fc8338d11193234240278cd3008e00441f887030c5e06dc1998d028023023c3bf8013002100fe02d8c47019a004c687838b08261bcc37b87010a620fc405c817f20ce344464c8d09011e1dfc008c3331fa900266378d0d0026343c02d8c47173e00ec031800900223d4a004c063007e2e7c63780131a1e343420983e11a26016c62380cd000632c40098d0f01162d24206840b0c3a002460d80bf0dea097c0c28c991a1205841b8861680c731bc686800319621174012403f80b6311c63780cd0026343c6868413000632c46858fd9015a009674e8d1080231bdc37d85310c9a029c5a14003899e000a004c5af0b520c12001cd110026343c00184131a1a105c68a800900b6311c1e78d0b088200440cd83d31b3a14b430780332002344c560820d0225004602d81a1025500261e78d0b07c60022001c03f1a2a000c0128b9f0022010e6f68d0a802300fc68a800307ae0f8c68680098a5a344a001c03f1a2a000c684817b1a22004c687808b00b6311c0048b9f0076031400880630c9203f434988710182065c60d8c99029a04940674009807e34540018d091a22068402d808d0012010c07e8871033604aa004c05b188e0194004806918de34341e78d0b08820542046c0c90421010e688803f1a2a000c684817b0026343c045805b188e198437f86bb0d22030460d808d0096010c0a5814d014a32641288197017a0a7c15d8d04808705ec0098d0f01161bfc3488042818305ec02d8c4702a6010e1a88210807f000c684817b0026)) (q (ReplayFast.packedGroup 6 0x358472084d5069a02a40f489d903a60382102c60d0ba235844f08b09040a3754475850a840b0d3476e41c99ac207220fbc4670239074e50f84c080b7358402d81d313c2119c4e641d3835e18442b68d610a9a000c1d18501039304742338b0280b70d1c6b08dd90bc608146f6888b0392074c4758d890982142c3ee8b3f00b625ec230898483a707244458ded1bb2226c09841c98ada184202dc05b19e608745e041af835e35842338a12835f3584514400383a606bc0018d6108c2119c55e41af800603a46b081af03ee2b8a0d7cd61000628a407680631225000e0e4860d0ba235846ec81af0422074c4ba81fb0412000a0e9c60d01d2074a108c60d0ba207246ec8d610412000c0fd820f88ce04d2104cd6906e6158a102c37316820df20d7c46101af11b400540639bb20d240d7903900c6035a0e4c0e91bb207244fa89f103ee118c4f941c981d218342e78ec1039107de30681d38b9e3b020e4cdd903a61ae40e488d883a7376407686b911b6118c46b41c99bb207244f9846113e907266ec86110a9a35840768a61001e15b452f8185135a20b44a6880901ba298a0dbc9f901da237a0d4c3ff1e8906962398118833b00845c0821b16f9066e1649035069e408410d8156832f185455a86c720d5064617a820b2089063e270839e805700c40158a371135063681e83b91dc6005a0c2c4d70ec1060e2dd817f841a18120bdc4d71242076c2a98fc682eb154c15881d9060d00e601c8fbe82e7129c0b8c0ed0163076c17180b104961b120b4c72f03b641c20b0c24506d1057e2b6815389be2c720a8c70f026d00fe2fb803e829f2c9413d414d85fa282a035c70500d504be3828658807b00f40974147894e1c4a09ac1250bc6360c09281351af6252a09ac00b114604d418c895a826b04941508971064a18442b6811d09ae15340058dd9129617dc49f88a30bc212ec252880712d604d432088f3069a02a444041358b1e222c4974125823225ca08fc11d023e15342b68e4314b2391c23787690ece293435f871b1ae214bc0e785030a0a0b741718a1f0b8203a452886ab0501047e0b8800a823b047c09288fb068a418c08e412580220494529903d026a2a12092c1251af62b62092c125207a2a1442d85eb041a391c3b387711ae21ca40088acd093a327c43982b70b2618942328765069a30740d081a711f60d140b9833a828b0514790834301862bcc76e4145848e172c69480c2826b21cc1784125824a0472095cb3f029104961a19063023f044c55d411d91a62b6208cc4690015044e230800a822318b4087c26b0cbe16c200dc343023631fc00d4109a0ee0aaa078c1fb01a702a41b98002819f003c3a840cd9df616842728238818b0d3417c40c38686168a060c5f90ab232b205fc55316963d8c37740bd80223112056c343057e0b4a055c20d1c8d01ae257889480bf1afc490405d80220ff2028c0110981008e0fb816e803715842d84013976a1422008c0ab0956006c33981e909d200443a78541092201442e785050c121dd2008c01b015612ac33981e900220144282805d1cbe0414246806a802312ac00d80ab0ce607a42f28fef09d237bc04983810916017c2b3856d0022131c51e80228023005c5928011064e097405e81fb0025017e02f806b9bae182a02fc1bd0159014635684108037006c27484ab003617947f78e430156014402f808f028a051c3e5856d064e01ac3a784910ba614346f6839c80d73a2400b808f0f9615b412e832709562edc00880bd03f6000c10a8e7b00d502f600b8a4b14fa27f44dc88e50bc20ac40d383d51c3901ae1938217042a365c2718f3b051a31d40934011802e25644ca893912921634008405f8036017c297877480bf15b459e850f0ba60a12028c05105a212ac00d805f1bb6143451585d30b9a0c7408784c720c9017e16884ab00363eec1ff83b5077a017c6e28c5b0662051c795803680bf12ac00d8fbb07fe0ed41de805f0b9e151c263405f966a39dc24a8491006e0cc480740518956006c7218e8901563e9c028806b011e05140a380bf09220fcc2e9828d0a1a02f42068ded0412017a05fc4ab176e0412048c49f1fc60a0a035c4ab092a26940ce835d098901467d385e506aa1d3c1c0848b134a0d7405c402fa09e24ec49581df12a5008e51589a48037006c028802f018a02fa00dc051005e02fc255874f07ea0e04048819d134a122c05d833f0ba2393c16b85d5058e02ac00c801b1fde2dcc0c8819b02ea12d423b840307fe3a9c189806b064e36f451980c101fa0f9c41c80230192030c0668c9318d2042467b4023991e008c0a78c0e81870f9c0648365019a030c6318756819b2fec60c8c1517ee034c20d85aa81870d9431a825518aa26a2060c0c1190a328c6558c5d194e32946028255023903063af800f09a61c9c35f82430f420b7c6e580ed04e501ae00980c100d61d7c6488ceb19ba339409a8c1080d7213c078806b0ae9030665e8ca9196a317c65c8c0705d6086c14340bf80a2006c25580c10176051405f89ef0929006e255801a8183014401780ab095602f406180c1068218642d28bc3065e0cac066820f0c020ab42d78892819b16940668d670bfa2d72066c017064e0694675859712ed0306028802f095602ac75b861d0b8a03041ac8327002e06945a240c389562f0c06185cb065e) (ReplayFast.packedGroup 6 0x2cea011c121004602f2090c04108d21f5205ec0410bd602ac02086050a4a1534105838310bd027e05580408047027c05e801100461da207fc8331e06205a011c7490e360104043808b068203fc7898023110e3c242c1886a81ff0d04043808b01e3220c784858310d102f60c58e4300220d042c18769017a1c6c35f8687014603fc74b85e51fde103c1e340bd86821c6c35f86871c8602f426f80110b06028c07f8f03039e14345958f18817b17947f780411c86017407887a704160d0438d8687010e022c04280110b06028c2078c33183e159c42f80ff03f602f43cd40ff810e02143d1815b105503c604580850112103c611405d86aa0172070c01103d5028e043808b0145034e3f487f302b6390c3ce40a3901a3c2440a409f808211cc41d4041808203843e3804101fe03c40708803013e209406987ed014602140448e350d861acc1e488470ada04ba07fc0e10082200c04f882501a61fb409086888083034c07f87e901a603fc3dc80d301fe028c0208d7b0fd5010606980ff00823c3c3448db701463c0c49081cf1eb21fe207fc0411e1e03fc04f87c30d1236dc09881cf1e061ef2098c6891b6e03fc04f87c301461ef47858f590fb503fe0208087010a0224158813101fe099430981590d1a1b847294131834e010207fc6b30dbe394a04fcd7b0145010606980a3008202243ce81310f3e027c3d1813d0646003c0fa80fe827b010407087a501a61e74158879a813f01043cf80e10f4a034c3ce879b0592021404482b103ae027a098c0410f3e010409880110f5504c602085e101a61e74051808701160214044849d185a1c7c39086b3145e0f243d8815f0f5d03c602080e1010e02143d2880302b620f2069c0d3014601040708089027a1e943d584b902621e8c168814b0f62091c76e8de901e1052e07080410f4a034c3d581310f46021c0458c2d0e3e1d34051808916763d0c42f413d894a034c0518087011602240a58f0f0d161a143a68719185a04f44438c9d1676220c0a8885e827b034c043808b02963c3c3428719185a205434686e1034e0d0c09e886701da223c0b0883082970d0c06980e1010e022c0428803108a30b4391868f02b620f409ed063014503fe7af87ae81a70d0c2ae80a381c2213402087b5010e3c3c3428719002203fc44440419ba204f444b80111112034c3ff8041106e021404484b9048e1fec6f480a3184904f66e888210022222424e85e102961c843b1858b0279052e04380ff896e21fa069cdd11042374417d888901c22134043808b010a02243f28c2d0562075c58240419ba220846e8808301a61ffc020800f093a22240518c2b0992050407f80f700c501066e8808b0112010444b8c9d027901066e880e1109a0104098888881a73744042808901a61b0c35983c9027b390c4484131869e021c0458c2d1c8a3772090cdb71c6a1f1a078c3231a590386001887f000640f4230886e81a738d43f240bd82b61f3a03ac0bd00ea034c011816f01561da439781e504a213bc07040bd80ea05bc12881f880eb17ac2c7807502d608340f280bd040101d650e80f10242094400c80750b863cf43c3834d02621e1416880f28263094407885c30242006403a8f3d0f0e0d3409f813d01e60f743184075868a10cc48f814100ea015c16c40f18c063e6c00781e51a0e1e02070c75f0321034e0a5816b041a163c2e180d303b2083425285ef1285034e0a5816b041a163c25289e6817f240452c82f1151502a644c827880c700dc16c9056805300a40f6405b89ae154c136403b837e06f45858dae80070c94001402b96aa3c2a00acd6916520dcc3164003802a1844001856d0056289c26b89431bb227d40fd800b1026153430685cd1ac2016c0f4899f00761a7c05f858f06961cb439a82f50e6e1ad480f85930b0a08dc6b48263055e0f5c3c88ded19a9016e1a382c301ba0bd42ca869a8057083c308856d000600542a68063005607dc26b8467086209b44cd402b89760d1c1618fcb01ba0bd42cc89db0239000e308856d002a15346b08dd900b6047401580a901a603c400140d38262260a015c6110ada016c08e860d1f9a037400184671305000e308856d03d2016c08e800303ae119c4ef40038c2215b402d811d00560054001854d1bb2034c16481fb05c20f9467640d3823a119c533405b8c1a173c01580e10c2215b400a80030a9a35846ec80d31f9a03740f4805b02da06bc4d58467135d06be0ed81af0456310a02dc5710ada15340b6820f00b5034e0e48dd91ac21834308854d000600542e7802b01c2034c2f0854d02da074c1a382c3041e261c2c5859511d21d6a0e9c9330b3224da0e4cdd91ac21834308854d000600542e7802b01c2034c0ed81af02da377c23689b71116298a0d7c1db059207ec17083d30f65034e09a880914ae07ec0b680d3139d04c62cc898c805737643088ded0ada00ac09880630fba111477a40a994ce166453b405b926603744c340158c2215b430685cf00b603840d780031ac218446ec80a904a207a42a685cd0b9e05b45818a75131612ec0eb804319e6163426080151625038624d8447001d02a66b080a9041e2612054c1af0c2215346b08dd9015220d45348a75136a076c06e8a7b208a1cb46b8890f1c8102a60d781c903b618442a680030a921e2c40586c30e664114102846100b6)))) (q (q (ReplayFast.packedGroup 6 0x4ac3878a68825704c454e81a7025628a2098c003025f17c412e4121824228a2095ce351ed6394a090ce4302420ee456b812b087a29a2095c121095e0ee448985e101561da435f83d5163e2c2426f8193138e2bfa090c46f15c5043628981a281830c8c086407583be01d2048c8b712ba0244548812f0255024609881211526024454a84db051e257424f878d0e7629fc0608a8c826312ec546409192ba02443878a4081233d540e78121152602442ac8a7e812304ac548856d05ca0484549895d20c207ec54684bb012234941178a9482570484549812b0aa62572095ca0102422a4c26b800f025629040988a9511e6163c4de8f030d861af439e86c912ba17ec6df8b57203d04c682287310b161774067412b82562a542c585dd001e0484549895d14023684013412b8bba003c0908a9312ba04ac17b89bc825704ac54b81210bfe178c6c4834305a2091c79c80111b6634bc6b78323044904ae277812b01561d9c6b8812115261fec008834d0a562a3a097c1db140104ae54889bd0b1e0484549888d12b904866de87748217154c40440ff858a16c207cc2810d3a208a07bd049130903d60ed89f081e3066c57d84590615034e1688f210686126c6ef88ff048e370434085c515a900360068eba807b003401e40cb801a1022003c00d000d02f6006842a814b00341d240a3801a0dd204fc00d1ff5026600686f4811700343314089801a196a043c00d1c5502160068df68107003470b40798bca3a6a03ac58f036901ae2c781df1f8e3c0a02fc2e30c261b0c399802680a707ec2ac805f03b607c2020cc210312095c672403797562f4428d8bd6806b3cbc0a140339f4e2d3c10a40278aa639d2011cedd048e0d342b4819e801b010400687690156009c3e1800d0f161b6c0118bf9099e3f6a013c00d0ed202f2006c00d039e009c05080f0801b00cc00680270d7e03c401183630082020c155816b01fd00ce00686bf1c8600ca006c00d013d009e006802700a600d407c8121026200da029c1cf004e003407c803780822c9c7238040806b003435f80410fd23c0c16e81830fd5009e3438ca1001a01040138075006a00dc42f85ed02fe18142a6818c806f1a1c6508041004e01d4664803581a6008a019c04101e603fa013c0231e1e1e72006c00d008211a4408400d80d6028c0068027077207a2013c0a30d7e008c00681cf05c603a416e85c100d61ac404280890d06272c01387f514f21f5a013c71b0d62021c04580850112121c30984a104ce1e72006c0a3095e03c403585e70d7e009c1dd8077163e00341fc8d830e361ac4043808b010a0224019400d895e1afc1dd8b1f0e361ac4043808b010a0224006882300a61a0c019c03507921fd4019879c806b021c04588830f5e00ce2508486804f020c35f80a3019603c42f38027006a00cc21a876507ee13ac1d983a1033214ec1e940278106028c02084af00d61c6c39780f1010e022c042812b0b7e17041648037049a1dec03c8c51013204f41d1820d004e029400082db09fa305c5fd88830b020ccc2448c190c3e304a052c4af010603c401b824d0132021c045810b080e30ec16d8c9680f300dc04180f1049a03d201bc2c90b7e03c4041812f01ee02941f380d90d3200dc79d8079027903de0788083010e022c0448c9b0b12036434c40a581e2020c2038077027a01e401b80f7014904f60a58040825f0b242df84af0082020c628812f027a101c04c8079029703cc419413d8116022467182db189904be0428089181a0b6c0004079808208340788083006208b427681cd09ce07cc42f859300f104ae02080a30ece35c43b7873d0e361afc078808305be03a4628812b0ba610dc3bd84e7049a08b42c981f3027a08340e6885f0bda278c097413d804601040798d39106504ae05186bf05be03a4760410b8662160a069cf0f0f5d032e2eb82c705be03a421f80cb05b101ae01180a30ee61b8c35f80f10106091c3a1852901e20d0c04186a9004601ac12381cf05c60b7407482c71e723b740ca834d06d206847b3812a80d7042c0e782e301d201aa051c68701e2008c04180d301461aa409e88691c8611aa09ec041014603cc10680d30ee61b8c433880d0e361afc02080870116052c0e782dd0aca170430984868147034c38d8687010e022c0428f09027a028c0ad81ab0f55052e0788041004618f4079413d81e2020c35440d381a603e2098c08b010e1c6c78481cf0d62008c042808904c20ac400887d682431ac4011808501121fcc13082b10f9d03e63588023010a048407c87f31fba1f3a07cc1210d62008c042808901f20f247ee87bc81f31fa404580870e363c243fa868701e202140ad80f90f39034e3438087010a034c3588023010a0224098880d15521f3a098c08b010e1c6c78486870046390c0088f0f0f55048638d8087011621a47848011110503c60788041041604845a98f1281e303c4090c087004601041b1801701561da438d808b002230b444340f18082082c5a9804100460d8c00b812110be021c04580f10b6e16f42df817f0ed21afc38d812f19923a2400781cf090e0b740088814825f021c0458011110630bc43b40f18082008c1b180170242217c04580890afa15fc2c68593025e1fe40788769015503c6043808b0e360d0c00880f0825f010401183630376005a090c08b0112) (q (ReplayFast.packedGroup 6 0x2cc17a858b1e3a37ac11b80c48167001409a8013023a202447f83430022160c5688abf097202d47f54055800202542ca83430b06044c55f403b800200d452b810b01d5002e00285e31b120252000c005012a00040098e5d01b900060028013023a04d42a980b30016073c04a82510bc63c841a182471b12004425788e7167e27fc01d809110ba07b411e80b501da015415786a10a4e0002059c0a10129002e09a8095016e02cc00584bb069e07ec172836302ae0b1c0a240b786860252059c0050026047404a8035016600140098135023a154c2f980950bc636240028013023a073c59f83630bc6034c0028013023a178c2c18dc1016e283c55c80b5034e1b6c0b040b78972008e1688022816700142f189f11b12160c6e088d7149a29440d380b509721c9c2694095800a004c01a811d026a016c4cd8035023a025409a805b0fde154c0f781e9014626ac00281db00220c8c260839b19e5028e0ed85f3061607ec164834f01662bec4c480f1040e16742cd80d5014502ce1a782c90be6135c2ee8f930e3a1e2c3c6879303c2075427986bf0eba1b3439d86e30a3a3f0c0688b0f06d20e3422d8179001902b62ee86150d8e1cac3c586cb0be6135c0b38d391f860d3c5878bf91cd6152c068859d0b3611640514095812a02760018004812b00d44dd8039023a016c09a40398026001201ac035093600142f18f211d6e0d141144035806a126c0028013023a135c09a855300723bd475b89ff068a0ba429b8155119100e609a8005002604745a587350d8e398416386b50dc6126c77a8eb7068a027405688e7007205d41a681f3012902b624d80051dea080c25080111505027651f820311ad00d609a8005006a0186009811c806b126c309800502f6113477a89fe800b0464002803506ae059400280e1006b00145458a170bc20b440088ad3093a00d448081a700c2027408e84b9015a2b742c58dca815b039c2dc8022813b0014168801115a6005c0738d7f0972008a030c9d1151600d448081a700222b4c09a8e531a961b8201ac01115a612740028a170bc20b441a281ab13a2390c25c811d0b1e077c3b189230e4217042dd8d7500c22342002ca17013a0d0c00285831581001601a801115a612e409a809d015a0b0c52c82c90bee04742ee8423061609740738add09b2162c7d58707069a001448040ad94b200445698a8b026a12e40cd409d94b2274404e8a8b069e285c16488630249027601a811d13a2027456e84d9142e077c52c82c90bee17740088ad3207a00645608901084603b4659409d806a047450b81df14b20b242c7801115a604d4730817b0d861af412e87330e323bec59183ed09f616f47f0403594b20044569803513a2027450b82c9015a17dc25c81351cc21af46b88719207a18845608593165e32ea056ca1713a20044569849d15ba16340218124813b00445698e43097202fa01ac0350212005a03cc01315c1014616b8666808330840208253184d012e3db852a802701440018012806f04e401b40138ada318403c804b16e615b47ab86090b9a004c72f81e70a0e17442418c6707fe3d5c6f7902d0c8e02b419b4079809615b42d88c61026e2c5c03c809d00321b44519874f02360cfc056c61b1eae18245a685cf205d02762b6804b0b62318409b8079013a3b1a03cc65f0b022992025c5e51e42012c26f8016809701e4283804b002d006e1ff8104802f01e401a811f0a12141c05b801b164217442fe8601079e0c9c00b834318fe073c2a285930ac202b46f68626815b25644a4871d12d1006e08f80790a12006c0c7834300f2004c284810f0f99006e01a80d900f2047c00985070a12063c00d8361081a02b200dc0b305b2006a06cc079023e141c28485e505a2036c06c83b707260e5418482ff1c86040457a40d986be0b4410c80790026142401a85e503c6038c6d3813f01ca037c06c853d01e5038e03c810f0a11036e1688079023e044428440b780f20d0c6aa80b7042a0b4448240b780f2004c28383431aaa02dc7c19033066e1f341c7847c816f01e4284804f0a0e35542f2821905a218047bb887d01b6039407180b71c1a04b2090c4bb0155047e26e83430baa046c63f80790bca3c842d885610816143a03cc56d068601e43ba40f3809e06c409340d78686365c40781b1132e0d7c19c40359c86035c1a380f31ce606b401a40f788e611b457740f381e60a8c72e835a81e70d1c161827d0bca39f2075c11f13e1035e1a382a8815702ac06b8ae2815703dc05580eb160502ae079812104ba02ac3b986e30ed21afc0988a9d145213bc07b89852092076c2c582dd16120b1c1a18011048e176c0d585c51b662baa090cd7b01e5029669c8bf9083a0d3c16486e30d8e18fc1b383691e0636c4064817d014903ce53480f304ba04c454e834f1452177407b812b02422fe4584850b0b1612ac23c887b122504ae0988a9d01ee1e2c3c986bf0dc612141908912824304c454e834f0b4e377457f40f7945204c454e898513c20484581812b01ee070c36d82b10b1e17741b681a7122635ec534892119421b1c0078614825703dc5148121160627840ef8131153a0ac42a68131153a31844c48a6881ef28a40908b0313c209742c780f682432784095812104b904ae4f0812b122617940988a9d130a0ac43878a6920421a9c285412b930a) (ReplayFast.packedGroup 6 0x23b208fc00314110476001893c8237000c50341198006259a089c00311e104460018aaa821f000c524410b8006291a084c00312c90406306801081fb000c4cc40f98006270a07bc003125903d600189c481e7141475f40e38046241a041c0231149014601188d8808f000c02340138026227200cc051003101e62578d950731004e04180110006004c25284af008e250c51381a701b2124c4cf40238106003c01180790021036e008801312f1008e0018091034e008c4ba89d301b322fc7fe402392ea008c572858b015e07bc50c40238022033407180030122296c06d802301b2124a071c0030122069c7ed86db0d7e2864490897481bb016c4c140b180ba02c2004c0090021036e2f985f50155000e001801081b312e404a40a7899e352204ecbb901ca037c69e8d951a75026e2b58010811f004467e80e500122e6a046cdbd002101de455896312a6223c4a2405b80260042013c8a103b623b2008c0e301ea00443b64017811e009a008c01100b61dd41dc808d1c86005a008c05b0eea00441dc8a2d0c2603642c680db00ee3324721823b097204bc027809d0136029c070409d80b61dd41dc8153013a354406f8bce81b3020c06c40118606004402d87750772005c03b81cf145a1344053c0e92039016e07a876d01c60c0c02d80a701b9016e071830301ee12e4008805b010603e2053c303145a004402d858f03be01d405380f281f3177406c858f034e372a07bc3030eea34dc51680c5002212bc02d808308f60362052c0a500e3031403840f5a07a1dd2049c5df084217d431d408d814a137c04a850d08220c0c3564073859217dc103405789ea00bc07e88c6804f024c0134051868a3f042588073018a009c0288057011a1fc2038c071018103ce2ee819681e30314038844881d703ac06980d712a503ae4aa80af14e9039e072879880030fac00040e587be000206fc3e50001035e2ac8000815f157c00040ad87ae0002053c3e30001009e24b8026814b0fe4013408d87f6009a039c141004d01c62548026809b01341b9400d80ca0032026c2a7015900f6063803c8023004406f40099bda364c026901d010635ec0048dbd0026000c00080710156011c2368ae113a6113452d4071800211b44ba406f87860002029c047069e253a00ec6090ba2000c0048d93003a014c00885b116e6023405740539f1a16c2004c00309260d0c0728d7b1bda004c0398dbd0c1218443fe90610ba2173409181ab0022029420780d700e20004027806f04fe046c23380ab00a6349c1868afd06661544053800881cb16bc072405391b6229c466805312210396027867504e1027e46f88ab03f62472014c09f0051038e69b877481b7000423380da81c3069c0ae405b834a016a04dc1a50135037e0d2891a81bb069446140db834a2c3206cc1a513c9034e2a88000818b10cc01340c18922009a05cc463000102de21484d503961e2c099871b0df21d52041c4670001016e0008467160d011e05c80bf0106290c05b8a0312be0b340558a9b1086016c40489bf008e2a7a05bc0b701063d0c52140839406257c05f80b9153620fc49086c30d7a1b1c39986a30e7a1b2406080ab1696020a060c5dd016e033475c8a9e810717dc0ed855303f60a246df823304620a2c2cd8353018e020a05fc49d0022009a05cc013016f069455040b3874619ea054d06f015102b683780b8814b41bc13a40a3a0de09da04fd06f038102763e983d2812b12ac01340818192021201ac5e100690186164834f0d81009e8378d83004d01761d48000804f009c02e89f700c2233c18c8a2480bb35ec02e402780c201740098027122e35ec5368afd05e1009e02e8d7b00ba178403080810d861af436386bf0e6635c436d80950c2a249c5fc80271175025604086bf0db61af43648d7100c2162c2c7809505920d3c2fb8bf91a722c3c6d8836906ce406420e8187052a032401c80850146167a04ac06111ba29c44d881a706d20db41a682af0686091c76e874302ed0206040858f012a23744d8809d03b6254204ed06f05c603b479084af14b90256030892111521f0417840818102237449088a88103017403084a50bc218543a886e30e62009a01ac0ad0069009e19089511b7a009c537406180c228142f0805d00262a8c5b18081154e162c30a86c71af625844908a44810301740308013154628140668aa50102291404a896112420c2c361841f0e6632dc1d18532812b0184048806101290206837806100ba0334552801315462d8c2ff896100b62704168824706863ce46d985c5029235bc04080c080bb069400084671601005e00b805d077203e204ac4611531022e837902280c340f400180f70001015629185210c3e0af201dc4ed0062007c27340398dae1c94045809f00ce0bb2005c0c9000b05f40424001800235ec0024001800236f400240018002295404e8a8700720474509800b026900d639586150f160292005c2c9069e000400285e303b6218c36089cd034e362447e4001813a002c01d800105e9002e0028013023a015409a85530e72002c01a8ddf0dde03d202ac005002604742ee803b000200d4395858b05e900ee09a800b00021444002803b0592015436587390c9e2a24144806080ab002c01d80050d7e2484030400b801617cc0008095006a0014009811d142204d426b855300aa))) (q (q (ReplayFast.packedGroup 6 0x1e2c9851107a6007400380df006d001e6a9851b1a3d00162c985b101fe052c14d8b11021a187c6934001800a00042ca82f50b26016c08d814105ca0474003809d01f9001e1a5806f008d001617280010b2a0bd40028251069e016c003854d001625144a1858f09762fe43c5872f09f20e8c02e894101f6004a005c5f31fee01ec22681fb0dba289c366873b00de0152003c5110b26418407f85b105320a742c38f5b021900161a780010b2a164c00282f50b620abc1b386dd0d9a001c02d89a105ca144483089290296087a003c5b100b60b9415f800705ca193c16380c2800b00042ca8593000a0b9417a805b103202744d04005800216542c9800509de0b9417a80078f7e0274494400589ae07ec277854d00020b942ca85f30b26001403785210e7a1e3c6c0400590260bd404e899e8003166c2ce85f30bc20b2400384d7001a00142a6800b069e01a403381fb0001002e003800b0616003427782e50b2a164c08c80f702560272005c005000e0b242ca8593083e005404884af008e1124223842901d20e8c00b8fed0a9a135c27782e50a6613f40a4809d0231001600580050a36145400384d7059217842f985110042187c175801f0eba1c5422f8046803f007c023842907a6320c03b80f08043002c010878b05921b2c03f80468043001c00585f30592178426b875d0d7e3f0c074801f008e10a4078400b800a07ec033800d000e135c16485e10b3616742f9834f0003002c587802d00d61b6c3ae84590001001600680070592166c2ce8021069e36c403480730d961b342a986bf0dba3c0c00283668043001c06984d7059217842f9804700de148439c873f0eba18fc22882f2803f024400ac421008d00360038f0b0b1e077c361873301a63d92003c5950b260054128800700b604cc00682e50a2207a40a4812d03f6035c024400d84a20b2417285110a9a07a40a4812d05ba07ec36186a3046629cc157801f00fa08540734007869e005416485e10b3616742f9803d0a3207f40108b0f010236dc3a98f031f860774003902106ce1b6c3438459030e035405e8b430132003433f8671084a10b409d8dfd01de025c0c04007802a17cc2ce859b007a02046db8f0303ba019c28c81fd00422c3c16485e10ea603547e182b3000e16cc0c384590131001e0bc80bd000d02062f9859d0b36005428c8021161e0d3c16485e10dba1e341b4836717f205f415984cd0ea2096c16e86bd0c76116406a809880430d3c2f086cb0c7e1b3435f87930dba3c0c5fc802106d100f61a782c90bc236c403981570d961b3435f86dd1e0600861b3825b099a1caa00ac2c905ca16542cd859d0a22164c04081fb014a0d3c0cd864f022a01cc36586cd01d206840be86bf0dba3c0c1b381cf03a20abc15a803d00b6008400a834304f200241208129028a2e82010c2af13d21fdc044823f0cfa0024752801f042a2e845ce83330041029602d82e5024a04cc07c809d9e360d0c12380850ba617542e685610151021632989811e36091c0a885d50d010206040805b0259020604080dc80d70da4035836681030d3c2cd859d0be6016c3ec800b161e12ec016c5b300d64082000c2c9008e0d3c2cd859d0be600b400085530a2a0bbc3e8800a8003011c2f9834f005a135c16485e10b2a166c2ce806900ce07ec0fe800b161e00044c4902106ce078425a81870db61afc3ae82df01a200344c38425085a02944ba40018b36011c2f9834f005a1674034806703f6002c587806b0b66061c04280c705920da436d86bf05be178426b875d01a2018436e86fd03c2146c0fe800d07120002035c1790101002e31f86cd0f261b74312836900160d9a034c4d705920d3c2f9807305de055c0be86cb0d9e1b3435f873d0dba2484290836700d20202016c4d705923c2c03586bd0a2a3a7a00ac015005901de08b802c80a704e401640218042089c0ce400589ae014c25e81df059217dc002806700d24064367873d0a4213cc03b400581920014029c4d7069e0b242fb85e1206a2fe40ab8dbb1f5616cc0ea81df03c2014a026c4d7069e0b242fb81e103be07542f081cf0ebe01348108bf902ae36ec7d585b300a71e2c0ff817901921afc7e180bd0571013626b834f00a60d9c1b4804d0b1601de266803480a70b242fb85e10db61b743ae86cd161e1164453404d915e0abc3294027805a009c09f81db11be24340cd404b88c2299a020d073127500c64fd80ed11c100b60188009011a0f4c01681010b9e102c1ff81050182010425f8bc101ca350a020c08d02860f4c016840b0202173c1ff8105018210342e681a90b5204dc02d80ab0096010424981e88083011c3c88fa7009a053c020809d069e26ba025c053130e1654053804a806316bc0a1402d805a2ef406f8d3e805b02b40728bba803f00c4016801f0d3209342c240638046242202cc34300b20e7c59f885d00c6058c4424003800601da013c003004d00466bd801080af000c02b40538006014a00ec01d002103fe00180fe819b033400841518006120a061c0030185052e0018f8c8293000c27a41458006195a0a1c611002105060018804827f0c8c008413d8c12004209cc607002104de2ff8010826b17f4008413380062ab2098c00311dd04be0018ab0825b000c4b1412b80061f22093c003109502460018090824b000c42441238006) (ReplayFast.packedGroup 5 0x2400c80010be6006c26b84ef0a2200443e280eb00ba02fc03a836b1256255c0d5889f008202d439c851f037202841238ebf00b2312a00dc4ef0032034c02e802b0172000400d804712661c7400981ab01da013200dc1690e720a2200cc0090f41005e00081fb069e34e419a878d0b7e071200ac5f703360b2438e8f0313122bec030817d083a0a2c35e8db70192019405f80890ea216442b9863b0126109c04c4013869e3f0c08a86bd0d7e35c436486db1a722fe4587836706d2000420e828b030e03240658039074e167a006c0af0161002e09a813c801312bc02d808d092601e4650800b018a0024223400b83d2004411d80570972023a004c01b07fe01c2003c1db00121c72002c08d000a00040038a3513160444090819a800f00140008593000e002c4a38109001a26442c5808b006900363f0809c8017001c2c98001000a002c2c5800d024e0274097400d800a164c00080070016162c004881d013a0bd2005c5dd0bee00042c9800b069e002440d808b0ef2152c3208e6b1ae21b24157828b019210740be85b1010e00e42a68e1b0b3e36046ef821b1b620bb4167810680171774000811f12421b1c0458614800f000400280070016047c07a858f0086129424e800f003204c2005c001069e00244d1858f00f607644ce86db0db208dc3978d7100160bd40d980af09f5002e057905a80130d3c00082c91242076c0cd86bd00c2262420e86c902fa0a2c0648db10072088c1ec859e800f251c0848103126900160008005011a29d2002c0010b2602344fd895501d6043c41a830311c2069c25280d9101226d404e8a7a8003016c2ca8001000a00442a6800712ae29dc17a800b14c60174004867a80170bd453b84af00160314078844701d202ca005c2f514ee076c24983ab093a0092003c0050a220004008800700da014c2c98033001612bc442800d002607a4014826f06ed00363e2803b146d002e0008005002215342c9800d12a624ec005800f030a0214495400d8022164c00685930a220044002800700da00cc009c5af01cd00360f48fb10139001e28883d3000d0026076830311c5001e02d80070012073c00880010b2a164c0098956800f016c004801100021654006800680270214017400d8012073c0088001005e164c0424009801214442ca8001000a00440278b2500b607a40068a77002634dc07940138d2e017453184af1b36028c208400d80b6002e7d881e90b260272004c01100021654004851100162e646b48215042e01bc0e380bb029a29aa005cb930a362e62002c01100b6000428880eb0009001e2788a76800b164c288905f07a6001c20584930009)) (q (ReplayFast.packedGroup 4 0x17405781730226162c6018731019d002e0018303001200040488131094e002a00bc001011a0422005c009012201740008019021204c4057817080070004088809b0002002c0884001800606ac02d8009003e005c00c801d0122006c09184a701da215436186c50e7a1c440048091000207ec2fd80d70041007e00e801b003d007602d8011003a006400d85110046027c46f82c900023c5a011c1ab0005008628f85230b7a02b4221401d8012008c00c801b003a1afc42a80110012016c0258022803b000402d801b0f1634e40088a670012118401140178006006c00c801d00b6005c0088952802f016c09680011a721e2c35f8855035622aa001c0090036006418180170106016c45580ed0022000a00bc01b00b6008407c80d7002e00444d9402180120c0c008801b00b6038c00c80d70be6000401082b10216048c0fd8e3520ba1b0c2de873d028e02b4291402181ae004402d801b00320084022810a8043002400c801b0606004400081d700b6038c38e81b711be129c070401f80b60044085401d8012036c00dc009003600741818082803b002400d80910aa6005c181801100a1006e0088019003e03b400e801b0606000401086130b1e162c45a88e30926025405b88da804300240ed8553001e06d200fc019003a00340ed805e803b) (ReplayFast.packedGroup 2 0x2d83030012006400185e10002038c00380111156237c002803f004e0052003c01100120004071801901da000c447804a8003000c0468009001e000403180190022002c00680070061002e004800100c60064456895501da004a001c009003217840488003002e076c00580cd0606))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25393 : (runProg 6 (evenMask 217) (s25393,get4 s25393 0) p25393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u108 := (R u44 Z2242 44)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25393 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4248,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,(R Z5342 u90 90),Z938,Z938⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6924,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4616 u107 107),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R Z1128 u118 118),(R (R Z5589 u100 100) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2316 u61 61),Z7275,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3446⟩,⟨⟨(R Z491 u90 90),(R Z5000 u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1375,(R Z5794 u107 107),Z1375,Z1375⟩,⟨Z2586,Z7564,Z2586,Z2586⟩,Z3663⟩,⟨⟨(R u7 Z719 7),(R (R Z5157 u84 84) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1656 u128 128),Z6768,(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2761,Z3877⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4307 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,(R Z5378 u90 90),Z976,Z976⟩,⟨(R u57 Z2086 57),(R Z6972 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u102 Z292 102),(R Z4908 u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1167 71),(R Z5623 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2358 62),Z7370,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3509⟩,⟨⟨(R u76 Z584 76),Z5045,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1427,(R Z5990 u28 28),Z1427,Z1427⟩,⟨Z2637,Z7615,Z2637,Z2637⟩,Z3739⟩,⟨⟨Z758,(R Z5202 u90 90),Z758,Z758⟩,⟨Z1706,Z6809,Z1706,Z1706⟩,(R u120 Z2852 120),Z4062⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4434 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1051 93),Z5433,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u44 Z2151 44),Z7075,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3341⟩,⟨⟨(R u7 Z336 7),Z4933,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1217 120),(R Z5670 u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R Z7450 u28 28),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,Z3566⟩,⟨⟨(R u93 Z635 93),(R (R Z5078 u84 84) u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6322,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2659,(R Z7746 u28 28),Z2659,Z2659⟩,Z3794⟩,⟨⟨(R u65 Z847 65),Z5239,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R Z6845 u28 28),Z1765,Z1765⟩,(R u57 Z2947 57),(R Z4130 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4506 u100 100),Z88,Z88⟩,⟨(R Z1097 u30 30),Z5468,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u48 (R u44 Z2243 44) 48),Z7195,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,Z3388⟩,⟨⟨(R u65 Z427 65),Z4961,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1312 u28 28),(R Z5755 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2541 121),Z7505,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3618⟩,⟨⟨Z681,(R Z5119 u84 84),Z681,Z681⟩,⟨(R Z1604 u127 127),Z6735,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2686,Z3839⟩,⟨⟨Z884,(R Z5280 u107 107),Z884,Z884⟩,⟨Z1828,Z6888,Z1828,Z1828⟩,(R u62 (R u57 Z2972 57) 62),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4267 u90 90) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z954,(R Z5347 u90 90),Z954,Z954⟩,⟨(R u102 Z1959 102),Z6938,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R (R Z3118 u108 108) u128 128)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4643,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5594 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2321 u61 61),Z7299,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3454⟩,⟨⟨(R Z518 u12 12),Z5016,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1379,(R Z5807 u107 107),Z1379,Z1379⟩,⟨(R Z2608 u118 118),(R Z7588 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3670⟩,⟨⟨(R u7 Z725 7),(R Z5170 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1668 1),Z6776,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R Z2770 u118 118) u125 125),Z3881⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4324 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z983,(R (R Z5385 u90 90) u107 107),Z983,Z983⟩,⟨(R u57 Z2095 57),Z6985,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3317⟩,⟨⟨(R u7 Z305 7),(R Z4913 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),Z5630,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2380 126),(R Z7401 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3519⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z5057 u84 84) u90 90),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u93 Z1475 93),Z6002,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2643,(R Z7633 u28 28),Z2643,Z2643⟩,Z3762⟩,⟨⟨(R Z779 u12 12),Z5209,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1726,Z6815,Z1726,Z1726⟩,(R u120 (R u104 Z2910 104) 120),Z4083⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4448,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1060 93),Z5438,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z2185 u108 108),Z7100,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3355⟩,⟨⟨(R u7 Z342 7),(R (R Z4940 u90 90) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),(R (R Z5676 u100 100) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z7468,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,Z3572⟩,⟨⟨Z647,(R (R Z5086 u84 84) u90 90),Z647,Z647⟩,⟨(R u126 Z1542 126),(R Z6410 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2664,(R Z7767 u28 28),Z2664,Z2664⟩,Z3803⟩,⟨⟨(R u65 Z854 65),(R (R Z5249 u100 100) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1789,Z6853,Z1789,Z1789⟩,(R u121 Z2952 121),(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4567,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5476 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u48 (R u44 Z2248 44) 48),Z7206,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,Z3415⟩,⟨⟨Z440,Z4981,Z440,Z440⟩,⟨Z1355,Z5762,Z1355,Z1355⟩,⟨(R u121 Z2548 121),Z7515,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3633⟩,⟨⟨Z699,(R Z5125 u84 84),Z699,Z699⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6746,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2694,Z3859⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5299,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u44 Z1838 44),Z6892,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z3018,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4279 u90 90) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),(R (R Z5357 u90 90) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6949 u28 28),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4687,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),Z5611,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2342 u125 125),(R Z7310 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3469⟩,⟨⟨Z531,(R Z5023 u107 107),Z531,Z531⟩,⟨Z1386,Z5833,Z1386,Z1386⟩,⟨Z2613,(R Z7594 u28 28),Z2613,Z2613⟩,Z3713⟩,⟨⟨(R u71 Z740 71),(R Z5183 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),Z6791,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2795 u38 38) u56 56),Z3885⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4339,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z992 u28 28),(R Z5393 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2105,Z7020,Z2105,Z2105⟩,Z3322⟩,⟨⟨(R u7 Z317 7),(R Z4919 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1193,Z5643,Z1193,Z1193⟩,⟨(R u126 Z2393 126),(R Z7413 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3528⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z5063 u84 84),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u93 Z1481 93),Z6066,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2647,(R Z7695 u28 28),Z2647,Z2647⟩,Z3778⟩,⟨⟨(R (R Z808 u72 72) u112 112),Z5214,(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R Z1737 u38 38),Z6823,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),Z4107⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4474 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R Z5446 u100 100),Z1076,Z1076⟩,⟨(R u44 Z2193 44),Z7156,(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3373⟩,⟨⟨(R u1 Z396 1),(R Z4946 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5683 u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u48 (R u44 Z2467 44) 48),Z7490,(R u48 (R u44 Z2467 44) 48),(R u48 (R u44 Z2467 44) 48)⟩,Z3579⟩,⟨⟨Z657,(R Z5094 u84 84),Z657,Z657⟩,⟨(R u63 Z1571 63),Z6602,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2669,Z7800,Z2669,Z2669⟩,Z3811⟩,⟨⟨Z866,(R Z5256 u100 100),Z866,Z866⟩,⟨(R (R Z1814 u100 100) u103 103),Z6867,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u121 Z2957 121),(R (R Z4153 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4584,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,Z5484,Z1108,Z1108⟩,⟨(R u44 Z2256 44),Z7220,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3424⟩,⟨⟨(R Z464 u12 12),Z4987,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1364 u28 28),Z5774,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2567,(R Z7525 u28 28),Z2567,Z2567⟩,Z3642⟩,⟨⟨Z703,(R (R Z5133 u84 84) u100 100),Z703,Z703⟩,⟨Z1635,Z6755,Z1635,Z1635⟩,Z2719,Z3863⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5315 u90 90) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1894 u38 38),Z6898,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u57 Z3022 57),(R Z4207 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4292 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,(R (R Z5373 u90 90) u107 107),Z969,Z969⟩,⟨(R u7 Z1995 7),Z6958,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3206 126)⟩,⟨⟨Z268,Z4716,Z268,Z268⟩,⟨(R u71 Z1158 71),(R Z5617 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2347 u125 125),(R Z7322 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3501⟩,⟨⟨(R u76 Z577 76),Z5032,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1391,Z5958,Z1391,Z1391⟩,⟨Z2626,Z7602,Z2626,Z2626⟩,Z3733⟩,⟨⟨(R u71 Z748 71),(R Z5195 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),Z6799,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u63 Z2840 63),(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4364,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1030,(R Z5406 u90 90),Z1030,Z1030⟩,⟨(R u121 Z2126 121),Z7061,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3326⟩,⟨⟨(R u71 Z328 71),(R Z4925 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1205 u56 56),(R Z5664 u100 100),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z7434 u28 28),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3547⟩,⟨⟨(R Z623 u29 29),(R Z5071 u84 84),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6138,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2655,Z7716,Z2655,Z2655⟩,Z3786⟩,⟨⟨(R u1 Z823 1),Z5220,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1755 102),(R Z6839 u28 28),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u57 Z2940 57),(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4480 u100 100) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R Z5452 u100 100),Z1088,Z1088⟩,⟨Z2202,Z7181,Z2202,Z2202⟩,Z3382⟩,⟨⟨(R u65 Z418 65),Z4956,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5696 u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2512 57),Z7499,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3614⟩,⟨⟨(R Z676 u30 30),(R Z5100 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u93 Z1581 93),Z6715,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2676,Z7831,Z2676,Z2676⟩,Z3830⟩,⟨⟨Z877,Z5272,Z877,Z877⟩,⟨Z1821,Z6884,Z1821,Z1821⟩,(R (R u121 Z2964 121) u125 125),(R Z4165 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4602 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1124 u118 118),Z5497,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2296,(R Z7254 u28 28),Z2296,Z2296⟩,Z3430⟩,⟨⟨(R u76 Z477 76),(R Z4994 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1370,Z5781,Z1370,Z1370⟩,⟨Z2581,Z7532,Z2581,Z2581⟩,Z3649⟩,⟨⟨(R u7 Z710 7),(R Z5151 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1646,Z6762,Z1646,Z1646⟩,(R Z2740 u61 61),Z3873⟩,⟨⟨Z924,(R Z5321 u90 90),Z924,Z924⟩,⟨(R u102 Z1905 102),Z6910,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u57 Z3032 57),Z4231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4263 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,(R (R Z5343 u90 90) u107 107),Z940,Z940⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6925,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z3071⟩,⟨⟨Z194,Z4627,Z194,Z194⟩,⟨Z1129,(R Z5590 u100 100),Z1129,Z1129⟩,⟨(R Z2318 u61 61),Z7276,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3447⟩,⟨⟨Z493,(R Z5012 u107 107),Z493,Z493⟩,⟨Z1376,(R Z5802 u107 107),Z1376,Z1376⟩,⟨Z2590,(R Z7568 u28 28),Z2590,Z2590⟩,Z3665⟩,⟨⟨(R u7 Z720 7),(R (R Z5159 u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1658 u128 128),Z6770,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R (R Z2766 u118 118) u125 125),Z3878⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4308 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z977,(R Z5380 u90 90),Z977,Z977⟩,⟨(R u57 Z2089 57),Z6976,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u102 Z293 102),(R (R Z4909 u84 84) u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1169 71),Z5626,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z7398,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3512⟩,⟨⟨(R u76 Z586 76),Z5047,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1430 76),Z5994,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2638,Z7616,Z2638,Z2638⟩,Z3741⟩,⟨⟨Z761,(R Z5203 u90 90),Z761,Z761⟩,⟨Z1712,Z6810,Z1712,Z1712⟩,(R u120 Z2855 120),Z4063⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4436 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1054 93),(R Z5434 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2161,(R Z7085 u28 28),Z2161,Z2161⟩,Z3351⟩,⟨⟨(R u7 Z337 7),Z4935,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1223 120),(R (R Z5672 u100 100) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),(R Z7452 u28 28),(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,Z3568⟩,⟨⟨(R u93 Z637 93),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6350,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2660,(R Z7751 u28 28),Z2660,Z2660⟩,Z3799⟩,⟨⟨(R u65 Z849 65),Z5241,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,(R Z6846 u28 28),Z1773,Z1773⟩,(R (R u57 Z2948 57) u61 61),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4508 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u30 30),Z5469,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u44 Z2244 44),Z7203,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3390⟩,⟨⟨(R u65 Z428 65),Z4962,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5756 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2542 121),Z7506,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3619⟩,⟨⟨Z685,(R Z5121 u84 84),Z685,Z685⟩,⟨Z1606,(R Z6738 u28 28),Z1606,Z1606⟩,(R Z2689 u56 56),Z3841⟩,⟨⟨Z897,(R Z5281 u107 107),Z897,Z897⟩,⟨(R u44 Z1832 44),Z6889,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4274 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z956,(R (R Z5353 u90 90) u100 100),Z956,Z956⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6939,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R Z3119 u128 128)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4644,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5596 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2332,Z7300,Z2332,Z2332⟩,Z3455⟩,⟨⟨Z519,Z5017,Z519,Z519⟩,⟨Z1381,(R Z5809 u107 107),Z1381,Z1381⟩,⟨Z2610,(R Z7589 u28 28),Z2610,Z2610⟩,Z3703⟩,⟨⟨(R u71 Z733 71),(R Z5178 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z6780,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2777 62),Z3882⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4331,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,(R (R Z5386 u90 90) u107 107),Z986,Z986⟩,⟨(R u57 Z2097 57),(R Z6994 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3318⟩,⟨⟨(R u7 Z306 7),(R Z4915 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),Z5638,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z7402,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3521⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z5058 u84 84),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u93 Z1476 93),Z6030,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2644,Z7636,Z2644,Z2644⟩,Z3763⟩,⟨⟨(R u76 Z785 76),(R Z5210 u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1732,Z6816,Z1732,Z1732⟩,(R u120 Z2911 120),Z4091⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4452,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1064 93),Z5441,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2186 u108 108),Z7110,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3357⟩,⟨⟨Z387,(R Z4942 u90 90),Z387,Z387⟩,⟨(R u57 Z1244 57),(R (R Z5678 u100 100) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u48 (R u44 Z2455 44) 48),Z7472,(R u48 (R u44 Z2455 44) 48),(R u48 (R u44 Z2455 44) 48)⟩,Z3574⟩,⟨⟨Z652,(R (R Z5090 u84 84) u100 100),Z652,Z652⟩,⟨(R u126 Z1546 126),Z6422,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2665,Z7769,Z2665,Z2665⟩,Z3805⟩,⟨⟨(R u65 Z856 65),(R Z5252 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1790,Z6856,Z1790,Z1790⟩,(R u121 Z2953 121),(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4575,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R Z5477 u107 107),Z1103,Z1103⟩,⟨(R u44 Z2250 44),Z7208,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3417⟩,⟨⟨Z446,Z4983,Z446,Z446⟩,⟨Z1358,Z5763,Z1358,Z1358⟩,⟨(R u121 Z2550 121),(R Z7522 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3637⟩,⟨⟨Z700,(R (R Z5128 u84 84) u100 100),Z700,Z700⟩,⟨(R (R Z1630 u30 30) u64 64),Z6748,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u120 Z2697 120),Z3860⟩,⟨⟨(R Z913 u84 84),Z5301,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1841 u40 40),Z6893,(R Z1841 u40 40),(R Z1841 u40 40)⟩,(R u63 (R u57 Z3019 57) 63),Z4195⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4280 u90 90) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z966 u84 84),(R (R Z5358 u90 90) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),Z6950,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4696,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z5612,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2344 u125 125),Z7311,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3472⟩,⟨⟨(R Z545 u107 107),(R Z5024 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1388,Z5853,Z1388,Z1388⟩,⟨Z2619,(R Z7595 u28 28),Z2619,Z2619⟩,Z3715⟩,⟨⟨(R u71 Z742 71),(R Z5185 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z6793,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2825,Z3886⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4347,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z994 u28 28),(R Z5395 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u121 Z2115 121),Z7025,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3323⟩,⟨⟨(R u71 Z324 71),(R Z4921 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1196,Z5645,Z1196,Z1196⟩,⟨(R u126 (R u102 Z2394 102) 126),Z7416,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3531⟩,⟨⟨Z599,(R (R Z5064 u84 84) u107 107),Z599,Z599⟩,⟨(R u93 Z1487 93),Z6074,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2648,Z7698,Z2648,Z2648⟩,Z3780⟩,⟨⟨Z811,Z5216,Z811,Z811⟩,⟨(R u102 Z1743 102),Z6826,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u57 Z2935 57),Z4114⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4477 u100 100) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R Z5448 u100 100),Z1077,Z1077⟩,⟨(R u44 Z2194 44),Z7172,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3375⟩,⟨⟨(R u1 Z398 1),(R Z4948 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z5685 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u48 (R Z2478 u40 40) 48) u64 64),(R Z7491 u28 28),(R (R u48 (R Z2478 u40 40) 48) u64 64),(R (R u48 (R Z2478 u40 40) 48) u64 64)⟩,Z3609⟩,⟨⟨Z663,(R Z5096 u84 84),Z663,Z663⟩,⟨(R u63 Z1572 63),Z6646,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2670,Z7801,Z2670,Z2670⟩,Z3823⟩,⟨⟨Z868,(R Z5268 u107 107),Z868,Z868⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6868,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,(R u121 Z2961 121),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨Z141,(R Z4592 u107 107),Z141,Z141⟩,⟨Z1113,Z5486,Z1113,Z1113⟩,⟨(R u48 (R u44 Z2259 44) 48),Z7224,(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,Z3425⟩,⟨⟨(R u76 Z467 76),Z4989,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1365 u28 28),Z5775,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2573,(R Z7528 u28 28),Z2573,Z2573⟩,Z3644⟩,⟨⟨Z704,(R (R Z5136 u84 84) u100 100),Z704,Z704⟩,⟨Z1637,Z6757,Z1637,Z1637⟩,Z2720,Z3864⟩,⟨⟨Z917,(R Z5317 u90 90),Z917,Z917⟩,⟨Z1897,Z6899,Z1897,Z1897⟩,(R u63 (R u57 Z3029 57) 63),Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4293 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,(R Z5374 u90 90),Z971,Z971⟩,⟨(R u7 Z1996 7),(R Z6961 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z269 u38 38),(R Z4904 u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1161 71),(R Z5619 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2348,Z7337,Z2348,Z2348⟩,Z3503⟩,⟨⟨(R u76 Z578 76),Z5034,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1392,Z5962,Z1392,Z1392⟩,⟨Z2632,Z7603,Z2632,Z2632⟩,Z3735⟩,⟨⟨(R u71 Z749 71),(R (R Z5196 u90 90) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z6803,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u63 Z2842 63),(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4423 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1044 u29 29),(R Z5410 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2128 121),Z7062,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3327⟩,⟨⟨(R u71 Z330 71),Z4927,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1206 u56 56),(R Z5666 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z7437,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3550⟩,⟨⟨(R Z625 u29 29),(R (R Z5073 u84 84) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6142,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2656,(R Z7733 u28 28),Z2656,Z2656⟩,Z3787⟩,⟨⟨(R u65 Z840 65),(R Z5235 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1756 102),(R Z6840 u28 28),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u57 Z2941 57),(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4492 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1089,(R Z5464 u107 107),Z1089,Z1089⟩,⟨Z2204,Z7185,Z2204,Z2204⟩,Z3384⟩,⟨⟨(R u65 Z421 65),(R Z4957 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1296,(R Z5700 u100 100),Z1296,Z1296⟩,⟨(R u57 Z2518 57),Z7501,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3615⟩,⟨⟨(R Z677 u30 30),(R (R Z5115 u84 84) u100 100),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u93 Z1582 93),Z6724,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2680,Z7832,Z2680,Z2680⟩,Z3833⟩,⟨⟨Z879,Z5273,Z879,Z879⟩,⟨Z1822,Z6885,Z1822,Z1822⟩,(R u62 (R u57 Z2966 57) 62),(R Z4167 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z4603 u107 107),Z164,Z164⟩,⟨(R Z1125 u118 118),Z5499,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2304,Z7258,Z2304,Z2304⟩,Z3441⟩,⟨⟨(R u76 Z479 76),(R Z4996 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1372,Z5784,Z1372,Z1372⟩,⟨Z2582,Z7537,Z2582,Z2582⟩,Z3651⟩,⟨⟨(R u7 Z713 7),(R Z5152 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1649,Z6765,Z1649,Z1649⟩,(R Z2741 u61 61),Z3874⟩,⟨⟨Z926,(R Z5322 u90 90),Z926,Z926⟩,⟨Z1914,Z6918,Z1914,Z1914⟩,(R u57 Z3033 57),Z4232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4264 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,(R Z5344 u90 90),Z942,Z942⟩,⟨(R u102 Z1955 102),Z6932,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4632,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5592 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2319 u61 61),Z7293,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3451⟩,⟨⟨(R Z514 u12 12),Z5013,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1377,(R Z5803 u107 107),Z1377,Z1377⟩,⟨Z2602,(R Z7578 u28 28),Z2602,Z2602⟩,Z3666⟩,⟨⟨(R u7 Z722 7),(R (R Z5160 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),Z6772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2767 u118 118) u125 125),Z3879⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4319,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R (R Z5382 u90 90) u107 107),Z980,Z980⟩,⟨(R u57 Z2091 57),Z6979,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z294 u72 72),(R Z4911 u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u71 Z1171 71),Z5627,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z7399,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3515⟩,⟨⟨(R u76 Z589 76),Z5049,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u76 Z1439 76),Z5998,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2640,Z7630,Z2640,Z2640⟩,Z3756⟩,⟨⟨Z772,(R Z5204 u90 90),Z772,Z772⟩,⟨Z1714,Z6811,Z1714,Z1714⟩,(R u120 Z2858 120),Z4071⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4439,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,Z5435,Z1056,Z1056⟩,⟨Z2180,Z7087,Z2180,Z2180⟩,Z3352⟩,⟨⟨(R u7 Z339 7),(R Z4937 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5674 u100 100) u107 107),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z7454,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,Z3569⟩,⟨⟨(R u93 Z641 93),(R (R Z5082 u84 84) u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6362 u28 28),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2662,(R Z7752 u28 28),Z2662,Z2662⟩,Z3800⟩,⟨⟨(R u65 Z851 65),Z5242,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z6849,Z1787,Z1787⟩,(R u121 Z2949 121),(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4554 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1100 u30 30),Z5471,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u44 Z2245 44),Z7204,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3412⟩,⟨⟨(R u65 Z431 65),Z4964,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R Z5757 u107 107),Z1341,Z1341⟩,⟨(R u121 Z2544 121),(R Z7512 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3620⟩,⟨⟨Z690,(R Z5122 u84 84),Z690,Z690⟩,⟨Z1614,Z6741,Z1614,Z1614⟩,(R Z2691 u56 56),Z3854⟩,⟨⟨Z909,(R Z5283 u107 107),Z909,Z909⟩,⟨(R u44 Z1833 44),Z6890,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4275 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,(R (R (R Z5354 u90 90) u100 100) u107 107),Z958,Z958⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6947,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4676,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5608 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2334,Z7307,Z2334,Z2334⟩,Z3456⟩,⟨⟨(R u76 Z522 76),Z5019,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1384,(R Z5812 u107 107),Z1384,Z1384⟩,⟨(R Z2611 u118 118),(R Z7590 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3708⟩,⟨⟨(R u71 Z736 71),(R Z5179 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1674 1),Z6786,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u62 Z2781 62),Z3883⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4332,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,(R (R Z5388 u90 90) u107 107),Z989,Z989⟩,⟨(R u57 Z2100 57),Z7002,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3319⟩,⟨⟨(R u7 Z315 7),(R Z4916 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1177,Z5639,Z1177,Z1177⟩,⟨(R u126 Z2384 126),Z7404,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3524⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5060 u84 84),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u93 Z1478 93),Z6034,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2645,(R Z7649 u28 28),Z2645,Z2645⟩,Z3775⟩,⟨⟨(R u76 Z790 76),Z5212,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1734 u38 38),Z6817,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u120 (R u104 Z2914 104) 120),Z4098⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4463,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1067 93),(R Z5444 u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2187,Z7112,Z2187,Z2187⟩,Z3359⟩,⟨⟨(R u1 Z389 1),(R (R Z4943 u90 90) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),(R Z5681 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u48 Z2458 48),Z7488,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3575⟩,⟨⟨Z653,(R Z5092 u84 84),Z653,Z653⟩,⟨Z1553,(R Z6542 u28 28),Z1553,Z1553⟩,⟨Z2666,Z7779,Z2666,Z2666⟩,Z3806⟩,⟨⟨Z859,(R Z5253 u100 100),Z859,Z859⟩,⟨Z1791,Z6857,Z1791,Z1791⟩,(R u121 Z2955 121),(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4582,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z5482,Z1105,Z1105⟩,⟨(R u48 (R u44 Z2253 44) 48),Z7213,(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,Z3418⟩,⟨⟨Z459,Z4985,Z459,Z459⟩,⟨(R Z1362 u28 28),Z5764,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2551 121),(R Z7523 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3639⟩,⟨⟨Z701,(R (R (R Z5129 u84 84) u100 100) u107 107),Z701,Z701⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6751,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u120 Z2703 120),Z3861⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5305,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,Z6894,Z1871,Z1871⟩,(R u57 Z3020 57),Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4283 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z967 u84 84),(R (R Z5359 u90 90) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),Z6952,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z247,Z4704,Z247,Z247⟩,⟨(R u7 Z1148 7),Z5613,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2345 u125 125),Z7313,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3498⟩,⟨⟨(R u76 Z573 76),(R Z5027 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1389,Z5855,Z1389,Z1389⟩,⟨Z2620,(R Z7596 u28 28),Z2620,Z2620⟩,Z3718⟩,⟨⟨(R u71 Z745 71),(R Z5188 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z6795,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u63 Z2836 63),Z3898⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4352,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z996 u28 28),(R Z5403 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 Z2117 121),(R Z7058 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3324⟩,⟨⟨(R u71 Z325 71),Z4922,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1199,Z5648,Z1199,Z1199⟩,⟨Z2401,(R Z7424 u28 28),Z2401,Z2401⟩,Z3534⟩,⟨⟨(R Z620 u29 29),(R Z5068 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1490 93),Z6118,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2649,Z7705,Z2649,Z2649⟩,Z3783⟩,⟨⟨(R u1 Z814 1),Z5217,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1744 102),(R Z6829 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u57 Z2936 57),Z4115⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4478 u100 100) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R Z5449 u100 100),Z1079,Z1079⟩,⟨(R u44 Z2196 44),Z7174,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3376⟩,⟨⟨(R u1 Z402 1),(R Z4950 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),(R Z5693 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2507,Z7493,Z2507,Z2507⟩,Z3611⟩,⟨⟨Z667,(R Z5097 u84 84),Z667,Z667⟩,⟨(R Z1574 u29 29),Z6713,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2674,Z7821,Z2674,Z2674⟩,Z3824⟩,⟨⟨Z873,Z5269,Z873,Z873⟩,⟨(R (R Z1817 u103 103) u107 107),Z6871,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u121 Z2962 121),(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨Z160,(R Z4598 u107 107),Z160,Z160⟩,⟨Z1116,Z5494,Z1116,Z1116⟩,⟨(R u44 (R Z2266 u12 12) 44),Z7241,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z3427⟩,⟨⟨(R u76 Z470 76),(R Z4992 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1366 u28 28),Z5777,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2576,(R Z7530 u28 28),Z2576,Z2576⟩,Z3645⟩,⟨⟨Z705,(R (R Z5148 u84 84) u107 107),Z705,Z705⟩,⟨Z1638,Z6758,Z1638,Z1638⟩,Z2731,Z3866⟩,⟨⟨Z919,(R (R Z5318 u90 90) u107 107),Z919,Z919⟩,⟨(R u102 Z1902 102),Z6900,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u63 (R u57 Z3030 57) 63),Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4296 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,(R Z5376 u90 90),Z973,Z973⟩,⟨(R u7 Z1997 7),Z6964,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R Z270 u38 38),(R (R Z4905 u84 84) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1163 71),(R Z5620 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z7346,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3505⟩,⟨⟨(R u76 Z580 76),Z5042,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1393,Z5977,Z1393,Z1393⟩,⟨Z2634,Z7605,Z2634,Z2634⟩,Z3737⟩,⟨⟨(R u71 Z751 71),(R Z5198 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z6806,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u63 Z2843 63),Z4055⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4431,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,(R Z5413 u90 90),Z1046,Z1046⟩,⟨Z2141,(R Z7072 u28 28),Z2141,Z2141⟩,Z3333⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4929,(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R Z1207 u56 56),(R Z5667 u100 100),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z7444 u28 28),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3563⟩,⟨⟨(R u93 Z628 93),(R (R Z5075 u84 84) u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6158,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2657,(R Z7734 u28 28),Z2657,Z2657⟩,Z3789⟩,⟨⟨(R u65 Z843 65),Z5237,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1757 102),(R Z6841 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u57 Z2945 57),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4494 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1092,Z5465,Z1092,Z1092⟩,⟨Z2207,Z7188,Z2207,Z2207⟩,Z3385⟩,⟨⟨(R u65 Z422 65),Z4958,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5703 u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2535 121),(R Z7502 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3616⟩,⟨⟨(R Z678 u30 30),(R Z5117 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u93 Z1590 93),Z6728,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2681,Z7852,Z2681,Z2681⟩,Z3835⟩,⟨⟨Z881,Z5275,Z881,Z881⟩,⟨(R u44 Z1826 44),Z6886,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4614 u107 107),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1126 u118 118),Z5504,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2310,Z7262,Z2310,Z2310⟩,Z3443⟩,⟨⟨(R u76 Z481 76),(R Z4997 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1373,(R Z5790 u107 107),Z1373,Z1373⟩,⟨Z2584,Z7549,Z2584,Z2584⟩,Z3654⟩,⟨⟨(R u7 Z714 7),(R Z5153 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1654 u128 128),Z6766,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R Z2744 u61 61),Z3875⟩,⟨⟨Z932,(R Z5325 u90 90),Z932,Z932⟩,⟨(R Z1923 u103 103),Z6920,(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R u121 Z3046 121),Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4265 u90 90) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R Z5346 u90 90),Z943,Z943⟩,⟨(R u102 Z1957 102),(R Z6936 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3106⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4635,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5593 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2320 u61 61),(R Z7297 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3452⟩,⟨⟨(R Z515 u12 12),Z5015,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1378,(R Z5805 u107 107),Z1378,Z1378⟩,⟨(R Z2607 u118 118),Z7581,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3668⟩,⟨⟨(R u7 Z723 7),(R (R Z5161 u84 84) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z6773,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2769 u118 118) u125 125),Z3880⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4322 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,(R (R Z5384 u90 90) u107 107),Z982,Z982⟩,⟨(R u57 Z2093 57),(R Z6982 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z304 7),(R (R Z4912 u84 84) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z5628,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2367 62),Z7400,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3517⟩,⟨⟨(R u76 Z593 76),Z5052,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6001,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2642,Z7631,Z2642,Z2642⟩,Z3759⟩,⟨⟨(R u48 Z774 48),(R Z5206 u90 90),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1720,Z6812,Z1720,Z1720⟩,(R (R Z2877 u103 103) u127 127),Z4082⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4447,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1058 93),Z5437,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2183 u108 108),(R Z7097 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3353⟩,⟨⟨(R u7 Z340 7),(R Z4939 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R (R Z5675 u100 100) u107 107),Z1235,Z1235⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z7461,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,Z3570⟩,⟨⟨(R u93 Z644 93),(R (R Z5083 u84 84) u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u126 Z1541 126),(R Z6409 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2663,(R Z7753 u28 28),Z2663,Z2663⟩,Z3801⟩,⟨⟨(R u65 Z853 65),Z5243,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z6850,Z1788,Z1788⟩,(R u121 Z2951 121),(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4559,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5475 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u48 (R u44 Z2247 44) 48),(R Z7205 u28 28),(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,Z3413⟩,⟨⟨Z436,(R Z4979 u100 100),Z436,Z436⟩,⟨Z1353,(R Z5759 u107 107),Z1353,Z1353⟩,⟨(R u121 Z2547 121),Z7513,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3632⟩,⟨⟨Z692,(R Z5123 u84 84),Z692,Z692⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6745,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 Z2693 120),Z3858⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5290,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1834,(R Z6891 u28 28),Z1834,Z1834⟩,(R u126 (R u121 Z2997 121) 126),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4278 u90 90) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z961,(R (R Z5355 u90 90) u100 100),Z961,Z961⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6948,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R Z3121 u108 108)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4686,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),Z5609,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2336,Z7309,Z2336,Z2336⟩,Z3458⟩,⟨⟨(R u76 Z525 76),(R Z5021 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1385,Z5826,Z1385,Z1385⟩,⟨(R Z2612 u118 118),(R Z7591 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3710⟩,⟨⟨(R u71 Z739 71),(R Z5181 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),Z6790,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 Z2790 62),Z3884⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4334 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z991 u28 28),(R Z5391 u90 90),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u57 Z2102 57),Z7009,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3321⟩,⟨⟨(R u7 Z316 7),(R Z4917 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,Z5641,Z1182,Z1182⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7409,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3525⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z5061 u84 84) u100 100),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u93 Z1479 93),Z6050,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2646,(R Z7690 u28 28),Z2646,Z2646⟩,Z3776⟩,⟨⟨(R u76 Z796 76),(R Z5213 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1736,Z6822,Z1736,Z1736⟩,(R u120 (R u104 Z2923 104) 120),Z4099⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4464,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1072,(R (R Z5445 u100 100) u107 107),Z1072,Z1072⟩,⟨(R Z2188 u108 108),(R Z7134 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3372⟩,⟨⟨(R u1 Z392 1),(R Z4944 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1251 57),(R Z5682 u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u48 (R u44 Z2461 44) 48),Z7489,(R u48 (R u44 Z2461 44) 48),(R u48 (R u44 Z2461 44) 48)⟩,Z3577⟩,⟨⟨Z654,(R (R Z5093 u84 84) u107 107),Z654,Z654⟩,⟨(R u63 Z1560 63),(R Z6562 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2668,Z7780,Z2668,Z2668⟩,Z3808⟩,⟨⟨Z864,(R Z5254 u100 100),Z864,Z864⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6866,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,(R u121 Z2956 121),(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4583,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,Z5483,Z1107,Z1107⟩,⟨(R u48 (R u44 Z2254 44) 48),(R Z7217 u28 28),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,Z3422⟩,⟨⟨(R Z462 u12 12),Z4986,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1363 u28 28),Z5766,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2560,(R Z7524 u28 28),Z2560,Z2560⟩,Z3641⟩,⟨⟨Z702,(R (R Z5132 u84 84) u100 100),Z702,Z702⟩,⟨Z1634,Z6752,Z1634,Z1634⟩,(R (R Z2716 u84 84) u100 100),Z3862⟩,⟨⟨(R Z915 u90 90),Z5308,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1893 u38 38),Z6895,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u57 Z3021 57),(R Z4205 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4291 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z968 u84 84),(R (R Z5361 u90 90) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),Z6953,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3205 126)⟩,⟨⟨Z261,Z4715,Z261,Z261⟩,⟨(R u7 Z1149 7),Z5615,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2346 u125 125),Z7314,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3500⟩,⟨⟨(R u76 Z575 76),Z5030,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1390,Z5858,Z1390,Z1390⟩,⟨Z2623,Z7598,Z2623,Z2623⟩,Z3732⟩,⟨⟨(R u71 Z746 71),(R Z5193 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R Z6796 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u63 Z2839 63),Z3899⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4363,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z5404 u90 90),Z1023,Z1023⟩,⟨(R u121 Z2119 121),Z7060,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3325⟩,⟨⟨(R u71 Z327 71),Z4924,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1203,(R (R Z5663 u100 100) u107 107),Z1203,Z1203⟩,⟨(R u48 Z2402 48),Z7427,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3545⟩,⟨⟨Z621,(R Z5069 u84 84),Z621,Z621⟩,⟨(R (R u93 Z1495 93) u125 125),Z6134,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2651,Z7715,Z2651,Z2651⟩,Z3784⟩,⟨⟨(R u1 Z817 1),Z5218,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,Z6832,Z1746,Z1746⟩,(R u57 Z2939 57),Z4116⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4479 u100 100) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R Z5450 u100 100),Z1082,Z1082⟩,⟨(R u44 Z2198 44),Z7179,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3378⟩,⟨⟨(R u65 Z415 65),(R Z4954 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5694 u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2509 57),Z7494,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩,⟨⟨(R Z675 u30 30),(R Z5098 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u93 Z1580 93),Z6714,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2675,Z7830,Z2675,Z2675⟩,Z3825⟩,⟨⟨Z875,Z5271,Z875,Z875⟩,⟨(R u44 Z1820 44),Z6883,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u121 Z2963 121),(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4599 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1119,Z5495,Z1119,Z1119⟩,⟨Z2295,(R Z7250 u28 28),Z2295,Z2295⟩,Z3428⟩,⟨⟨Z473,(R (R Z4993 u100 100) u107 107),Z473,Z473⟩,⟨Z1369,Z5779,Z1369,Z1369⟩,⟨Z2579,Z7531,Z2579,Z2579⟩,Z3647⟩,⟨⟨(R u7 Z707 7),(R Z5149 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1643,Z6761,Z1643,Z1643⟩,Z2735,Z3868⟩,⟨⟨Z921,(R Z5319 u90 90),Z921,Z921⟩,⟨(R u102 Z1903 102),Z6903,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u63 (R u57 Z3031 57) 63),Z4229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4306 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z974,(R Z5377 u90 90),Z974,Z974⟩,⟨Z2083,Z6965,Z2083,Z2083⟩,(R u63 Z3231 63)⟩,⟨⟨(R u102 Z291 102),(R Z4906 u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1165 71),(R Z5621 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2354 62),Z7367,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3506⟩,⟨⟨(R u76 Z583 76),Z5043,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u76 Z1426 76),Z5978,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2635,Z7610,Z2635,Z2635⟩,Z3738⟩,⟨⟨Z754,(R (R Z5199 u90 90) u107 107),Z754,Z754⟩,⟨(R u65 Z1704 65),(R Z6808 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2848 u56 56),(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4433 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1049 u29 29),(R Z5431 u100 100),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2145,Z7074,Z2145,Z2145⟩,Z3339⟩,⟨⟨(R u7 Z335 7),Z4931,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1212 120),(R Z5668 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u63 Z2413 63),(R Z7446 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3564⟩,⟨⟨(R u93 Z631 93),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6206,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2658,(R Z7741 u28 28),Z2658,Z2658⟩,Z3792⟩,⟨⟨(R u65 Z845 65),(R Z5238 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u100 100),(R Z6842 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z2946 57),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨Z87,(R Z4495 u100 100),Z87,Z87⟩,⟨Z1095,Z5467,Z1095,Z1095⟩,⟨Z2215,(R Z7192 u28 28),Z2215,Z2215⟩,Z3386⟩,⟨⟨(R u65 Z424 65),Z4960,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5753 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2538 121),Z7503,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3617⟩,⟨⟨Z680,(R (R Z5118 u84 84) u107 107),Z680,Z680⟩,⟨(R u93 Z1591 93),Z6731,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2682,Z3837⟩,⟨⟨Z882,(R Z5279 u107 107),Z882,Z882⟩,⟨(R u44 Z1827 44),Z6887,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4615 u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1127 u118 118),(R Z5588 u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2313,Z7265,Z2313,Z2313⟩,Z3445⟩,⟨⟨Z484,(R Z4998 u100 100),Z484,Z484⟩,⟨Z1374,(R Z5791 u107 107),Z1374,Z1374⟩,⟨Z2585,Z7550,Z2585,Z2585⟩,Z3661⟩,⟨⟨(R u7 Z716 7),(R Z5155 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1655 u128 128),Z6767,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R Z2745 u61 61),Z3876⟩,⟨⟨Z935,(R (R Z5340 u90 90) u100 100),Z935,Z935⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6922 u28 28),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u121 Z3048 121),Z4247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25393 ok25393)
