import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s41865 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 972878686393663536) (lf 57349)) (node (lf 88521223397517) (lf 8412535038512355262492) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 8043735281518988918842) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 8781442887394336833544) (lf 15772459235) (lf 15772459235))) (node (node (lf 7379382255801213173892) (lf 3359091) (lf 972891874627551300) (lf 7379382255801213173892)) (node (lf 3020202019) (lf 100059853537320) (lf 3020202019) (lf 3020202019)) (node (lf 1044953874766045320) (lf 125352782102592) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040943819) (lf 7674566187574735667212) (lf 16040943819) (lf 16040943819))) (node (node (lf 11879456905) (lf 11543830572) (lf 11879456905) (lf 11879456905)) (node (lf 11879686285) (lf 8633895976193365557292) (lf 11879686285) (lf 11879686285)) (node (lf 12396576851988690042896) (lf 1026937271326900308) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798679) (lf 7010510428015306260502) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619768341) (lf 8412417942723020161048) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107957927) (lf 837769590544482358) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 8781280757807751200776) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326231) (lf 127554086797344) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335429) (lf 3342667) (lf 1044953872617635888) (lf 1335429)) (node (lf 4228112407) (lf 1035913683047809052) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 125356808634426) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134568224772871192612) (lf 909801896486141960) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 95118293082253) (lf 3391869) (lf 8191327257303536304202) (lf 95118293082253)) (node (lf 56627600613411) (lf 5771886632) (lf 56627600613411) (lf 56627600613411)) (node (lf 129206509461699) (lf 125357748158536) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503516619794991923246) (lf 8191327223218675843084) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013707411) (lf 102263037575179) (lf 12013707411) (lf 12013707411)) (node (lf 1564847) (lf 981879282807078956) (lf 1564847) (lf 1564847)) (node (lf 6107619411) (lf 128651317035094) (lf 6107619411) (lf 6107619411)) (node (lf 208915397443676) (lf 7969930271034297679894) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 101715631349911) (lf 102264782405656) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653869361651925158) (lf 109963377180726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52233044189259) (lf 7969669054559328321544) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293473) (lf 7969786163542802956324) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630618117) (lf 3178841) (lf 127556637884486) (lf 4630618117)) (node (lf 35736342749209) (lf 954848890963263516) (lf 35736342749209) (lf 35736342749209)) (node (lf 927851487757353094) (lf 109959619084352) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108608643271) (lf 1044953869933281288) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385035) (lf 83571944112152) (lf 385035) (lf 385035)) (node (lf 8486322024707295297670) (lf 116554004594728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458639373) (lf 119860458373196) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040730801) (lf 828753600833699860) (lf 16040730801) (lf 16040730801))) (node (node (lf 86321931657363) (lf 13691314252) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686289) (lf 8412634126500250615852) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 126459138850916) (lf 48933972254741) (lf 48933972254741)) (node (lf 3416479) (lf 7305703371390492999706) (lf 3416479) (lf 3416479))) (node (node (lf 7969714099905612644488) (lf 1026904284635775000) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819325107) (lf 125356540198966) (lf 12819325107) (lf 12819325107)) (node (lf 122060489244874) (lf 7305631303900850290696) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178801) (lf 1044957170347261988) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3457381) (lf 972881979022803006) (lf 1122439)) (node (lf 1335331) (lf 8634112140179386712092) (lf 1335331) (lf 1335331)) (node (lf 12101460473106039095364) (lf 704576) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 9076870068535266164902) (lf 7969660049559096819724) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187857) (lf 109960223064104) (lf 1187857) (lf 1187857)) (node (lf 15772115119) (lf 983080) (lf 15772115119) (lf 15772115119)) (node (lf 7449731147) (lf 112158642733132) (lf 7449731147) (lf 7449731147)) (node (lf 13651140118577370775602) (lf 7674737328758622568468) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 47832447000599) (lf 15301640199) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824083) (lf 8634058105779951190060) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470487) (lf 128651317149802) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162383) (lf 747685503637438496) (lf 3162383) (lf 3162383))) (node (node (lf 120409073868947) (lf 1053928081825529884) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309487) (lf 102262634971194) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913148743045081579550) (lf 747672309497905160) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3391803) (lf 8781505954281794551846) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548869) (lf 3162439) (lf 7969849220534656024624) (lf 548869)) (node (lf 87971467575444) (lf 837755298369716252) (lf 87971467575444) (lf 87971467575444)) (node (lf 14161633475) (lf 954865384040333370) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 936849886690279432) (lf 15504007363) (lf 15504007363))) (node (node (lf 106507) (lf 3539315) (lf 127557845057604) (lf 106507)) (node (lf 6778331173) (lf 100063611633704) (lf 6778331173) (lf 6778331173)) (node (lf 58829979639883) (lf 128651317035072) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742797) (lf 891813890684928012) (lf 7315742797) (lf 7315742797))) (node (node (lf 14027202705) (lf 12214919222) (lf 14027202705) (lf 14027202705)) (node (lf 1433647) (lf 7822257251347178405932) (lf 1433647) (lf 1433647)) (node (lf 1513254010118275088) (lf 119855223881814) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16577773750) (lf 101165136642070) (lf 16577773750) (lf 16577773750))) (node (node (lf 48930482233367) (lf 918817891967893528) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802505339063) (lf 102266795671606) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691760790363645214744) (lf 6124985639985762959368) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3277083) (lf 8191246169420499304480) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597575) (lf 3211601) (lf 999903583229689918) (lf 1597575)) (node (lf 10805829783) (lf 7527172387765978988572) (lf 10805829783) (lf 10805829783)) (node (lf 97926681115943860034904068) (lf 12483280954) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 127558718603428) (lf 127552476184584) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 112710479093893) (lf 3506557) (lf 1044953874765119568) (lf 112710479093893)) (node (lf 56628540137507) (lf 8053588008) (lf 56628540137507) (lf 56628540137507)) (node (lf 1053955576194228418) (lf 13422805064) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16040943847) (lf 7305586274501646270484) (lf 16040943847) (lf 16040943847))) (node (node (lf 14161207443) (lf 524299) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 1053936877918748716) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 128657491050586) (lf 14698586323) (lf 14698586323)) (node (lf 14093884496544902398014) (lf 1071984264730230806) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 119309428007063) (lf 7527172385566955733016) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653868811560468630) (lf 8633995060882726027318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905995) (lf 6125012661583527231496) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227943) (lf 936849888569327652) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 999910180299456586) (lf 9463472261)) (node (lf 87045020344130017658339344) (lf 85770363387932) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035941177349128326) (lf 13690830912) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777063) (lf 5534689831825006821388) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723245044590002182) (lf 774704900767711243) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26940786647049) (lf 116556286296104) (lf 26940786647049) (lf 26940786647049)) (node (lf 13960323274) (lf 125358016593996) (lf 13960323274) (lf 13960323274)) (node (lf 1712305) (lf 7305703368091958116372) (lf 1712305) (lf 1712305))) (node (node (lf 117108525703317) (lf 14227767303) (lf 117108525703317) (lf 117108525703317)) (node (lf 483379) (lf 954857684774584364) (lf 483379) (lf 483379)) (node (lf 12544200348022960848916) (lf 128658296356966) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3383707) (lf 972878684917268506) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 126454038577176) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 12214845494) (lf 1564735) (lf 1564735)) (node (lf 999919527894007962) (lf 1044923083607244808) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309873) (lf 1044931881713664038) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3359083) (lf 7969903271426765963326) (lf 1122313)) (node (lf 6644097059) (lf 85770363666460) (lf 6644097059) (lf 6644097059)) (node (lf 128107132035271) (lf 14630469696) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 6125012663782550487052) (lf 15638257865) (lf 15638257865))) (node (node (lf 5435957261) (lf 9060401192) (lf 5435957261) (lf 5435957261)) (node (lf 128655344124076) (lf 126452293746728) (lf 128655344124076) (lf 128655344124076)) (node (lf 14027448523) (lf 1053958868151484500) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 7674755343157132083220) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546404981246148614) (lf 15435874315) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 169328146415636) (lf 126455380754476) (lf 169328146415636) (lf 169328146415636)) (node (lf 65426780905495) (lf 101166210834470) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293455) (lf 855785095008075808) (lf 3293455) (lf 3293455))) (node (node (lf 981886983818403986) (lf 774704902110019612) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015844192414) (lf 8043681238323460374586) (lf 105015844192414) (lf 105015844192414)) (node (lf 122610177917086) (lf 7969741112153366380552) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522875) (lf 127554489450534) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 972874282441408560) (lf 286731)) (node (lf 1302559) (lf 837755300651417628) (lf 1302559) (lf 1302559)) (node (lf 55530236715075) (lf 102262635151418) (lf 55530236715075) (lf 55530236715075)) (node (lf 8634112179769926238370) (lf 1071957875511640072) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 42334217805837) (lf 3424633) (lf 7969930297422576746566) (lf 42334217805837)) (node (lf 125905692565637) (lf 918836583665713192) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 8633995070778330677320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315497005) (lf 999900281742016524) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 954865381221548043) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 8486340038001930223660) (lf 4228243495) (lf 4228243495)) (node (lf 14027432137) (lf 983126) (lf 14027432137) (lf 14027432137)) (node (lf 25233924184) (lf 127555698081814) (lf 25233924184) (lf 25233924184))) (node (node (lf 48929945329673) (lf 1053925882802274328) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642841255) (lf 837769594302578742) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564360392) (lf 7305577260705321746440) (lf 14564360392) (lf 14564360392)) (node (lf 3391773) (lf 1044953871543894048) (lf 3391773) (lf 3391773)))) (node (node (node (lf 873787397950718084) (lf 3277139) (lf 114361557975108) (lf 873787397950718084)) (node (lf 12819095707) (lf 112160655638556) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 1035930176930496570) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808365607) (lf 8191246156226359771144) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 918820095555379332) (lf 3408255) (lf 8781650096957661364312) (lf 918820095555379332)) (node (lf 88859811120685952419553286) (lf 109959619084328) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1679437) (lf 116561923440716) (lf 1679437) (lf 1679437)) (node (lf 131407411994831) (lf 7674539170375017906196) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1220629) (lf 954873081225707592) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 900814489246040108) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 8634103167064992415834) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 7305631313796454940698) (lf 3195139) (lf 3195139))) (node (node (lf 101715094446217) (lf 112160387203096) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416630936) (lf 8412670160794827784246) (lf 12416630936) (lf 12416630936)) (node (lf 104576584825608357357961242) (lf 7674539163777948139528) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375401) (lf 1071957877390688292) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11074117765) (lf 3244383) (lf 999917876880851032) (lf 11074117765)) (node (lf 88521357631641) (lf 125354795368476) (lf 88521357631641) (lf 88521357631641)) (node (lf 40136939708425) (lf 112158239719488) (lf 40136939708425) (lf 40136939708425)) (node (lf 127008828350631) (lf 6124985642184786214924) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695889) (lf 954848888546885643) (lf 1695889) (lf 1695889)) (node (lf 11745468579) (lf 8053768232) (lf 11745468579) (lf 11745468579)) (node (lf 13960323212) (lf 13691240524) (lf 13960323212) (lf 13960323212)) (node (lf 974931) (lf 972878684514615316) (lf 974931) (lf 974931))) (node (node (lf 7822122132367603810436) (lf 1053958868151468043) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691405347) (lf 954857687056285740) (lf 3691405347) (lf 3691405347)) (node (lf 118761551708308) (lf 15704506474) (lf 118761551708308) (lf 118761551708308)) (node (lf 3260681) (lf 8781541976481743814682) (lf 3260681) (lf 3260681))) (node (node (lf 102815008792731) (lf 1053925884144992280) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356211743) (lf 100064014827574) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 7453223270889304653832) (lf 6241820749) (lf 6241820749)) (node (lf 3473717) (lf 909828290939273254) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79790579942186610048679940) (lf 3506539) (lf 1044953873557159998) (lf 79790579942186610048679940)) (node (lf 15235063971) (lf 918828887084204072) (lf 15235063971) (lf 15235063971)) (node (lf 128106595147913) (lf 119855223881792) (lf 128106595147913) (lf 128106595147913)) (node (lf 61030211084363) (lf 7305604284502109274124) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 3288604689) (lf 9060679720) (lf 3288604689) (lf 3288604689)) (node (lf 26941055082509) (lf 6863008545114027376684) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 8634058127770183745620) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 6125012669280108625942) (lf 2023543) (lf 2023543))) (node (node (lf 100615985504407) (lf 1106040) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307680279) (lf 8634103141776224976940) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511432038389123694614) (lf 5903588682303826657288) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3227925) (lf 999900283084193824) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236557) (lf 94568469331996) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 900822188511789114) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610177917086) (lf 828759097586614280) (lf 122610177917086) (lf 122610177917086)) (node (lf 3350935) (lf 7969930279830390702118) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3162443) (lf 7969885249331675054128) (lf 548899)) (node (lf 6375612447) (lf 954848888547180572) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 8486484160886587736122) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162274341) (lf 7674701293364533772296) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 81000834017453136398098442) (lf 3539321) (lf 1044953874094030918) (lf 81000834017453136398098442)) (node (lf 125355399856260) (lf 102262634922024) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410282221763) (lf 954873080219074632) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324303) (lf 972854491232108556) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5570224147) (lf 12483354682) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 900814488306450476) (lf 11879702695) (lf 11879702695)) (node (lf 941365585509941392) (lf 125352782102614) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007675) (lf 127553415708694) (lf 1007675) (lf 1007675))) (node (node (lf 84122774184073) (lf 94568200896536) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322663) (lf 12214337590) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564262040) (lf 828744803935240200) (lf 14564262040) (lf 14564262040)) (node (lf 3178785) (lf 1044926384021225508) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3473749) (lf 130854232637508) (lf 2483101701)) (node (lf 14966841503) (lf 116558702215196) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 102263038083130) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400242012121219110) (lf 7969930263337716285448) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 253969) (lf 9060220939) (lf 253969) (lf 253969)) (node (lf 819750800901554310) (lf 1026932871938015272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551710789) (lf 13690912844) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040927441) (lf 7305631310497920057364) (lf 16040927441) (lf 16040927441))) (node (node (lf 5704458261) (lf 1053952273028038728) (lf 5704458261) (lf 5704458261)) (node (lf 11215841098488869093392) (lf 7822338316140471222316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51132995625029) (lf 1035947769519194202) (lf 51132995625029) (lf 51132995625029)) (node (lf 3293443) (lf 747682205102555162) (lf 3293443) (lf 3293443))) (node (node (lf 119307817394313) (lf 8486457120597125791768) (lf 119307817394313) (lf 119307817394313)) (node (lf 1414197357364863026) (lf 100063611895862) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 122610245066955) (lf 6493974564656153624584) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391789) (lf 7969903257133114802212) (lf 3391789) (lf 3391789)))) (node (node (node (lf 73735) (lf 3514795) (lf 1071978769453793374) (lf 73735)) (node (lf 88521290514584) (lf 10470015004) (lf 88521290514584) (lf 88521290514584)) (node (lf 48933703852101) (lf 14227767360) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266394310) (lf 666609715228344332) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433759) (lf 1026906483658555403) (lf 1433759) (lf 1433759)) (node (lf 15772000419) (lf 119855223881768) (lf 15772000419) (lf 15772000419)) (node (lf 6376005711) (lf 1035940072535146572) (lf 6376005711) (lf 6376005711)) (node (lf 1007667) (lf 936830091722784788) (lf 1007667) (lf 1007667))) (node (node (lf 954848893111279748) (lf 14630838362) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12550856883) (lf 94566053756972) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 1053967665586847844) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 8781650062872800903194) (lf 3195149) (lf 3195149))) (node (node (lf 120409073885339) (lf 918820090991149084) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823216705591) (lf 981886979388473402) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 1044925282630533128) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408183) (lf 127555698212902) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605869320014209030) (lf 3285391) (lf 972886377069330500) (lf 79791760605869320014209030)) (node (lf 1466531) (lf 1053936877918584872) (lf 1466531) (lf 1466531)) (node (lf 128107668906121) (lf 983104) (lf 128107668906121) (lf 128107668906121)) (node (lf 13355992209000642732106) (lf 8781343810401557757964) (lf 13355992209000642732106) (lf 13355992209000642732106))) (node (node (lf 10805715085) (lf 918828887084204043) (lf 10805715085) (lf 10805715085)) (node (lf 1351139265060642828) (lf 8043600165833586163756) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 16040714439) (lf 14228062292) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 828750302432985110) (lf 8121147447) (lf 8121147447))) (node (node (lf 819738705199775878) (lf 125352782102539) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11437512784544503578662) (lf 1035922480751755308) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603545) (lf 7305541231908302716936) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211543) (lf 8781505950983259668512) (lf 3211543) (lf 3211543))) (node (node (lf 51129505521677) (lf 774704905868115996) (lf 51129505521677) (lf 51129505521677)) (node (lf 1597507) (lf 8486421110491804434490) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 7453277314084833198088) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 1044957170481479718) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3260741) (lf 999900284157935664) (lf 90117)) (node (lf 86322065875085) (lf 8486322014807327686684) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 116560715481146) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 855785093397463048) (lf 15369789635) (lf 15369789635))) (node (node (lf 900799099506311300) (lf 3391859) (lf 999913472794427460) (lf 900799099506311300)) (node (lf 6778298403) (lf 954863182198259752) (lf 6778298403) (lf 6778298403)) (node (lf 1663051) (lf 126451891093568) (lf 1663051) (lf 1663051)) (node (lf 15772442827) (lf 828753600296828940) (lf 15772442827) (lf 15772442827))) (node (node (lf 14026940553) (lf 11543085067) (lf 14026940553) (lf 14026940553)) (node (lf 11611185293) (lf 819749698637578284) (lf 11611185293) (lf 11611185293)) (node (lf 12396576851988690042896) (lf 1053958869493825620) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798647) (lf 7305658333195195957270) (lf 7986798647) (lf 7986798647))) (node (node (lf 13745439023113) (lf 8486204919017992585240) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 7379535399074901999670) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972287513) (lf 5534689829625983565832) (lf 48933972287513) (lf 48933972287513)) (node (lf 3490073) (lf 7453376406470775062560) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597573) (lf 3391821) (lf 8781623053369664536624) (lf 1597573)) (node (lf 6375596055) (lf 1053928081825726492) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 126456320278586) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603340847750348836) (lf 936823494653018120) (lf 1603340847750348836) (lf 1603340847750348836))) (node (node (lf 112710479126669) (lf 3416479) (lf 1044953874362466378) (lf 112710479126669)) (node (lf 56628003282983) (lf 524328) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314800843) (lf 126457259802696) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503584176538449985582) (lf 1044953870201716748) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14161191059) (lf 109960223064128) (lf 14161191059) (lf 14161191059)) (node (lf 1958063) (lf 11543248940) (lf 1958063) (lf 1958063)) (node (lf 5839151171) (lf 8456699990) (lf 5839151171) (lf 5839151171)) (node (lf 69826438225983) (lf 8191327228716233981974) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119307817394327) (lf 10201071640) (lf 119307817394327) (lf 119307817394327)) (node (lf 9076653869361651925142) (lf 8486403093894271664182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52233044189211) (lf 8191029983444245594120) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326241) (lf 1044931881579446308) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483200005) (lf 3211609) (lf 1071965575314260038) (lf 2483200005)) (node (lf 35736342732825) (lf 10469687324) (lf 35736342732825) (lf 35736342732825)) (node (lf 8486430125394151096454) (lf 954875276826345536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608643239) (lf 8781623031379431981064) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 385055) (lf 10201653272) (lf 385055) (lf 385055)) (node (lf 26940786663461) (lf 14227767336) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551661581) (lf 8412697194487219961932) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908945) (lf 7305658332095684329492) (lf 1908945) (lf 1908945))) (node (node (lf 117108257235091) (lf 1026932871938015243) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318457409680) (lf 8633995055385167888428) (lf 97318457409680) (lf 97318457409680)) (node (lf 51132995510293) (lf 128658162139236) (lf 51132995510293) (lf 51132995510293)) (node (lf 3449251) (lf 7453277323980437848090) (lf 3449251) (lf 3449251))) (node (node (lf 7969822190145161576584) (lf 83570937479192) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325083) (lf 126456051843126) (lf 12819325083) (lf 12819325083)) (node (lf 122060489244826) (lf 7453205256490795139080) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211569) (lf 828759099599880230) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3506533) (lf 7453376422963449479230) (lf 1237127)) (node (lf 2617548835) (lf 1035913684256079900) (lf 2617548835) (lf 2617548835)) (node (lf 12101460469257547055112) (lf 125351037157440) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9076870067985174806694) (lf 8191020978444014092300) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140957193) (lf 109955994943499) (lf 1140957193) (lf 1140957193)) (node (lf 15772115107) (lf 1032232) (lf 15772115107) (lf 15772115107)) (node (lf 6375989319) (lf 14227783764) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 8191246162823429537812) (lf 2023651) (lf 2023651))) (node (node (lf 47832447049751) (lf 15301927012) (lf 47832447049751) (lf 47832447049751)) (node (lf 3422855189) (lf 981879284820557868) (lf 3422855189) (lf 3422855189)) (node (lf 47834326425623) (lf 891787501265010696) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211535) (lf 7305658338692754096160) (lf 3211535) (lf 3211535))) (node (node (lf 837756402579759250) (lf 85769960357916) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015911309471) (lf 102263037624378) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913288357382577569822) (lf 7305658325498614562824) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3440955) (lf 891803990382641190) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155655) (lf 3211591) (lf 8781505959779352690736) (lf 155655)) (node (lf 87971467575436) (lf 8043618171436002656284) (lf 87971467575436) (lf 87971467575436)) (node (lf 15235375299) (lf 12482953274) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 972878683709308936) (lf 15504007331) (lf 15504007331))) (node (node (lf 221195) (lf 3252619) (lf 1071975465952673860) (lf 221195)) (node (lf 6778363941) (lf 100064014286888) (lf 6778363941) (lf 6778363941)) (node (lf 99739700883462732043010058) (lf 8456699968) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742765) (lf 909828289194442764) (lf 7315742765) (lf 7315742765))) (node (node (lf 7674638256168252833928) (lf 1026920777309929483) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 8043618180232095678508) (lf 3288719399) (lf 3288719399)) (node (lf 114912858317001) (lf 15301640278) (lf 114912858317001) (lf 114912858317001)) (node (lf 206716307161176) (lf 891813891356016662) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945346057) (lf 954846689523728408) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107859607) (lf 8412553067204515938358) (lf 101717107859607) (lf 101717107859607)) (node (lf 103972048106303450790821912) (lf 6493920521460625080328) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3293467) (lf 1044943975939096608) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335443) (lf 3244369) (lf 127556101013566) (lf 1335443)) (node (lf 12819112095) (lf 109961632350236) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 8486529196882861523002) (lf 1630279) (lf 1630279)) (node (lf 15369781412) (lf 7453376393276635529224) (lf 15369781412) (lf 15369781412))) (node (node (lf 112711552835717) (lf 3539325) (lf 8781623070961850581072) (lf 112711552835717)) (node (lf 56628540203047) (lf 954873077803057192) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173398221003) (lf 1026930674257133640) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16040943823) (lf 828747003763834900) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 918844280247222279) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 94566053576748) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 14630715482) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544365527102) (lf 6125039693076896153626) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88520954912905) (lf 109961363914776) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416630936) (lf 918834387595395126) (lf 12416630936) (lf 12416630936)) (node (lf 52232909840411) (lf 693629113969360904) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 972878685588357156) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 972891881070067792) (lf 10000343173)) (node (lf 10625473221738958618640) (lf 119857237147676) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1646665) (lf 1026932871938015296) (lf 1646665) (lf 1646665)) (node (lf 135805324288199) (lf 5682263784414951669772) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187975) (lf 837755296490422283) (lf 1187975) (lf 1187975)) (node (lf 1333091880732508196) (lf 116556688949288) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114362968260748) (lf 126457528238156) (lf 114362968260748) (lf 114362968260748)) (node (lf 130857454665904) (lf 855785094202769428) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 117108257235077) (lf 14228185172) (lf 117108257235077) (lf 117108257235077)) (node (lf 417827) (lf 116559775957036) (lf 417827) (lf 417827)) (node (lf 12544200349672429617172) (lf 15436021862) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3178761) (lf 891797393312874522) (lf 3178761) (lf 3178761))) (node (node (lf 85231410240267290920763402) (lf 128653061865496) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 8486529194683838267446) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869909) (lf 6493992579054663139336) (lf 6241869909) (lf 6241869909)) (node (lf 3375413) (lf 855785095410728998) (lf 3375413) (lf 3375413)))) (node (node (node (lf 22541666164741) (lf 3391851) (lf 7969930293024530235454) (lf 22541666164741)) (node (lf 11208532131) (lf 819749693805658152) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614601) (lf 1026940568519524416) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 828747003226963980) (lf 15638241481) (lf 15638241481))) (node (node (lf 2214731785) (lf 119852807553035) (lf 2214731785) (lf 2214731785)) (node (lf 128655344107682) (lf 128650914381864) (lf 128655344107682) (lf 128655344107682)) (node (lf 14027448519) (lf 116556286312532) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 8191327227616722354196) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279848181766) (lf 15704580202) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 20669825044) (lf 128654404042796) (lf 20669825044) (lf 20669825044)) (node (lf 103367511432038939215151174) (lf 127557845344344) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326223) (lf 101165807730720) (lf 3326223) (lf 3326223))) (node (node (lf 981886983952621714) (lf 7527046286976412385308) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015844126878) (lf 109963645616186) (lf 105015844126878) (lf 105015844126878)) (node (lf 14967062686) (lf 8191102041038283653128) (lf 14967062686) (lf 14967062686)) (node (lf 3244351) (lf 7674737338654227218470) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 127555160539184) (lf 548875)) (node (lf 2214846491) (lf 837755301054070812) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021443) (lf 102263037804602) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 855758700554993672) (lf 1876069) (lf 1876069))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 8191291226307494019142) (lf 80999653353768227677749252)) (node (lf 94569074278532) (lf 12482723880) (lf 94569074278532) (lf 94569074278532)) (node (lf 113813212455107) (lf 918844283200045128) (lf 113813212455107) (lf 113813212455107)) (node (lf 1957999) (lf 127555697999884) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 102260353220619) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 8633913990591875072044) (lf 7449468967) (lf 7449468967)) (node (lf 114912724066449) (lf 1032278) (lf 114912724066449) (lf 114912724066449)) (node (lf 1040507) (lf 8781505945485701529622) (lf 1040507) (lf 1040507))) (node (node (lf 48930482233353) (lf 83571339755544) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642841239) (lf 900819985864589366) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311240331416) (lf 7674512142180183867400) (lf 119311240331416) (lf 119311240331416)) (node (lf 3440925) (lf 828753601907441700) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3375445) (lf 118759604551748) (lf 1089541)) (node (lf 14966579355) (lf 8412634117704157593628) (lf 14966579355) (lf 14966579355)) (node (lf 56630687883331) (lf 1035930177333149754) (lf 56630687883331) (lf 56630687883331)) (node (lf 65428391780423) (lf 1044943974328483848) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 918828891648401540) (lf 3441023) (lf 1071984269159415896) (lf 918828891648401540)) (node (lf 88859811120685952352403462) (lf 954875276826345512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 8412670172889455689804) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994799) (lf 8781343814799604269076) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1946329107) (lf 981894678989979720) (lf 1946329107) (lf 1946329107)) (node (lf 35737416605713) (lf 109962706092076) (lf 35737416605713) (lf 35737416605713)) (node (lf 981901281160872082) (lf 1026940569861783642) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227907) (lf 7453205266386399789082) (lf 3227907) (lf 3227907))) (node (node (lf 119307280490633) (lf 954846689658306584) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416630936) (lf 8486457137089800208438) (lf 12416630936) (lf 12416630936)) (node (lf 104576584825608357357895706) (lf 8781343808202534502408) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3457321) (lf 7969849213937586257956) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074183301) (lf 3277151) (lf 127557845844056) (lf 11074183301)) (node (lf 88521223381137) (lf 126454307012636) (lf 88521223381137) (lf 88521223381137)) (node (lf 48933703852103) (lf 112158642372672) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941383) (lf 6493920523659648335884) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302663) (lf 10469212167) (lf 1302663) (lf 1302663)) (node (lf 12550791341) (lf 8456421416) (lf 12550791341) (lf 12550791341)) (node (lf 1695823) (lf 8634103159368411021388) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 999900282278887444) (lf 974899) (lf 974899))) (node (node (lf 954848893111279762) (lf 116556688949259) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3691405331) (lf 954857687458938924) (lf 3691405331) (lf 3691405331)) (node (lf 118761551708308) (lf 1032312) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293449) (lf 8781587012478017601562) (lf 3293449) (lf 3293449))) (node (node (lf 120407194837147) (lf 774704900767809564) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956087) (lf 900822184887844922) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820701) (lf 7674584199774221926408) (lf 6241820701) (lf 6241820701)) (node (lf 3506485) (lf 936849888703545382) (lf 3506485) (lf 3506485)))) (node (node (node (lf 79791760533807327459983364) (lf 3539307) (lf 8781623061066245931070) (lf 79791760533807327459983364)) (node (lf 1368227) (lf 954857684640038952) (lf 1368227) (lf 1368227)) (node (lf 128107668971721) (lf 15301640256) (lf 128107668971721) (lf 128107668971721)) (node (lf 61030076801099) (lf 7453178237092054122508) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5436088337) (lf 9060728872) (lf 5436088337) (lf 5436088337)) (node (lf 59926672416781) (lf 819749694476828716) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972619) (lf 125358553464916) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 7305604289999667413014) (lf 8523817079) (lf 8523817079))) (node (node (lf 100615985488019) (lf 983051) (lf 100615985488019) (lf 100615985488019)) (node (lf 30239992635415) (lf 1026915281094344748) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 6493884492663606050824) (lf 1777753) (lf 1777753)) (node (lf 3277077) (lf 127555698163744) (lf 3277077) (lf 3277077))) (node (node (lf 15944730714125) (lf 8412490002516081475612) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 7822338323837052616762) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859683) (lf 7010555456314998652936) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 8191327237512327004198) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 1044943977012838448) (lf 77978150488493595035746308)) (node (lf 2080595991) (lf 85767678853148) (lf 2080595991) (lf 2080595991)) (node (lf 46734143692805) (lf 8634058113476532584506) (lf 46734143692805) (lf 46734143692805)) (node (lf 1603340847750594628) (lf 7969849198544423469064) (lf 1603340847750594628) (lf 1603340847750594628))) (node (node (lf 81000834017453136196747268) (lf 3187075) (lf 1044957172628963398) (lf 81000834017453136196747268)) (node (lf 1026915284114751620) (lf 102263037575208) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206375243971) (lf 13422477384) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826438324271) (lf 7674737324360576057356) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3422773267) (lf 12482723851) (lf 3422773267) (lf 3422773267)) (node (lf 12819243183) (lf 918828887084367916) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 126451891093590) (lf 1728595) (lf 1728595)) (node (lf 1007725) (lf 7674737329858134196246) (lf 1007725) (lf 1007725))) (node (node (lf 101715094462613) (lf 8412490000317058220056) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505322647) (lf 1026920777310011446) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311240331416) (lf 675614715459846152) (lf 119311240331416) (lf 119311240331416)) (node (lf 3211553) (lf 828759099465662500) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3490133) (lf 936857586492899398) (lf 4630585349)) (node (lf 8191210140627843104918) (lf 8412670146501176623132) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821735768159698950) (lf 918844280247222336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400238163494748198) (lf 8191291192222633558024) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385041) (lf 112159246352395) (lf 385041) (lf 385041)) (node (lf 1035923583015338118) (lf 1053954470104891432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 1026932871938097228) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040927409) (lf 7674566191972782178324) (lf 16040927409) (lf 16040927409))) (node (node (lf 1946329093) (lf 109960223457352) (lf 1946329093) (lf 1946329093)) (node (lf 11215908654132681342992) (lf 918828887755554860) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 46734814781461) (lf 1053962167626055770) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 7674593216869081333786) (lf 3318163) (lf 3318163))) (node (node (lf 119309428072601) (lf 8634031073187070640152) (lf 119309428072601) (lf 119309428072601)) (node (lf 11585104751532957909018) (lf 100064014549046) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245066907) (lf 828750301493461000) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440941) (lf 8191327236412815376420) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3375461) (lf 130857454469230) (lf 188423)) (node (lf 88521290514576) (lf 8634103132980131954716) (lf 88521290514576) (lf 88521290514576)) (node (lf 44535120437257) (lf 1026937269984591936) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266394278) (lf 7305577262904345001996) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695903) (lf 94560953106443) (lf 1695903) (lf 1695903)) (node (lf 15772115117) (lf 15301640232) (lf 15772115117) (lf 15772115117)) (node (lf 7449747535) (lf 1035940072937799756) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 972858889278619668) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 14630469643) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 94566456410156) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 125352782266468) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 7305649331493499338784) (lf 3244301) (lf 3244301))) (node (node (lf 102815008776339) (lf 954848888546983964) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216672815) (lf 12482773050) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451407) (lf 6494001586253917896712) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424567) (lf 1071957877524906022) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110511187370117) (lf 3309935) (lf 999907975236206660) (lf 110511187370117)) (node (lf 1859747) (lf 94566053412904) (lf 1859747) (lf 1859747)) (node (lf 1044953874766045382) (lf 1032256) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 13355992207901063921738) (lf 828750301761896460) (lf 13355992207901063921738) (lf 13355992207901063921738))) (node (node (lf 11879456909) (lf 954857684640038923) (lf 11879456909) (lf 11879456909)) (node (lf 1351139264859242508) (lf 100067101294636) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 16040845519) (lf 14228111444) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 7305631311597431685142) (lf 8523800679) (lf 8523800679))) (node (node (lf 819742003801809030) (lf 128651317035019) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11437512784544503578646) (lf 1053936878858616876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882121) (lf 7453115184498247565320) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227927) (lf 891800691847757856) (lf 3227927) (lf 3227927))) (node (node (lf 10478164980977407000588) (lf 774704906270769180) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4765294659) (lf 8633995063081749282874) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 7674638242969750470664) (lf 6913024067) (lf 6913024067)) (node (lf 3547567) (lf 101166881472560) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 127555698294832) (lf 155653)) (node (lf 88521223348365) (lf 7527109337371195686940) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 8634031091878768312378) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 101164197117960) (lf 15369789603) (lf 15369789603))) (node (node (lf 900803497552822404) (lf 3424627) (lf 127557308121156) (lf 900803497552822404)) (node (lf 3020234789) (lf 12214255656) (lf 3020234789) (lf 3020234789)) (node (lf 50033081294923) (lf 126452293746752) (lf 50033081294923) (lf 50033081294923)) (node (lf 130857656139978) (lf 7305703363693911605260) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 11879587985) (lf 1026915279751708683) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 837764092986343468) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010252525584) (lf 116556689244244) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 7986667575) (lf 7305703369191469744150) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945346069) (lf 83567179005976) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091751) (lf 7527109351664846848054) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865689) (lf 5682263782215928414216) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162395) (lf 7674737335355692335136) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204359) (lf 3490125) (lf 104465953226814) (lf 1204359)) (node (lf 6375858207) (lf 85769960554524) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115941660810297348) (lf 128655343566906) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474425509) (lf 972852292208853000) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 112711552868493) (lf 3441021) (lf 8781623067663315697738) (lf 112711552868493)) (node (lf 56628540153895) (lf 125351036977192) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314768067) (lf 128656283091016) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503584176538181550126) (lf 8781623033578455236620) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10403111059) (lf 116553870213131) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 1026915279751872556) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 125358956118106) (lf 5839151123) (lf 5839151123)) (node (lf 14093884496544902529118) (lf 1044953870872805398) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715094462601) (lf 1026904284635594776) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 900819989488533558) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51133398278219) (lf 1044917586049024008) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178789) (lf 855785095276511268) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3227993) (lf 936859785516154954) (lf 4630683653)) (node (lf 35736342732817) (lf 1053928081825906716) (lf 35736342732817) (lf 35736342732817)) (node (lf 1035937878814244998) (lf 112155958018112) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805726957799) (lf 1044957168468213768) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 647199) (lf 83571944390680) (lf 647199) (lf 647199)) (node (lf 22542605918217) (lf 1026937269984591912) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939107644646129676) (lf 8634058123372137234508) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908913) (lf 8781397857995132813332) (lf 1908913) (lf 1908913))) (node (node (lf 117108525670547) (lf 116557292945492) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 918828890037256236) (lf 1466419) (lf 1466419)) (node (lf 12544200349672429731908) (lf 15301804132) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3514795) (lf 8781442897289941483546) (lf 3514795) (lf 3514795))) (node (node (lf 7969822190145161560200) (lf 119856968712216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824091) (lf 128655075131446) (lf 12550824091) (lf 12550824091)) (node (lf 122060489179290) (lf 7674566185375712411656) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244337) (lf 7305703377987562766374) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3408231) (lf 7674737351848366751806) (lf 1368199)) (node (lf 3422855203) (lf 1053928082765594652) (lf 3422855203) (lf 3422855203)) (node (lf 12101460473106039095304) (lf 128649974693952) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15638257893) (lf 1044916486805815308) (lf 15638257893) (lf 15638257893))) (node (node (lf 2214731789) (lf 112155286634507) (lf 2214731789) (lf 2214731789)) (node (lf 102266259734690) (lf 125352379449384) (lf 102266259734690) (lf 102266259734690)) (node (lf 7449731143) (lf 1026937269984608340) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 1044943975133790228) (lf 2023635) (lf 2023635))) (node (node (lf 84022336846697872777953286) (lf 15301640203) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 20669939748) (lf 981879285223211052) (lf 20669939748) (lf 20669939748)) (node (lf 52232641372183) (lf 666609718919331852) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 792721499911225376) (lf 3244303) (lf 3244303))) (node (node (lf 981871590655615122) (lf 6715389547731715719196) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 860289795624386718) (lf 7527172404258653405242) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12913288357382309134366) (lf 7453232278088559411208) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3473723) (lf 936839987327434790) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548871) (lf 3227975) (lf 891809487940780080) (lf 548871)) (node (lf 86321998758028) (lf 102265050841116) (lf 86321998758028) (lf 86321998758028)) (node (lf 1017928978064261315) (lf 1026922976333447226) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 15772442819) (lf 999900281473581064) (lf 15772442819) (lf 15772442819))) (node (node (lf 614411) (lf 3375481) (lf 1044946177512521798) (lf 614411)) (node (lf 88255274378863047984037892) (lf 102258876825640) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291179273090748661770) (lf 7822338331533634011208) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693645) (lf 936849886958714892) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 900822189115768890) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 102266124582956) (lf 4228259887) (lf 4228259887)) (node (lf 14027448525) (lf 15435874390) (lf 14027448525) (lf 14027448525)) (node (lf 25233924214) (lf 972878684648833046) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619751945) (lf 10200875032) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669479) (lf 8486340043499488362550) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900403601361141784) (lf 828743704423596040) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3326235) (lf 7969930276531855818784) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597587) (lf 3260753) (lf 108863999754308) (lf 1597587)) (node (lf 14966595743) (lf 8486403079600620503068) (lf 14966595743) (lf 14966595743)) (node (lf 47833655337027) (lf 8634103149472806371386) (lf 47833655337027) (lf 47833655337027)) (node (lf 15571132580) (lf 7674737322161552801800) (lf 15571132580) (lf 15571132580))) (node (node (lf 112711552966797) (lf 3359103) (lf 1044957173300052048) (lf 112711552966797)) (node (lf 88858040197222780681601030) (lf 13422362664) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1053962173263995074) (lf 1053952272424058952) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16040943791) (lf 693635711039127572) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 918844284206678088) (lf 14161240211) (lf 14161240211)) (node (lf 26941189365801) (lf 94566456229932) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 14630764634) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 828750302701420570) (lf 3162371) (lf 3162371))) (node (node (lf 101715631349909) (lf 8633977029991542095896) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515702) (lf 918834387998048310) (lf 1515702) (lf 1515702)) (node (lf 50033349713947) (lf 7305604282303086018568) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 999900283352629284) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 999913478834339920) (lf 11074084997)) (node (lf 10625612834976808796176) (lf 8412697168098940895260) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535120453701) (lf 1035940071326974016) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805324288167) (lf 5903624713299868942348) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1302673) (lf 918820090991050759) (lf 1302673) (lf 1302673)) (node (lf 1333088032240467976) (lf 704552) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114362968260748) (lf 128656551526476) (lf 114362968260748) (lf 114362968260748)) (node (lf 1007735) (lf 101165002424340) (lf 1007735) (lf 1007735))) (node (node (lf 117108525670533) (lf 14227767307) (lf 117108525670533) (lf 117108525670533)) (node (lf 417811) (lf 8412670155297269645356) (lf 417811) (lf 417811)) (node (lf 119311307530389) (lf 15436071014) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211529) (lf 7674737332057157451802) (lf 3211529) (lf 3211529))) (node (node (lf 85232590831888008332066826) (lf 10201530392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 1026920779055136822) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241869901) (lf 828752500516749320) (lf 6241869901) (lf 6241869901)) (node (lf 3391797) (lf 101166210383910) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40134926016521) (lf 3441003) (lf 8781587032269226901566) (lf 40134926016521)) (node (lf 1351843) (lf 837764092583575592) (lf 1351843) (lf 1351843)) (node (lf 128107668906183) (lf 1053962166686400576) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108541542600) (lf 7010456379322219577356) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3288473609) (lf 1105960) (lf 3288473609) (lf 3288473609)) (node (lf 128655344124066) (lf 128651317035048) (lf 128655344124066) (lf 128655344124066)) (node (lf 14966989007) (lf 119860995244116) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 1044953870738587668) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279781031942) (lf 15704342539) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 11543707692) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 5460866824533992112136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178773) (lf 891813892027105312) (lf 3178773) (lf 3178773))) (node (node (lf 1286173) (lf 7822194192156302082076) (lf 1286173) (lf 1286173)) (node (lf 105015575691422) (lf 8633977048683239768122) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610177917086) (lf 1044926382142177288) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309887) (lf 7969885243834116915238) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286739) (lf 3457353) (lf 7453376415266868084784) (lf 286739)) (node (lf 2214846487) (lf 900805692213428252) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 119859250413626) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930162520101) (lf 7305766411889671651336) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 81000833945388945089052676) (lf 3473785) (lf 1044949476047454278) (lf 81000833945388945089052676)) (node (lf 125355869642914) (lf 1026922976333217832) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410416455883) (lf 116561655005256) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324327) (lf 7305766414088694906892) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5570207763) (lf 981886979388424203) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 837764096744439852) (lf 7449600047) (lf 7449600047)) (node (lf 14027432081) (lf 1035953265466703958) (lf 14027432081) (lf 14027432081)) (node (lf 1007723) (lf 891795194289618966) (lf 1007723) (lf 1007723))) (node (node (lf 10330573015638421438472) (lf 7822194189957278826520) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 100617327796375) (lf 918834384642506806) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564360344) (lf 8191020976244990836744) (lf 14564360344) (lf 14564360344)) (node (lf 3473693) (lf 7305658340891777351716) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3391829) (lf 122058139484228) (lf 872488965)) (node (lf 12819095703) (lf 8633995046589074866204) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 1053944575440011322) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 1044946173351772168) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 918828892453732493) (lf 3473791) (lf 1071984269562069086) (lf 918828892453732493)) (node (lf 127005875298467) (lf 112155958018088) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 8634031101774372962380) (lf 44535388921869) (lf 44535388921869)) (node (lf 1076488969238724782) (lf 828750302298767380) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1946361877) (lf 13422878792) (lf 1946361877) (lf 1946361877)) (node (lf 35737416572945) (lf 8486403088396713525292) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 1026940570264436826) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 7674566195271317061658) (lf 3252619) (lf 3252619))) (node (node (lf 119309428007061) (lf 116558433779736) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515672) (lf 12214517814) (lf 1515672) (lf 1515672)) (node (lf 104576584816600607743361050) (lf 6051252706886319079432) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3522857) (lf 7969885242734605287460) (lf 3522857) (lf 3522857)))) (node (node (node (lf 738671712145571973) (lf 3318163) (lf 1071975470918910040) (lf 738671712145571973)) (node (lf 725166411895472272) (lf 128653330300956) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 44535120453641) (lf 116554004594752) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143297191) (lf 828743704692031500) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433735) (lf 10470088732) (lf 1433735) (lf 1433735)) (node (lf 15772016813) (lf 14630469672) (lf 15772016813) (lf 15772016813)) (node (lf 5436465227) (lf 1026932873280389196) (lf 5436465227) (lf 5436465227)) (node (lf 1007715) (lf 1071957876316946452) (lf 1007715) (lf 1007715))) (node (node (lf 954846693886673028) (lf 1106006) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3959840803) (lf 11543429164) (lf 3959840803) (lf 3959840803)) (node (lf 14295908500) (lf 1035953266674679908) (lf 14295908500) (lf 14295908500)) (node (lf 3326217) (lf 8191327230915257237530) (lf 3326217) (lf 3326217))) (node (node (lf 102814874558611) (lf 837755296490520604) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956079) (lf 918836583665762362) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241755165) (lf 7969732104954111623176) (lf 6241755165) (lf 6241755165)) (node (lf 3522869) (lf 972878685722574886) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79791760605864921497911300) (lf 3162479) (lf 8781650082664010203198) (lf 79791760605864921497911300)) (node (lf 12013854883) (lf 11543085096) (lf 12013854883) (lf 12013854883)) (node (lf 119311039013001) (lf 15435874368) (lf 119311039013001) (lf 119311039013001)) (node (lf 109412288176133265261609034) (lf 7674539165976971395084) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5436219409) (lf 819749693805658123) (lf 5436219409) (lf 5436219409)) (node (lf 1351106279510409228) (lf 7527091331768779194412) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040714443) (lf 126458065109076) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 7453178242589612261398) (lf 8121147495) (lf 8121147495))) (node (node (lf 6715326495144419672198) (lf 1106046) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 1026915281496997932) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 828739306377019400) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326229) (lf 7305766425083811184672) (lf 3326229) (lf 3326229))) (node (node (lf 18143888187405) (lf 8486276978811053899804) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028256) (lf 8043699252721969889338) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913040483) (lf 792708305771692040) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 1044953871946547238) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 7969930285327948841008) (lf 1106053)) (node (lf 4228112411) (lf 10469507100) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 981886981401952314) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603340847750594596) (lf 8191210127429340741640) (lf 1603340847750594596) (lf 1603340847750594596))) (node (node (lf 86321394720901) (lf 3219847) (lf 8781650087062056714310) (lf 86321394720901)) (node (lf 125355869642884) (lf 112155286831144) (lf 125355869642884) (lf 125355869642884)) (node (lf 129207314784459) (lf 119860189937736) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438291535) (lf 8191246158425383026700) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10134659219) (lf 1026922976333217803) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 954857684640202796) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 126452293746774) (lf 5839167571) (lf 5839167571)) (node (lf 1007709) (lf 8191246163922941165590) (lf 1007709) (lf 1007709))) (node (node (lf 119307280507029) (lf 774702706844860440) (lf 119307280507029) (lf 119307280507029)) (node (lf 135801968320663) (lf 1035927976698970166) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 7305586267904576503816) (lf 1794139) (lf 1794139)) (node (lf 3244321) (lf 7305703376888051138596) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3539285) (lf 972886383511928902) (lf 1409392645)) (node (lf 1318945) (lf 8486457122796149047324) (lf 1318945) (lf 1318945)) (node (lf 127007083520195) (lf 954873077803057216) (lf 127007083520195) (lf 127007083520195)) (node (lf 13208400242012120989734) (lf 1044949471886704648) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 647185) (lf 9060401163) (lf 647185) (lf 647185)) (node (lf 1035927981061849222) (lf 112158239719464) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162629) (lf 1053954470104973388) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958097) (lf 8781370836397368541204) (lf 1958097) (lf 1958097))) (node (node (lf 5704491029) (lf 109960223506504) (lf 5704491029) (lf 5704491029)) (node (lf 11215908654132681310224) (lf 8043699245025388494892) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51133264076869) (lf 1053962168028708954) (lf 51133264076869) (lf 51133264076869)) (node (lf 3326211) (lf 8191102050933888303130) (lf 3326211) (lf 3326211))) (node (node (lf 119309428007049) (lf 954846691940007960) (lf 119309428007049) (lf 119309428007049)) (node (lf 1414197357364863002) (lf 119858981978166) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 122610245001371) (lf 7010483398720960593928) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457325) (lf 1044953871812329508) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3391845) (lf 891817184522174526) (lf 319495)) (node (lf 88521290481808) (lf 1026906485001322524) (lf 88521290481808) (lf 88521290481808)) (node (lf 48933166948361) (lf 1035944469373550656) (lf 48933166948361) (lf 48933166948361)) (node (lf 8781695141208057757862) (lf 7453151215494289850380) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695919) (lf 100059182333963) (lf 1695919) (lf 1695919)) (node (lf 12550791331) (lf 15435874344) (lf 12550791331) (lf 12550791331)) (node (lf 5302214727) (lf 1053954471044661324) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 127553281490964) (lf 811059) (lf 811059))) (node (node (lf 30238650343447) (lf 1026940568519524363) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 119858310889516) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 1053968765098475622) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 8191093047033168429088) (lf 3260685) (lf 3260685))) (node (node (lf 120407194820755) (lf 10469310492) (lf 120407194820755) (lf 120407194820755)) (node (lf 96111964126363120197550110) (lf 1035930175722225722) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364418639) (lf 828753600028393480) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522871) (lf 7674701309857208188966) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110511187435657) (lf 3342703) (lf 127556636950596) (lf 110511187435657)) (node (lf 1351717) (lf 94566456066088) (lf 1351717) (lf 1351717)) (node (lf 972891882211819656) (lf 1035953265466703936) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13355992209000575549514) (lf 720652910756888588) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 14026940557) (lf 981879282806915083) (lf 14026940557) (lf 14026940557)) (node (lf 11068532859376786243596) (lf 8412535047308448284716) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8781650092566125297862) (lf 8486529211176512684116) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523800663) (lf 8191093041535610290198) (lf 8523800663) (lf 8523800663))) (node (node (lf 819742003734659206) (lf 6346382606463792283672) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512780695877238806) (lf 1053936879261270060) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106505241) (lf 7674476113383164837896) (lf 48934106505241) (lf 48934106505241)) (node (lf 3277079) (lf 936836688792551456) (lf 3277079) (lf 3277079))) (node (node (lf 10478164982626875768844) (lf 819740898383806492) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5033730115) (lf 918836586618650682) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 7969786148149640167432) (lf 6913024035) (lf 6913024035)) (node (lf 3178821) (lf 891813893100847152) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 7305766433879904206896) (lf 286725)) (node (lf 720662262378037388) (lf 7822257242551085383708) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 954865383637680186) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 891813890416492552) (lf 15772475619) (lf 15772475619))) (node (node (lf 900803498022609030) (lf 3473779) (lf 999917870841004100) (lf 900803498022609030)) (node (lf 55528357437477) (lf 1026920777309929512) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 128650914381888) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742821) (lf 101164465553420) (lf 7315742821) (lf 7315742821))) (node (node (lf 14027071633) (lf 900819990092513334) (lf 14027071633) (lf 14027071633)) (node (lf 96768634421388) (lf 7379535393577343860780) (lf 96768634421388) (lf 96768634421388)) (node (lf 1513254010252492816) (lf 14630469718) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16577781943) (lf 855785094336987158) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768329) (lf 900803493189976088) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091735) (lf 837769592020877366) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426767385) (lf 5903624711100845686792) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195163) (lf 7969885240535582031904) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335431) (lf 3178833) (lf 972881985465417790) (lf 1335431)) (node (lf 10805829787) (lf 85770363207708) (lf 10805829787) (lf 10805829787)) (node (lf 97926681115943859833552900) (lf 12483231802) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15571132642) (lf 999873890375729160) (lf 15571132642) (lf 15571132642))) (node (node (lf 95118293049477) (lf 3473789) (lf 8191327260602071187536) (lf 95118293049477)) (node (lf 30239724199971) (lf 128649974513704) (lf 30239724199971) (lf 30239724199971)) (node (lf 981897982156300482) (lf 13422755912) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 110621361574202983892762670) (lf 828744804740546580) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12013723795) (lf 1105984) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 1035922479140831276) (lf 16040452263) (lf 16040452263)) (node (lf 102157552558725185994768402) (lf 126458467762266) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 14093884496544902529086) (lf 8781623039076013375510) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 119307280507017) (lf 1053925882802470936) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651826838) (lf 112162400469046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398212635) (lf 5903651732698609958920) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162407) (lf 891813892295540772) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 972888582535184458) (lf 4630814725)) (node (lf 35736342700049) (lf 85769960734748) (lf 35736342700049) (lf 35736342700049)) (node (lf 1035941177416278150) (lf 981896874993221696) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407277777095) (lf 1071984263790706696) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647215) (lf 83571944439832) (lf 647215) (lf 647215)) (node (lf 26940786663433) (lf 1053958868151468072) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082829) (lf 981896877006602316) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638077617) (lf 828759098391920660) (lf 15638077617) (lf 15638077617))) (node (node (lf 86321931657349) (lf 981901273039798283) (lf 86321931657349) (lf 86321931657349)) (node (lf 450611) (lf 918828890439909420) (lf 450611) (lf 450611)) (node (lf 12544200349672429731860) (lf 15301853284) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3547567) (lf 855785094605422618) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 125354526933016) (lf 1269787) (lf 1269787)) (node (lf 104466155454618) (lf 12214796342) (lf 104466155454618) (lf 104466155454618)) (node (lf 120410617757850) (lf 7969714090555602108424) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260721) (lf 7969786164642314584102) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1630343) (lf 3457383) (lf 7969885257028256448574) (lf 1630343)) (node (lf 3422871587) (lf 1053928083168247836) (lf 3422871587) (lf 3422871587)) (node (lf 119311039013063) (lf 8456421440) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108608659657) (lf 8781316788803793485836) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3288473613) (lf 116553870016523) (lf 3288473613) (lf 3288473613)) (node (lf 128654538801314) (lf 125352782102568) (lf 128654538801314) (lf 128654538801314)) (node (lf 7449862223) (lf 1035944469373567060) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 8781541973183208931348) (lf 2023603) (lf 2023603))) (node (node (lf 84023517438318590189256710) (lf 15436144742) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 20669939732) (lf 125355869110316) (lf 20669939732) (lf 20669939732)) (node (lf 65427317907479) (lf 101166076616740) (lf 65427317907479) (lf 65427317907479)) (node (lf 3260687) (lf 7305703374689027883040) (lf 3260687) (lf 3260687))) (node (node (lf 981886983952629915) (lf 6862963500321660567580) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015844192430) (lf 900822185827434554) (lf 105015844192430) (lf 105015844192430)) (node (lf 14967062734) (lf 7674593206973476683784) (lf 14967062734) (lf 14967062734)) (node (lf 3506491) (lf 972868784883269670) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 936845484885573680) (lf 155659)) (node (lf 87971467526284) (lf 8633913981795782049820) (lf 87971467526284) (lf 87971467526284)) (node (lf 46734143692867) (lf 1053944574500323386) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772442787) (lf 127555697967112) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155085) (lf 3408249) (lf 8781560015069509140550) (lf 1155085)) (node (lf 125905692565667) (lf 900822184887795752) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385855918090) (lf 112163608428616) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315693613) (lf 972878683977744396) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 918836583665713163) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 8412553061706957799468) (lf 7449485359) (lf 7449485359)) (node (lf 14027448521) (lf 15704342614) (lf 14027448521) (lf 14027448521)) (node (lf 206716307161176) (lf 999900282413105174) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48930482233365) (lf 1026904284635398168) (lf 48930482233365) (lf 48930482233365)) (node (lf 135802102669463) (lf 8633913996089433210934) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307448473) (lf 666607516205088776) (lf 119311307448473) (lf 119311307448473)) (node (lf 3375389) (lf 8191327234213792120864) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597603) (lf 3342673) (lf 111063023042628) (lf 1597603)) (node (lf 10671579287) (lf 7822338307344378200092) (lf 10671579287) (lf 10671579287)) (node (lf 47834058006599) (lf 1026922978078392378) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 7969885227341442498568) (lf 1892455) (lf 1892455))) (node (node (lf 774704907479523460) (lf 3383707) (lf 1044957173836922968) (lf 774704907479523460)) (node (lf 88859811084653856798556166) (lf 109959216431144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173398212802) (lf 109959619477576) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911023) (lf 7305604288900155785236) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 954873077803057159) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622121) (lf 7822320301741961707564) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569923) (lf 8486529214475047567450) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 720660607338283034) (lf 3187075) (lf 3187075))) (node (node (lf 119307817394325) (lf 900803496411463704) (lf 119307817394325) (lf 119307817394325)) (node (lf 12416630936) (lf 116560447045686) (lf 12416630936) (lf 12416630936)) (node (lf 104576584825608357357961290) (lf 7453178234893030866952) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326247) (lf 127555698196516) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 127557308973136) (lf 10000375941)) (node (lf 10625612834976808763408) (lf 8634058096983858167836) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 48933166964805) (lf 1053954470104891456) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608413863) (lf 6051198665889813790732) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433745) (lf 918820090991050763) (lf 1433745) (lf 1433745)) (node (lf 1333091880732491784) (lf 128649974693928) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13758972044) (lf 13691191372) (lf 13758972044) (lf 13758972044)) (node (lf 974947) (lf 891813891221798932) (lf 974947) (lf 974947))) (node (node (lf 702645114753925252) (lf 1026937269984591883) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3959873587) (lf 8634031084182186917932) (lf 3959873587) (lf 3959873587)) (node (lf 14497259730) (lf 15704457322) (lf 14497259730) (lf 14497259730)) (node (lf 3227913) (lf 8191246166121964421146) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897410068490) (lf 10201579544) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211759) (lf 1035927978309894198) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241869853) (lf 7305649318299359805448) (lf 6241869853) (lf 6241869853)) (node (lf 3424565) (lf 891813892429758502) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40134926082057) (lf 3457387) (lf 8191327250706466537534) (lf 40134926082057)) (node (lf 12013838499) (lf 94562295316520) (lf 12013838499) (lf 12013838499)) (node (lf 119310502125705) (lf 119854821228608) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925227) (lf 693631312992616460) (lf 1925227) (lf 1925227))) (node (node (lf 5435957257) (lf 125351036780555) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 8456699944) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 8412697198885266473044) (lf 16040730831) (lf 16040730831)) (node (lf 135255098540210) (lf 1044957169273520148) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 100615582834835) (lf 983047) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307680295) (lf 11543756844) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511405016791359471638) (lf 5682227753418909384712) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195157) (lf 972878685319921696) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236565) (lf 8043555121041219354652) (lf 18143888236565) (lf 18143888236565)) (node (lf 860289795624386718) (lf 900822188109135930) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14966964382) (lf 8781397851398063046664) (lf 14966964382) (lf 14966964382)) (node (lf 3326271) (lf 1044943976341749798) (lf 3326271) (lf 3326271))))) (node (node (node (node (lf 548883) (lf 3490121) (lf 7674737344151785357360) (lf 548883)) (node (lf 4228128799) (lf 918820090991345692) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 8412697184591615311930) (lf 55530505183301) (lf 55530505183301)) (node (lf 55531981545509) (lf 7453340364479616499720) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 81000834017446539126980612) (lf 3506553) (lf 8191327255104513048646) (lf 81000834017446539126980612)) (node (lf 1026915284114751620) (lf 1053944574500093992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206509478091) (lf 8634031099575349706824) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076833839) (lf 7969849200743446724620) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812127763) (lf 12482723847) (lf 1812127763) (lf 1812127763)) (node (lf 1450159) (lf 837764097147093036) (lf 1450159) (lf 1450159)) (node (lf 14027399313) (lf 1053967664244621398) (lf 14027399313) (lf 14027399313)) (node (lf 1007707) (lf 936831191234412566) (lf 1007707) (lf 1007707))) (node (node (lf 88520954929301) (lf 774702704563159064) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642742935) (lf 100061330014262) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311240331416) (lf 8781316786604770230280) (lf 119311240331416) (lf 119311240331416)) (node (lf 3522845) (lf 7969741127546529169444) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 15570763844) (lf 1409359877)) (node (lf 14966579351) (lf 918820093944234012) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 1053944575842664506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400242012121219142) (lf 8781559980984648679432) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 918828892453707908) (lf 3539327) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 127005875364007) (lf 13690830888) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458688581) (lf 954875279242330188) (lf 51132458688581) (lf 51132458688581)) (node (lf 1958121) (lf 720657308803399700) (lf 1958121) (lf 1958121))) (node (node (lf 46731190542357) (lf 1035937874518523976) (lf 46731190542357) (lf 46731190542357)) (node (lf 91880723694654925561987088) (lf 900814491930394668) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972369429) (lf 1035947769116541018) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260675) (lf 828753601236353050) (lf 3260675) (lf 3260675))) (node (node (lf 101715631349897) (lf 8412670144302153367576) (lf 101715631349897) (lf 101715631349897)) (node (lf 1531963) (lf 1026920777310191670) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 6125039683181291503624) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3375405) (lf 1044943976207532068) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3342687) (lf 127558248497246) (lf 1105927)) (node (lf 725166411895472272) (lf 10469965852) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 48933166964745) (lf 981901273039798336) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805189808295) (lf 7010429357724455305228) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695879) (lf 10469212171) (lf 1695879) (lf 1695879)) (node (lf 12550774947) (lf 1053962166686400552) (lf 12550774947) (lf 12550774947)) (node (lf 5436465223) (lf 8634112166567665778764) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 891794094777991188) (lf 1007699) (lf 1007699))) (node (node (lf 954848892909928580) (lf 8456421387) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959840787) (lf 1026915279752052780) (lf 3959840787) (lf 3959840787)) (node (lf 14497259668) (lf 1053967665184194660) (lf 14497259668) (lf 14497259668)) (node (lf 3178765) (lf 8781623041275036631066) (lf 3178765) (lf 3178765))) (node (node (lf 120407060603027) (lf 85766202261532) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956063) (lf 102260353269818) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826911) (lf 8191093033839028895752) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 999900283486847014) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605869319544422404) (lf 3260783) (lf 936857579513495620) (lf 79791760605869319544422404)) (node (lf 15235080355) (lf 1026915279751708712) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035209) (lf 15704342592) (lf 128107132035209) (lf 128107132035209)) (node (lf 13355992209000642732130) (lf 8191048000041778364428) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 9731940489) (lf 837764092583575563) (lf 9731940489) (lf 9731940489)) (node (lf 1351139265060642852) (lf 7822239236948668891180) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 14966972615) (lf 128657088397396) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 8781343815899115896854) (lf 8121147479) (lf 8121147479))) (node (node (lf 711652314142883974) (lf 1032203) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11437260579116744491030) (lf 1035922480349102124) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426882133) (lf 630578719186059272) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162391) (lf 7969849211738563002400) (lf 3162391) (lf 3162391))) (node (node (lf 51129505521685) (lf 8633850931400998748188) (lf 51129505521685) (lf 51129505521685)) (node (lf 175926222913568) (lf 112162668904506) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181475939) (lf 7305703361494888349704) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 8781623047872106397734) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 8191327243009885143088) (lf 1204357)) (node (lf 6375596059) (lf 1026906483658850332) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021381) (lf 981886981804605498) (lf 55531042021381) (lf 55531042021381)) (node (lf 1603336999258325028) (lf 891787497708224520) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112709673787525) (lf 3375485) (lf 1071984267951456326) (lf 112709673787525)) (node (lf 1368103) (lf 116553870213160) (lf 1368103) (lf 1368103)) (node (lf 120410416439491) (lf 981894677983346760) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826438291503) (lf 1044943974596919308) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403094675) (lf 1053944574500093963) (lf 10403094675) (lf 10403094675)) (node (lf 1433767) (lf 94563771875372) (lf 1433767) (lf 1433767)) (node (lf 6107603027) (lf 128650914381910) (lf 6107603027) (lf 6107603027)) (node (lf 893021) (lf 1044943975268007958) (lf 893021) (lf 893021))) (node (node (lf 88520954929289) (lf 100065759117336) (lf 88520954929289) (lf 88520954929289)) (node (lf 7010591510958326464662) (lf 100063611715638) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52233044189267) (lf 7674521149379438624776) (lf 52233044189267) (lf 52233044189267)) (node (lf 3277089) (lf 7674638258362913259556) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 999907981276201030) (lf 2483134469)) (node (lf 35736342749213) (lf 8634031075386093895708) (lf 35736342749213) (lf 35736342749213)) (node (lf 127007486189767) (lf 13422362688) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777123) (lf 8191327221019652587528) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 253963) (lf 1105931) (lf 253963) (lf 253963)) (node (lf 1035927981531652230) (lf 112158642372648) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388872717) (lf 112158239801420) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958065) (lf 828752501322055700) (lf 1958065) (lf 1958065))) (node (node (lf 83418980732527781374738436) (lf 981896874993221643) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 112161729380396) (lf 11879702701) (lf 11879702701)) (node (lf 51133264076821) (lf 119855224127578) (lf 51133264076821) (lf 51133264076821)) (node (lf 3350935) (lf 828759098794573850) (lf 3350935) (lf 3350935))) (node (node (lf 6789122479188201341064) (lf 10201251864) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1414197357163462682) (lf 8412697182392592056374) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 120410684874907) (lf 720650711733633032) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522861) (lf 8781623046772594769956) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3424613) (lf 936853181466968126) (lf 581639)) (node (lf 88521156264080) (lf 1026906485403975708) (lf 88521156264080) (lf 88521156264080)) (node (lf 48933703852041) (lf 1053958868151468096) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076843046387410583718) (lf 7674512144379207122956) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 927837191354318982) (lf 102258474024971) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15772016803) (lf 15704342568) (lf 15772016803) (lf 15772016803)) (node (lf 6375989323) (lf 1053954471447314508) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 7453376399873705295892) (lf 679987) (lf 679987))) (node (node (lf 47830836387863) (lf 1053962166686400523) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824099) (lf 8486484153190006341676) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470535) (lf 126452293894246) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326221) (lf 828753601639006240) (lf 3326221) (lf 3326221))) (node (node (lf 120409073901723) (lf 1026906483658653724) (lf 120409073901723) (lf 120409073901723)) (node (lf 96114251522628260181950494) (lf 1053944574500143162) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364418591) (lf 7010510420318724866056) (lf 69825364418591) (lf 69825364418591)) (node (lf 3359035) (lf 7969849215037097885734) (lf 3359035) (lf 3359035)))) (node (node (node (lf 684626317392527492) (lf 3482023) (lf 972888576092618820) (lf 684626317392527492)) (node (lf 2751766563) (lf 837769590141796392) (lf 2751766563) (lf 2751766563)) (node (lf 1044949476249747592) (lf 1053967664244621376) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407411962059) (lf 7305631306099873546252) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10805715081) (lf 11543085063) (lf 10805715081) (lf 10805715081)) (node (lf 11879686309) (lf 8486322023603420708908) (lf 11879686309) (lf 11879686309)) (node (lf 1712209) (lf 8634103163766457532500) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 828753600967917590) (lf 8523800631) (lf 8523800631))) (node (node (lf 1253401) (lf 85772107743256) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503480342) (lf 94566456688684) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426882073) (lf 1044912088490803208) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293463) (lf 972865486348386336) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397525) (lf 100066027552796) (lf 88521223397525) (lf 88521223397525)) (node (lf 5570601027) (lf 918836587021303866) (lf 5570601027) (lf 5570601027)) (node (lf 15504023779) (lf 1044931879700398088) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 936849889374634032) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p41865 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x488610e808b2441488e1ba87aca443045c1ba91c8a4334864257521f806a025a3b4c0c90ed2215443d86a4a437135402c84012435487602c921b88aa10da3b2c7650191486601480de8ecb1d943a780748ed71dac06443df8e460f7a90bc059030e059a90ac74f10551cd602c8734a3e3061c8f852138ec20322638c72307e216ac638429d853a0aba441c8a311061b82908c3cd14fd483e02c82c5007201c2906c74f0f8946be0c380eb058e0c2c3d6433d87e20cf28c1c7230d491eb602c91af10aa1eb41568015000e460a8d7c0590ea61dfc8d751a3a3460ac28c5c01b0192462c398520b823a48220bcc06302f14826031823702ed2006445880090271fc440951b7a36e0322903c0510606481613682928ec71d8c06450f18192141c8788760a40747ac1fb519384d6464a900c1ad076947fe02c80e3012601cc8fec74f0eb547ee08b8164a2d701948b551f986360faa8fbc33107ed47d61e683f2a3e722c43f0c8a30fc147c602c80eb042a09240b291ef8ef61e728f6c82f0fe21d7a8dcc0fb060a46e28f5c8910fed47a618c82b8a3cf1c348f2c721111e228c45047b390fe1eca8f1c063023a05e28f0c51f0b0a172c8b147458e8a20ea8b5c31922d5477e379870ca3bb22c4425c8a31095453637c870c8fbf45343ef4891912622428edc769019120d64518834a3b30d241b35151a2a21f7a8ebc34906c90fbe11883ee8e831d04390519b81f2466a456c8af115a45723b7c76f113a1d328eac34907761f7c457888d0e19474e07f819f00fd1e9e07b87a6a3a303348b751c5869247123d5c05d0ece1eac064869d0565448e02691228f53222c3d451cf8f3a1d3e445874ea39b07bc12451bb80ba0b1c8dd51cb830e09228e4c05b019246940b651c781ea03228e2c365228e0eea8e1c8af0fbd4706083825ca37f036c1f751bd86ca1f0e8ad870c8eb31d643e18338a22b012c88a51bb806e01c28b9c89d0eb143868b98338913f1b8439090e111011ca644f87288e931d24456914aa373014405751a3a3461ea28dbc76111361d5a8cec0e705e20ce23d3c049015d1cfe024804b04191cee40980c90e7e1daa397c7a70f5a1cbc39d874b10224672406c76501911cd606487610eca1cbc39a874b101a46768ce8074a36b222c40651b38f5a215440851b18802159421d51af80e200140b251ad809a43da8d5c7590f8722743e151a989d2037a8d3d1a5019146868d080c88ef7222c3bd51a58ef6468e4458764a3431d9c8888164a33f03243b4833b0f931cec3e4519d801210da8cdc20522dd1dde44d8776a33310f43348658a32f05fc03f519580e245c606491710e95464e1928065070a0ae23c4c8790f1145fe8bf87a6a323086c0b2518f91361e9a8c6c06100fd1e1e44e87869013226c404518b913a1d8a8c4c0cd0685461e06491858ec21cbc3cc824a8efb1df443c87aaa307059403891818eee45fe44d874aa2fb1e6c8bdc89d0edd45e639d87aca2ef22c4435c8a310d50a763d680c90e761da214ac29500420a728bac12503d545ce06487c122e3226c3b0516f809e02ba8b6c065064a45ae13582b8810b018404251698dee2d6a8b3c6f30e4e4596866870aa19f008c0178292913f22b43a487dd913e1c821f4c6f3219d0f9e1f480d907cd1d1e3a387dca28f451c3ef427784ea09dc37751638a8e1c3e41d870f0e8b1d1444b5161814613428afc6f50e154576379914aa27f44fc3ef515b911e1f3645187cc8e8722443a187f707e5456639788270a05455e083825aa2ab1c04218856aa2a708e41f580dd0bdd45463a487f2a29f1bfc394514d8e921fcc1fa47d7915e1f5a8a5c7130e5145264569147915e1f2a883c3670f9f1c8488387cea28b05841bd4885910a1b8241bc893106d1e0e3a28782a287213c42c87e6906720cc424c8af10914506424913f915e223289ec105068544ee3a187db06f520fe457883ea2730f1c1af82e6a26f224c3e74611805600b4308513586420b92899c31f05cd44c624e84c8a25f1bfc1e98378a25b15d4895c51d0a8944a61e3826d224f0c84173512580c2040403f512380c211e404250ef880643ba890c4f1080612ba88fc11d029d447619c87a711361f0288dc0cd01a217a288cc0d101b6095a88bc4531c6511060338440a22b018407f81ab0101444e407911190f21df2887c4430c83190432586eea21b035c018510b8c464426390885f220f224c452427184de09c4377510580ce13c4220510389e612ba880c061020e06e423a8080a1ff13ec06f50fd845a17a287dc0ff0452067c12b50f981fe01840db807e84bf06bc2cd425984be033412c50f780c211dc04150f581b2096a879c0610202020a878c89b104d43be27884a68bd708b412a45e78bd6036c2f350ed89da17b2875c4eb08d61102874c72107e6228445187f48e8322943a187cf11421d0444790c0a1cf173438b84870d1243962d790e38e422124870c8af113d437e19182e8a1bb09cc17250db8e1a187486cc88f10bb228c42e50d78e2e173434890d585ee434e39087bd10fe229a868c123025a0822867c70d0e4e433644690cb915e22b2864c6f70afe1c3a863c12d03c9431637c870ea18714ac2968030a1831c3c85fc6d306c942f638c834f07960ee285dc273063e0b0285ccc610af630fa85bcbb50af62e82230c43108c1) (q (ReplayFast.packedGroup 6 0x404297ac04901614bce117812503c54bc62dd90c6a5df0c6c1a152ed8dde09c4018860305354bae110837502c94ba608f822703fe078a973c0e9008212fc04b52e583c6079c09685c0a5c7081412c52e188ea021a96fc23502ed49b6307926ca5bb16742f452db89da17ba96cc62f088d101e20384050ddd45fe8bf82aea5af13ac22152d588ce1102969c31b22794b461368298a59f098c907917f05594b362378080a597136442c52c980c608d406f52c7806a116c25f92c580e64b0e8fe8094a583117c03992bf8eaa20bc28352bd846e05d295dc4bf0a054ae600f918ca56f1804313528380964a0a92ac06324a94ad606e8518a1ff08e487f52b387f610d2958c6ab01bd4abe08e817ca55b05dc0168440a557092c04a91730f354aa61cd83930ddd4a9e27b8448a1ff0ca487f52a589ee111a951c7710eb54a868e7824aa53f13dc220529d8f0a073294dc34907714a668eb914707714a5e25f809487cb0db41f250f7820643da94ac4eb08814a4e3238448a52313ac28c528f8e9646ea946c36d07594a2e42c876b0e96204c03a8009086947be2ad824b23de059a944c56502d94a1e3f486e0a50b150409f528383624632940c13f24ff1dcc39b527d8e9e01d293dc73d0f9549e6026918ca4ef0fec21b525ba2121882926c3b707c9492e39087f907e9490610f8858a44f01c48c09190a44b0ca41f652218b9a21d290fc0ff03564876025918ca42f041c28c5213823a05da8ffc51f082a15128eac46d088d47163ac8092a367061c8c843a7889616621cfc39f0dce0e9a8d8d1b3086d460e2739182a35f016491251a38112490214ec05d0539459e02e91a28e531c4c394514f8df247523d5c3130f55443e033910e8e77137439d472f80be1cba88bc0ef244d22be26c8506867b0c3419e48ab86224882454c4df2361229e04491fe87d31c4c1f448a5842a496a3b3c0610ecd228e033924c913b019c925489b842a485a449c215235d222e26b921c9113022490f48858e32471243fc71322cd21f6389914e90f7117c88b407580b201d2038c05900e101de02c807680e70164039407980b201e233ec7150cf919e638a86788cf71c5433d46778e2a19da33ac7150ce916de38b85b68b671c5c2d945af8e2e16ba0e5c08b03950ab602e82ac812f022404b409b8112026a0e6c08b0399073e04581ce886f017c21b40938112024a246c08d091910d602f84348877017c21d443980be10e2159c05d05650abe02e82ae85630174158416d80b605b20b3c05b02cd05a602d816882d7016c0b5416580b60592245c08d0915123e046848e812b022404a409981120262248c08d09211c96389872487731c641dc45b58e2e16d22d8c7170b610efe38c83be877b1c641de43bb8e320eea393c7130e4d1cae389872a80ff018c03f4879912622123edc8930fb5217e449885e90eb228c44448239146208a3dcc8a30f711e4645187908e67222c3994845911621123b8c88b0ee1216644d92128e5b226c3964819913621d23fdc89b10311fe63fd87f88fd31fec3f447d58ff61f523dfc7fb0f7d1ed63fd87b48f2f1fec3cb484f90b2213a41dc8591075209642c8824902f216440b486f90fe21ba433c87f10cd205643f881490c321fc430473d915e1cf2434c8af10d11fc63f8887c90af1fc442b482f8fe220ba403c7f1100d215642a887a8a4f21e4293485390f2214a423c879108d1e7e43c879e8e63227439847ff913a1ffa390c8ab0e4122864548720911322843904887914e1c82440c8a50e411b8644486e09063221c370473d91021b82293c8310a4d006e39e801a8e731ce400d47378e6e006a399c73300351cc6398801a8e5b1cb400d5191822e016c8c8527581ee01248c651e980ca47a2875c06721d50ae603282b88583019416042bd80ca0af215dc06505750afe03282be8887019c221417580c605d20bec06302f902060308080810f0184043417780c605da041c061010511160338444888f019c223510588064412879c04d21e546b608191aca177019485d51d380c601248e952738326092a938c17f23c549be301840ca44b117c912526d8c1a00c2935c7d10f7b21fc3de51bb81da46ea0bdc06302f549a60318229033e05d2933c30d01e20fc419b523d80c608a40cf923ca32f012407b8061232d47ee10e805d06ea47ea932c3f10675498e41385048893019c22447eb8ef61faa930c22d0bdd446688c85ee8fdb21543f648218fe22082892c04d224901fe025807ea4bf1444264478591361e1292ec4ef0999471e04480e705e200fc049518581e202348c291c6a4b7043c0c08164a4b308cc92252578512436a92ac22901bd494e0b7812ea4a30c8c35a45ad80c2013404145a78b5a169c44f4767809219a404140c98ece03228e3c4d5238d493e02690f8a49b11c4041524b8212492627580dea48f148487352458212490e27680dea48346dc04b523da47a05d291fc19f00c605dc91ec01f23a501fe0cc807e8ee721e43b9523b85de0ce291cc3f104914566404874a8ec303248ac87608e770164046873b243548de3c3880aa46b448433151a3a3460322919c109245d48c641385069037227440d522f862e037a916c05901921d8444d874b00ea001c14e522b8682037a8d2c0c9234a059a914c0650632037a913c45b0a01489603c91cf049d) (ReplayFast.packedGroup 6 0x52ae01d807308461ffc3a654a98a3a45526c7c0671b1e115422d8ed69b1f019c0308d91089a363a75ac06300c23ad2a53c4132315529622a845b2059528e3a588090869528622a8e44a93f04e42a552fd87f64bf27e2c06700ca01846f18f959f2a0b247e2549d80ce0194030845308be378aa4dc9350aea2552a4cc2c3058a37f2a4bd41906c948369068338a92b035ca49c0d30bdd52461e483a8a91f230c4aa857d126952363ff8420a91724244b382a511d93ad67538eb51b1a018c03094898302366275ac0631d4e01846dd4ea79d6a061c0c68ea69d6b3ad40c18ef882db0acc3be816ca16b061c7b84e1d81a6032c12e4da380c601846d183751c393fe67fc909b0c6a42d2a43c3d310fa0fcca42c7f9116d520e1618dfea9030764104547f8f9a0d9aa3ec06700c601847858e07030e3db27cdc2c7058a3e6aa3dc06700c2381c1638ffca8f3007401382989c03380431a8df6a8ef11e404354758ea2203c22a8435001201caa39c6810d0619621eec21707b951c61859318a8df0c2c14e472f8e5e0abaa36c2ed28d70d641e35469845e069c0bb546787f6113c21a546586260abaa31c50124fb49f44155461809203dc040545f804600a401790c30aa5517627c8442a8b7193c9f2545981b603440d1825ca8af034406786b4a8ab041412d5453861e039c40645bb8b7607aaa28c2770571207e24686a110aa207a0e7c5ab039d513e04583c31b610f7e112831507bd513602d822323b5512e20586eea893065c0bb54478b7a43baa22c0f70105510e029862aa8834cf4388467f89ea19fc20584a8930351044c081391475510609a813d136d50fe03180dea87b223c42e861aa86b1a34a1a543b8dba0da2a1cc419286f17dc30d54098da21b4ca045435882e186aa19c22b274950c624e84cea84f17fca13542f892e1332a16c68f050e0cc417e542b87a60fd2708d0391c22114482154299bba3f342288fcea2ff45fc03a54278cce189aa12c83b0a89508e2e893209d573ad475581f11ca9508644787cd23b1507e09c941d86ce506e3ea88990e15506643087d0a82f0d1c09a8366a82b0d1c1b35387a70e1c823e7c7cf23ad504e44787cd23ad50462fb861ca81f121c33a540d8a3e151a8a2c7052289502e28e85790a8d50262a3940786ce20f63ea883ca80b14a42e3463f8c7e1bba3f2c86f0fc9500e44388610c35500699a8676a7ff1c6443a53fd8df24ff289dd13b11654fee9fd837aa7fb0dec38593fb8e8e22629fcc349220d4fde01a807323fa222273ac1f503de39d29a7d34f11014fd69c08544a7e71c2c44793f190ba21d436a861ca7df0c7c9f6c27305754fae8c08164a7d30c649f24aab958a2acc20b8aaaa7cf09e413d86eea7cb09ac15d53e380ba098c39653e1822e46929efc08d09be21629eec311044a20329edc0e701e235c29ecc04f27a94f5e0c5816aa7ab03ec18080b2a7a708c41e181e2a7a319bc17353cf8df61c9a9e6c105279708ac06f53c9820a4f1e11680dea78b40cc22d904aa78713e422353c1862e0bfc9dfc26d05c94ef607f9278a7770fd43fa87f70f9a224486053b9809a0202456c8ad11194ede86c870c8c4317dc31053b5896a12cc72c52fba5f610d29d9ce61031639228eed1dd0b614ec6410801a86ff041c07c8e5e86ef0ddc369837e9d8b0c2c1878ec4a75f16ac24553ad80a605529d5c21b022e072a9d4d2150a054e9e8fe8092a50b011494253a58642037a3b7c45d0a821dbc03953a3821e045c725476f8ede04fa8d2c05b23494e8607f81b901014e7e304939d8e0e1bba3acc4b505e21d6404b539b81ba034415d802101054e66117812502f94e262789388a34f08548d3816aa72f0f0c89a5395a26e1fda9c9c0ad041d4e4637991e082b3047c0f1415382b2007c0a9538fa6ca153a9c6c32107d94e2e294854ea713100c22153878f2e07ea9c2c6dd0c414e0e1a387d506c94e0641d88a0a6ff14a42a8537d911e4d329bdc68726494de641a885d0c361b6e36d8544a6ef174420e84c48b6f17642db5375879a0ef29b9c60126e319ac313536f815a0764106536d8a5215529b5c68b0cf31f744348678a6d30d1c1e9837aa6cf221c437867aa6cb1ba431347b790d21eda9b1c1d926c312742e3535f8bae45729aec7e326b744dc8ec53598aee458a9abc6010d094d561e483c6a6a712742e0535183b2170a9a7c8370a8d4d36379870aa6970c841f553498ffe20a29a3c88f0e154d160eb8030a68705342aa53418c0a180c018533f8a521702915c33f24554c6e2e5931aa67b47ac1fa533b8292154299cc5210b6d4cde09e81faa66b21bc443533387920fd2998c3bf265f470c3c7532d8e421b34385532b8fba0d248e183bea6530d241df532784da0b9a992c08d26394c8e448886ca6434794385484d909a4c7e448870aa63b17dc33d531b8a3e16d21f7c32107860fba98cc05d102246d48bc9317901a00441575315811a138442c531381f2037a988c01f052520c631c886710614c3e21b915900e94c3627b82270b7617a2985c22d020e490a984c05b0aca22a4889816ca60f00f402d80e526062294982c7770ead4c0e0fa809287bb0c341f883dca603181c34252ff861a0fc48ed87ed07b9468e07384bb0082468a97ec03b08a210dc97dd15900e54be697b901908ba403297bc45108ae))) (q (ReplayFast.packedGroup 6 0x19c71683a71c0e19840318d9d117a38bc0dd8dc1298213642b0856701e608540bf810f00ca378c6b18971102e01146c7870b111a09a445f80571182258c3328967291623b41b682a32341230620b84110a0a20bc00d48178e16205c23148bd8af625c2330c06100ce112ca4785991c5d0e9e225806700c2198445e88c1074e3b246c194b31b21360e2258d8300ca01846f686bd00ce0194030865d1c8e18d44b34d8380c601847f894b31b06361c2b28d8902fe1662764c3a711820184762c6c31c1d0e9e460806700c20e9c7038ec39c0a113470443a791820e9a754c06700c237166df8dc5089a37026c7c06700c238cc714844d1c790e9e6c783a7117938762268de69afb35f42268d769bf737d42268dfa9b3f018c0308d9b1b2711346cf4d8f80c2363c6c948c1917a112c0338065118238747e794b31d85387646088bd08963aa470e80671fe252cc75c4e1d918222f40338ecf1c3a3db2754cee108963b5c01d88c1117a19840338057047a03ac10c8ea929b251eca3e86b900e2410c3a584e7062622fc42c4ea9843203ac06b80cb0a32019c031805729663aa477281871d8a1ae43638ee71d92139c16380710e964f7c42c8edf01125372770ced708b6230445e80672076524c770501d86ea224a76ec2f1012d3b5e03388c1205a22f476b83a7836a0e9a76cc5ff0c4d2306460817f2039230622a84510cc2138c033806500c2015ca7482230aca2304a6b94d91f9a1ae43638e111ff618d407682c728e23c0a460c8bd08a2115446081b51db12306330845108aa53a42b288c09db33b643618edca9d3018c78b8f198d863c62a3cc6c71ff540761d388bc875f05fc1b683ae9fe306ec2cc4f8184c60ab2762c06500ce3b0c18583131d921aec7734da18faa0daa6cbcd971c0e11748164d9788ae113c70248e98dee1c2a3a2c4150e8a151245ec66128f23b1445e88e91b4253bc474c06700c2018ca748e2e917b019c03188bd1b2e3e0422f8f1b202e156c4744f8180ce3c86848845b20f122f6032806308ae11547f88f21203a3e0445e4ec5a8f2198476294ea9e4b1c34782d15b06cd3b163618ec4917b138c02b82230aca22f4781c0ed058e0c2c42c91a50e9600140384ec59d8a01940318f0320423fd4a768f249e07019ca694ec592aa115c033806500c6156c7828ec51e0553b62b288e9858e23a2a75c66129d653b4a77c55912a953b6033806300c253a2a75c0610d863902a74cd9d0ab62552a73c4552095539622f903aa8f3019c03086c90d8a51e46c58e32a8f30184a37947908a638f2a69d07d08ba4262a5dc45108ae4222a37c45728dd368603180611b4252e62b28954a8f30184720546f88aa42a2967c2c5259d506e19582c71f8950361b683eca5ef22b48ef52639c66113c714520f889e37da80cc2c328dd3fb642c92629efb0764a354f0b8b965032777d41b23b136567bd84551ef92316950920e8cc336543308fed12cd19863308d951dde3c2c462806500c240646ee8e05089a382436386651be223b416194791b994066777844b29661982785c8c508960184a598e0e918b019c22a8f0b118a5362785c45108aa019c03288ed00de230c0da94d71f9a1b1ca694eef9b2a3bbc22b8f0a9ddf035c06980611dde3ff62f78e3e9fdb10c44aa4f0b88a21154032908921023f9c3638ec525ed36564b8806700ca01846ca894b0b0252e47178fed20f2116c84890990d8e3b1480c4d95a9ca1984a5d857312e2019c03280631b2a06d40d794a529ae53647e78f0b1eda255436386f71ffa1c2ca4e8892a9cb1984a5d844b00ce0184a598e06a977035c06980671dde425ca5d854ea9c71b4c1b34eef9dde25c2a4ec88f0f9a5052777c57b12a9365e03380651fda52747f54d8ba12a117c84c46618cc23bbc6c586c31b2d3b1616388ec9b2f114422a8ed89b2b230c03788ec84d309a4133873c9b170184a4a8d949b13018c0308d83042a01946c480671b22015c36386b91b16365c76280f109ca18d4a70843b0026005c8d254e1901e46d4888880d001e059aa6fc5f70d0e1872a41d4831bd9524e0da83b4902f205c44b4f8d8622488a7c0c0631e42034c065817f030e09747c648c788ae524a462c06500ce19743498063036a231c2288f191fd2421436094b7202623147c048c780ca019c32e869300c642547f78f1f0d8252dc80d8f8b118b03b4163830b030e085491188c507d2231aa49c0d7292642ba777d4951ddd533e3e6836a8cc3035c0698067299d197633086e30cb953762638e5aa96f034c06594b69c3b06bc70e54db88ae41027b5cf09030e3daaa6cd03708a24102a6bd03b29ab114481854d3858e3feaa38d471002610eaa3dc06700ca3f3ca3d86c72081534609f85350b21533e2f78ee2a54707d495154cda99a3cc40f98e7ea99b07d40f78e70a9971ddc0b254c980ce018c77d81831d71531e3798724a98b127434254c386ea0c448d354c180c2019ca4a8e30a97f16f42f654bd815a1342a5dc5290bd152e62258590a96f06ec12e54b5879a4572a59c1b50b3152c6200848aa7c3086c9f054af911e50863e683649b4f0a248eb4d85a8421c426b8c375234135be6b78d871ada07c46c24d6f9ade35c40f98da69adf07d40f78d6e9d6b034c065817f04ba3ad2951c095254604faa56d4a51c0d4c3e00c8007261d) (q (ReplayFast.packedGroup 6 0x4c0c6bd4dab842a03c48d24d91852618aa479c29b1176231c478833b1172363c0dd817f074e043c0308d7d042a364447980f10d8637fa6c8c6c300ca01846ff830b1bd935f603086c31b9123ce22580d701961464258840109ba034c0308057234a10bc2b2881b091616742f486c31c8922e645c808d00c2370426386c31c6922e604480610f431b0c6bf433b853623c447980611b1e37ec18588c7117606ec75480f1042a05fc1d3810f00ae0cec71183fb008a1e8445c8e33085e092439881ed03ea098c6be8d911ba51e86479830b01e20354069806107e238643d0944f07d51e860308e23008a0fec10a88f3021e015c217917322f61cc41318db11ba604fc20a8d87240e35f2217c779085e1d8a19dc29b11e223cc0308d8f1bf60c2c46388bb03763aa4078821502fe0e9c0878025089a0cec1f88e131d0a092c0f681ef27a636aa19dc30b01e208540308057004e093c3ce87a11c661dec3e4808b25d60cec6d58e1305de4e5a742c215021e018402b879d1c661dec04588a51b5639fe1b683ee9b63018401281ed03de4f4c6d84e47821e21643b694d09c671e743cc877b10b210be21781669b1f23c436486c51b1d3876889843a91e701940308e1d1bc123c6723829b08a2231c45d81bb00ca3d8471986c91c8e0a6c22883a7118e22ec0dd817f021e3d948dd82c70e961ddc4788d7925d64bdc4794e479c660a6c22883a702fe015c73f8e470d921b0c8094e7f9c660a6c22880650d863fa2719c29b08aa11441d388c7117606ec0bf80651c663f94228845500ae391c73f86c5201d39fe22a84512109391e10a80eb021e46ec163830b0e961d3c3bb918f113610c421793169c6711440338d948a6714cc37748c79c8e1b0c14d94b9118e38ca723c29b1c66115422b8451210138ce719829b0aba2552719c06101a6035c7fe94b90535384637286ed075122ee45d83a702623ad245dc29b00c222ec7088ec29c5711347024e1180c222ec76242a7807a022408782151b0e03943ad87570ef61ccc42c82a702c9370622580d70196146245dc06729b222ec076829b08aa1b143618ffe91770a6c22a806729ae0e9c45d829b08a2019c03294d91f9a46eca3c48bb80ce22eca6c4d79844625162b2816691770a6c22880651f9a115481887530f921d2c40c80d500ce018401386b90d8e38447fd84e50c6a0c3c16383390d420bbc9e8429b80ce0a6c45d94a529b21b0c81d48c385e2024a45ec22302c922ee45d829b00ce22f4a5b94d2917b22ec14d844b00ce1b0c7f88f2108be117483b48bb80ce22f445d8f6700ce1b147c548bb874e019c03188bd1df6043c0328f6302620a6ca64802523761d2c3bb92eb1eea22ec0f688c327a65332461c3a7053622f403388bb03da04c4a6480651ec646ec3a987c906160b1c07680cb003a48ec05748bb80ce018c77d810f026253240328f6323761d2c3a6917b22e603b401b813f11863e147bd8415081e025473f92071eb64f8c04688bb098e3e0a461c06709fe116c6ca48bd8536019c0318d79128a230c45e82151e36116c78a48bd85360e9c0c6844b00ce01940318e2b1fd63c6c80b810f23761d2c3bb889b117a37048484e2b85360e9c0c680eb00ce019422d824b0f3a1d3c71591bb1fc538ae033900c9187230c14d8945074e063407580571c560854125879d0ef64a344524e2b80ce018c3628f1e9b83043c0c680370e9a45eca6849459af20a6c1d3818d01d6032c0338063003a07b40fa81ef128a3c6c74d8f4d042a02bc180802500c6019c78d80651fd6405c71582c724464f4c83249458536019c031845b1e2a0a6c22d806700ca3f8c10a83a703da009414d845b1b8207d40c680eb00ce251474f86c51d0a38ac163922327a63a524a2c29b074e251422d80670d8a41f24a2c215004a034c0f1818d01d6019c7158ec91c66391c4a284d521193b2671580d3004a079422d80670b7a41ec26c88bf1289391e71580d3004a08540f1818d01d6019c719894509b6135435b908e9c67023480a83c3058e488c8314e2b80ce0094185831127a6401a4a2c215031a03ac01b805710b21d2c0388d91128937060f780671e95360e1e692f691870a6c1d3818d0262018c03081bf118535e66bc821500c6019c3618f1e9af30a6c1d3844b01ae032c28c8d791b0612c403386c30d92063401b8e9f2036361c8fe91ba9b07035c065844b0a32131c03386c30d921af484f8313031a03ac0338057211a406c98a928e9af3019c03286c31fdd2516a0d80671f8a159e1628f9c8537018403380631b3a0e9c7038567128a370410a810f0302059c3bd879d0efe1f24888877908960a6c71680f3049607b40fa8d7900c2019c0318d9d042a043c0c081670efe1f24715429b80c2019c6e080d70196146414d8d83096245cc03080671b0e35e4715c0cb003a02bc177806500ce01846f18d910602373c6fb82c3061603c419c4d8783ea361a6c8c0cb003a0c0c057429b896245cc030806700c636746e0810f00ca378c09880d500ae007401381ed272636246bc84c71c3e38ac02283fd011a1cdc13182e71b9e0a6c36192b69b1300f46c3c0e5012925160338061128a52dc71749458896526c09885730aae25126c1c0451c3d358e0fa92aa918300f407292a28acf159c361806100ce38ca40bc6270cc31ba42aa456780c2) (ReplayFast.packedGroup 6 0x252624a84991292418c14d8935237714442685063a0c613424a4c4950906453c4a451af84fa0daa8d3c87522cb223c8ef51338e2a4034440908d19e6294489b86dd2265453e4b5900d12c544ce09e83669ae330946a78c771ae22f126cccd99135615d44df4edb94aa350c6528d0f027a10642ba8edaa1bb016c8d3508f827204f44bf508d8e2a4d9a83ac3cd110941b61a4935d077d418e16b81e1203200c40848291060d410e991915ea0171bcc86d500786d6475c09e8a0e92630a6c4984fe188e63f827ffc273063e0bb27f0c4670cb93de6010801f05da03640f14f13819e0334176802b03c5368e08f81569ae30f2c7bd4949a032234e28a84d08f2b16fc0e3849509060bbc04783030602131c05290171ae240649798fff0c5617cc37586e30bfe368c06c830906460c7c1d4900711a61e544a48c0319ea33ec5d78c5904b61a541ec8f7920da3f848059075047e03cc26c82a521c1234e50688d314b2294c4ff869507b241b47f08f13201641d426c82a5044603d48704795a66e1e543c7886f238619f4994901b98461a546145007a00e33da807c7e50cf93ffe807900720361c5499b8fff0f1e1a1c8e19329184135c646a894b266e1e4c448897512e235c49a6500f980633cc8078cf6a0372944506900f8d0e403a803ca55200e309280cc2d303be037a80bc32127a608c401280dea01b1c54343900ca02b151c809c6df06cd403e38c932aa01b17dc9b35007827a0d2499881fa9fff04f49c34ffd8e261bcc9904ff1a3ca1c4233cc7150cf13fa6113825a9f8b03bca31481f89c2207a7cac23702f93e2e10c91ee9f0703bc8d74f7b8e32453a461c0f111853dd607794749ecf0224a294f6580ba4f727b1c0eb24e53b7611193088e7703bc39d4deb8d0e37aa6f2c6f71bc900fe01f8edc9ec352eca6941cf843e073a7adc68728713d3607492969e970c6c9e645b78a4216da719c0e9258d22be07988ae867b03c419e48a980be22a2453c035114d09d613a8e329b6f13546db4d9f8372367a6c7c2331b1d0e9e11983a69b0f00f46c34f2184525122310c6870c413c7e09294689e330f4c43e4efb847248923b3c0f70ecd229602d88a491470404451488981c622222ddc2330b753b9e02494449dcb08cc9784ee1863e43723dbcee10112240c4b287b712d93ad675a8ed701653b86481828b12c93b7e25584a9005e10249a882ea9daf00840118ecf85ce03742544ec98c6a1cba762c1d90b893b0e04593289d6b033c06882e7005e12a2754c4fb1d3f0c8c06f4e9b8e26221a74ac28b05f53a16098836a9c8f22443864e4583b236f271bc26b05711ede17d87b72649236e14488da9c6b00ac00f82989c670e0415e4e2184d60af270bc6010c5137fe076872e9bf71bb41d24df9a30201ca6f9c17b255e0712397d30f0e5d37be41585069bdb08e42f64deb883a18826f2c5770a3a15ba6edcea71c15374e38086f70dfa357a6cccea71b323a9c0c48dba9ba31c1c2ff86589b170bfc894487b9b1638f443d8e409b1751bc6c54da5806a36922ddc12d0b75372602484772889370e13183110559370607b92f49b7f09b414b4dbd8a52170a0acc23302b136e6305803091731bcc45c4db787fa12cc2454db58c8e51726d8c2732265369607193a700e1368e9f386ef0d060bb22b3cf95058e159a6cfc0ff28ed363e27994be93bf183424d868493a7274c142828913e5274e4e9828b13bd3626082825c873b00dc0768070872b018c1ce839504ee1bbc20580309b03116425f80e909ae0fec6c09467236a20ac2804d8188b212fc02080e90af210849a485009aff022c08b821b231535f62bc857f19f135ee08094769aef008c2204d738dea17d4a1e870c9ae3252c2bb89549ac70d1c44f48f38d1a436a153c63528c90a6e153829b1ac611440318f1911e5358e153829b11e6018403186c31b49230e0fa88c291e7018c6cf845108aa3c5a478c44d1c75231e10080b09177172c28f85449173459439247a184c64062153c8bb054e0ed2217c7430e210e9e2de81e4867700f40728d62854f23c446388bb037605fc1d3810f0536112c06b80cb00ca018402b8d8f067622e44798d7d042a146425884c7054e37846fa8d77061603c40fa8d8922e610ba153c44b01ae032c28c84c709620854087806100ae0fec02282a7018e02f4272842f22e6361c6bf86b91b010a9e06b80cb0a32131c03087a101ae032c28c84b1042a0194030805703ea03941538e471bda376c18786b91bdd23ce14d88c711e20cec45c8d8f117606ec0bf83a7021e0194030805711e635ec26e84011ae637846df8df51c260c2c10a80f11ae135ce087806500c2015c0228d731b6e36e46de830b04424bac1ba91a10ef24f6c3988263240e36d26b9c045021e01940308057042a368c6f98ddb25d60dd4188877923421cc407282631ae6481c6e54da3821e04c422580d701a601940308da31bbe0c346d585651bd616449b685e89b4703c410a810f01ae034c02b830b234236ac2b285ef1b4535ee032806100ae370c6f28df91c2e0854078830b06ea38d48d084e50d7238da479c29b118e23c419d88b91b1e22ec0dd817f074e043c06a806500c2015c01388f31b8637947108df9042a0fec02280f1061610bc3c391730e62098c6e88d7b272e0b946d783b703de4eaa6bdc2ef0606)))) (q (q (ReplayFast.packedGroup 6 0x33a638a85f90df64d9a616c483201a450c6104a4d99de293460b8d35027a456c69947e7890634ec6168c051a0628fc0e493290fce213c6744c2da60634ec6168a6514ce283c5119007879a477c89f929a985b120c09e91430a3e1c5c61b8c35185a45943e6883510ea4bd4803514383924c6c8a193289a77306c5278cf11a7a04f469d915ba3b2456c8ef54b989ea0c8ca495303a93652e406e84af08164c0aa5cc2ed296f09ec995549ba9360bb406e94b3895e52762058626a93709ec1368628a9270bb401784ae99d316dc6745225a44a22caa47c5811949522e2bb8d0ea51f1bec34a867d291621bc1e4928ea917147c38a85f90df619f4436887110f2213c1a29309263551f6117812503c94056385888f0f9a20d480a547b8dba0da4a3cc27d0c5551dea578710a8eb1c4c8d354718aee2912a37c88f0e194f7637993919c8e21b2998c8751102223c89b94e30e194c260e383c6a5e3176468752ab907615228a0c13d06d5431e9c08548a13b1764218909c9db721b475fd13706d5297e57682891ab1289e2fc908c944b1e540df8ebe9067533c44741bf89ea124c28680db01a2035c0df830109a11e4e28f931b106615120dfc2d709061b2c12d84d1011e0c0c0558031037e18ac332866b0dc64fbc7738793144a0f242c88a2719f233ec67a869507d1289e5138a5f07d23b2e97b86951b33349c575c5d91a19297e6538d2b1a22352c2ba85d90d2a42c2513cd2d1aa6344c7658a58944b0d841e38da3024a0ea42c883ad038236623c9c3610f260f1c5128cf68f270f243c94a25838e4f746e98d0e93032894513898114411e4e67b87931a52353c5758d0e93031a5443f478fa6f2223a0dfc36105a606fc1e383c907da1e3c0988981201a33cc52f8d451a4a342c575c5d925ed297e69a8d190a3e297a4c0ccf71a52353c9558d0e8f2734f428f92f08f1f1e3c8068cf30f2604bc28d93308f2705bc4c08d451a4a351c9c889c68f1f33dc3c79309025e0e6c377478f8c2219a42c88eda837f0d8404781c70786368c8638125037e1bbc378941b19ee1e3c8a0813d266e1e4c89b889106d61c341448aea837f1b8c30886430ece19a41d48591075a3b6c0df93589d7f519475f4edb9db633da75fc795095e102c75f93df8c4e4c0e31592c78606376a75fc2d70f2a12bc01182991d7d4aae28f92c69d7f120c3ca84af005200b4011815727be0c1c16980a51d7e037a763c67d1a813afe18380a505ae0b4c75f943328da0eb4a228ec722661a1c6928a511a8a342c765c51f26053b1e63b8d511a522f1468783d30bb240a275fc2d705a63b2c11d83e305720eb4a2292ab201a2b6c528813d1d8e3b041618ebea8d303d43b04ecb85ae0b4c11a946d075a3b2ca22d35919ed3b2ea349445201a351c5288bc1027a0f4c765546994aa350c56f813d05123afa9efd3df28cb0c04a31c6c909a1514e34385f724ad50e68068c72a7bf1e54257840b05ae4f7c1839439289f189c6edc6c309a136660df8c9519f226d42c38dda837f06fc6cc8ddb137e27344bf94498a3a4c0a9e2d3c51c155116899943d8d0e31caa1cd439095d04de09b91e0a873008c14c53df8f2a12bc0e3840b0906023c181862b27be506e8068cf30f1f1e3c99b8a508f1f1e3c424931b1a494f7e9ef8cf6a7bb4f748a0ca4f14ca4c6c8a0870ca7bf29549eed3370f1e34a4424931a8f2b234c3ca4df39be6070a9e8c02701aa0bb29e6c053060d234e24a8499279a4d24056820d0416170c09193d10042234c0a382ed27b7036412e53d1a61e05541289386a79b126424a9349015a120c0e381d703a64e1c176930f062e0c1c13e8291279a40349d38c20a79b30949d3d329228e475a9c3c02704da48ac1835349815a0b4c0ec936f0416170c0918f210dca1bb483683c7286608ac12e806526470fb40d683a48f2b1e542e186e90a62453c9919348a6cf405c33e53498932120c67b934926b3403467948ad915a1c2a99ec4310c6d4c8e3ca914f0b8614c4374851b267a4c8a33ec5f90d2a19f299ec499267a4d26939932b261d4cf6241900d2663342c52893031a89297e6ad930314bd403e6068d191a2a0f3434a900ea65709b431552878e2a30849438d40a01f303468a929b0bf2403a943c349253617e43809286a64b106489653238f2a170c984c51b26114c5e41d889726994c269848d0ea5e3299c09e92f0a61f0bb406a8030a61329546a79303827a4b1a97ac6190a91453e2e185310dda1ba48a783c6a5e334846b092c78dee4d628a7c2d7229d4abe28984d0a52f223c2fb8882a29f125424c906d0906453c01893a524e60f8c955900d19e629446858bc1252e3512955ccf71a1e29546a78bc5252f15dc94b52a3a93a431294bc347027a3c14862514f89060a6c0338061229e3b5449a528f916a1c9a946d33d218949ce148862a9dab1444335847e9da73b2c76a87231da5489644891dea3df44dc1b3506d814a234a80bc87910d93c4e11380de8f2b071c24a84830f2a25249798f131ffe405c8f7927320da283452c9225143949ce6018cfb18b2489699483cd0fc222143fa827d07e60cac183506d827a41b409e8c27185249cc44787cd10d64892939c6f30e1648ee2bb8c0aa44b0d9ca0a86dd068a2e2433e83a90e0e406a8fec5ff0cca189a8f7ccf714aa3094831c13d20d9) (q (ReplayFast.packedGroup 6 0x4f44a68d6119ba1c4c20e868d2702152a4a6d4090e16223c3e69013129935c65328a4514ce28d437b87131ae139de0df8949090639b673b8e6d12a2351273bcd571a2e512452d4e6d94a2351438a813d28124c843448cc89ae31a349904b8b86b24e7a519c40309e212a24bdc5c312bf1bb41e349518aee343c8068d0a929b20d42a38545027a253452d841d146925364358715263a21d43448a32929307642e1853108120b5c25480d101b64434053820d0416051c12e48d78d0e21d2469c577148521c638a85f70d0e2136884861c8f2b0d1ca5741bf837e21348a1884d037e02b43ca808b0112120c43894b92926526c9a581eb1cda39e473b872329b225ea438c84d037e1e5424182d311a65344a6b94dd10e240344a748d392be52cc4a8484d91a606fe3ca81bf129a022c04488d712364cdc9978ec2837f25245c581bf09d2131c257840b289d06fe5c58949037e12bc205884c971725243ca808b0112120ca0d896c92930b5c3ca8499229e07844a480ab117e00c24a4c949229d1f96274854f0a5614a425742d185a235c49c3950d0ae653f4a4d900f29723ffc890848325061f94699900d0cc61b9437887070e16223c3e68b8b250f04c42aa4b8ba3b20d9c1a38b8aa01f09ec205930e8fcb120c806900f0fca4034a1c8d47200e30823f2d4b92242120c65594d30fca42746aa5283aa1a53d2769c243138d0b469c3950d1ae2526ca4994b91ffe53f401491210906163ca64814f02ee146c37286e90dda430c33182d107d60ea494383b51da535c69c3950d293652e47ff94fd2242120c2a7851b0dca1ba4376852b0cc612bc068850d09a2155c180814f0d9619b42ab847d250606641d28d71250f4034807900d28722f046a383d3250d403e8078c629ae334a46b88c2503922952a86d387078a00a4a7e82d72a0a52f4861950b8aaa05242888598aa1320cc38555078dba19eaa82d0c30a9d540e0a28030a13b1a5484e43c5a70e4f7c1e2531f8e2a423444086cf263d4f7e16b802929fa430c2aa854f2a0616640a193deaa07144433584d129ff0c0c3164ec78bb216ba1e2c2d7270e00a4a7e90c30789297e37e85d90e5118460a78554878b4e1c16983c529fa297c2a785730052120c80694ff005a0d8425783c701b6143427a83ed2a06166426883010d9619a430886ef0de23514385888f10d63b1c6a355038286494aa7fc483201a15cc16b82d3299200c42cc840b0926155409881af033a06cca7f823b07c60f0437786f11a8a1c2c44787cd06ce0d1c5e055019942161c4e34a5fa70e0f142a78d4f14be09640d7855494bf0b4c16b94fd0052297c2cc9501095e00c406d836102860f1c097816f07d954062b982d30816124c2aa8131033a06cca7f823b07c60f0437786f10e16223c3e68367068e2f12a7fc0df2456029428a810aa9fb008c05594fb895e143426852f181b60fb252fc5730a2215542688131060202aca64802d06c212bc1e384f507921b2c33486110dde1bc46a7870b111e1f341b58a5f25ee4bc469454f1a9e632921e2c2d7270e00a4a7890c307892136315830309a10f169c394f1078a0b5c01494ff29e2071c014848329fa4034a7d811f0062102c377854f0de215cc6928d451a1621346a354fb890640340e385510ae634946a28d0b29f6351aa7fc2d70aaa047c9efc03108164f7aa7ec1c70906153c2b994fc9da729546a889cb026a3b4aa7ecd4f1a1e34a46a894fb8dee213642685b6a9e3007c01181e501b612ba9c3c529093212542e194f11ef202b40eb81d326864e1c98747e38fc61bcc98f54f98ae6153aa7bd4f729913de629485c31ef253de08f85549ef314a42e194f11ef21264241930f04f609b431594f5201a50e46108d45200e351aa7acc771a9e30948038d50a9e715ec68754f1892a12640ec801d83c200749e6493d853624f200ec529003a5324a77c29b126924ee14d893a92470a6c49154e987a64a3249cc29b127153262a785550b1e053a9e6c1e105ae14a480c8031014a13442aa8109279951ee38a8881211a44dc2f9947aa93700ac01682ed01ba12baa49c0d901b6524a69bc23107d51f9e0e393288f2b1e543f384831a6e450ca2251f3a53647cc8a54d378f2a1f9ca778d37228602b424194d90de6532480694e89a6f450c24194ef1a6740346a247e5890634fc6378d332936199460e8d37079a19f43f2929aa9df02b42418d4f1a523544379948b260553b60988366a9d7144c06f514782720d9a014c029228d530619583f6a6b31e543f382d30906450ca6094d129ae53744389358a407480c38548718de602b42418871263a53a6a7193038a3e4c0aa71c5771a15537624194d9a01a351aa6bc48329ae403468054d7890621c46a2931d8d0e4c72a69d00d1ab553468a194c9890640346924d338906403469954c18f2a1f9c6948cf72967147c05684831a9e3544379948b260521c6056848310e2213c98d81c7297a13a42578029005a008ca5954bb8dfe0f4c39354b3841a082c0aa810727f3094406f536784a60552981c70b111e20d4425854726364bd609881c70419451e06b84aea28702b4a5e8ddb09d252ca512c40b095d1f9e3ca8a250fcd34ee38a85f90dea220ca374d35827a456a616d1472535293638c93f88fcf120c98187e7201a33cc98187e7090640345268c2d14a1) (ReplayFast.packedGroup 6 0x33e45a589f9851617dc8054951898609e44a89349229e3ad476f848314b227e438f8a2b14ae29542c086f30e16223c43584c123fa294a4fcc9f926d6160451549f98e26120c53289f90d16221c43784c123fa298a9b5c6f30e264c849b3c9f10d1629529a4c1d90b861ba437691290c553ad63358eb50c4e18b40ec86eb22514c8e38383a49dbf04f4261932312a2174c2418edf16da1c4c2418d4f0d161c8444387d510de50542608bc721a6352a76fcd511dbe2dba991c13d098609e48a7895103da3ad42e99015255715dc2c08c9a9d6b144433584d10c4e1e9c3758ed500ce3ad294bc5110cd613443d38480a2d71bac31350d38bfe4a0c3838359225216fc3774eb58cd61344313862d0dd21b8c02892ec84ab04141a180d904a9254675a8d4f1d6a254413c914f092a130c2418d4514ae07642e186ed263a0f1c4368321226e0b9c01080271cee4e941f18bc715562db2860c5f70e2a0d1c37f8a3b0fa21f2c430873d0a72188275ac95104f212542618eb5229e350c52a81d90b861bb41e3832105ce00840138e77274a0f8ca458b6b178a406614587958f2a431275aceb512a209e48a784950986120c6398a1d03b2170c37683c706420b9c01080271cee50cc105808f263a21cc3df86871d2a2c8a75ac95104f2130c8a784950906406486081d90b861bb498e83c710da21cc1e48321226e1fe417383f50042009c11e8e770412037c09883e31d69430646986870e2a3fc452c89f10de60a2c2a1c70b111e21743e686210a860daa80cd14f14a207642e186ed29c60f1c19082e70042009c73b80df28660f8c104813125462f0273bc0a304164d9c1064951898639dc80c813d0ba6355c5bd828b0d1e25446b05019827a174ca044e778ba6120c73b8d32a02f174c8364edf8e2a174c3458881226e04f41b386dd21193b5e34393309cef120c73b4eb5a82a19e457d4e778ba6403409e85d329c640526e8c23d07ed368637a870c9ae31a2c443886f19fb130467a4cd380a202da65acd0116e30a2c4384b4386561b2a5a0c4c114a52aae1458a3b868e0d92517c5410c4125ee204944a92a31c4c4a6cda10e41252e345888710de13024a4c665250619743658dd122d519e6145836a898b00bc011894a898317e434a8674893f04241a142798986120c4bd8949098a127ca4d8279098228fa13cc97b1dae3ad46d8827889831c7c4f68a2f14760a2c98e886d10e6217c3df862109820bea24fc4c50ba2333c6668483098625ec4a484c50ba2332498e886d1d6a3b5c4bd8db10cf209e676f81d90416037406d849f221a170c106913904f21b940aa8f21264519e644891370ba617444f5828b218214fc1b544c5898625ec4a48679098a33dc241900d0e2a3ad451d894d18b63b7c0ec820b0e42037411e87f907ea20961e49138898b19e4261897b129220946d88a3309061312412cb4f1a0632d467f89510516405a262c715201a32cc5a6894d012239dc9b58721114233f434987bf104a197417d84c50cd20a145554a5da7061c824a8c9510d1e1a345a1495196e21a44669494d8d161a245a04679898625ec4a48eb51b6228cc241894d12a219e45328b7b1ac233746ab81d9041a1a44389841d0b8604c4450851b255519e668f900d211a19e452e85f30bf21a4c0ec90191aa925464a684c312f6252475a848312a2434c52d94711ae125460ec820d12a204c480a50d38906403452850198cc61b942e1494d898625344bd894920da2dec6b08cdd2032355a836c4831a6540661458691202f1c4c04890d305f5253624184c312f625240f6813d12a22532767d38722652546241895092f700ac0168ece92933b5c4a4802f1297102c6c84949895252dc88648d5827a4052261c8d51292130c836871d19f20b5c16984950932453c2418cfb129633dc37980df006240644bd85c307c6146c3748baf24e60d1c67985f7202e4c7246ac949098612542e988d52692295a46ac4c30ba6252424c906d092a4d2438e82d705a6453c46a8a5514b2037c01890190de625ec2e183e30a361ba452189ff24e615dc1a38a51252e1c2aa57c051016125264a484c32927524ca5754b39886175450c54af9472526e2ea8cb0a92717442e98a30a61f0d1c987547b90ea223c8ef8cfaa88b0a245775409a9164056a049014a8731a546a54a498de61bdc524541b84fa18b29c3c6890d0e332268fc6890d0e3352393c5911fa9130e0df8d1f098647f467b8483196239dc67a44c38e4e130c6a75381827a5024a8444c3837e347c393894909862952997c66b0c4e18b4205829100614c3e13e836489870b5c666930f038e354438986f3291604f4990870b111e1e4441a81fb0986152a987d14f0b861ba4204896b24e600c2393cd1f037e1c9a75ec13d1d660dac3ea88990e1a338434a8cd89d673acc75e81f11ccd1c9e4a4848323fa1c9c34488b51cee294a45ac13d28f51c9e8fe89490906333c39382ff0f2f1b1431647279462332c09e86f519a21a5433e886d10e621bc89b8797116a1c9c1e4897b038e4cdc04791af060d4a0e2ff86650c51453e29881e10b85404e27484a89077023c18347d38fa61f5441d87210dae1522807d0130a91347e2418d1f288939de3448a269a3f06fc4a484831cee40346b889511ac2299466e8d1f0e2604f420e868d0a3a431a6b8d00d1ae2))) (q (ReplayFast.packedGroup 6 0x15cc9c5540985162dba9b5d4f70a22155402784d0a0db41b40ab85290b86391424a8499003941b60ab8e4526d641b4a03ca570baa333a9eec72307e9328e6518d52a6d74dac0ab53cf8b1e15429dbc4f50d951a661e98347218a53a49fe888f111a226410a87cd10d61f5c3fc8a3b0cea44bc1f98699272303c43d053799892175450e536b9c8a4dac37993790e3e4e0c2fb9257270b2adc2ea89dca70733242ea8a50a6f31bcc2948715270e53e4990536ba9ba4d6666885d514b14d5629480530aa94cf68ae81bf838e4d520abc157037e33da981c3d321d1457e34a84c122ee4f3a80bc5d91ab935c6a5b82e68e8733b42e78a3884f31d0c38641bf84f2055c80b915f23fa33e49818157090606fc38f8aeb19e906fe38a8157090606fc6b88b4aa607055c67d515fa2be33e2910c6891ab9457e38a8cfb23be223c6588689244233b2884c6f30d0e4e44260501782ae405c67c85f70d0e33ec37990bfa1b60a2456150438d0e4edca1b501782ae33ca6e8c32b1ba13af63439043098135762609177251d32b6347887490c710647ad942510c529be145828914dd1d062e98740904b172c2e88cc28e8b4424a1b45378bee1c546b18afa82af14dc0ab82790e8a448465684c5095a12bc28684f501ba289c6a88a551a52353c24186f316d631dc6ae86cb06562094385857308f6523a412c483111e226442587f926360fcc0e388249abb1bcc33591df15be523c447828506624c0c3dc808f05e932b65138d431aa21c4c6a78b6b0de6405c347828b0e42221c99087d510c215049c2836492971f5485f474584f214dc51380292242252c0df84ab095a13a427a802f005a25249978cad1a52147c6a78ccd194a523c3a291de995b289c69e8d6119be3574656851f291e1d148af494b84f214dc5138d43037e252a736c6c92979289e2e58d28929737ac6a88e6d1a9d1d062e58a4a8a6f055c13c85370e82448426284af09ea12b428689490906289c4a5871f0b96349c6958aeba7ba13024a5c4830e2a3af424187151296147c99e868b110e2284437884f09822bac2d7533d96d2459469cc86b0cf9252e38a8b5d1296349a513c4c5095e448427a84ad0a1a252406e84831ab634e45bf8d5f0d16289a69ccd5b224234e42b98581195219ac23d4d39890634e498f851f0e2a120c3458b79165a27ec2fc86f5202a1c2c098888f1096220c98d8363038e44e410483c9047a4eea69cc71516ca34e475ac68b1d671bd499047418a6e1c5413c912109061d0475a8d2b0b9606fc2558ccf09d213d434489491d654a3e34a86fb0e493ad60ab82791d6a172c6f5914314953ad613c80292242120c0df84ab095a13a427a802f005a25249978eb5251e1a249558ffca51f4a3c6654eb599821a24a3a47418a6e354c13c8d5b037e12b4205862b04fa00a4016802f265e1c546688ca90d1216043a04b63868e220c9a349f9883a4de244fc5af10f317646854839850e436a29bc83904f2120c75a85370b9634cc28f85cb0e2a1bcc43c86870bee3b5c4408ffd113e150442f933c90f32d9c34594e31ff914de29b871f1a562d744fc8d248a6f14dc5b18b711a8914de38a86f31a4a1a1c2fb8ed711023ff429b885f10f2150499ec3630c413ad62418d5b29b120e613c88391d6a4cf469589730b964d6299ec27909061bcc0df85cb1a4a4e4498e4eb589064cf46a28eb5199d4cf66f5938728e94cce28894bca52f1a1c2fb90da9bd7172c2e88cc0907309e441c81bf1ab7172c69648398e2a120c41c8d5b1a7e338468f85cb1102217ca228dea9073351c6688d2d0ba2147c41c91338aee344a45ac139202920e620e8545107221bc98e415784f2055c45a9133098a12b46a7813d0ba607b480a8573252e523a899c15704f222d42e9813d2266350c80bc713202e2daa899cd3d1ab22df438b901785161a3c4a648b582ae174c13c8029037e12b4017802d116a4cbc6a7948f11a922d60ab8d4f04f2055c2e981bf116a350c736cccd0d1a51d245ac5d31a7a356466f87170a3e04f4346841d218d055e2e98e6d037e1c5413c91210906055c45a84c5095e143427a89491d9f354c75ecb6d0d163ace3ee8869194713046a548b5a02e055e2e98e6d037e04f413c84831dae055c27a84af098a3af20abc2792242174c09e8e6d03da06fc76b871509063b3c26284af01ba034406d850d129222d40ab868b0fba3ff443485730b02130494b8ca282af07b412d813d16d21a5417381ed004200ac0ab80af03ca3aca45ac5d316de1a2c45a4ed78e2a3b5a767c4831d7b2d9c34585d303da44ca736c2791cda174c2418ebd116a1a246674ebd8ba607b47674e6d83da12ac27a84ad005a036c011815701a202c40f2840b0ba607b4241825b1cda22d48fe862b0d1209f466886f31d7939b62e9900d03da39b2869c2851589152ea03854aa0171e847284eb58ba2403267ec4310af61c2c44a88670c6d32d611e933294c70d1c381873c92a31f34435950706cd130e2fc8695267909e6531895119f633e42618b4b19ee130c13c914f1d6a120c3458cfd0c5a09f465a8c950af6338a67ec6f30cca1c34447886b19f932d637984830e16223c3e6886b147613045d790d319e929ce1448a7294c7130c4a88cfb14c632d276fd41906d532d667b8b4b196a2996389868b234d298e38f8cf719e6) (q (ReplayFast.packedGroup 6 0x35446a78ccd14aa1bcc38595090baa223c13e87910c5a07ec362883a9a6714a42a785730aaa04c46a88d4f199a29545b587130baa1a447bc4cd999b200740ab85291c8a170c24c914f1a6614a49b58939092a12646a885550a9e04c42b993cd1a3d34ce294936b127215542a784d1026215cc027803106be181431586ef04fa1bc4a848d4e99b3055c2948555003a39142e1936b127212540ef851501be1f9424c914f19b2166268fcd4f1a8650cc5b54cd982960b7401847bf8a4216ba1e2c28b1d9d00a6145828914e9007600e83c50f7e42742568409004600b401784ab09d20344014912102ae120ca888cd92a0a15540a48d331a3e450c806908d0bf2355284ecd2b0b9a333a699c149265e166266cc01d078a120ca6c8d33078a00743df84ab09ea13a4a8884ad005a53642058409005e00a4890815709062524315932f04fa1554098943b0d12331c6708cbf1926427466c543b8e2a220484691372875544600e87bf095a00bc25580dd05cd450e2cc8669231a11fa3dfc157003a450c3df95112a2714ac257850d297954468a187bf2a1752f40ab950b0fc9543e2aa9017829216623dfd14302ae0f1400e87be90e70a2c52e47bfa02e3b6c6a2868709061344047931d10e61efc74a8b6ca8ff1c1c30586eea2870f1400e914328fd543644091372a19450ea6c9142aa1b50545e3550785160a2453d54fd809e03ec057547f803a0f14a6c81572a1a51faa7ac5d91a21536669585cf14ad4f7e9ef8156a8ff0f1400e8edb1a8947be37486e523dd4bc605484d0a24f449c1e3501789d21f9425784092a15254606e92f0878b00741e284ad0812055c24190170d0e1c54a2589510de64df2a19c6f3051654229beccd10b9a34b280bc01d078a405c0ab5109989217346345017895a10242aa8131005e00a401195050ae6102c25584f509d2448438a901728961a2466893870de6536431550178812102c24189510de21bcc37a86f90dde351c1ac8949179d227e66485cd1a490f1644f8157003a0f1480b91092287120c8065109a286442299ac6f32865450e9be86f3228544263438483266a44242fb912128fe1b94374852b095e13d4a7a8db10cc553d6379925715b951fe24186f312a150ce37b8d08a66b2dbc94bc28b252e450e37b8d12a02f17dc3438a590de6495c4ee489f803a0f1480b81572a1a00741e2901702ae450c76d84830e2a34945b3868b0fba512c424889ea2873b6c6a3501782ae405c99a91431a8e1bcc9bec483297a13a4257840912a14cd638f848314a2292c52c91fd14a635742ec8a42a63f182c38391ee92a31c7c2a785550ae604c43858951111d47be15a8662a02f1c7c89084831b6247bc37286e90a5612bc06e84f51ae2198c6928d471a16405c6a051ef8e3e153c2aa94f50ae604c46a3895126f918463858555111e04c4a3f43c5878a00742fb8687090618448464cdb8d0e469a308c5f70d0e173c69686f324ae2b521e2c01d2242055c1e284ab095a00b48f7840b0812008c66d81ed0c22153c2c78d47270e4cd266dd1ef09ea13a424189490c5609f42a785550ae604c498f868919b654228f7c5cf0baa33021e2c1ed02ae47bca1983c4913f146c44f54d18de65422a19c4830e3e173c6968d2523fa2bac69351efa3de3b6c6a3943328e94cd638a86f31942534499051ef8b9e349476dc4c5095e03746b84ecf910234e689b928706d107e686c870a803b055c72281f9003a34e4a0391fd0906328e38a8ccf0d12328a69cc1570a5239142e1936b092a126400e81f91a7224ec9e64d399a72120c8fe87151d9d328e99a8ca29a7314a472285c326d6125424c91ef0a52155438f813123fa120c5b68b411db6328a5a0c28515c100760fc81570a52170c72284831a722d0424c8495003a14a4a7ac5550262153c2b9871f23fa53d4447870b29ef1bcca2254f5a3fa1f34435836b29ba13045b4828515b953765b7949b850a2b8a8f7d4ef27992d060ab8e450a52120c8fe93590de6526c8f793590e3e2d02a4dc6f30e3e14a42ea8ccb098247be436889120d934e638a8d3902ae14a4a254f79a642220436991ee9a73055c2948e450b8634e49b581f923fa1554098854f0ae63de4a4d54d98e1609f4419549b8d162dbc379870b111e1f341b38b6916661b7434a8cfd16a93de60ab8e451ef134e60ab81f90e2a34e429491fd29f23ff499094458dea353269cc68902ae14a424191fd19b633446658d3920db53e43854d399a72223a66dc6f30dea336a0fcc157288a07e47228a5683f3055c8369445293635145b681f918f152e6882865c83f30a2ca5c87f503f247dc57041f9851607dc0fc836b0fa21ef4a168ae0a937055c836944529362db414586870a521c54a6bc881296f44dca5b549b9a8a5116a2281570a52120ca4d854ea9a715ec5aa549b8ae6526aa5cc5292971526e3889471911e21ac98e544582ae391483694450a52170ca38936b16ce3284a4d94d18af6342aa4dd49b29930a1456d549b8a52351c37994c90e1551c6a4d852928e2153a76fcedf0c4151c69c185f70e3e15cca6889f1051651c447954d193d60a2ca4754c9911e52e63e694b7a50e0daaa4dd3830bee1c7c2ea8b3f05164e2c2b9948fa1b651c63699476a88b41b40ab85290e2a5114a25c881112253e438854458d0e50ce3458b66a84b) (ReplayFast.packedGroup 6 0x4dae385888f111a21ac865931d22ba120c2eb85c4a6bf4eec9b59508a273076465191392b0141b637c834706ca1f5444c906ca65b0a2ca6b5177852a0ed47d650d98d0e4362860c6690b312dc63858495111a3b14865935e94bb0b746a2934919f256746a98d4f16da2dc41458359178e430452e4b7196da0a2c6a78cf916e2551c4384b7198f23ddc6a785f716da354cace8cf92692076499683c7224e2f1c1e483e300422dc42e88ccf1cee009c24a85c71d8a175c27b84fb22ee47bca1c4b7196da2dc46a755178dda545aacfc7b90fe95676347868716f5566e1e183a8a65b0a2c55583470dfe45243e5873d0bae146c9a84a2f8d1e0a2c33c8a2f265956668f68500ab2f147c2a1559581ea140aac9c28b265956462468edf8ff61d5a5b1c0f5061e43822a1c6f916c514f62a1853d0a7e3b7a310c6210a820daa86cc70b21b25042ac7c5850aee26faac6c41d0832323a6adcd5b19f5477637e85210bb247748a5527b9a5a49ec5b74f7780563dda93dc5f70e2a2f24689828b068e1484382927b1475562e55b85cd15a95626054820eaaff076424c957f06bd055612e8154ab0f0cc45615147868e451aac2c1c7041145de33b91770e55435e142833121ad452678c914914752c9e34a8b268cef17dc33b4ebf85163afc17d558385125062ac0c1570b89545e0ec951726a11d1638a8744aaff051c054820ca83328eca0c9410aafb0a2ca4bd497282155ee0cd81a1041153ae27a897b095d142e28594eaa80b0764a0242f990be0be283fc40708913a6620a908120fe12d474c41558412082c0278154aaf3036c28c5577825205e2abac5d912a955ce27984aa8b431684575557189061322ab7d17b101555b642485b0aad71c5c38a8cc4a25354c42e34ca3a71a0f1a16ed12905ba328aab4c87511621c929a4c7130e2a358216ec1d926920b7437685c7098a559e27984a8aacb1bdc387912caac7105489655618b0a22d2aafc72d0ffa108aaadd14f1ffa2f226b8c57719712ea66f5955a96032ea4348868916012ea65d4868b15e90b7689382dd1ae15576104820d01f202caaadccb10b9a33b2aacc6d127e94e762ff939c9a7b1c5469e532da65a1f54a928364aaaf555c344868b167d555e666869116d55556658868919ed554e6688415195155462c0858513552ece37c86f51765553e3028292aa9b014c106554b8b06329aaa4c3470df20de2aa3c5cb1a5555165a582851585550e19883f2aa8334ac28f8cf8aa7f2ebc2c08ba0aa7b172c6345129a2524d240ec91392a7717bca9cc4ed092a13223c9c5cb0f25009e01382dd01bd4aaea9d92ab2a7154ee6718cf90af63252a9ccca70aea3442a8dcf0d1faa382c8008f6f203a409a894d51b0bce44a40ab925eaa6f1bcc37c86f5179d44a62f39128aa6b05dc1cf4d91805e008c3018d90a253546c0ab9128aa67543c2a7553189e617baa97d527078e54b61158208aa570d7c1e34f7783aa449a1b0c3610afe161c64d4361935615ec4df435f86be0d8401848c59eee41bc7ef8e1b04322312a94c70b0df21bdc5cb55278412083407c825ca65b226499655258db21b4c99054fba9f6133aa91c31705cd54862e68b3eaa3f1bdc37c8bb4aa3b04fc8be824aaa37328ca8cc5291c8a0764a8bc5c709e644e42f75515aa2a1a243458b46aa2b2df43488cdeaa2717e434a867699bb3374344868b168933765bd869119b954460a4944b8b1e155aa19c51b0dbe50826aec4871ab94df637b857b2641328e6518d531aa22dbc34587152866512c8fe937d1a9a220437a8e46aa170a141b254ed8dfa3442a1dc5d9298d328e6518d2916ba1a2c69586f323fa1c34693888f0bf21a544358676994750cca2587132876328c59f8b6d0d1217348d34ca38d16328c24394ed199d16868ef94750b422232a76c6f3090e1c4c8fe8ccb0e1a223c44688750b43432c2d0928e994753b484e91fd194553b68fe868b29da332c2e69474a9db1a2c3898d5d0982176443788870b9a32e2a25c4c90a2244a6a779128a877353c4b58b6b225233342e6869128e944a626491290d8645aa894c4c9099e1b0c05486270c5a1ba4371912903aa4bb2a19c1fb09e6363c2f6913981b208e489c5421a9da15529efcbbd0b9a2e9a9e6c1c70b691eee2908ec685f31eec3fb83f7047a083c04782f89d7f3afc3dd4d3d8e261c5c69e536b826208f4104532f850a28ea8a7c6f92641450e09a836aa1071bdc9904f799ef21b3436c941c9db7477c767d0db111e1b74a1042d18da6525a0fdc01d1a9e3b3c0fd82d1095a102400e81571a52350c66687170d1a1734a254ecf83f60b4400e81571d9e353a71dd0832126114471d4ecf895a102c315827d081215542a78d1f826215cc66cc8330e210b460ab81fb1a3e3b3c66c801d1a5229542e782d09d9f347c0ab81fb2a26542a68fccd9003a055c0fd8d1f1aa2353c6948a550b9e3b3a68fcd511a9e347c767cb6b1a861a3ca3a4d1f9a3e15cc687857f139634ce0a485569a3f1c7c37984831a52343c68f8d330e1604c4047888f041a212c0e385b69a671bcc5b58d430e160a2c44787b905f533660fd93df1db507ee00e81571c8a336429485c3038e07ec6a78e450a5235446668d4314aa1c4c34685d5289507ee29485550a9e04c42b981fb1a653556148828f006120ee362830683f7))))) (q (q (q (ReplayFast.packedGroup 6 0x390c7fb90ab01ea4b3a5bccb1716fe2df45bc83491a7537c635b935695d32ba46f85071a16641c439190aeab5f0d7401850038d6a1b2a64fc3d307b22a32641c327057530c6a7a8c9e8e57179c2e381d30bde13ec27686ca8e4b1c9439586fb18620f346414f0380ba3c0a5f0cfd71c1a400c78788931ee12e7e5f083d9173d5696800904b208e3f547d5903d20aa414426c80f5011a5692ad6c31301de4b3a1dfc3bf2b5a2cc41a48be0ab5b0d245ef54ed8de653b2ad5c8b925ee0f3480d55a98bce2b642f755a78d1230da1dfcc7923be22e444787e1077e2f7e5ef869517b9406e80d8c249f7730d434a8c3094bb42c47dd901f2142425c7f98e3f214e138431a82c301da2972ad2c6350f414786a7a8d2a95d30b241618ddc95b3074c128820893272bbc5658ae915b2264c09c86f523c1568e70790052b2f0b1c7ec55938a4217648aa557fa18600c40a28550aadb16045f554459aa6511467d555b97fe33841a49476aa974e9c61c5519815a1332a8bce0b1b4a3a3a5f4c6ed07412f9e5f485d917cd2e1e1e683d3170d524663c8c590b0230faa22c581195150d6813900107e23dbaa11c3cd0771507e67185d919d94fe64e285d9137d37c67e18f9b1be12e461e983cd17211f6e3ed88b2a613048409186eea52f034406d825ca4f70d741d052258106094c042517784a64fe2486c22b07d5229e49e829b1246457c486487b8b224aac43d8e41114e3a8a8afd1d7079a30b289cc349068e2e22597c601165d42fe1f483cd1231420ea0991dea0db0a948974fada8ee354a7bbcc3f18d231d463085d9086240fa78bcbdb23ae1f5444c870d23be1bd46424f1595c20a946a54edb8b9a297a73bc6f715a536e629885c299d70ed4a9a4c978e1a477ca224b518aee508a598d225298d2cbe35b862693774d44762852f095126be1fa8b20933b26bcaa5899c935b26ec2c08585135926ee64b85871375265e59785770b0a265a597cb490afe26524e1c9c30b0215dc59849c3969215ec59749bd8a3e172c17c49af99d626f42be8c98933b26bc2ba89c28af32d445ac85791339366e78b8d9b08aa3c5269cc5f72869346e1458eda96e307642e34a738dca153a52ec4550e5d21ce37d8d1a8cf7120c33d4699819e03341f646758bee19d2339c1611e191886383865a8c231c4c38a8d028b3f0f4c1f941bf883a06fa282c28b14e50f168f6850485f355b43ee42dd903620a20dfc4191925009e16e82f91a8a009c0df8d0b0af615fc34c41bf8b3e009e17c82dd1a8a009c0df86ed068a0d645e086f90c2106fe16e82f91a8a351c37980272a323494685870b0bb21bcc447888d21960f140df914a878b432c6a18b670d1621aca898d41107e212c37987150a4217642db856d2296531c339888306e236c4a488bc0804f0f1417c82dd12c635146798d470ba2172c3798cc91a4a076401386ed068a171cabf941f138d009e17c82dd078a33cc2e58d2503b217446648d471a8a3ddc89380211cee18840ec83c707921bcc1f18b71004d1d262eb87488c430be416e83c519e6172c89c8d24878b0f142b982f905ba350c38a8b670d16351431086ed068a441c09894e30aa233ca310c2f905ba350c38a8b670d161884a8c8d251a8e342c2ec93088f6f271c2bf8d0a8d333284a8889c68c430f142cfc2f905ba14f66a28537a9c633ca1e2c2f905ba350c38a8b670d1635148418d0a85f30be43768359078a353c5b58bc5051641b417c83c516d61a3c1ac8bc519ee354438988732a2e289a1e2c2f90dda14dca7c83c505f20d6416e8db90bee1a1c38a87b72ab614f457d8b5d16de2c8c2a183d30b4a457c34c453d851645dc93d43c585f21bb429b868716da0d142fb828b1a7222cc1ac8bc70e2a0f146a986ff1b7234ac2aa813106d21f2c39e8c790b3e3c6229bcfad14ba0be41ac8db90a6e356c379853d2b4e0a2c2e58b4a8a7b1bcc2fb86870a7a42fa29bc6870c422d2c57d8b5d0df2147c29b46218d0e1c543108873175d3eb652e82f906b236e42fb8715252e0a2c7d6879526bf2ebc2e58bbca52f2d2c57d959716b93eb634387152ab536e6a8b82f890bf173466642f985f22dac145868f10be353a168c2d10c390be617c86870bee36e4379925714ea0be46dc86f305163eb28bbc6f31f5b1a1c76d4db985f21a1c2fb8db916aa1bdc92b8a749b734a5c17c4a2f8c1236e217cca2f2a3234ac68885211aa6179ca7a90e7199e007417c857324be329c2be8d3313990be651795191a56354ca7a85e705ba2db41458c790d0e2b8414a83311f5a3eec8bb81b505f14c2629088a114be213c1e493090b6128be5178b6b05161a3c52e885f9aa21bcc76d46218d0e1c541458881226e217c3104a2f94ba4d7cac98a2f0d0e17dcad14a2f8d0e1c5467d8b6f1ab6220489b885f145d564e52e868726be5694ac955a799da2d74145853cab4b1a1c2fb86f324ae00a4561853d1ff952463839490ab272dbc6ad9592a6bf17dc3438a5d03b20f1c1e4935f2266568e379925726d72b0c2bb8acca26744cc67d535fa6be1bcc9b5535f96de31ec689828b0dee4d7aa48c83f219614842ec856d2296056ca4855a183b20f1aac0c5d916a9535e2e5851f2873176499e54118afe273a17cc2f928214cb6347932ca67b223c446884b21964cf42d853bb81e61d82456c6f31159) (q (ReplayFast.packedGroup 6 0xd0e06e834299d32ea467454ff8c021b143134ce98cca33a2a55c0cd2af133a66749514a92b08bc0bb4907927a248c49d829b07d20f4c483518981b24622a1ac6911ff90d0e0688342a6d301047a6531184da0baa4c9ce0b1faa40041638992a5bf3a3c8259033278a12fc64952cf845e04940ba51ff846207aa855c02b262141ce7508e3f210e38cc853479399f234ac6f58792a0df2fac2c08c0299d3555c7fe8d4f184e55046678d4b1a560d2467450098c0218aa7efc0dd05c91fbe56182a519e91a8e35187f10fdd3eee0b3800f10b13ece08781669e9313142534deb99f2333c20a8ca699d3121c6744dd386420bb25a0cb4116d9372eaab8ffc99bb1f3441a91d71812307c5f891ff17fd322620484a6964f1b948618063074923861d292df0741028e05192071dce18ac31686e90c0618142aa8149029a051436283b5006201944704aeba18654ca557c5292a6524c65ae931b1695028e95580a315d653fc498859115d653fc35b86c50d86080410291fd1dce2abc70593c520020c0c7d582c915592abe16d80a71dce0ed41d6957b02fe0db41ac830305ae18ac59386e90c0604bc018893d12720a6c49b49318d86028c57582db23fa337431586030c0a16440538ee7126224ec018830127de32249e28ae9155d32261da81412b6924c605380ad05de3b9c4988e0b1ede412c9e2805901d632241018f490d8a1adc9f7808b0426400482a8ae9061e136c8704c899ede322470549319dce0ed41d68dcb02620504018910d126252544dd8deb2029372ead981c100c600c266ec0a306062baa49bc695126d32260e28ed1031a26aa5afce0b20020b1c7ea4aebab4a009a462cb610d2a2d7a439cdd310e514ce1d081a907510f5619282ba860b080410181c481474aac90380a282ab0ca435a40a3a3fa0c14ad294ef02aa41bc773862b0c5a1ba430283d5014602a461884950062075c2e18c890dd2075c2e186eb0b22454c2f780d9045a08dc15d812f2a3605041da43d58a661ba477381ed1b9657142e085c3013a120c9c484a90cfe08040e980dd09d20d0c1f582bb19ba164405d955718ee31e45758c74817750d41da92cf02fe02ec1ea88c51f65372e2eb8dcb2ace171c3628cdd96ee071c1df86c319b9372e27b844299bb3b9cad58dca99130d0c06c85ee8a6753747d6426f87d20f3458691df111e1f341f483cd17ee5514a3b86910ba254920aaccdd2b62014413e95a520de0c148fe82930c0a189c0aa8f1718f105561378051052609ac01580a31dce1b0c2649389095e440c06e80db09a613d41a183eb03d60554955853297cf1bfc9b4453382fe1644299906b20123f7c830907320ce569c70d4a8f8aca4f82299c3cd0a661c8c5f390ab1c86116c8454533951e3eec858426f80a20a4c137802b04fa1b0c26484af01b607ac299823d1a7a356ca228c891aa62d6c388888f11321fe4a554bd198720f2c5e84533841214cc09894450de254246a94cddab620144ad283050166033413e8293005607acaae951502622ea469e836b0faa226439091df19b95456a229514ab832a8c1428b22ab6b56d41da55b18c561814ad2830505d554566ad8d3d16de54547f88d3eab4b1804903862aaab70f341fa555387a62e227abd35704da3d5a837c3051b212e3e24c84c896030f4c1e68b01171e2bac5c64eb5894a4d5a644cc89165a322c75a8c84951f41bc71f9097210e407c58883cd08a20cc454754aba3ee21d43458aeca5af3e3c83783f1203d30c636184c894bb34b467d955311750c1695595c10c021814ae180a7015a0c14ae3872ba9de00c2182c0ad175257043008d3d2b8612b437491fd1dce184c52e827d0c4a0c147df85910e56556c82990212112428c7209099215e0ed41fe84dd1ec203b40bf92fd295630c425c8eb29f7f4b5ca2e86ca94bb570cae086010c0a1b8c37591fd015a12b405380a11dce0c049f782ed27a2036406e830906460c8401885ed0a32110c2c88fbf14ba0eb4ad895a4ab93409c828872320a9571e29881d72b8a56feab385c69f5b56fc7d6555b97523eb4aad8d52ab8b17042e184a903ae4432ae1c6032b830c0c31555bf869230a2adec1d30b85569e07a863525f9556e3698d3d2ab64c841a495a697bf56f438848b98e2222e444787cd23ae2f7aadec88f0f9a45429fdd57f028a07540978209034654ba470c29b15d22382908c6f327f64d3211dc1d107c609440b8823a973f1c1c5bc86ee97232e445cf4b83879a2e0a8a8d1d717b5435e01b807297cf30fc1e68be69b972b8419890d71b962fba86bc3cd2a863e6e8a883bc97c74ca45f14c9f993e48445404ae995d237347cd8f929a7f33846458aef21ae34faaddc2852b730cc417a556daada5512adbc28523ad5516aa291d7180556be1d294a182521bba6e5c2851b9549ee06780cd07d53e7e5bc83a09f3b47dc5714dcb9f3e3e7422a8dcaa15b426ca5090ac9f7f49ec1d483b5024a55ea7abc6ad05c93c9e9ba8b0c96232c4445c4b7986b656ba5adcb5316f214745ad4b279f7e408c7218f571e4e00e407682c9244d2c465938d8316212dee11b81c296232c4434a8b1296ef2dbcadb8b272b562dec34a8b76964f2c9c59455b791722db2adac3ad2b6705bc0e055b1844a409a967c3b5075a05fc1b692cf0e463ecc70d900901da2312967cfbf2046) (ReplayFast.packedGroup 6 0xb4c1d6835903da189436186b7192e223c41a892d1aaa066c22380d10b5a24e452e8da5a0e62d6c3918e9720d638cc70d4939a046390c7fb8ea512670b1c6d2419b881a13f437291770752066c107492d80c224f414d893920e63e74499848712593a9e0f6887b8d8a1b2487986270c06111443d4ddb8f2e0c1a6e5c3ef07da08ac10549378c0a18aa483c29b120e24dc49c4d8daae6055a6aac03103aa54aa69fc3070c560cfc302860105d9313e6aa83590c560b5c9f786e90dc6313c01881d519d305049294c4f86b2051c02a81b7034a566c1034c1f9f7a39041628ff496830c1c19f82ec9537180ca2740bba3fa02ea1dfc5cb0b9a310a05dcb4115362d0405d857301460efc49d8c4f0aae153c0a686e92656430a1dfc573077e307c2ab4a9b9aa6353454d86f50f850efea4891df111e22643e687e10ff20efcab64c4fa55602ea60fc14906c12d0605d80270c0215cc315920500a62c462ab92aa91733a9c6dd94891b190efe8ad83492ab622e41df48c58862348a2d0c8bb164102ee2d080bb1aa6009c46249af8e321c5461b40bb814618043138ddb0c0218ac05d85a1014648140a69355041e08f45718b6f1a7e1c4444c87f923ee31ea462c711111e1f3454d47e58e2e1c6460f47938a5615522d0d1fd0b4116ee60a85cd17ed168605d80a30f26168426784d1098a1f94a7d85292a1d16863c9802716821e4c01380bb155e16ec2d09109135d16ee4628b228b4316841e685ba8b43555c6128c150b42308a462cb0d079a21fc46295211b9526be7fe86910d16313a3c9c0a30c02513c3c986010176028c3158eed0c0218ac31381ed0d861adc9ab9205029a4d54026820d041e155c7a48d8f07864a5c0dd8b1102fe47848268e0d1c663a423c9c6010146513c9a686010176028c3c9862b135e33a4776caaf1d473d5c7a4826d1fbd33a6300862b0c4e22643fc86b726ae4fbc902814d26aa1554106820f0aae3d2437286ed078608f4a2c83a923ee50ac54249af8c02189c31580bb01461adc9ab9205271205349aa820d041e155c7a48d8f252e06ec7bb4793a69a22643fc888f109618043158b23135e48140a68792935f180431586270d6e4d5c9f79205090605349aa8555041a083c2ab8f490dca1bb40e383c3047a51641d489af0b6e2d523c9c88f0fc208340e38f26817702ec6a980bb0f26009c5a0cb4118f2457c6134be3879a550a5bbccf90ba2333a3c9c793256d22e60e3813111711e4e0518ddb0f252d6e84590608f271e4ca1a90088f271e4c05d80a3201209f410681c7274e309a588d025206a1c8c81c47938c0202ec05186b726ae1e4ca1a862a8f27120c10681c703b21e4a498d4570d9517b667d85d119a10bce2f68d8f04df08e41e340bba3fa02ec13782f3004e53fc0518be3126102ee8fe82f3004e09bca7f80a30176175c5f18b1081772d6c13780bb26ca170205dc2f3004e09bca7f80a317c60bcc0138b5b1b7253bc13780bb0c5a45ac13e84b1269a22643fc888f0f9a028c58893dd0c4e134437486e30a2a4bb42d680530b222c347518e411dda556c0c68219067502ee2628b5b04de0bcca7f80a3017655025adc26f05e653fc0518b5b099e2dda5f1c59120423a8c17893111f792dde13782f3004e53fc0518b7701b2036ca55900296ef18b431390ab0c0a07acaa6829296b7131425684af160314349db4a9b97c630a2498c02716b522e611e820684df24c4137475987a60f3457845bb90fe401c80d43bf879a0eea137c71104de1994179802718f62dbc54d823d160233a4051820b03a62ddc2dd952484df2c04179802719d2199405183bf2b56175c2e086e9004e56ac38888990ff218ac13e826f22190efe3328b010d6e0bcc0138ce90d8653fc05183bf041608342e2825f222a48042eb915320aa382c747904b2002411c81388b9062a00e407682c90eb10efe388888f0f9a009c0e383bf0bae1704374947922a13e76852872320d12c06179802719d21c4433294ff01461314a8a80bb18f62dbc54d823d041e04c4a6e8cd8953722643fc8f9c8177037401380db07d613d4ab380bb0416083412f92012b9102ee013956709ea037406d83eb153656ac6dc84e9090602ec13e8b01221b083c0988cd8960309f438888990ff209be11e826e8177037438888990ff2009c31586eb0dc6181488682bb017608f40ff929707ea015458081b7074102ee0f6820f0096051c2cd80ba97bf082c900820c9537009cae08bde85e74adc17989318146376a179cdf10e2222643fc888f0fc2028c1798f491262402454d943580a648125f1d4dd23ad2a6e107820d047a071c0ec8be326522c5c8fb8a9aa7bb475c582493185e63d2438888990ff2223c3e68601014607b4361862b04fa4814026826d00a6083c106823d044e363c0ec82e5019e09740bf91510b2241cc137d3dd04dd0bce2418711111e20d435584a309e629745d486010e2222643fc888f01461c4c315920500a6083c106823d038e1644a1a893107ea0fdc43a82f31d4a1c8c75049af95f20f4c4d74931911e212c498543597522c8ca1a8c48aa8312a4a8dc6030c4d422e84387232115526e36484cc96ef009c105820f023e04c40f585c10bae56ac5bb949b19b153fea7f80272a35549601385c10dd218ac13e8fac9b73075c6dc551b862e0ba2a8ac4c50951))) (q (ReplayFast.packedGroup 6 0x1dbe01b876e92ab088c944494187f6113c49ac541084122966c393051149249e07e84e9098e02c401184a68c7b0a9431e491981da01d2484c6f71ddd23b678790b51c1922fe2728263164d20e634084a88bbf1aec23f429b827a505206bc149279d035638c83490e79034e3e68719069250cc39e405791da25c406b86c5053624d406b866b12c620e448489670dea1c34447885d124e17d46c680d301aa537c479896b12821444898805712b224644ba957516610356033806105860b1470040579212259c06982a30dea1c3444c87f9111a432c493829b117e25d41f4869d229618d44aa85df07e6019c0308057066a0b1c42c92311c59034e14d893501ae19ac4b188391212259c37a870d112a219c2fa86391b9624244b38839124e0a6c49a80d70cd6258c37a870d112a219c2fa8639123218ec27288990ff2223486580d501a60194031806107e60fd419a8ddb12ea0fac8a58ddf1e023f742b2889a9bb71b0c06b49199b9624641e689749b9725d434a82db12d536961a783cb06f1363614d893501ae19ac4b188391212259c37a870d111e249c349890112d625d41f483cd05b62462480c86b0ced20e64848967053624d406b866b12c617d437a89010d1e20e206bc90912ce1bd4386888d219625d414d893501ae0354033806312aa36344b193710c0225ac35a8695251e3ca42b2909e9b1b24244b385f5053624d437a806700c211fc28889410d1a495a69fc88f106a44aa484c06700ca0a6c49a86690cba1a4c4ba83e9079234fc48483d3124d34fe033806500c61c1c0ab86eb07511986330862a9a6f195464148c3807a230a580c18116011d0e05684ce8ceb1a1c33a46778d0e19da3a0c7410e8533763439436807f039c01f47e58e261f924d7c713135d315e08e8f20989f0c548c14bdf80ba530a5e8c05b23412d7e10b92fe96b7016ca704b278c6a46c41534b01842a3eca575c45b007601ca44dc1871eea1154888889b002e001497d4a5d81164f824d6c5cd110126760258080932704f48ec493d8ba2558a49dc6f7268d24e618e93c892673b84331492d9ec23902491c3890ddd229e07b80b2877f0efc62385d118ad21ce3c3874c8cbf1bcc43941578e0e197a090c35f124502eea9f8bc6814747f405180bb02ae34fc13e88a70176028c0ab8d3f051e04841488aea83370aec1cf4157824202ec0cd815706b2241c316862704fa0a443748603124615542a7893d127604c42b994d09247430c9fd8030920f1814147862882af066c05d82db0146055c316862705220a3c3018d5505a6372a0cdc12101760b6c05186c5060e4fbc16b829103360ed448383590b322c9c2a7490781760b6c0ab80a301760484362830705220b6c9f782d70336430c43dc5990a9d066e0a485570aaa083c0d186e50dda430c0dd83a502af241c49e4121a3fa02ec05181570336048469f8933051e21ec49c41218176028c4918ddb12660bfc580851504ba0744115820d078e04849d6419b82ae02ec051819b1a7e0a3c499892d12730bb406793da925b055c0cd86010c4e028c05d8d3f04fa229c1488933252e0a3c35b9357125a3ad401892611b7124b649984a7005a4eb41068797844e07aa0cdc1570176028c16d8ddb05220a3c04282ff27de0b4c49987970336076410693ad005a571a0cdc3b51b1a066c4964933841e082c08f93ac8f2f4a5c90b900283372ea42cd83b50d861e5c0cd492d8b3651144c947978b360ed43cb89ad2aa251d43448cb08f2f411c7478b5f206612ec55b419b933a4b7a0abc0a30176066c49d879702ae34fc43d828f05220bb406e84cf09a21b0c3138603144a00c40eb8141041921ee300944e8f2f066c0bf80bb05de028c0f68797060e4fbc13689330b224aac496887b1272297243dc27d038e552c05180bb2556164449d82d5256e34dc35b935710f637ac5ad487b89e6363c43d49338176028c3cb830705224fbc0cd817f05de07b42c892ab125a07641e18d530bce31e48f0901f1fe63a8496b8933244a38fa43dd17704151e5e0bf80bb05de028c0f6887b0f2d2a6e5e88c8a833705fc05d82ef0146066c0ab8d3f05220a3c54d93ef099e13442748591255624b4a2786030c0228949e89344960354643658b010d02494254dc19b0146518a395c50d285d055e0bf80bb05de028c16d85912556313c148828f02ae4fbc4968a9b0e5524b60f6820d04162f7c88a8b5f2a2d1cae0ea872a82af1b2449681572a31313e05d89230c59055e0ab8d8f17bd248e36194bc833702ec051819b1a7e0a3c49192b714bb4f0417680cf01ba0c8c6274923814602ec0cd8d3f051e05fc0f6892312734aac2c8827d05de4fbc9e082ed019e036406e832106461b0c2d685ef1f5a369449c4923a556164405180bb033634fc147829104fa0b5436193c10d6e248c7478a5d2001248e9ab8483255616440bf81ed17be071c69b8d8f19ba3ad40eb803100c224f44918da5217d337664b888f10961f849558ba919ba3c5c9ba94770dbe16d460a4c4f8a321b2a0cdc0a30b224aac0cd8e8f125a40048298a5d81ce07b436186b7209640cc82a84db008212fc1e28f4c925b1b14829419b8176028c1d68bdf06b207549f783c30336189c37186030752018c627419b814602ec5ef82ef02fe0b6c2c892ab1bb60a4414781d91b1a179c75383c327de) (q (ReplayFast.packedGroup 6 0xb6c0fd84f325f5579e80a95e5870a39529d5cfff076e0f0c72593a3039e46449d58e6302fe41cc0f685eb1c99578e1b695e187de392aaefc211043256d696d8e62a7bb0ac48b3918f00064f72ad9c2c3058e39947278d6d0c8a46b472f46458c6a139407a8e652bae35b472a8645249e398472695a508a620ac8da843708721004ad985591cba56d473155dd8c6a13948da87a9086e006415355db9cc257660de8e54abaf03d418982c708aa3b22aeac4511cb1574e35c8e64aba3135c4ba8e5eab9f16f489055cd8d4212c433784a8ab973934085821721fe395a8bfc003002245faae4c22d2b8b13dc2f755c389aa57068828e5ca44739249d99222ab6b08f410a82131c92392c107895882ab055472b821d1b1e392a0aac4f30d020552ad9c013061e03d426b805f21e156c61648e4eab5f0fc472b539587f639620bdc17b26bb3954933c1a5035235b422b8e60a103021c755c1a51ca938e631a83fb09ca10ea642d35d0779093693383f1042e0932322c1bd224518fe322863e986702841074c2faa864e54a854bcf979e389422a9080979f11342288e38979b1c54ad74b9d8d1e1a345a34b91990a3aaa5c6cb9d18660f2c5e74b2d979a32041e58c2e960b2e741e983cd17191d663ac8af3160a0f6459647598eb22c0c1e58b1695372e4454d5553a18a2f328e5d55317320f645ed49ed8bea18ea4cac0eb239525f64be8135027227b24bec995027a25f2ad7c7170e32306a7b5cf6b1c093ba6ad78ee90976397aad7c4bf0966397293ec0ef24fa55e295dc4d7257556ae27c8d370caa00bc22455a7842a15740b555a589ae114c283559b821e2f42ac1c4db258155ee2738858a7ef038c9fb557989663c82960c0ef258155d61448ae0aae713e42244eed8d523bb2ab6d1a516b6558e00b8434947b3ebc7ec82c51c1d260e4c181391479319e633898c8b431a3c20c85a0aaa70f34aa94c679546090c4ee4c13837a41a25c1c3d317052eee6098bbb0796319aaa8ca6f1549553634882faaa9714842b555458d1a21d2a9fc1012a4b06f404355218516457a5a8c6f716a1547628e85770a8d44fe862913f21794036243900caa2f04d47bc4f2f9e5e3c62783cf69030e3c1aa8ac5210b6153363e68a3a9d5f5334757550f83e2092a91bc8a9246e073aa7fc289106720cc8ef54ef8e2a1a242ea8874a9c31a1cac154dd805a14bc84fc5c7213e17020fcc1f919b9282e38f8fc8940f282c2e785cb140d282e50585d3180153462b98556a9930b5ca61c03103c254aaa4ac5d51419217e42f8d28a9131814147862aa90b29542e78d28a9070d340998366a8b3068c1d1544f8b7a43f2a1bc68d05a105a6087816884cf098c1338364a86b1be43e18a3a805300a4a648b66a85f1b741b253fb901221028acd15912d5468634791a0a7e745cc6c353dd8e9601c29edc8090ff94f461108fb2a79f041418353b781de2baa9d6c1fb0b811d163438744a74f295c09e8cf8a68b160467949c18b0a27024a0c04512814cae9fc89cea62f0b6c1718296a6230a2484153059fb23c441ba902aa5ff0284183529986924a6297dc4090b7212ba976c3a1074a08d4ad7817682b3171c0ac85c0a3430a2c1684fc985120b4249cc4fb12713e8e24e8ec49f3313ec279930084df08cc1374dd99f32520c6ec4f999f320b1c1628fa29f333e641648fc89a371bcc3478d1a9eb7043c10a951c914f01244534b0f961e0a245364e7b9eb616040fc43b987b20d3c1dc4c85990a468473d52e18f8a0ce296fc11f0246170a96bc6a9260132160fa8e7a97d312642064bdd8dca2fa25cecc8517ba0f645ce4ec989ca3b22962c55d16014a260718074a4af085c079876a9b4b0c8c17647038e060a946d2524389d6111a912cfaf200a0b0c7ec4f2fa90a50aa73ec5d310e939be73781f303de39f2737ce6f03ea3cba757ceaf1cb5483694a8023010546c675681f11d6d3abe75c81f11d5d39ee73d81ef1cd546860f98f2ca3070a241428afca16b00e485a47c7807201ca126c24d0f3e1f1a8b5c02b029d454608b8166a2774c240a7511f84620f0c972511584e6192415d510d8bc204342ce81e4a17f190c37750b5859201c2852c03500e50eee1a783baa13f08cc0f1508b846e05ea839c1811ca941ae403875ea0d3040c9705025809a189c14c502384520972810c0f3049540561399003863e0ae27fbd527045208227efc12529293f76025911e9f5b03fc12e4f9d89e2100c2244f778026006414e4f7598f6296412189ce9ec7114c2804f4d89ce1a9a7a4c05b00ba0df2767c77b0e66148c7d942d19d9e1b3c1684ecf9d9e1c32794c13d0ba64052793c0ed241a01d2790c4d50a053c5e28e8577262e151a787d3f30d9e1b34426440b8dd2170c2e3840b2acd265e27984a68af3265c2bc4f0198420f645e04eed8c0e196a75ac4a50b813a9e43786769d4b17547f84d3f8aee34fc9a64e9780c654ac09280309c8718d48204dff861637fa700c6ff227621f26f5c2e105a6009a6efc227020e46a23b2c0590ec9376e13b82bc90e700dc08881ef01d60734439807284eb09d4224907f005e0e3415e4dcb8446156c7d94d8d89c6519a593c4d70aba519a4bac10300c208e49214971863e037a4b5c4dd080210d24b3c45d09764b1213dc2e905ca09ec342496384323d8a4acc125074d) (ReplayFast.packedGroup 6 0x9d613a8e4cabcf396c2b28e670c5e08441b6816b0f02204cb21843b00da004c00b8bd1062a579c72b562d81b2584eb0d82baabef393c164962ca3ab47549cace612766064c1148e4ca3ab4754b098e4ca3ab05fc06c81871c9239548ea95f71ca1475606d817f2c8e39940c38e492c92396c075821100b208d472b8315045e392c045880d236a47542cc844b272a10dab24c46d0b314756317863523aa396ab09d6471cca01641148227045a08ac7248e4b1cc6395cb098e512c9203b407786bb8d76394ab24c3150e46022c10880db0ed622ac3f885650d4a396c31791d4ac8f139cb228e63046e4ecaafbc38b2bed591627284db09c2396c72f8e5d2c83119c8825613830e393402d964101da03bc72996131cbd590e2b28438ac8308ac72b8315045a398c39184e7044e392c04582110ed61fc46c486a484eb09d4b1fc36d20291aee3638e5e84eb39946b680eb1cae036cb1d8e4f0592394c72a86bb1cce58f472d864f04e958f6108831509ca43742b28e630466392c9d1808b17a143765ad90dd0026362421d563b9cca35b407580d928b64f9472d862f0c92399c2729606ac7346cc725563786da0ae2b1ac64f1cc958ce72485651cc60ad4192823907d958c618683151ca6399c08484ef245158be0bf855d02ca398410a81bb1c99581e97e8e58a77b569441787809b3f135c22a8d9f2c024ef26cfc74b1012367a9dec45501de135c02f83192bf601cc0bf8fdf1c96022c9de862f0c9210dc73391b52bee0e5c72b8315043a2032afbc2b9005605e29dec31927d20afcb038e4ea47b13541fe848c9c3b0fec26b882b236a367e21b8d898c5e4fba6bfc30b0b2525d61928103064e393410a808312ea39640108e6307f60aec2b2862f1c3a05aa193ce652bee396c6c48e67064e164e35d8e52864f36247338d9f1cc20c9c26b86b91cbd0c9e72c83271ca2362473391150b26519c6bf88111c9245e491e819f06da4ef4b178e4eabef11c4afb562f84c60ab4161962dac22394aafbc0ff2bed58ae19484f901bd58a6110805b06ea05b440691c90f520054159416d801e00440b656279c920e5c72b5625872e05f4a50c1272941588e2f78e62ac4339747ce8e5aac3f05fc0c381751c9157be2b295eeac3b579485d961b8c923992878c4d921e1586611c85eeac2f19bc1765615820616b472782c31ca6584e3638e649f7720ac413877b1f754e6e238864f2736110ab08c6bb1cc9583e030810101bd5726726806302fe016403480e11cc207141c583871ca2395c188821710b2000c9604f659cc63d942ac839b1cc148ce1db81ed03c53d96731935d1012018c0bf80e1086a004c0048e5500e60e2c1c3874f1ca23d9472b4f9f842e0c3442c406380c60e6cae481a1834239521cdc1a91ca9018e0d3806282e30c2c9198e5280fb13bc2f74063833e018c72f81711cae0e4c1cd807d1cb613946f783291ccd01f620390ea80c7069403184d709aa136c72d8e5d1cce100c7ce910500fa1c1c32a807b1f3d572626981c5071e0e0c1c38e5702e2397c73284d709b6396c733864720fd3a7e1bf84d709b2396cae48e6282e339340b881090206394c6b681c507e20e2c72882c7154505c60b880631d5607141c783831d3e396c203960da52a582e2348e649d3f134c2728e9f1ccd582620190ea80fb134c26b84d909b6396c7318e670806110403e90feac0f0b14b02ce5507163942b00c03b1cb157fe72a838b1c911a5eaf68696abeb084410a82131c92392c0d3812502ed1a5e34b95f51ca51a5e079840109aa018408093b52bfe398cb008697042e08541098e571c92392c0d38e6121fe3d8c733882b236a10dc31a9399072e394234bce5901e6100426a8697086e46d441595788d2f4ed434b8e6108f254fc72a469781e6100402f84d5011a3d8c41488271036216424686972c071aec7335601abfe398c9da8e59020203cc26a8d7b231a398400f8f63105646d459392091c9157fe9da80f309aa140441591b512d615942ac8e491cc2069c6bd55f589aa03cc02f808d222a57d4731821921e157d6afa8215042639247258eab1fbd57f6aec9122abeb445402f808d09aa03cc3b1881b10b2209cafe95d92be957f607995a51cc157d623c80871cb2033406892dd1b6d402e952862f0c9e402a88ac30906160c3c72891151ccd57ce72481a71cc157be0be8e48aba3136c73350f9a1f20084927d23f010543e606890f9247f11c473250f9805e11026f7c4e32ba2398a6bfc3271ca20c2c07f805f1b3e398472c83fb1caa06dc92790f9010e393c019847704c60b0c72f84d701ea2c9c6bf88111c9645e4156836d06ea0fbc72b43279b12399c193864905760084af94d89a1fa39246c48e532bea37ba6c4d5f51cb2139491f8d9f1cc2519c408917901fe4494043918d1c9e00846c483190cd20aea6c4ce51062618d413182b306ea395c1158d889bdf03fc72c923f09ca367c0438e61089611dca338e5f236a03d46f7523fa47e1574af78e608b2757f42c9923f9c9243f6114923e8b2715742b28e611cc606e423c90fd26da164aafec0db09f6398c2ac85651cc239240dc847902ee007c9d055fb81de01d2afcc3b51ca957de04395f5836e3952af9d0f91ca957c607a8506abdf367c73255ed889a3962af5c0f51032209c27284550a0d57a61c58e54a5f7)))) (q (q (ReplayFast.packedGroup 6 0x48fc72682751ca201741088311002a392411b90f11cc510e622080230101005613a8e5100ba47ec72f876101820844188880d0f52251472d83750566005421c8bd11bf3062473040c1a3f6397c3b089451cb609d472880db011a022c0608e5d1c96100c11782310466392472b8e632c52156c220846f1cc1164e91f8e4d23f6397c3b082751ca2164c0458003001e392c11782311c92395c0c38df925d5164e2c98e649aff20bc457459384ea39448ea8e671afe475473391fb1cbe1d8415582751ca2084491682c70b2547568fd8e5f0ec209d4728805d042247541899525901a1d3c9cacaeb1cb148fe8fd8e5f0ec20aac13a8e5104220c9c1148227045635b47248e4b2746395c045831106ea48b45e882c723aa43e67298d77ac0639923b0c0ef01e643e2155c62f128a396c1558d6d247e251472d80db088d0aae31789451cb647ec72f82751ca2017410882ab272a4e2472e808d276a1d82155c2751ca20c4415582a31cae58b4b1c8d76a72b549472c939523f6397c13a8e5100ba084401d8aeb2bce1d2c152877710b2022c0078e4b02ca08bc7245525928a396c9dec46d1cc925168fd8e5f04ea394402e8211128a392411a822f046e08a472b8e4b1cc63934188808b01e64ef46b6845521e14f5e0398009086d4ef64a28e49277a4f5c0d39524ac8f113495953d7a3f6397c4a28e49046e398c73084530ab2326a9ded1fb1cbe2514724822f1c96022c10882751ca201741148e4d01e608d472b8311046e398c22590f0928b47ec72f84d704ea394410889451cc24ef472680f327ae159473182390466395c72593a306220dd40458bd102fe061cb1dcd6d2a4a569e23c8e64aa4b033404353d7a3f6397c9de8e4d09ae03cc44d8d6d128a39840668e6508f2549472a53bda3f6397c26b82751ca20c9c113822d045635b47258e631cae03bc2b288aa928b47ec72f84d704ea39442ae89451c9a0c9c113822b1ada392c72b80ef115525168fd8e5f01e64ef44a251fba3f639924a2c18904ea3944ad3894527ad47eeb1d8d6d064e393413a8e510d8e394c18580f12c7635b423b80cd23f658f60bf8086a3f758ec6b6847704ea39448fd8e632c7a591c045800f1c9608bc1188e491cae592c1ba964ea3f747ec11b8e48a3f708cc72582391cae09d4728837523f6593e3be964eac7b138cb1e8e5aac9f395c13a8e512c7635b48d68e4f1b860b0cb245647ac7635b423b82751ca2017410880c92222593c72496471cc608e41198e5723f6392ab27c0cd210159360d28086ac8f58ec6b683271c9a09d4728964b274608c472b964717bd592eb1d8d6d0422059cb23c55b182739546098e60ac7709d4728805d04223994b1d8e57045608d411882392c5a39347248e4b2746398c075808b2c8e592c72d963d0d8e394c72c830b058e00ec8ca563d89ce137c733963d1cb9592eb1d8e570462392c04582391cc608d4724962d1cca09d4728821109c615947819648ac8f112c2348e591cb600ec6fc8d78ac773994b1d9648ac7b100c6da563bac7639241148e4d01d608bc725808b046e398c73282751ca20b1c13a8e510622017410886b9067a399cabd87c0ac773994b1d91d50d72399ab1dc2751ca23994b1d82c72c9158ee13a8e511cca08447c680ed2c9158e68c08078ac5b08ac11a8e4d030e3922af3d39504ea394402e8211232a022c725822f0462488c72b53d786ea395a8c8c0f101da43e672683271ad925161088235046208e472493a3128a398a6bbc22b046a08c472696391c911da6af4901484eb4054af487692c7e09d23b4ce49019a0c9c7268e652c7a1da24bad5e51cad1da680a836d2c76399c72480cd01b235dc72d89750c5e0aec010802f0ed2020a6bbc0d921f2313e32782ba84eb58ec7338e4904ea084406c8d6d23aa313c07595e71cc235dc9eb91110ea201e403884570072399472d945b1c9d313e726822b1cae08b473182271c96036413982bb057258b4317836d1cce46443bf8855189d579eaf38e672c7709ccb1655e79ada061cb2295e7007258ec72755e7830e09d4b1f80eb0422579c038800f27d5579e8ea805904ea0844075963f244e465472583150462395a6bbcd6d04ea036473093950ab615747318e5b046608b47258e4d1cca03aca2d963f244e00e4727443981b603342378d77010509d606680d908723924af382752c8e0ae40108eab2319591e21c95feabcf10e472480cd01b205fcaf38d6d231a0084af482b8abef39847328d7b1ca5579e21c8e4901b247547338e552bee0e2c71b443981b240541b695e71ada09d48ea818700de399c72695f7044e08b413593e52746398c69b862f1cb625542b284e30f02204c21c55e7abce18bc1938e4d019a3994324864f1cce396c4ba963d82fe062404384791cc125d62728e5906da0c9c72696471cbe11dc4ba8e572c7a03c4b24c6c71ca5591e27283fb01e61134b1e84371cae203c118823922224e8c4aa8e62abcf033406c82bb057e0084017836d231a020c0bf87691cc94e6e2728e668ed30c9c7268479273611dc7308e591cb6397cad39113164d09d69f78e651ada0164108862f0c92193c7338e5b09ca09d47248235045e08dc1148e571c96398c72683150e46022c075876884eb39943248e670c9e396c2728d6d2c86579c7318239045a09d2b21c3ad1ca9) (q (ReplayFast.packedGroup 6 0x47ee39183c9024e04940b8802b1e9b3d348eac66f0cad422e8d6802d254e396c72a848f1ca218d402e81251c96022c0b8821d101a1d3c8da91d5211605fc0d2926727ae35b28eac48f1ca218d402e81251c96022c0b8821d23b645e41e48129024e007c015836d071e0acc8b386ef04c656cca368e4f1ca6180498b93c0a35b13942709620a21b399c2478e5100ba049400a910d235a134c2739622a35b19bc3178e671c960874045817123b6215435387231cc63e648c2c0150bdd443609283c9024e00ac32bc3c705d9123eaf4848e8ca3194432b86ee92eb12441db96168f1b00ac15d448f80560ae20b8c171061200ac15c8171091e399c18a8974891f05c4184802b2c2505c6184802500560054728830b1ca644340b8922b05cd05c672883111cae44340b896191cc505c672883131cce1a0472e866f0622395c8c283c31c960edc01281711cbe031c08685ab039e1e3441093b5091d4616728801506224d2c72b510d9ca20c4472b8309002a0fac1898e6709ea397427d8e63004a05c472f83111cae04341db83c31c9616ac0e7878d104243c66db8e5882e30c4c733801509de05c2812c223043e08647248e4b1c9a049400a81a102ed367e01784491f3a111472e8d9f04e639426cfc4d31b3e3992790c21921e1367e22584711ada39649da803b1f8a0b141368e4e91471a4c130802f0056008400a862f0c163c841b68707056a196c728817711460c4c159817f1ada463c3a58f831b3e397a7c1c46925293c86015801502f9227626d84e51cbe227472d4e1d8442016c3b0874b001e21641888e512c364fba6c4c22100b61d840c38d9f0e961d3c404877702ca003c00b892b1cce56ac72d8d891115367e3b093948013088402d876100060024002803902ca393c3c0877b27d2204c317888b1cb61954733892b89b60c544064919858e24622efce5b0896177c31a8e511c3a22ba2efce5b07f6135c2258437236a20ac4574061802a13cc2ef8061020248ba2efc4f30bbe399c7908e4d1cb6396422584ff1ada11fc6cf862f1255367e1fd84d700be1d8497e843702fe061c4098e551c92367c8458fdf1ca20e1c72583131cae022c92b4f219cb6135c72c8761002a0c9c0828d6d2452394431a92fd02fe09722efc4f309fe005418e960f0bbd09c63b082712b4a396a138c44b04e222bc73142719cb209c42388f211ada399c01d81932b0509c6201844b0ae61d8427f84812be2142426d84b11cce19fc8778f830b72393cab9865304e24092790c23d0ec213fc033832b08e235b40858e5903262bac3a8879f2b9643fcad7824e9dd31d8427f8e5d1dd23c827c1c0671cca11c411e84ff0656572c11e84ff065635b408582c9032643fcad78f82a10313e400a900b863a583a5efc08d09b21d841938e4d00c200540c4855b17be395c8058e53020258aa805c55b03120174046821909b21d8400a830b230a1dac9f091a503da215c8868e4a98270234ae045938ec2017473284791cb2164c2268e6311c643c252ec3290f5f00541f642a79ca2098c72d82a70f5e204c52e8c131cc615642b295f2982705fc21c8e5f2bb61d847288e5b04c60a9c3d7882f2b49297671c8e58928b03ac0c98072917f068c8e045938c5e0c9c72686971cba01842c988bf1cce24ae31a93ef1ca122fe34094568b2713cc00a80df0b26394431a82aa8b2700544b844399826399408184ed0182396c0308015235a393c21c8e531cb2037c91483fb089e0c747288e672c2a22fa21cc10309da030472d8061002a39641fd844f01be395488a83271c9a03c4b268e49042a157413a84e505570c8c733427596b610d2060d29f0046399487b80818046228c7299115064e393407884031cba023472c8405005a005472f84cb1dd213540408e6108b214044958829104e206c42c8f9f1b6e08541098e570b3a392472592a502fa2e2c8ff4081864e393407895f5201657f47274015842209d472891fb1cbe251472d87610556112c00a8e63046e08e41198e491cae392c9d1831106ea022c04095c317a102062c98d6d0556112c4a28e5b01b603340bf8438802b164c6b682ab089647ec72f8761128a396c13a8e510422036c06684d9002a05fc9dc80811c9e008c2218e590c5e116406087a12bed00562c98d6d0556112c06680152102392200ad1fb1cbe13642c98d6d064e3934155844b128a396c06d8a5d0462395c96c801494bb164c6b682ab089647ec72f82751ca229741858e531caa54fc73084591cb1297672591fb1cbe13642c98d6d0556112c3b089451cb6036c0668a5d0ab611047308e55004606f40404593855647ec72f845b1cb10aae8fd8e5f0ec209d472882ab09b2398c11b8239046608b47248e571c9639341ba85931ada061c8d99073a2221d449ca4593a3f6397c15584d51cba251472d85931cc235fe23791048b2709d472891fb1cbe0aac26c8e630472395c11b8e49045a393411993a3128a396c26a8e5d0806136c733876103124bac3c0882f0a1212c451986a92ae50aae8fd8e5f0ec20844155923f1c9a164c6b691d51cae08d411882391c924e8c73190732bce39842ad81671afe1e02af3c5931ada57642c9963aa0e703048fd8e5f0ec2251472d82751ca20844066817f031241cc730846f277254fc72787a11ca547568fd8e5f0ec20aac2c98d6d0182) (ReplayFast.packedGroup 6 0x12ba1d7c17b1c9205c41118e5504e2396c2b2810d234a0ebc8e44269a6323ddc21d41cb839609a4733848f1ca205ec724821b011609c472d8171021a009400a831d10ee124406f960f020a04246b68e4d1cbe061c26b8a8f17a2398c1b68aea892309a4733817b1c92086c04582711cb6016c0b884d309ea13ec277876b1cba398c72f881308021594af68434839705ec724848f1ca2072c1ba8e5706da1aec3d741cb9ca61aec2478e5104e2396c0bd8e49004a00540e58e570922134c26b8def01be0dfc6b688931c991246729919104d2399c0bd8e490436022c1388e5b02e2043400a91c90aca398c0e7c4fb0bdd072e35d919104d2399c2478e5102f6392410d808b04e2396c02d8171004a00ac00a878d0ec622ac0e58787103615941db8e63039e0bb406f866f0d02397420084910b3a446a3c6c2711cb605ec7248025002a134c26b80df1cbe040c1bf8d6d203a393235dc2ab04d3123c728817b1c9209a43c68e5323221aec1ba87b18642395a3c6c31704d309c472d848f1ca218d40bd8e49021a009400a82690f1a03843b086a701be397c1ba84ed09d2395c7318e5d249a48da3c6c17b1c92123c72886bb06ea395c13487ae8d7709c472d84e502f6392410d81710116016c3b5881323b645e42478e510c6a04345e89167056656cc00c82631ca610dc727844b00de43cc6b6426984e2396c272848f1ca218d40bd81c71c92086c045805b02e204346b2836d06ba04bc28d86a723b61dac5e891c922ce45e440985692b660acc00c826304d210dc3d8806f059d1a9e1388e5b02f639240868025002a03843b080df1cbe13b42748e631dba3972247c31f0f1a00ac24783252bca0ae2247ce65091e1d848c886ba891f18bc73286430c9258fc1388e5b1cce13940bd8e490436022c02d8171021a00b400f8025005600543b58bd12392204c0bf85650aba398c730831f091e394c92291e91af6397c5cf8d6d2186486c2cb806180c23972247c17b1c9218bc72b8e650c92399cb1f805b04e2396c272821b02e2022c8ed831f10aa00ac0e583b705ca3ffc177866f0d4e09c472d84e502f6392410d808b00b605c41e6919e839705ec724808b043604340b88bd102fe016c3b1878716be072c72681ed04b109c60bd8e4904e2123c72883751cae0db400a938c891f58d42474aeb86ea3bec72b4655a74a395a247c02d089205ec7248171021a00b426984f709e213ac7318e5d1cbe088c0468761091e46942228df91c91123e2758e5f0ec205ec724805b09a613dc731822302e213c472e808d10b21d2c138802d02c2156c2228e6108de10fe72c8aeb1ad909c60bd8e4900b605c4016827109a613dc27884eb1cc6397472f8223011a1d843b5882f087e111422595791cb110fe13884f71cc605ec72484d3044613ac72f8761021a05c42788e5d011a47242ad8e6117a205fc21f859884e300b4220817b211644443a882711ada3ba4728848f1ca6582c72f8f4d23224e52247c02b002a195418c848e9dd309c46b6908b22221d443bf9179089605c448c90f11ca602f432a4271a1161e04417844b064e11ac2378e4d1cbe39647308ee904e2394c32a90812ba143c60bd8e6508da11a49d993951cbd42fe85f807492330b1c48c90bf800e0ab2845c17b1c92422c11191851cc5422e0bd8e49021a05946fccdf91ada3d369de93b29bf30c9c2378df91c99195618b817b1c9205c4086802d004a005406f960f01c204146b68e4d030e08540b28bd12222022c00187511c9601cc095812d0896443c732448f913a399c32a82ba857b0db415e417b891e0aac247817b12eb0c5c729417b82f6394401581270252399472a838b057a193485f417b891e033c00f817b058e56cc6b6924f1cb505ee016817b09b6139472f960d1cb505ee02e919112ea123c0928e4b011605c48ed87c90642395c0bd8d6d064e0cf4726417b92ea01740928e4b011605c4406848f01ba00b400a8f4d1cb618d4aee916706da05ea7a6c449088218bc225922c92eb123c06e80cf024a392c094812702e200b401280150172087c109821d1cc6393472b90ff064e3d2c1928e671ada394c72882c712ea396c76495d708ae397c45f8e6092eb399432084489043397431fc62f1f39178eaf68ec91ad9123e2478e57002a0fb41c38e54839f134c086802b09f213ec27a8e5b1cc639742d581cf080225d2247c48f1ca201740928e4b0116049c0b8802b079208742f188770c7e134c27c84fb09ea1dac72d8e631cba20842d5840123aa124231fc5e30252049c7a6863f1cc93d362f181250792049c0158f4d1cba1a0432b4f4d805a178c7a695731cb621dc0928e4b011605c410e848f1ca20174845876b1042100435a80150cde4b742484f4d8bc621dc0928e4b011605c410e848f1ca2017401681270252422c3b58821079200ac73190f11cba16ac32b866f092210047a650f18d02170c257508ba30a398c2718f4daae6396a43bc025002a03843b080df09de397a2f1c1251c9608741e4848f1ca2049c0b8802500560054733908b01c21d8406f8e5f09d613b472d8e630c6a1c8c2f188771e99178e3b08e5f09da398c2748e5d0b5602f442985e2a117399c88681251c96022c0b8821d091e394402e91ad0ed620848ed8855005a422c73191fb0c6a396c7328f9d1f06397472f85ab21e1))) (q (q (ReplayFast.packedGroup 6 0xc9c726821508e23fb4ae082b3276a397a030c0c11cce018472a40c18566397c1938e4d002a42041558e5b0d2e3972030c0c11cb20acc72f83271c9a11c472d85df0d2e018473140c19cb20a9c724953f1cc20af42ae855b1cb6030473142bd8566397c730845919350aceb2482b308ee040c90642b3a22a4644ae98e6708ee0a9c72483271c9a040cb1e84391cc6139c10a8e5b21ee15940108b5b1cb238e41fd8e51087618bc15e90dc855713d480542a780320054755817684e308542ae827484c75764131426989ae113493b426388f20c9c72686971cba135c6bd8087010a072c72980cf01a239640108023102246d4187844d0576215441595950c5e57320bdce5b1cca11e40bd8e510c8a393c15395f882f7399423c817b0f8a46d4aec81cb89ae021c04280cf1cb2008422683fb057618bc21b417b864e393419e8e571caa0e140de83b282e3088c112962682db367c627415d876e0f720adc1872bfd055672a836d07160e147248d891cad04b67248221244501f63c2877709c21a4c241901527de0db41c28397260201f472480e1275504ae183939680fb0c940328809011a0054317864f0c86193472d805f0802216421b96251c9222a410a8e631c9a57b49858e5e80d7009473184e31cb6137c72e840309a64b547268d6d030e056c0e0898c804b005426985ee803309c472d81cb1c96006427184dd1cc6363c72e40198396392c0bd8e4902e2043401280150256398c00c806b00fa399c24784fb01be04b472f837f24b2040c7268e531ada061c6d5412d825a098c726412d84d201ac03e8e67091e04ac731816d003204b472882711cb605ec724805b02e2009419389392bda35b4729928b02aa204440991790eaa24640ae807882ab09c472d812d1ca257b4012807d1cce04ac73189391ca609a41938d6d1bfe18bc0bd8e4902e2016c00c806b02da123c945896b02aa3972134c07d1cce04b4728812b1cc600941318e4d064e24e46b682c71ca5098e035807d1cce123c0958e6302da00641388e5b02f639240b8810d003e085444d91a5151e35b203ec12b1cc601ac0b680190396392c1388e5b02f639240b8810d003e009400a807d1ca6496472f82631c9a085444d8d6d2c1e0404279918d1cba05fc04691a484c7098c035812b1cc6009403e8e53025a394419393c91ada0d0c16282ff1c9d098e035812b1cc600940e58e4b00fa394c92c8e5f04e2396c0968e510c6a05b400c817b1c9205c413482151c9a0c9c2f1407d84e2396c0968e510c6a04ac731806b02da00640bd8e4902e20094ad98269042a3934193930b1ada575c72f406b803204b472882711cb605ec724817100d60c8c73386352c521ec2035d19112e900660958e63003246444ba816c803309c472d817b1c9204b4728812b1cc6072c725810d004a006410a81631c9a0c9c18c8d6d0582399c72e8635080201ac9858e5f2bae222c729880f2792444494b962f1ca901ae06e92608033098c72b832100320db413187af1cad00661318e5704e2396c0bd8e490aba39840968e510256398c02d8171021a009400a82ab062e399c247807d063243fc3b18bd10032397cb088433021601ac2c9426384e2396c0bd8e490aba39840968e5100b605c4086837505560c5c733848f101a1d8c5e8874f0f5205fc00c8431086639940358dc3217e0ebc727406b82fe04b4728817b1c92016c086801f05421cc403588ab1ad900660bd8e4902e204345e8817f00b620343d491b5025a39441388e5b22ce0acc00c82631cca10dc727806f075f448c6b64317855604b4728812b1cc6072c72582711cb605ec724805b02e204340128635062e20345e89167236a1ea40bf95b30566394c00c826324b210dc7278e5f08aa44946b643178256398c0e58e4b004a00540468e5d09e616f488d80de855704ac73181cb1c96005406e82ab011a52fc72e42ab862e394c0968e5102f6392402d8171101a1ea415582711cb605c431a95b3056104b618f81cb1c9604b4016801f004a00ac15c82bb173e190c732431989f64982160c4f3289d05b6012801501c21d8406f84ed1cbd04ae015816d1ca20c64192963702da394418c832502f6392411182711cb615940e58e4b025a04ac0b8810d005625543c08813075e472404680131cba10ec1e1862f1ffe0b0434183990ddd0ebe01586a6863305b4728802b075e12448c88e5306321a9e353878d8c5e0aea248ce5704e2396c086817b1c920ebc0b68e51044615940b891c9063e123c733872312ad0ebe0b68e5106da00ac801416d82f639240b683750f1a395a0b6c3af1ca609c472d84911cce18d418b817b1c92088c2b28171021a1a9c0b691c88f1b0ebc7298317002a5032248c3af1ca60c74248848f8396392c016802b011a123c72e4491875e394c18e887702f6392411182711cb615940b8810d23920db41ba8a5d1cad0ebe0bd8e49044609c472d856502e2043400f9191075e35b41938e4d0f1a399c24891a5151f05fc0c48e611157569c04244918056023472e84910fd71a046d2478da32205ec724822304e2396c2b281710d7718d4ad982688923072c72582711cb605ec724810d076e0f0c72b837512aa1fac1ee43afa32205ec724822304e2396c2b281cb1c9605c4016802b058e09a431a8e67075e023472e8323091f13d434082ed03c2) (ReplayFast.packedGroup 6 0x35b4082827680cb0db40318e491cae088401280e100c235b402c80651f1a0b1c72981091cbe01f6a928067804a042472f80631c9203840308d6d001e41cc0b2406586da018c7248e570442009407080611ada061c726837f020a394c1638e59007605b422d87650e9600448c782ac80c7006400a817d2c0a019c72980651cb6006400a817d02ee05fc01280e101a201846b682c700c605d472f845500f21d2c2f78f6480c7019c729830b00c235b416380651cb6006400a817d02ee018c01280e126ba1cba033c0651cb6006400a817d02ee018c0bf87691ca2019c31a8d7680cf009407080612c0e35b2032c019002a05dc1cd8019002a05f40bb806302fe0db401280e101a201846b680651cbe0dfc0848e4d038a394c1c58387071e0e0c7288e5720fe0b1c18582170c5e4f72032c019002a05f40bb802501a201840338e6700ca394c08281c5071e0e0c83f86471cc9019e03380651ca5019e0308d6d1cc2117c00c801502ee05fc0be802501c203440658105038a0e3c1c195c920fe101c3a588a3006200cc039406580c213fc00c801502ee009419581a1021500960608e5b004a019427b90251cc501960608e5b004a019472482211cae005403393a480cb01f472f80c11cb6098c0328e51061601846b682c7003200540be836d054e1d2c8c782ad0562001c3178f9d1cba09c472c42a780fa397c0308d6d04c6019472882c7053b05b472c402580fa397c01280c11cb6098c0328e51061601846b682c72322396401d845b0eca45fc046882082f7112c882416d8076116cafd412d842a393203ec0c11cb613ac00a806700fa4e940b6407d825a397404680c11cb613ac033801500fa05ec32a407d8182396c03e862f248505ee012826300ca394418580611ada0b1c8c880590032005414e9167000e0db41ba919502f639220b6ce5709d60054112962280fb030403e412d81820b1472d4025804a0af472f4025854e398c13180651ca20c2c8c880611ada0b1c0b68025025a395c0608e5b00ce136c87f8e66857b030472d82bd1cce138472e82c5ac16441215ec2a71cc6098c0328e51061646440308d6d058e05b4012812d1cae030472d806721fd0a9e13180651ca20c2c8c880611ada0b1c0b68025025a395c0608e5b00ce005426c84e709be397c7338e5d065246a2012c0c11cb6019c00a96451cce009473184d909be397c72e846723521abc9c4416d8032005415340c18032005406080c502da0a9e0bb806302f903060328e510182397c0ba80611ada098c163830b054e464439784571cc2006400a95df1c9a0aac72482231cc60ace27692608557068c0bb42a780ca39440608e5f02ea098c18580611ada0b1c8c88019002a05b40be817706da05fc9ee41758c6a05c20b6c0c11cbe05b40b8d5d31ccd056e271815a82db098c0328e511c92030472f830b2322005427286bb0aca56d20adc0251cc503060328e5100c235b41318e652bae1adc7334065863e019203ed60b1cb501960328263232201846b68059002a05b472f91a91cba02340608e5b00fa137420082c92ba6393c72a8e6727ca464c71b838b061e18bc72b8e49044220348da95d5086d03060b68e5f00ca0054924407d82da397c032801500fa398c276897080fb05b472f826300c235b400c801500fa115cae98e611cce03040b882190446393472481a302e90306187840109ba02348c880611ada016400c8015101a46d40ad88a9018210ea0adc30f232201846b68059262a1d2c00c80150c5e4f9472790b502fe4704726815b2c3d01f626e808d02da397c131919100c235b473295d31cce0c3c03e87350eca18bc01c93e51c9d01f60308d6d003200540b882250446395c724807d02ea1d2c0bf807882db399413180611ada00540b68e5b09ae4fb431786490c9a190c733830f054e0aac1648e4f1caa57ac8c98e3707161a943508e570702392433787230dde0884731873b1cba13cc2dc9218855701846b6960104e90a9e26b80611ada11548c892be82db193c0b6426384c6394a13bc1551c9909d622a95fa84e3116c93e42638d8a39920e5d61f1c9905ee0bf817482bb09dc15d40c1abfe57ba030c0611cc90216187880c810305740f140618566397c1538e490182399c0308e5b08e2191c6da9389005e008c0408e5d1a6e02147318e5117be576a030c0c11cce018472991150566397c3b083271c9a0a9c724821500b6135c0bd8e6108f2098c0bf91231cb2393c2268271101a46d40e582691ca20b0c2c9427191c60b0c728864927dd098e0608e670566397c1938e4d0d2e397427a82a71c92005413185651cc609c404594bf1c9509c61938e4d054e39241598e5f0ec20184729911502f6398423c84d7042a016c40691b504e209d44c381cb224639441618e4e84eb01847299115054e39241938e4d0566397c3b0817b2bb509c615995ed1cbd098e1938e4d054e39241598e5f0ec20184729911509ae085413195ed2ad9098e0308e53222a0a9c72482b31cbe135c1938e4d042a1d8400995ed04e905ee26b82150312114c2ae8271002655b2060c0611ca644541598e5f0ec20c9c72682a71c92085402d84db0182396c0bd8e61031256942ae8fba82f7396c1598e5f04c63944ad9817a84e306242298270818311c460982b31cbe1d8426d82a71c92016c0308e53222a)) (q (ReplayFast.packedGroup 6 0x5842bf921083971f34555812b8e0e06845e0812b23422bea0bac57702e904ae38381a11782042c8ef888f109620d45da86f102562ebc2bb8175174e072c5e28e7b26662e820e5c707176a2ebc28e817d03961d0a095c70703422f0408591df111e21ac5da80570dc61b9411280d7133e15fc2aa8131029a05144848b8905b62f1416b931d0062120c09542258dca54ca110d3710145072e5de935f09063b1a0d0d427014505f6372936126a6074c0be41758a3a10742e88544825710f4206410b8dca1bc4689812b02161c2c44787cd02e905569a8815516e105d63838bc902b74c3c941410b8dca344c095893b1a26056c67d851d02161b94095817482fb3e642f7417590d620d467d8d4702ea15145058ae282eb351c20e841919a232a42889131099235440b8c4832639056e085870717921b9c3728d13025623a444787e118f642f46149351280a0556137953082171b94689812b0e0e2f243788d2d0e2e1484085888f111a1f3441a83470e7a47f46a38a3b0c2e22ec67d86e51a2604ac3838bc920322dbc69687170a421bc4085888d068e1cf42fb8d510aaa04c477782db185104b61448ae2825715dc2bd857f19f632a406b89ce8217344c3838bc90dca042c86285730aee4cec67d410ba192273a065c38907d9031e05780cf01fa44c4173408594ae174c67c4081a186155203ed54719f101ae26484cf00cf03f405740658152133a031c7171379018637586e3074100e626c822510b1009619493ca803303c4042401580964b32008c0f3259500260548d54800f125c9804005800a0db4b21400580c2001c00280250012394c085830f02e100260048e57002a394400880631c9201846b680071c9a061c01280e1003209cc0328e4b244e00cc01c8e4f05fe0a4a004c0250212397c00a8e510022018c72480611ada001c7268187000a031c06180e1062a002473380710e963874a654065a7a630cc9cb4015802a0012008c0050022394400ac30b062643e2008c0071c9a00140308d6d002a004472b96311cbe055480a4011800a031c0084007800a00940828e53061a395c1878e67061658747284005804a00140038e9f00cd001e0328e5300c235b416380071ca1019e002806100ca0094085806300d63922003c0651ca600140308d6d000e56c2032c00502b6396c01280d1019e0054084889d1cbe13547338e5d08064a4c732400784d6009406782bb1cca516c324939b1cb5001603280071ca20014008d5e500c6392401280e1019e01846b682b9057e45b472782c91ca6399408481050c9e397c7268e5b2c66226a002c0071ca20194002817f1caa0e141d5400580c63924002812d000a01f43a5880900c6392410d8e4b00ca001c72880110102019c1c880cb1cb605d4139812a82eb00941bf80cf04d639643c682688197018c72482231cc6086c72593ef261a1942033c00500c6392410d8e4b07de0192002c065000e394400880631c92009407080611ada01648ca800500722f44727836d034100460318e49004a038406780611ada005404580bf0006003c725807107861d2c3bb83e502c9001e03380631c9200940308d6d000e061c726837f00221d2c14e401180ca01846b680631c92019c01280e100b2463c00888590436392c1e1927a8023022c0088e4b1cfe0ab2003c06700ca018c7248025019e00540ba80070436392c1e183ea80fb00940318e49042a393403e837e800f032c729806700c6392401280e101a201846b6805910b220348ca8f030e961ea40038079055e112c218862f088e396a0bac0631c92009407080611ada022c05f8e4b1cfe1eb2065c06700ca018c724802501c201846b681051c9a08543d6836d0102022caf0408180c6392401281051c9a085407080611ada0164b00919480cf01940318e49004a03840308d6d00b20b1c7298109020a397c7268187042a019c42c874b0101019e0318e49004a0414726821500c235b40c3808b2bc6019a040c02500fb0384030843e80cb018c724802501c201846b680591cae08840328e530212041472f8e4d030e0204728837500f9019603280611ada032c16482c702fa393c1358e508197009407080611ada01640318e491cae088406588590e9601940ba8e58834309ac01280cf057105d60308d6d007605d2065c0651cae018c7248025019e000c00880cb1c9e09b472c817d02ea1d2c8c781a11c6e39420d0c375055905f601280cf00c235b416382b91ca105d601280e100c235b400c801502da01c41bf81ca819701940318e491cae01846b682c9010239441ba88dc81034054032ce5700ca39440408e58818305948c090b481030304007800306da018c7248221004a03840308d6d0102394c08481051cbe393422d818727d601ca040c0c10116392c0468e5d001e0db40318e49044200940308d6d00320054065837f1c9a061c1f8816523e21dfc0f687ed0101032e06588091cca09cc01280cf27de313c0ba40cb80c235b422d802501a2209c73293ef1caa190c38383810dde56542df84b1191103061b680631c92088401280e1019e01846b6805910b220343a58799236a1dec06580c11ca639640b682c91cca393ca2d93e502eb396c31782688197018c7248221004a03840308d6d00b2006400a8e5f06fe04247268e5323660fc45af8e4b24662652060c02500c2) (ReplayFast.packedGroup 6 0x39662e9813d129920e627a88389caf14c40974e5581164902729c55b0f8921e643c8d469ca3504c3854e4fa18a4334a5d4e4d83f64cfa725c2851531392682d8e431fb1248e5bc89229c731ba43424e3786c2329a6b2c66b1ac938be37386eb0cb538b605694fa9c47388c66a869116e5388e347868d1689355eace8b730d16355a70fc27d23ad387624e93009c2f0f943314e038a9e1ba43154d8d838e36326fdc35d24a537e62c7938a99fb08cc0f347df87961f7c67e4def8df23c926e5ca2b0b9e32726e1c03f235646726dacb8317e1369607f85ac9b3f0f346be4d8d9f360fd2580ca0d026a26821ddc3cb069e431494693fd111e22640c0821916021f843fc877b07760fcc3ce81ef1b1303c41254d7d87ea47ac8ef4d659aca189a6bbc68d0bc5284e509836a9adb1acc9804d65a68234de148862c8f5311a43134325853a0c943d44a13942604f46044cfd87960eea484c34905122422627cc590ba62872620c5851961304e679868719ed2f7e6a58d4f251e354a5e8cf2914091f8e3f19374979f2a543438a96972f50f463b4b71941e04f46024b638c3233625afc27d20e920f60f7955a86d320f41b44b2d9e022cb25add0a1214e3a8471f84b527ed15ae29085d90ad52bae0a1814b00611fb610987ec8d4f1a343534025820e0092326c6fb0c9910fe109843e871f00ec1c74a8f8932537252ec68b05ed27b637a89ec944f08b412e49f989b65652454c02b115126f62e9933693731374a584995896648f24c3c4d72c8d00560d98014930708a445f42ab84520aaa4bac1991fb925c607190a4921b00d4944431b863624324b1c1851b9524ee2ac8d8c867b081419e434383fe0d0a48cc22f22e91c96a63872485e713cc17949098d0e525a471c4db16c5237637b8cfc918f174c9c048ab81e22d7a454c01f2b8d228e345957c913b1a1ca0c489b8d1e3a5243bc68f1d7d21ce1ad947e803b19bc00e4861813e4aba410c4050aa9204607c88c68fdb0394a8747c58436454216ec4df096636dc16e91168f6316f488147af86461a04993418983123e2a3d6c0e723891ea63728dfa84ef09dc5e7845708a6113c711427784ee1ea422e84591c591ea683b845f1c3d09de13b90788f1f52b481d478d8dc61bac193477f829a05145174769a50e3de23b2c78f0e211d86a8d86270dd218142aa93432a051cee2fa85fd2abd1cd62368db48e5f08b488c46e18a52035a31ec705086218f230dc85d0be6186a36ac5cf03920be235dc1312b091a9e2e889f88d4b0f2c1dd81ef2519009627780248ce715fc3394697854a3fba13bc2772121187642e88350c3a1c7ca0546559b42223c069888c8ca33c1c701464d8bf21a5431c42218c020882325c4db28d119267af8eff030e3772322c6f923cd178e14485488bbf1c641a788828a07135c28145938082108483580948a93221c39088610faa15222b6c68f051621743e68549a85e187227fc51d0dee458a248c4d71135123e10a824a887f06344394439826a04e450c44338bea1c0437044078a5212740ac8554818f4024a18826d00a20c0c06343e5880e11021eec983027a04d44dc43b98cd6385a062c66b0c5102f62c48841108a20243ce8435018a02f412543af89c6156421a83aba7f616221cdc80b0e9a10d405e8072872f0f2c1ec8c40872313a4253438f88ba258c8e789448717063c810917d25090e16088876e8707137c9d7427584ea135ca5143818416013c104437f80a60144106437591021b5430d4371823e07921a1c11f044e079219ec0f90653013c0584327880e111218fcb87172d0c668f08d52862f00bc17282eb0646277a162d2d721de51ca15fc6ad25610af60168023029d0abe6be82af0b0a338a15cc4e9098e12aa158c4f3278d0abe6be8d10854f2734ac789b4853b1b9437683a284ef2f3c22d8e2e84d73f7c1d141cb86b20552095c5212871042e09586e502161bc40e5834729f250720e5c1310dca15520bec771027d042e13586e502161b9c383817d02aa072c6798c211e02538c9a688ad111e175c3f085c304e3071c1de426b84d605f408587070dce072c6798d2529c617649a688ad04e23c020e5c2690216477c37386e504d605f40e581550cca09c667994d71a49072e08591df111a1f5c865826b02fa04ac37886e504e20d3c1ec81cb24224bdc2b285d70bb209dc69285c3038e3dea13bc64b0e0e199c2c883e720cd09c60be8665184109ae0be8d0b0cca05f468582698dc6189a0bec6f102fa51ba131c0f121c1072e1bd855b10f905f6095810b0fc20ee4085812b0396098c42588350e261bc40be826916aa341c2e5851f04d64aac13b82712a8a32e213bc8350f9a04c42a483471106185c1b44271815a08340e3931b0a22120ca8c426b9176106420e8c9b266632e2134c83502fa042c37385770a3a4d341348b5d161a17642e5933c84d314742bb883502ea212c095810b0e2609a416d82710bb209ac69442718aee4d34446883f0a3a1c4c37886e7115a15b41b888830bee289c99e8d2884d3147460a8bf70bb2172c2d784830e8505f6095810b0e261b9c372826902ea15dc28e815517ee05f4612826b8bee150a134c1551815098e131941f25ee0f4c62c426399c61f843e686e70dca055460183d9044a26d48ec83bd0262071c2e185c709e656a2112c3d9069e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22d45d74609a41e271a21ec609087a14bc5f4526d8ba235c215bc2b71585499e34a8e4ea4b304c49b6525799ea174c5295253827a5472927d24f14a147b638991eca49f173c6924bb78dee1be45db4fe18dda1b9ca288e2e94e73f84539865aa49b324c924814f010149262c7854ea48b4e1c6a141df83be49142e286ed04dd49160ef85c6a48300b400f901d05a6076c06f4b8d83f61712582cb05171933be233840c904b209465985cd19dd48fe4cf8585175d48de978954f26e10e8e1d18cc8a4671c546a8493180a224c2917cba70ba22eba916c9ff0baa2e9a915d4b30ba6174450b5219a4322eba4edc053006127664ed85d313b142068408cf2a447488c5614aa18a22497c9c58aa0a453173469352278ba604f42a542639c9e0f4c13188ac8daf15540da854e8da31b442a2c6d70a89488e2e989dca437174c52c52198ba627fa0eece6103ba171a131c69b218a22643fc8e4f09ce53a42cf821904c5483e37c834702721614a0e48efa69a22348658f191c9e139c1e988990ff21f5c44787cd11de28ec5f3954929d20fcc10a9390a41b2d2c2e58b5ca3ff029426651fba076083a8f8c0d91e0d395e0b781411cad47162f986269543448423d49db956617544ed49d98ba2276254ecaa7153a2a7c8e28aa0a3db1c545764f559d423d540f88f8ea3d71a2472c51e998c215dc62c48d391a628e2498c0af237224c28f0cf9d09914776ab381faa2af52ac8ab4817aa36205c313860515d5475628a850d01bd473e06880db04b5471638a8b50a35b4d344e0c88f0fc20f3494d49b7936e270467251ab826232d28d4c3cd14bd32d665a8f7c852f00bc011829690f321e469243a38ba233ca0acc52902b10ade2e88ab682e71c1c1d083a3056e05cca1f43878a521bba0e0c1c1070e07128cfd38b0bcd464e3bf8554a323324c5cf50f3a1e6155a8c7c50f0a2e037a8c2d1f518e5460625784c8a2ff0f841f180dea2fb0e841d283e1259145e605594faa2ef153c8b3c52b22cd45d62f385ef0466171a8b6c68d1841459e5758556a2c714ac2a7515195d61552892c1472b11446626685c1013e3982135c35904d60f1a88ad4111a25443627583e4a1ff08e406f50f98d1a17549904cb5996a520287bc6ed26862de2732c5cf1cc926de2bf8577136d43d62e99448a1e7053481250f19fbe0ea272bc1d71cad43960a28030a1bb051404045478e261c546ac43698a3a04f41b48546a103174c5284ca3911a432c44787cd03b23c642eb93510dda56846519081219b04c4a0a4f5b83023d6a797cbd3194d380625286849b6b32742ec8c9a97a732a45f58ca126222ab25d2c0ad04152e4e0b085d91c011f7e79787df0bae071c6de4b83a02a52e2359c6b10d66037a1cbcb8317262e0c1cb8bd2970736d41e58b8317493f767ee930085d74f9c17550c9a8fa0ea232ac5f50dea195242dc85b10d219da822ca2b0baa323a746c0cf21e93a2e7468e8b096a12cc7434e8ba05e12fc7454e8d9d1a411425d90308f2f1e5c10650c78b32155a861c27d1ba142fe51d941504fa42d60988dd0a14b50cc2a1509196f20e926e8d3931ba23a7a845d2cf1fed385e37486ed1c2d4206118952c9d031bdc8f3405780ae3a02754c0571d513c4e02b8f129cc7015c7314e6180ae39822a9c0570aa52bae02b8aea9acb015c6b2492380ae248a3bfc0570efd009602b80248ec3015c3b042b180ae0ac2517c057145d0afe02b82be8013015c004507980ae46a2040c057010141de02b94c8973f015c5cf507380ae530a835c0572681415602b95049bbf015c6ef493980ae24e26aac0571aa940ee02b91768243015c090502580ae55fa5bcc05716f1142e02b850a86bf015c1af501d80ae54aa80cc057245d402e02b93a49e97015c7a5500380ae48aa7ffc05726253fbe02b90fe81bf015c06f403180ae00c2649c057218526a6649956113513f963478fe49fdb090c1fb4fe5851639627eed1050cc53ec697285c49f37015c0569393297a1d0c6ef820c8da34fd436893208d4f1a9c9a34f998c3251da7c6c0ad0e86083424193cc9267181c4994f8b81ea462a047c08f040d2cbe3008b2f298939fe3898ca89957015c9b081df22620b8473f4c99809e155205bc0b700a240220dfcc99037e32aa75ac0571cc23ad40184f858dde3de602b926c9453323409e8a288f2f1e5c1074f778e2e4392060c0ed01813d961e181e688931c1c2244f4d80ae02b474f833f06824e4c1068f130a1a546424b84f3092a3d340fd8b409e9b00ac16b87968c430ad43104f07a94205da781c4511fc93c061fd84209df740f47ea863520a93bd634689ac9dd31a24a074edd826a3c92763c4511f093afe26b84349d7702340458ef49d571a248f349ad8e2e26b26f7c3471bdd3a7e05683069d2b02e40394dfd9d2a3e9a6facdf5241e37f274ac6351f611ceea6286e926a517ee2fd873a9bd30b246f44e8185c6398273fc50d0a2a037a3e9c7d306ce1b6436f90c681072d542bb8b4a8097012c0414e7b9cf607cc0f88eba9cf700140f78e809ce7292c52185d914b1399e8449099089a42a2644c089011a39ca2dcc5b909e63222732c1c923b90abe10a91a2812f135425a850123da025a153c2af054d154e57585529cc71bbc730c5310a5e00c272fc4db0a0d397638987191871396e06880cd0bdd) (q (ReplayFast.packedGroup 6 0x153c550851b0cd20d1c69d8c748bbf0df49bc87150df231cc34391e68b3714748e2888286fb0df4051859a86fb166c37c837d23d21c2c446871518b2318428e942718ea17e4531459b86fa1be48f4870b111e21ac62c8c6118e62e5c353851d0bee31242ef8bdb0cf6009a1bec0d306fa544485c437d81a60df40a4859b0cc1161629495bf1b790df637c870b111e21ac3e6885d01a6544461f8c73172e17dc69c8c490cf64a7a069c37d1396034c2bf8d0f06fb16141be899e9317547c8f3458581a60df42bf8bb486fb1be4386888f0f9a269c2c2871501a615e4345864506fa14fca0a437d934e034c2c2857906fa1be4386888f0f9a4cbc4c546739486173c68345278b9e271200dc6f90e1a223c3e69415286a010c44687d7068e3d2443587150d0e17dc9bd90430506279473e86451106520ca7785cf07fe1cdc00d8527100e15ec21045858b0a19cc37c80d30e1a223c3e6899112fe0a6c4da458581a6161433986f9134e28e41a38edc8ce7034c339837d132227424f2c0430e1a223c43587150bee4dec8218283110604541ff927f2509274637c870d11321fe444787cd0e2a505485f89b10d12191429f89b486fb034c33989a70b0a15fc37c870d11321fe444687d7111e1f341a38a3b282a06140c7837d07ee0b0c56049a781a6264637c870d111e1f342b99415116b04c42ab46739346034c2bf8c6081a7034c5e280d30ce6269c4c886f90e1622343eb888f0f9a09e41e989d08ce719cc06986f90e16223c3e6941714a919ce45a86730df21c2c44687d7111e1f843e680d313ca27f413c932f162527f685e8a9693cb009c45ac6f90e16223c3e680d3228e22d421cc43919ed22d633980d31169269667f8263158d22d637c870b111e1f3444687d715be09e413183d31ab119ce37c870b111e1f340698aa70ce64cbc594467381a61be4385888f0f9a19cc63f8439228e317a339c0d3154e1be4385888f0f9a098e1448a3a81a7098c4cf89a504c619cc0698a850e2222643fc88970f06223c3e688b513ca090c7f68195826a06541b549a581a619cc13189fd15022bcc09a828519b1034e339826301a522d638888990ff222543d98a6a81a7269401380d3116a1c4444c87f9112a1ecc50f8a6b866247dc14282cf031a336250fcaf7255e2bc245aca7f255e2a0a069c8b5004e2694535871111321fe444a87b3111e1f340698cd923ae2bc41988a1f23ed034e388888d111e09f4142928315fe2bc437a85f901a529ae53f91ad151526965408af30e22223c3e695b7004e2e0245ac8b50e22223c44a889910ba1f343d987f9134a460ca6f8afd066247dc1b58a1f831a0b3a4d2ca87234229aa45aca81134a2e6a339ca1f04c62a9445a83b304b219cc12189fe832b0b240ca46739ede19cc7b94aa584c62e6245aca1f04c610e445a8a9da45e4ccc0514a1f84c62a145e089a58bee1a1c144948e930b09f41eec1310cc109e637c8a3b04f20b0caa44263930a098c4d283dc93a7440c0fd43dd87ba166e13e879487bb096437c870b112a219c1d9928313a6054c2cd8ed11ede0f7463382a50c9a3dd24e9c5991c05269613186f90e16223c3e68a3b133709f43104985930a263e13e9434930b098c31080a28ce719ac2cc4609829a05148354439814619ac3108d65120e0a4486e4263876610e413186090df21c2c44787cd147619cc4e9941713364cbc4c7467385de1be4385888f0f9a505451d804311321fe412c8ed31ee63dbc1fb928d0b320f3c22584790ce636ea304c98504c6182467949858872098c37c870b111e1f3451d9415008614d40f6888d0fae351c5f394e91eb6091c4e3467385923c9a131c439214a1be4385888f10ba537c435937b111a1f5c3e6834705122aac8628f4904c62b2a21cc6f90e16223c3e686730872287c4d244398df21c2c44787cd0ce62174a6f90a50512505421c89848ce71be4385888f10ba1f343398a9d154a4cbc5924a9d94de537a339c6f90e1622343eb83b3153a2a944d2834718c61be40b0837d21160a943398c7c953b1be4385888f10d61a1c94590a529c22a72339c1610ce6430478852af8272361251aca3514b53e467ba8f90a53f2aac59150c58d0e431444687150df20d1c29c93208b4b011c9bd85f70e2a1be41a394150506150c7a483ff022a1cdc29385a526394a4e2288e0e943f505c50f528b8d0e4a22368c6910ba2105436843738a3a1be41b952898bee19ea943c0f31eb50dce2fc8d3b086218ec1b98de49ecb0b5c6494ed394a23b4c639496781c6259a72fc0f51cbd15ae37e856a8bcb13642f24f6381e63d8a248c0eb09211886335862c8c17182c3104ecf84623d92513c107144d22a601688a89913022c644411982323b3a36ac7190da949f638a9400a32b01648ca4fbb80b63eea325c30f0c95259e020896684eb115413a438583220e127cfc0f11f3d004610c80108bcb08642f2424d81e20932764c3131d913d8e26b8f628edf06443b74dff858e37fa3e7c7190f9d49ee4e18b6ca117478c845467b8cf61d0a589c3cb1625228e1a388a2a14b1c4444787cd0e2a17dc8524a3f8dca385a51aca350d4e28fa93bcb2d0d1e1d6291fc0a900a914e62fb90430a721cf2907cd2d0b9e2962527d20f149e173451a520f8b9e17546624be994aa175466640d79926035a45ad23f133e) (ReplayFast.packedGroup 6 0x15f24c8c5e71321062e7ea818b1dfd0f566cb83d49433413c81b84bf1d2527f64928b5a93cb40f4a738e0a93a33f3c22a8fd2934b4414323935691e3389c4788e3093232494828498b931652646ea82c71f41262e7e38de91f2d26167d384551f5123be9e1840c91c7238c4778de6924b36d465448ef9bc211346f148e391c6116c22a8fe291c73c0c7f5424f81d6093a451c45b08a23c6a41ecf6124c51e3ea6d8e0e8ed31e3c3b494d51c1115f64e6857d1a211fbe3f78e0908a6381a3f7c45729c91f8e375840c87ab0f548194769a94a38aa399c0dd237d0f56705845120790e961ea83a48bbf177c3304703a452332a352c6a50b9a175452546a59462173c66046759876130c62645df8f2653ec0288081291202bc06880fd230115462fc8695251e156431b443990d655c433a437d94a6173c693437593ba173c56a427986b22a3c5bc40d3a73e28bc5cf40bba6ea20f48ec401b80362f142ef837d06ea006c06984390aa2486413c80ba8aa315cc2a8938b13fe173c5de44398bbe0df400d8711111e1f3421c92190e06009c352837d0036177c21c870315f60a145424703953a486221cc01b0e22223c3e680d308721c0c353827d13fe33642e7813126da2ef2353c6610d4e18aa381c149004e198413e86a5a3ae2e2221cc88f0f9a522421c8aeb0262180c8d7862a8bbf0df438f801b17823f245424551aa2242da1bec55106fa0dd400d8baf176a43d414989fe8aa3006c1be85510ae642dc2c2c66b271d1546069801b06fa1c547f8868b15f6522421c81310286052c66c906b28f110e6399866086fb006c38a8bc10d0e262a1bac01b01a60dd4917922d27be54440a487930b0a071c0ec90b717322e243f18bc886eb006c5d387150d12262a1b9d51f0e19091667b85d314a9006e00d86f9048a1c3444787cd16d64cbc00d8ade85371c34447889110ba0dd2122c6f900360d1c79280d3048a0a6c21c813d19ed0a6e1a386f906fa15cc79289850f29091600d834706e60a6c37c80d30bbe1c34792888f0f9a0914381813d1349091637c83471e4a04c40bf944b0e060d1c37c870d111e1f8479282451e5e53cc3528c24848b1be41a38f250fde1da46a1871b286a0d1c37c8f2502621c3444787cd05de098c14186151106146c2a88573048a0f4c6a84245868e1be4386888d0fae3d2444c87f9286a3c9402183f507e655249fe896d048a08fc185811925c11fbe098936d29091da63228e7f29e60d1c37c8f2502621e4c3b4852922f23d92381c6f90e1a223c3e68a5b04c627822efcc7f0df21c3444787cd04c62a9a21cc01b06e6295214dc29b0bbe006ca1a827d068e1be4386888d0fae4a0c56f8d4920da354214dc01b199a006c1b988a30df21c3444787cd08721c0c14d8cf68e07234c51a4439999a10e42ea8a5488731be4386888f0f9a5054098936d1a7a19121b9c6f90bbe1c3444788990f9a1fe485f801b199a1fbc21c86f90e1a223c41a801b0e061c6c687893d194a19ac1b94703887217443f786f90bbe1c3444687d7111e20d400d8d0f127a15dc65294271a922b7ca1a914f0e0609f469e8c250c56217e0ec840a8873006c21c87ef8036177c37c870d199a223c3f090bd0bbe006c37c870d10be1fbc451c68d1a85217e42f8d51194630923f7d4751aa11e9633094890e670a4404045df803631da2d2cf0b02623e3229fcee71bb914ee243931c8a4b14fc6794523a0064bfc06f43dd9aca028a1e8c07b00a907e667985cb1a49006e0fc801b286a09f42b98e03073b188495542678ba22cfa0fcc1f900361c5437c870d111e1f34a1a827d250618842c883ad282a18ac13386e90dc6376c3f78fd48527028c13cd3710a22188430292f1297a0a4a133c62b206617cc29d854283f31be4a1a827d00361c3444787cd07ba50520fbc52114c5006e069827903ee05fc00d853683ef149413c826701a605fc0fb8cf31e5229420fbd4350df21c3444787cd282a010c44687d7068e3d2444a881510d61c542fb81f926f60f44a2988a30506431446b854321f2520c2e781f70b4a148c90181630e5a1ccc3a587fd103a3a9c1ce842111c611944dc931c8a4b149437c82670e1a22643fc888f0f9a1e942ef90bf270d1e96133852504f21be438688990ff2223c3e687150f4a42fc2efc0270bbd1e966858cf316a23322292c1ed01a605fc1e8c6f921b207e4023870d111e21ac9bd85f70d0e22343eb87cd0e2a0d1ca0a82832642150c8628f490b4a148c292928086f70b5c575416387a2058c1bd45df8df21c3444787cd286a44fc587932f152909e606982790df21c3444787cd02fe177c866944a84f3099c37c870d111a1f5c44787cd214a351c1e9926704f223ba2efc01b0b37342c2bd8ca086fb52248bb4373868e166a146cf9d08f9099e2ef837d217226441468c4f0c261be4385888d107e2254433888f0f9a1c54a0a8a3b10ea09f4021868b25060dcc14d8133187a31544928c5d0bf210c41338a6286e7285450d8a1906e62882146c9910df242e4385888f0f9a50544c28a3a84cf18ec29182a527c6099c3d2828c93231be485c870b111e264485c90a518e5177e37c80d30bbe19ac4d391e90e16223c316827d2999269ea2593710d4f052c0a1906a8bbf0df437c85df0d4e47a4385888f1323313c63988d78e2a235a353c0d30b1e))) (q (ReplayFast.packedGroup 6 0x22d414d868d28ea3244098936d06c60b6c69e91e70fba1bdc4348d210a7634221b1cc9102624db48d0947506c62a2a14dc68d28ea3f2414d841d159529265249042916b1a3445a8fc9151a2a7c8039358956f181c5cf4a9f8baa2752546c68d1f9251d46488131151a4db43f28b04951b1a3414d841d28ea2b2a545d1a128ea45a48f348b5916a275e3468fc8916b2a2c546871913ae1a347f88573116a3242545d22b0d1a0a6c20e8a9e90ff1a3420e829a8d9f1b3c5058a8b0d9e21fc57a8bac90ff1b3c54591df28ea223c43f87cd04c61b3c00d931117092a2e3468fc90d9f2adc9c2868d28ea0a6c648841d02622a2c322871715864db456a429b85361b3c3669402970b0b6c5c241f78bea07da60acc1526da300a680c9c714a2505c5e04cd79ffa50247874cc7827a3c5a20ac419082932f609e8c91a6621b3436c8f2486d30d241b441dd803e07720b9c35d02e5046602d811898cb03cc79043698ba60da25b2c2271b792bd61449434948b160446a487f90fe291457a4b059cee479a53bc5d12a8929c613785ee93d71a3455394ff027a27aa52ad1051265291637c87c28c4710743114a0994fa468457349379a3649ea467ca0b074521fe1318af48ceb29c453b4605894607ea20ac5812ac9044e2e88581082a044a06ad2830c42028c06a454586b243c41e343d1814e051c1e844ff86b207540a0816f21a204ba04bc0e9012d0d861da905281ab035431084ff0ae60d8431589370dd2180c2a944ffa01213fca7b935919a234046a844ffa9ee1c2c44c87f9112a219c44787e10f9a1884804862b0a8a13fc504867489ff51d427f9379198e291420545458c56180c30286e30dd6402458294f70e16223441f80d50c424fbc46684ff19aa233c1e485451d9621fa522c1c726e919d6666867517ee02ec5184a0991321fe444787e10f9a1a245048c2501762952504c68918ed233e38f86891a5204ac68745458a8a324233ac6890cea3192466d38b26da184657585988a8b335c6629593197913fe3528ffc86c71c5c5b241138226223c38586cd2ab1044e41a854481ab524c06a92ab22660ee4a3a95551ae215dc3448d0e81ab53dca4980d52012555430840d5a9ee1c3444694932012184438d8a450a3a188431585910be61e3439e8363022603545044113911e20d4895862b0c0613fc0228b0506b24774095811286c7524c66888d50d12299a089c4ff0226365434488d506c60d2c46788cd1f6a318c7dc4d9591aa2952522ca450d1232e2522c8d51489319663286891889282650484ff16e21a245e84c7f8a420352504c8d5141118469908ffd0e2a184446a8a668acf159c63f8dce9b2714a49b692e914fd182637486090aa935be3c6862a9a27344c6544797803e05343cb42eb8e0e36c417490df05d6037470b4d138af6344a6acc5e720a240f48258e0b08aa24926a6c2371b792e565ca8b85200e2eb26a4c2e3024134e64d68b3e9a031c547554cff9f56382c1649000960b402400d439781b6078c2e4431f87ce409c81e831f072e10c45824ce58d9a391a2a2c54510e9335686483c6818b031405149d78baa275a45dc58111752bd6346868f15e929c6346868f14e129de53b86911571331ea4a8bf68cbb1aa496b901521de1972659cb6b0d0e2d9a657d06b1cc530765fe84871839313e6278b6c9947144423e4c4d989a2b8263fc5671bc60b0c6fb4c7d8c0e3f7263ac49701bd31be17b959f2a85216e42d94de98cf3144643848718dd0abe800903d1ede40cc8238fd51d1e3c34185805f09ba0aba631c401276226e24d2c6690d95199e33389a498bf0a1c4264c5d9f3a11ea2efd36d0bbd3156a458cf6989f26642bf8b54989b2b342bf898c98774dac5704bd9a0d64dc234bc4310d2d2f5e38b871916152f16687857f13952eee6338f6e918b23146574b9b804202ba54ec44715bd06fe54e81be972f1c5c38c8bd8800b39bc8d88004944b53ec0278067015e13240688a2497273de470080308c7317d431c4b87a43633ea146c28d09912e0e2d787bf1703147c6724b5ba476300a1a7c34f07964ff25a8c5d118052ce612189f096531a3439043d9a3960f62589c90321c12a1e5438a5692034a3c34a890111612c3e347868d167d2bfe6e28d9508b63b1a57ec0d905cd2a0e57f8afd15052bfe82e8e1308ae418257ec45d089e385257bd2db09912bce73085c295e3076429784a50b8d2b7e37286e308191f8e37687e287b330a463d83cb17910c7e5dd831f07b22e1c5eb4ac199424d146a24aab8e2655a2552ce67154a4214229907c954f2a9c346868f16712a9622c844f21292a7654e8aa51a012a9e5a6869119652a9620a841919a92a7620b8419196d2a1e1218c78950b110ca2e938901ba09ea541ce1b08a2419a540c713246529ae2f38a6a94ff44a42e14a6b86324142531cd991a9924b62bf8cb8907b20f449649e594c62794228845b20c9298e82f8e1308aa4172529ceaf1ade1144737800514a607c47564a5ba71251749ab4a539d6e114475c4a35946a294c22e84591c79294e714845f210928d684490a908b63902517c6a917064b5a499c6a9126528861ec834f1725279670a844d1c311e3e3c790528fdf1fbc4f24a1ba20a4f0c9ab49d193a23772451cd9b1146286a50fccbf19c217646634a1b9b2636722bece3706c2) (q (ReplayFast.packedGroup 6 0x11447434d8b9b1647e2107c20f041a089c7d64d99829a48fa219c7d50865365e3e1836a9b2b11e42a74d739c1a3dc47eb9059207e03ac7644af98dca2be26b8c54d08f935b67e784e31fad00160028eaf089a39ec79a8e7b1cea3ac26afcfff060d115622a8e3a91e3241c69b803088ab23c422a845b20f5356e37492731925132e77384ca864b0c941434d599ad64c826aac5d324a5353605780510c5934fe9528f9d088a10142e04d359f3a490c2644d098cca314a672c49d213d331e8ea84cc995b1804a624c9f8f1a189a63ac04d034e424262fd1d509a1233e38388ce98bb1e9c1464c538e0e3b847764be989063dda5ebcac30b962b52438c28910e129e61448a78970b03640bb43699456326c5f58369192929e61458a7896cb0af43c9465f8cbe452a397c72f16c92be637486ed25d92bd67ef8d4d11dd160e2c1949e956b4d0c0904a67a2c643ca52ad105099d099e1338b4a862314ac1884a4fa2fe490251fc2bf05c231d43424a09a6a653149b08e5b126f08cc75448c5918a357a477c52914fd23866b88cb084f7125c13d48cfa646047447047e5aa7a31623d6c1cf004d0eee29483bb26da2e2c4398aea81a70d64069479794aa4b5a3accee70b5a1ad608184d08b433174264450b814e1e5a221c8cf056d0fae06c80db0d690eee2948a8f10e645421b9c0ab02960152188c9df093623ba14ec49b0606133a143c3eb053909462e88c5883ef007c0eb814182825572004c01b00120b6c18f8009015a0bbc0f6861307ce094428885150d861b2474f85ad202a0eb40fb95a31d2640ac7ec900500660c443d64251863e52f400441f7a5a23a7a004c31f003600240fb82870d7a09441d98613052a3422128c9df039e14542868511198e09441dd93ef08861ba4375953305e64aac2c890b3213242bc7fa863514c50a1e361800883ef07dc1f38613075a0a548158faf0eb20a1c64f8a0883ef00242888613063e143435c866d202a0dcc49b81f686e728fca9941f780121ae400d86130a2219b430394c506e6223c0fb9277149d0eee3428deb20762e148928f7884a32fa41288af483ef1f9400485110c262f4c1b9888f106a1f342858bd714ce293c65692f7156a2d2c8ec8419117634fc2d083bb15f10026629831f0036184c1d68ce503ee34d433686a913be00242bc8699a5e23522004c6a913be0b8c0e786990012134234cd2d70d32021c62f4d358c260a541d68d089a1f4bc46228a8c83ef0c7c00d8c5325e23114546869925de07dc35489a49a1300a47d74ce5863e006c62981f7198f1aa496b8be91bd6125c81d41f7863e006c0e7837303ee223262fc599220a3562629c61307ce0eb414a802907b23e92533cd5b14cd311624d84c883ef46840fb8b6e98871f343f086ba9883126c01841cfa6c61ba40e74be9a24a2e1457d4a4f949e2f5e8d0920c97ab36e475a45138a264582331c66308da196a5e4d16320492e160ea814104112c4e0a69588960b324c7c24b039f924daa57dc9df05c600c22bcd1a10af107de38981f695eb1a146f58c74839f1274a628fa303be073a55acb0911762c2a54fcc4113611aee8ec86bb0779015e0ec93510702015a546c2e31aa92a2e0a6936c926f24dca224a618d1e317a50ec58f22ce4922367c68f0516435218fc263063e0ce616d801a863f098c18f833917920f6452c8c290d9e34b219cc2ef23be22643fc888f0f9a0f6489c92f707d20d942738289143a0fcc1fa80f1061e086419c90070f82246c48b8858943b2f6c5cc8a1d18d21b3e0e48f7a863f098c367801b05b6127496b95370e1a223c3f0831f0a524cfc9b085d7038e4ca461483d925ed0c7e00d86cf063e1444898431f8d9e006c131849d25ae0b6c54792ab0b2211141d6831e949310c42bd856a84c71acc2858d1b0e1a22643fc888d0fae432c44787cd15f60d1c1318f4916462f9c78c859f285652ec11184e7061e03c458946b3a3422dba285c6f30df229820eec2db149212745478d6d26020b6401881dd0d66142c8ff4a678e1a223c3f28cad16dd07de5b48afb16aa07dc5ae4a61a3422c0a527c87527e20a2c5eb4a49815650c250bc49d0a524cfc9b082332a7528165ae85cf13e122ee20c88ba86c727ac06a8363199127ae06a836313d64e0c50b86f7140a479a50bc0d506c627ac9c194751a312816389836301aa351a4f5c69113d603541b18a0505b64912502c36301aa2d9a4f5c0d506c622d66398d4723be29446108675911e22643e687e10ff202ea30dca17188631146638c5286c719d41b189eb1f92186c9c28fc9192204c49b6956b1169186e1b191a10c3627be16d8b3e8fef1fd43fb8ce510e927ae1b18687199a186c16d8b0e916b479c37b8ab48c37186c1b18cd08c370d8c30d91df111e1f3444c87f90fc22fdc05d8c488ceb0d8ca498675199a1c5434387451fe23f246488541156519d61b18cd129260d8c06a94750d1e19d48ef88990ff2223c3f087cd0c3622d405d8bf68ceb0b6c4f5867493b304f41b58619201d22d66218d3517a9186e50b9007140914ee048942c86c71b3c45a83590d1a0d8c2ea85cd0a7646844ec8d7313de186c52793352085186e6b98a4914ce29848ef8707111e186c1c349ef86b20b6c4f789f50e0e181c1c349d9a342175425b89f105b64d645f4947123bd14ee50589d886c7) (ReplayFast.packedGroup 6 0x3b0425d81ed03e20cdc7e88f37047e047c7b383a709ce3f5a15bc17f0c92099e9098ec0848b02246ee805910b21f043b19173006a3f0c5748f930efe4652042ce5b1fad01f600d8ae0808f01f4122804705de021417b82b704cd0bde0518511246e188215bc085048a011c17787ad056e0214122804705de1eb417b8c272a4231e217bd1a1008d0ade6398c211a8a456c29291ac84cf011c6a991a11a8d094633580a280fb2f5c03e87e5048a12c402382850e3e0cc4128870d0da6099ca85425186620a1438f888f11321ee43e6833b05f9091602382b716ee0a141288245245d09c67be83c918dd09460238251056e0cc438f932f04cf1f443de82f6848b09445d48047010a468422183a3111e226406a87cd0ff209f41b591d7026232d412241a1815a50c2023c085008e06845bb8ba904ce09c47be85ed07924bdc2eb935125f63b12138c1a1048a06842218271111d110e5bb870d0e221bdc9368ce2866b1f9c10642718f9a2ddc8eb827d01aa110a133c1a104a22ddc023801b245e1be4386888f0fc20b6c85e82448343011c0d082710012021463c8bc704ce2f1c63c807d034202140e781d926de353c5d28131113a08f4a0a827d0f9a3a7c3fa94c084e3011c0d0827118f21a6c19a8c268d37354c63c8b5f010909c602381a1010a02b438f869b04e21f9463d91df111e21ac944943118ed1a6e0d0835905b60214056853904fa3a7c1a0949b03f629bc13784f3201514e638f82d084e3011c0d0871f04e20f2e7e48a9284e3011c04281f922660f2a0fcd1df1b3e0f34447823d0fc209c45d241a1810a0a4c6398d45034207e429c8c2083f3021414981f903b23df45d28d47079208f46be4539810a0a4c29b83cb86921c446c294771bce22620d0c0850526351463981f900362f040e781a118410cd65bb807d010a07649b78f7d174a04c41e4823d07ea1fd43e6957506d5099e61381a1879630b2023cb6d010a483413387ad161a2c8c38e8b6f079a1bcc3da85d707d21a4c27391df1afa1cec447888d113208645b5885d0ff229d448188ff16961a6c34a83f316d20cd40d08b670a72410ca6f835706aa011ca5347b596da021490682670f5a2c346c18b2284a309446244741851e0a44657424596a22fda042c24521021ed404242458e82524c0638245170e47f492b4b87810a2e1c8ef888f10d61c7ca8947b59416488a19dc36b06621fe43da954323ee0b3c0c68217067515d62ba94a898c7017c0468c629bd3125c92e935695f30ed457c4de784fa1fe485a4c3381424f3c6194d8d8e421fa494d4c2d9b1a04c461691d89b1b02b49c9820d047a36325afc3cd015a2d7c3fa87cd0fc2476497a83bc96bf556c8fa823d06562e9474f81c716bd378e13e915e9bc3028c3b0c66b0ec1376e389930299af03ac8c34b2d9536002459649978b7a265a5b9c3fd09760e0c76f809495cb13b487f4ac9804245aa3c3c79b0f0e045c0e686a38b3a179a1efc31509ce0f7c39186a294f70534649494baa0e252a4f1d3710b31252e572828516e521f618f8ac913c63f9453d47db8e42252c8f346ff8dfe0de43ed887c98fb20d43e68e7d13b3174c4ec4a5d86620a1452e926b2b6d2f2634484c0964b1fe43ea87e9017529ce148907694df0f1c16d867f9b1e07ea256d49d0cfe4adc256467f94de29cc365867f0c4d29ce3168a73164a07649e04b9585220a3c0184b258c5a0bfc3168a73164a462485581e2964b29cc6c792b703f522f608788bc94e729cc3134a8b91a6295a539c601081529be95b949d202528be0c393b694330c2c1618f808eff03c417891c704860cda21ec82f0a050b165379551050a2c920abd0d31699034e162801b0e0e034c9b682c502ae034c69e8a19087a1abe343865d8d1a333221ed4d11fe1034e162801b01a6153c2958149029a0ed457c82b52049034e0a2814d058a006c2a680d310e61dfc0189199202d034e162801b029a05142a680d30d5e10f401782ec887b15340a6877f173d0bae01382e882af0b140ab85292686006c1758b9f087a54ca175c1570efe4db20abc1570dd2464a0abc157268600244398bc90ae61bbc5cf83450f2604c4782871082af0b14376815725e2002464982b50812497c1754409a9d648d2175d519004e0baa0abc52b0dda0b14288910d0a1a12bc0328c9300124c7c15a86b902ad0b16303865d0e0e102417183590dde0e1c6498a2f058a14449784a2f88120b8c303865d0e0e0d643778c93029a0b6c1c392d70d52441432c86c325e2155c50c8573161e335a50cca0b2b15102632e92d7145e286420484a5058a54ca50cca2f0e0e181c50c90f7070e0b1250cca730e0e14a450c8796945f181c35492d7298a126c5178a191dc229cc3348c7c94e74d0c55b4a198c0e0b6450c4a2fa5ae126c30386a9298a314c3058a198a16464232ec6071bb61aa4517901500123bb47178a730cba1b943658a8b0dc2055457a93d507660f9c9828a191729376e33486a9202a54cc63ec6e518f90b1633482c50e0e19726ead0b121423fcc84b901f1c7e138431a8dfe9b9f0dfc6df4dc781460a5214ec28f053a2bac3d24dc584fa1f3a6dac6472785367626a84b3222d140e226850289c71ddc404856509c6558c6bc4a35946a443441e4c6f866231ba228cf7f1f0e11446e34d9b819e4ad26bace891aea)))) (q (q (ReplayFast.packedGroup 6 0xbc1fd8fcb011635a43ff87311e02109408d84b10c2e129c9ec88311fa231c47e14101901646d43ff880d1e020c3425893d91f8503fe29a8fcf07f600ec07580692566202c40980e10ffe1d54136842500ea0a247c940fb80d208f413340f780d208f43bf8648807301a411e81931faa00347eb864901d605fc37386eb00723a0c01a80f707260d641ad8fcd01f635b48f8833b006a3f5c10c80eb03e22dcc7e88fcb006a016404482e50fd60bbc7ed8093062a46da07dcfdf1e6e07c45b98fd11f3a44143f5866281ef01a411e818d1d8249c4324403980d208f40c68ec10c9205fc01c91e3046a0364027811d06b20d6c0a781ed01c33f2c17282ef06020c0c7e18ae9049900e637586e70071030eacc80948133049c1554097897e0216acc9368807305fc7838648801b3d7c0848ddc8003396c0428fd31fae136412280011f9e00e474180991ebe03fc0828ddd1f8600d40618fd1096a003404b832d1f89030e07f8ddd006a041407b80851fa6136412280e1018614047e2882915d245cc44482ef0f5d030e04284431fa50266044805f010a3f4c1228c6501ee02147e984d9048a03ec6ee81011f860c347e580c3105620a48da881b22e602647e88401096a25ac1c1848b0aca3cdc2ce83a31dfd02660428fd301c2033c3408443007e3e4c13693270fd60bbc1e187a90131030e122808501863f4a07dc0851fa6136412280e101f620ac29240fb80d208f412280cd01f503de7ed80f71f8604046ee81051ebe09140428fd3019a22bc41580fb8e9e0bda07bc08900be02147e984d9048a03841878e5f18ca20ac4138f5f0e9e216472a80ff04463cdc6ee8eff0efe25c201cc0011f9e017c7eb8245010a3f4c07d80f91f863d7c01c8fd1011a03dc7ed830f18c903de7e8840101f63f0c07b8ddd010a3f4c7eb82450d263f3426c803b1b3a12cc7e2882b10520b24400881b0846216c4ca403980721d54417816c807302147e984d9048a038401c850682db09140428fd309b2030e0708506807303e47af80f71bba017c0428fd309b20914070882b104e46d42f680fb1f8603dc6ee80851fa603441878fdb0d0200e425483f9111618bc928403981f63f0c1878fdb01ee3774042816d1fa500060428fd31fae136400082b71fa2100c0618e8301ee03ec6ee8fc3061e00e47ed882b10721d3c0b6c0a50f5e3f34574816c81873f5c0428fd309b20914061875b0ebe1d3c41780391f8604140808f5f1bba25c434d818d1d81030e7eb8001056e3f4420180c31bba040407f8fc31ebe0c3c7ed88390d0212c4890803f1b0e3e4c76092df04da276a061c2b71fa2030c0428fd309b2091407087e51f8604147af87c11d8206340fa92a112e11f962018245061e00e47ed882b10721d3c258890d065a22223e0c0851fa6136412280e1257e1a6a3d4c1f11e6d1a6e0348245019a1f044b842b7810a3f4c26c8245019a1a6c41588290e9e200440d91730f523f0c07d810502023a0c7af8ddd096a361c15b89708f8305fc90986488f5302147e9830d061e3f2c3d48e831f9a36dc9b4859d0b5607b47678f368f6b565c48647a981ee377412280851fa63f3401d84b302da0ff44ca84230592216a34dc245010a3f4c0708501096a3a0c07d95f11f8500060428fd31fae13640008e8301ee03ec07c8fc30072377402c8f5f010a3f4c26c824501c2209c2f6c0111caa05fc324833b9fbe3cda008c0591056209c3a78011000601ca01cc245010a57c47e94001810a3f4c7eb84d9048a038404480011dfe016c11188590bd9000604480851fa63f5c26c80e100023d7c07f8ddd00b21a6c72a80391e6e3f2c0928ddd006a09140428fd301c21dfc4b8874d22e6110c19d477f82fe3f7a006cddd006a016404480851fa6136412280e1019e12d404b85011f8a0bbc4138ae91caa00e49df8f3707863f2a000c089010a3f4c7eb84d9048a033c34d87fb00220164000800d1bba04047e1877f1fa212d404b848d05de0bc433793271f251dfe02c8ddd220a1d4e2388fd88d3709140428fd301c217b641385258a02110e25f8fcc848b02147e982451faa11647e642459fb2110c2258db51fb63f340428fd309b6038422d8ddd020203dc07f8fc31d063d7c25f83c50489110e04283379fa63f3c2268fcc8493084c10a8f371e3e3bfa0d3c1a71dfd091601f8d871f263b040d99122810b021435e8fda821305fc324818d24163b02042c085020e3d7c10c80fd1d06040c6ee84e701c204247e1830f04923f547e680591ece1d3c7ec8473019a0cdca1482451f0644147e891a305de433a19bcddd1ebe0bde4b8826782fe19240c6826684933f340848fc3061e040c6ee805901fa3a0c01a8089020e3d7c070845d128a1d2c1248fd709ce086442c424981c2042408180fd1d06041c7af8fcd1bba00d422e894505ee1d443cf874d22e61d3c0c980591f86034406783371e6e07c41098967012a024c12483851ece3f4425882ef07e23b0427285b9277e4c9c7e580531f9e0f043418dbf08061ea48878626866f1d348b9874b1f9a04247e1830f0206377402c80fd1d0600d404481071ebe038419b8f9f10b23f2c10a8eff024a0cec25d8fd10b7a0e8e1e18918867702540f693d2866f13847e885bd22350bde3a987c90e9a45cc3a78fc3061e377402c8ae91f26230c01f91c705e2) (q (ReplayFast.packedGroup 6 0x214c42b882d0f4614040c5848e82bf3f4c08d8fd709b200547ea800d0002057c77f855b02f2088c79b81ff0686089c2ce82570bc206ac4288ddd0e9e4eda0bcc11b1fae00547ea8fd302be3bfc2ad800d1ca644443a893b71bba06ac4df415f8002065c114807f04ae05e46ee411b82be3d7c90f8001002a057c7af822d1fa637740bc811b04ad057e00a804b0002057c77f823700fe571423e415f9fa603cc0c681830096112c0af882b0a11057e7e980151faa057c6ee804b236a2c9c3a98fce831b08547e9800d03da40843cd917326d23a0c10187871e6d057e7e980f30096112c00693b70ea21d543cf882f091e07b40c18508802b012c00a815e831707b40c14015802a067477f81af1ebe3f4c0d98ddd092215947eb84d701e6012c225800d000235a47e6803b276e0fec97e874b0e9a1d543a78777105e4aec741818b1e6e080c6c784c90651062e24885630ad2085402c80f30116045c8d9873106a217f444188310fb224ac1bc4183800212c425f83291d05005600a859482f300340f682051c663a0a0a8c1b31339046e2f3859d001a37749db874b0ff636dc7e884f324c22dec2f7404b802a4aac39340158096377401c8fd3023600547e78fcd001a4edc3aa882f1b3a0542025c11b0002012a0b6c4f90d95005600a8fd500723f4c229811b193615648cf8fd6823700547ea80391fa63f647e6938b02f23f3c23e816d0aba046c0cc8efe82f300342388ddd276e1d544178d9d1fa23e74877864709623f6c26d911682db00547e68fd908963f5401c8fd30a6a00340bc8fcf08e237740b693b682f33f3422580151faa00e47e98535001a0eac4c3416d8ea2211c2c4412389b24b0208dc5590aba3f5c9058efe802b00e47e9853500023f34091858f023612c400a921d1bb9005600a800d00764edc3a687ff1e02057e0948fce8247057c258812282bf00e47e98fcd002a14d4006816d0366057a0b6c0391fa63f3400a8535001a00044ce815f9bba00ec9db874d0ffe3c042108fcf07fa05468828fd0802b0004226845b1f9e00546ee411b9f9a00e47e98535001a048c22581291f9e0fec0a8815f1bba00ec08d93b682bf163c000921c82a33f342c78001097e3a0c19e804f06523d7c0f682031e6e05448c68ddc82a3084c079800d25424eda094c46d1fb1048e7e680391fa614d4006800102463f3c00a91051bba3f4422d803b024f4edc25983fd0235048e7e680391fa614d4000844d07f616640a4819d035e06cc1948eff1ebe3774741803b145e12fc08dd48d0e9903ee3648fc2810b115c8ac897080731b0c7ec400d801a3d7c07d8ddd00720212061c6c11f8500e60068f5f02fe00e412c40938d723f6a01cc11b03da030c74180fb1bba00d40718059011200e47e9800d1ebe05fc7ec86b90d8e3f6c7e1830f0246024c3ab91c1144e0844abd8fd682470bbc1788dc71f25046e01c8fd3021311cc7ec40fb80723f4c0bf9069001a3d7c07d921f1d8104060a9814f0246153a07dcfd5001a3d7c0c290fd1dfd030e0068f5f0186081476080fb1bba060c77f81911faa00e44c18fd281f700347af80c30402081476080391fa605fca3084751faa06147fb8efe818700347af817f0002095c8cb8ddd001a3d7c0bf82291dfe060c9718ec0807300347af817f04b200e40068f5f02fe00041028ec1018637740c190231dfd030e8cb803980723f3204ccfdf1dfd02167ea818b0322315c760403f81d2030a01cc17f000200e4225845b010e377201cce83007e00347af8039097e03a404282ef2b324b9a042c00d1ebe00e425f80e9013207b4042409982fe003412a8f5e807f03ec6ee8e831f8600fc40080fb1bba3f0c7418099007f12fc3ad881d1056222401f89f905de3e4c7ed826d0f5e0c8c1738fd10cde48f204ccfc31bba016425f8041011200347af91b50e9e24343da8ae9059202647608053020204247e78c5700b23bfc0c5846d0236192c6da8fda8237057c64d41099d8200347af817f07f6135c21b8f01130e108c38085350bea054462b861d03fe3bfc4328f370436192c31c41019d820164016810d023a047c77f818b1e6e086c3258fdb0e6a3f3c1fd84d7086e3c044c384230e0217ec31c861d10c902660068f5f0322060c7ea8eff02023f3c2368099055600b40948641088904061fd84230c2638d415540fb9d0603ec7ec40ff85563bfa07dc17f0002021c23c84711faa36047e7403989b613647ed89391fad00360bf8001001a377401c8eff0302487476040e1897e164a01cc17f1fbe00346ee817f000200e4760818f01c23f5207bc00101c34ae47e68f371d8207bc9048075089611d42378fd31ada03cc04b92751d0501d60008086807300346ee800100fd003611e817f00d206340c986491d823f5408e800d1fae00e403a817902ee3f7c46780db1e6e3e742238fcd1fa2119c2d582dd1fa501d601c8069047a064c7ea800d1fae06347608649023a03ac0bf8fcf01ee3cdc07d807502a614d46de8fcd285200ec1fd814f057a013c74181f116e6164c25f8fd109620e447e94075846a0f1c08e80691f9a50a40bc8bdd074256f437885951e6e35b47eb823d041614d40f6823501b23f3c03480ff0abe03841fd803b046a3f2c06d808b043203ac02c806904da040421b81090e9a01d45748301231104261368f9304c2) (ReplayFast.packedGroup 6 0x3f3c214876d0f0a175c2418f930c323f647bb8471039a01d410d8efe816b00547608fd50a82011422c800d009201446ee8f93276e1d343ff8505085102ce27980151d8202f479b811101263a0c7ea800d00023f3407080b50166229c0f680231bba4a141c284a70eda02e42ce929c81c300547608fcd09e602f479b80931d063f5400080f50046012425395671bba167422e843f01c23d7a07acfcd0b7213cc00a8ec1017a3cdc08880931d063f540068001016207b4942876d0f0a045c7af80f5095622a4205859d039a02e410d821d0ede3bfc7e58ddd255249a208bc0151d823f5405e8f3702220034942877104260e2c7e98117046e064a07ac01500020824070c2d5056102f60498e83000203847eb85bd046602f40f683a703ce007c01680af05b61ec205ec0bd1fa63f540498e8301c23f5c27985bd1f9a00547608541008a08cc00080df001a03d477f810f250a1db44048b271f9e573c1708cfd04024a1c7af40f581c23f5c11985bd09e6024c741800112b2049448c80f51f2a0c148bf953481eb024c74180e11fae25641008f5f0b7a24642798fcd0466000406f80bd1fa63f5407a84b103320b843d8419988b200547608541008a0fe420184211f9e065e400882b1ec503d60498e8301c23f5c2de891909e6229c16d84aa81c302f47e980931d063f5400680f5032e08047af821901e6092c3d1882f01c222ba0cbc0f51faa00547608fcd0aae150451c40f581263a0c24180bd1fa606440248fd509b20054760800d000207b46e084b11f9a01142a0845901ea140441591b50ef62004422893b12c61084214858d1f9e3bfc1fc831f09e24bcc2248b7922f903d605e8fd301263a0c0f6848303221e9c07a83011f8506466ee80ef024502f60498e830906000426381911fae02f40f68dc11bba048c0758fe91ebd02f60cb85bf0002024c74181911fae131c7ea80bd2b7a089c6e08f5f1bba0e3c7e640bd832e00549bf800101263a0c2638fd51d8241e405e94af1f9a0d8c2a08a40817b00040498e8303223f5c26384e91faa120c1008f5f017a12a40cc8ddd01d6048a0ccc2d5114d02f600a8ec1001a0fe42018fcd1f9e150422785590179065e00080931d0606447eb84c709d23f5400a8ec1001a43bc2538fcd1f9e0fe42a0844f075d064626385bd0466265c15c802d004607ac16d80b28127024c7af81911fae057c0498f5f03223f5c00a8ec103ea005c7ea8193046e045c3b881a6822f1e740cc40939faa005476080931bba038c08b8f3703e6065a08bc483012607141608fd68127024c20190eb01263f342788fd5002a3b047e98017097e07b40f98f3721f63bfc08b944f1fad045e07484d90ab608ba049cfcd1f9e3f5408b80751dfe157400a8ec1001a113c127823528ce3f642728092822f112c08b8234849f15041d5424d92c6444c49d42359f9e0054760800d1fa6005c07481ed03e63cdc87d8eff05823f5c26b84e3246101d60cf80748323120c0e280151d823f5400680e5043207d400b824b0f3a3f348da893b032107166ee80e3024505f6882817b88d23f62091cfd51fa200547608ddd006e00340bd81231fa505ee7ea80151d82377401b800d000213a40bd8519089601cc3a588090eee20644b18eff09d23f5400a8ec1001a3f342a0893b1f9e28cc877937f02fa07144da417d8cde000492a83090d5a3f6c273863f0d4105ee00a8ec1006e003400084b1098e3a0c7e6845d023607b40fa81f31ebe3fa479b40e188a605ec7e740179fa603a400a8ec1007a003411a8fd51f9a11642a0936901c21d6c00b817c848b135c1224235846a3f4c07480151d8200f41268fcf08de44147e884b509aa0f1404a424d9fa60054760803d09ae3f34122c4bf089a00fa11acfd3001a37747198fcc845f022400a8ec1001a00040878223234a3ecc18487791e2645cc6c38f5e842300547608f3703e63774071800d1f9a38cc1c28fd31faa13a40ffc109242d07c6000825c833b131c0ce8e830eb61d748b9808901ca1dec3cf81ff1e6e58240f841ff801a1fb20f8c1f1046616f487641f19f9e017c00a8ec1001a00047eb8d6d043202643b18fb306123bfc1179078835f13a400081090a31069e00a8ec103de04440068fd5250a3f320cec0151d8212c42638d871d05066600084e9033240647e14199842600346c44193802a3b040c98ddd01d6065e1c28fcc8327005477f8ec1022200347e692850eda1ddc9628191ac123f3a0c7c0f12471063649d956f250902662b28099031715642b281a71fa9062600a8ec1001a08dc11682331dfe3d7c79b81ef091d060e23781b9010d05e69db92151b3905ae27b94be82cf00ec4a2415f9b1e3cda08dc97101c64b0a08bc4771fb1005601c8014812f1b1c35c8fc31fb60c3c8ce40779bba003403b89712b4628f48dc8e8280ff20243bb8435002e059a00ac0151f9901e66ee804b915e004610c80f3001a20ac41680110e9e1e7c4b880790f8e093c741832f1f2646e47e14015802a3f547e9804b08960034000811b1fae13640af8f5f012e3bfc03f8ddd276e0e3c3aa81ed105e060c88b4097843203cc26c800d0ab605e42f285e10b3a025c79b81171ca606243c081ed105e060c2804097801a047c04b818303ca1404118882b1f763f2c3bd83db02d5025e0f68203012e3a0a0bcc0f3001a))) (q (ReplayFast.packedGroup 6 0x1dcc245813f0b3a07b40f7947d1e6d039625d88c0817300447e8808d00ea3f5403c8fcb042e0c5402c8ddd002a3b0405c80e91d06039425d93f30ec503a62258ee6817300447e8808d00ea3f5403c8fcb042e0c5402c8ddd017203cc0728fd31d0637247ec40b980223f440468217062a01646ee83fd002a3b042a08045001a203498a88010f32108425884bb1d0601246e081ed031e4f547e1405980b21174075917102cd01e67eb8001047201e4276900a80f301d47ea8fd31fae00447e880151d8201e47e78fcd0966065c259894080f3000411c84f7201501d67eb807500f202e407480e101c62742074c0b91fae01e40088fd100ea3f3c26e805f011a0054760800109da1464258942904923f6436386b91f863f6c078830f0ec645cc6c380e39dce3a0a05cc0b91fad038600a8ec103ea005a05cc07901720394075853f1d0502e607084ed00223f4403a8fcf09ba100403c8fcd01721e6c3bc874d002a3b04022805f011a003400080731bba09243b1830901c63bfc087816501be2b941198fcb1e6e0f3c8e640e3846e50fa070c0111fa201d47e784dd080201e47e680b910523f4c07995788173206c0088fd1000202e47e984ed0a3212c4351848a8173206c3518db680f304247e680111fa201d47e7800d1fa603cc2598fd908f237749db843d0ea901d60088fd1002a00347e680751fa603cc03c844b08de37749db80938eaa20bcabc407989ee1104202801500ef15542c8407589ee119c220804b90421642008c0151d8201d403b8f5f00223a0c0fa80172c82004474180771ebe005476081f5002e3f340228075001a06bc258819d1bba50a408d401180ee3d7c0498fd70432012c2638fd3012603840f6804b098e3f4c03b8f5f01263f5c26c80791f9e03cc258807501724414280846f00223772049c0791f9e01dc7af8075002a3b048828093089611bc79b8ddd0d4610fa070c0771ebe03cc00680e10495024e119816a80f301dc7af804b098e3f4c2588fcd01c63cdc045821301d203d4049807900020c2406f82391f960c541868fdb1f861a041808b9b05cd03d600a807701c60822074c44d09ae017c9dd40e380f2024c11994be8127012c2638fd31f9a113426b80771ebe03cc25880151d8200347eb80e10432092c28081ed03de20ac0088f37236a377404c898680f3012c2638fd31f9a113426b80771ebe03cc25880151d82003427984951fae038410c824b0a0207b40f788271e6e138ca3e8efe809701dc7af8fcd001a024c7e980f3009613c42798fcf1fae03842268219049607b46e080788097012c0498fd300ee3d7c03a80151d8202e40718fcf21de4414a23859d08de3cdc21f8ddc81c7038c6ee8dc1009601dc00a8d8f0411038e00680931fa63f349db87510f3e135c02f804b00ee3d7c07980151d8200040c480df0612057c045821303de335a025c0771ebe024c7e980f31f9a00347eb821901c2092c0f68dc11bba116c02540e19f9a01d4006879d0e9e4edc6ee80e11afe3f3a070c799017200347e6879d0e9e4edc6ee91b51fae01dc7af8075002a261c04c818b09c602f607b8efe81733f34225844d220a3f3a049c1af00e901de03a80771d06024c27484c703fd024e03a8fd301263f3c0949104812700347e680b91bba4edc3aa882f0e9e03bc02c80771d0601d405e8eff0556024c114801f1e6e022c070821f1fae13cc93040e189ae3f34000880d0612037c27a8fdb061e140c7e184b127a902f626b8075017a00347e680b91bba4edc3a587770e9e03bc02c80011af23f5c6c782b11e6e0c24045821b101902f600a8ec1021a043c07f40b980ee3a0c03a81b924e901de03a80151d8201dc79b81f3002e02d405c844b220a50a205cc01500ea3b0403b8f3703e6005c05a8ddd1f9a0114006811b0962084205ac1b920d101de0448075002a3b0400680931dfe043c1608fd7044601dc6ef830902fa3f3c6b68565234a038c0738ddd1f8606e46bd8fd880ef01d40498eff05823f5c11180151d82043c02d80891f9a011400680011fa6005c07481ed016613647e784f1220a3c4c225846f08da0c248b880768167113426b80b19af215943c088132565024e09282aa80eb3f3405881ed01c2100c27880b9017a3cdc03a8fd7043e0054760811101263a0c7ea800d250a1db43bb878512c6073477f859d094e131c7e9838b016502c60498e830172012403a8fd7017a3cdc7ea80151d82003400080b1098e155c7e98fcd08b2150405a85890ab63bfc54590fb03de3d7a05ac0151d8204440068843108245ec3bb928512c607bc05a40e181263a0c05c804900ea3f5c7ea80151d8200047e7855901c202c425884c71fa63f344c393db1281038603a8fd71faa3f3c00a8ec1017a3cdc088800d03da06347e640b980ea3f5c2418ddd0246064407680fb1fa502d677f80b3a3a63d7a03ac0b301263a0c03a80ad002a3b0405e8f37000202e40f780b48173024c74180b300ea02b47e68001022e02d67af8e8d056101d600a8ec11faa024c74180b31f9a150402284c71fa611642ab84b1017a3cdc088800d000202d405781ed250a1dd440384290c260a5400a80931d0602cc2ab8fcd00023b0405e8f37022212c42638fd3016a02bc0f681171ebe011c0068fd5250a1dcc3a893b71bba011422c85410eea201c21083ff1282) (q (ReplayFast.packedGroup 6 0x166039804919ee1a3c67986010d2232c49b88cf900b20db4023869326ae32b42418ced19f6028c37991df1472223c44c884b0ff2561c1f983f707be16cc2d781ef0dbe3c92039ccf9008e51d467d4059809233dc67c83b705de46846798d0919ea1bd4386888f0f9a56dc56140498e2a1a2c023947b19f100f65708c791a9e2db452e8c268073006c1d68017953640aa00ac4f909de11ea006ce4320b5002e54d8f6880033f3400a8ec100163f542a0800d007237740088fd1002e000401b844b024e05ec7e9400b8002112c01c8ddd002e00447e8800d08ce3f4c03f8fcc8003002c7af80591fa600f40008078807b005c01e8441080a3f3401c8ddd002a117403b8fd4800301647e980151d8200e46ee800d009200447e884df00023f341fe874b0ff6122c2ce8924800301647e98017000201d202cc0111fa23f3401c8ddd001a05e201ecfcd0072377400b80111fa2003427581791fa500e600b8753002a3b047e680111fa200e47e984b3007a3f542a0845900b2132c6464059807a00542ab403d802e002c7af8001030500e60058f5f016a005c23584eb00163d7c01c8eff0452067c95640399faa3f3400b846b00023f642d68f9301c60054760810f00b615040088fd107fa011404684bb0072109c01e87390f920a2404b403d80223f441fe84bb002a3b042a0804500720a0c2134039802a3b04087805b00223f441fe8045011a20143fe87c90e5a09fc04b401780163d7c00a8ec1001a00e401e801700b2067c7e680731faa155c2a089b280e7067c8344059802e002c7af803904523f3c6ee805908ae22fc7ea4059802a3b0400b803d00223f447e7800d12d6204c3aa8049a1ae03b407d4017866e01240058f5f03da005c7418fd3007201cc077805880e700447e8803d1f9e25ac40987550092002c7af81ed002e3a0c01c80151d82003486b8059a3a63772024c03d00163d7c01c822900223f447e78401002a3b04006800121f6095c6ee81a3006e3f5404284571d0625ac1cd880f0ffe3f3442389410a8212c42c594af13d500f60058f5f007208a401e81a3001607c47af403d9f9e3f542ac8fd7007a37747e78fd508ae00e40058f5f04524b6c7e980931f9900f60058f5f21fa00e67e7800b1ebe000477f8049007215942ae8fd71faa06e42f581ed24ea002c7af8e83016a005a01cc049007200547608eff021e00447e88fcf0802137402f800b1ebe0234039896b00b21de440d9173137212342ce866f01623f5c2d58f37017207b41008e83007a0254073809b0e623f0c17782612a4502e60058f5f044e112c00a8ec103ca007c9d08fd5049a3f32058c0b100163d7c11680011d5102c67e780111fa2100426e8eff007201cc21d80590ef2206c24685f9137225ac2258049002a3b04087805f011a00046b48fdb0c6619c42d68f9300861cc413280b10b4e3cda058c05f00223f4404680151d82043c20080430e62002c7af822d0002096c00a8ec1008645cc0058f5f03da08047418281013502661e18dd280b33bfc00a8ec1001a0162039c0151d820034407911100b305a43e293d106da3cdc1f78fca80933bfc7e780111fa20054760800d1bba00dc024942900b225aa024cddd00723bfc7e7800b1ebe15947eb822d00924b6c4e84049802a3b0401b80111fa23f3c26e800d00923f4c07793a900e5024e0088fd1001a01fe9db80ef0125012600582b31ebd00e600a8ec11dfe043c0088fd11f9e13740058f5f001a12c401c8fd31f9a12ec7418049285202c403cc2b31fad0166407881322221d5474a8fb280930054760810f00223f4426e800b1ebe00340248dc1102244040f68f371faa086c227855d250a01fc3b6403980223f442598fcc80173f34005803901c23a0c7e980111fa200340bc853e8017002c01c8fd301e600447e884df002a3b04006844b00b23f3c7e6804507fa12cc0bc85011bba20ac2378801126a3f5202cc44b1f9a00447e88401001600e47e980f309be003425981790a0237744158059236a3afa03ac4b12521016600580150ab202642b2818b017a3f52005cfcd1fae01d40088fd1001613747e784e11fb601647ea80151d8201e46ee8037128a1d343ff80010a820ff42108485087e24dc79b407980223f4400584dd1f9e13547e984e11fb611ac03c4059889601e2005cfcd00b23f6c03a8fd50016112c2278fcf00f336d47ec400b80b23f6c03a8fd51fae005476080010016377401b80eb128a1d443cf81891d51002e02c8fdb00f23f2c061800b01720c347e180e50d8e3f62072c0151d823f5c02c8fdb000201e47e58ea904663cdc0f78111042e01d47ea8fd307163f32005c0751faa00447e880151d82016c0058eff01ca3f4c7e68541096603d2072c05f1f9e3f5400a8ec108d64a547e6945f0a8224ba061c0f301e2030a05ccfd700b23f6c27d80791f96085c0088fd1011a0054760800123b621643e4879901723a0c02480e503da07bc0578f3705de08cc06f831d24ca3f0a072c21700223f4404688590f3200340c7902101873f0c3608fd28173085c00a8ec1001a07d4070818f018501667e680791f960c5410b80751faa00447e8808d002a3b04006854100b2377405c805b0016017c77f8fcf01ca3a0c07480f509663f4c2ab846b125d03d60088fd107fa00547608045001a10843fe88030ff6) (ReplayFast.packedGroup 6 0x1a2c9b98c2480df01b4479933317ed01b65498c27022641bc5f5812718461bd4385888d107e225443388150f66223c41a8093008e01cc48b891b181654742188575225a3794207841b021e088c036806f059a1194167830b054213647c5406f821e245c48d806f117a1de4398834b28ed01b621882a50c7a0b34165863b061e139c03685fd2315024e091827d01260a4c06a8c26824728346138113008e01cc83788d48227024c089811b84fa380c35385988227309c089812718461bd4385888f0f9a024c08d8e850cc1046e5f58a93184e044c08d812718461bd438588950f66048c167806f00da0b2c151888d107e223c3e6836506d61b7436f86f506da246c605843122aa04cc46e41238276309c5f58a930226049c61186f50e162254433888f0f9a048c0ad836506d6268436e86d9026204a45068093184e2fac089812718461bd43858895102a223c0af829d17ee302c752843108ca12f4231415f941a30942ef94ef17ed056e8a18a0c8277309c5f58a930226046c0938c23161a04ec1988bda82530b1c094863a82771bd4385888f0f9a2c34a8586df0dba0dac446883f112a219c3d9836d12360b2c16782a300de01b4605843122aa18dc099c56f09ce088cacd4127a3fa024a091c0a30125046e613811301262e2437c870b111e1f3408d815b1845044e613811317d5046e0918a9281272fac6138093022715ec6054093984e1c44447809302d23082049cbdb17d63084613811302be049c0b38a0d027a01cc0988c0b0dee1c2c446883f111e212c3e6813302760db448b891b02361044a198c150e2e173c9be86871f3230941a58737222205e40498c2282f3302c96b84830f7630a208dcbeb1842049c613811302be26840b3811b141a04f4039813118161bdc385888f0ada2c3442e879306da337461281791846181c16c9191003e02ac1dd81e91cdd05e637b870b112a219c40a888f10ba17d421888dd08c2187c4f695ad08c5046e0b38a0d027a01cc098823d28820f2408d9477068a15542ab86e5037651620b3c16702622f6c8d08711161a223c44c885d0ff2374413e94df184a0b547cd416b911e05a608d94ce82cf046c66c415f98522a4c5f58c21184e161c388888f106a057c0bf94ff0262431a0afc073008e10642c14127824e309a094c4311815049e5fb8c210d1a0f2a091cb89054a0eb480a800082272fac5c486f900122fdc6f7870d0d1a044c0988891135a305208dc2891525045e1da83a48213463c4d240ff8b1e03cc4e640fb896227aa07bc00d13a503d606989c881e715cc2c789bf11d2223c42580f326e6271c07a91bb24be120c24e80f70ada266207bc9c5137e02b44bf85cf26561efa07ac58f01e64dcc4e389b10d1a3f244c640f38b1e03cc4e3942713924dc437186eb0be626fc37b85730e162234865889510ce272c4e786950c9a4a3c07a83e90c6e157c4cf836f1a7503d634a864d251e0fa414f93f907922bd41d440f38b1e26fc37b85730e1622643fc888f10ba272c66e94df0c3209f407989c9139e19a4069897f06c6144421c86930d960cac4d191f513423ff4006852681e7163c4e589bf0dee15cc385888f10ba537c66e861910d61c54079848324be26c425b8ff081e713044e740efa2fe006a074c13d0fa5039e3f18b9481cb0d6466a40c3983a30d205ac6fb0e02348a03ec691110101460e4906280232c545bf83cd1655003600680c301ca00440108359224e02d406180e500420034008835915fa449c04f80e70f5a132426785110d86143435e86c90f4e01448bf8db11bb203a457b807c81d31b947728591255628d48388ab08187127406181df15ed0046073800d0f5a006c9a480e5013e004426484cf0d861b243d38d4d00a236c46ec887d1a89004607280230042006c9a4800d01ce011c0fd87b1224e0d1437580111aae220489b894b06c9027e06780cd013e317a008d1fd002218aa073c5290a9e4db4073804f029646ec2cc40e78a5232ac072c00d0f5a01ac0fd849d092a12643d896192039030e24e873b03be0b8c35e9119057d01f69a993ac8023006c710807d075a352c06182a50021030e00d8bc681735024573828516e902d62de81fa801b003405a80b901ca02b405580c31dca45d2072d5390171030e2e382d71cc1003624a80b90b7a127406186bf067e400c362823904de51ac7f083ad202a006c7ce8001001a352a061c0c3093202e42de80e304da00c4055935509a20b4c28886c30a2a2b94a3592ab0b220eb482940e3860e02ac070c2d70061030e05c8499092a00ac00f961920e502e616d81fb017102f61538ed08173170429780b501563b142e2911f20ed02d60ef84cd05a64752058d1e32aee155204dc04f023e080c0a74097854a0002049c43122aa22f42b740858a3e169203fc0ad066901e662a8d4e80e72b0c0398cf319f2012400489d7196101ce67c8049175e50d413e900919f2006c024ccfb00f2300c0398cf719f2011c37991df28ea22544468c1310ce432c8fe8cf50d2a4a3c1f483c928d601245a58ce3283e130c0f08d65192901e662c807799f2401c67d4075879a0fa2039ccf918b233ec0399007180501ce02482db16950166349927c809331640248baf19f21be4561870d111e1f34997404999f6012467b80730d1e33cc3488cb100b233e45988b2f283d))))) (q (q (q (ReplayFast.packedGroup 6 0x224aa6417592e605d4411826312a625cc41182630d1a22643fc87e104ca24a4045808926ea244413d94750baa234416d8cb511f604c443b427b8d1a22444d6894684cf17342da426584ca25cc4b6826726f509964b6897304ca099e436889104890996132896923fa2592132c08d0cfa25da131c08d01121a349bb424b8fc21e4404580891d86092a130cec31239093e42587e1011602341308ec3049d09863f08ec31221095e26280f684ab23dc42587cd0f72022c046808904fa0bec1b2871f0d161a4436f891f121e16d47ab849d1229093e98d8914849b1e94488424b937a232a124c8fb137a0a4c464424581061c4211ac8a907b908ce7ac8f3d0c6a3d3a116c86f1d3508a61058dbd045a23ba113ce690c6a3e7473842259bc2011a0c6c0f50036098c0ba831f2a6605e629685290a560b6416d850b006105d607a8009008e01cc0ba8c8f082a32e20bac00900e603d4ac6804700364684309868d02f22ccc16d8bd281eb08940c680f5001205d46244225831a03d418f82250afe54444d14225831a03d4004801b063e089c88482110dc22e6403789a3044a31ea113c0f50012312407a9529111e006c8d0868d16464ffc10fc2db00dd063663080f5831a2ed40c68009063e006c10f80f504224f7c37b9511174e2ef44cf868d0e2e15fc990418d844e06349cc80f5063e006c10f8211001254441d98229198226c438b85210afe05842a187950c2e3c22114c68d1f922b5434687170b9a1912113c0f50036468416d8b54831b1be418f801b043e03d4108818d044e0b6c346831f00124684aae8b5d02921c5c2e68c4f2641089e07a8009003646844f7418d829a4d0c37695112a5d03d607a82270d1a3f2456640f580de063411480f4845f3f2453a40f5843e0c7ca88865501e908a62bf8161069d063610f831f0caa0632113c22700de36844478009174e1f8485e4227843e002418f80d3199505d603986f702ea15dc387421f808e0a6c00488e10e22223c8d08b3f06721f84004821f200e2fda10fcbad217a2ffa10ec6db0c3d086e216881e842f184c14a42139bd64752108c52915e205549a1835e8413037413d420384da0c1a005c3e70015025e1d68d4b1d162af404b8baa83ff09b401841f198a2321c6458c67244107ae076830b223a28620f4ca871399079e2fa8a6083bf20f43618276835f490c9e24167827a2802041c1a718aa06bc29b81e70e2a4aac0b391e903be1fdc64887db11a604c413e80d518763744142808283cf4aac2b9868911c2509c288866b0b41077e8f38e8119221bd409e942719cd06be0d38c550d0e2c0a0d3c1af02ce15cca68813103be069c64881e90dee079c792827d0692380c0378d4322c60dec3478b6a83d306bc0f489a71a2d07a60988acf29fe34820d3d4d10262059c76b81e903be534409881670ae6324434481a70dee0714792916324be0d2407b806e834f04c465d916324be03dc0d38d1883d3077c4d381ae83cf1bdc6cb41dfa9a204c40b3857329e23244343859b1c0609f41b587d51132477c68941c9997204ac66041c5a48a4e1c32e41af854e06bc88a85730f6e380c13e8557026220ca0d7cbc50d0e059ca3a9114834f456c606419f935615fc64d4167833e059ca128046833f011c2b9938b033e011c2b981af034e15fc68385cd125a458c2ab8e2d0262009c5aa806f23420d243db8f25284e53da0d7d511008d069e02389c5137e173437b870d1362223c8b185570f9a38b4098802703474764037419f82ce011c2b98d330af90676841806e82cf059c2b9920f0ce615ec6e58b31290a1a940238695033d059e0238573033a1a9490794850ce61bcc2bd870d124a225444688672196059c0cfcaa10cd20df20cec19d008e15cc0cf88791c060a3c1489054833f011c2b985570292282c626419d808e06740cf91152a22344a0cfd165033a009c03780470fc2067c68385a32651067e2bf857b26565444492419d808e15cc35286730af6249455091bb0a2206663348c5c832f266459c8b2283270d1c8a483d3290e0b0c37f41918faa50ba0c7d1d700dd06360698bc283170ef40f791d883134be46fa4183a56e006a0bec00d16ca177c07b8a25288601aa080c1010aad05ee24e917526a505e62c0876481ef03dc8ee416b86ba33a20b4c4f30c0902d637a80b4800f1ac400341678df615420b1c5810da1057e382816280830104122415b8cea30f209dcf15178d04ce0238a4500e504a62fc8ee8810b20d44258084824f26146e641238a524db4a18840704064d82089d38b1a3e4db2079d51b11e1021ea3086b5010d01be0378bda812704f4039406f984e03cc0398093184246840918b0d111e1f3461487130de6044c63e827d141a0d9436e806e812747f40798047024e2c348d08c21012651d4614412798461bd4386888f0f9a03cc023807300da30a4a3a811304fa0dac1b2813d0dba28340378c210cd60a4c5fb8689256e3092089c0f3008e51d4389807300da044c3108511184252f463e8a0c82272fdc06a916c81e7309c0798113184205ac091d1df1851044e0368c27284e1884611827d0dea365a079c06d01e630844d38761160103ce61380f314162a4a079c06d184e468458681310aae15cc0798711026a302c44c8a0d0dee1fe40698c29184651d42fa868d00de430c5fb409380da) (q (ReplayFast.packedGroup 6 0x31e4a118d5282a74b1c0b7408b876a054c045426f801a03dc0fd849304de17a2166c3ad027704ec00042cb9302288a0b7c83b0cd6199431586e90f1a05bc353887a82df05bc3358ee70cca0b2c26386c5058e09dc55692ab27de262a165cc3102dd0b1e2cc86a70b2106763448d4e82df19ac33286c5060e4fbc77380d51ade352c57085671a2210c4653412faa360a3c148819d19262de45ca8aeb273a05bc0978c831d9e0e7a0cec6b7033a205c1da419d833a0b6c16391fd24a10b1e35b83b50d7a13e416384f908fe06f400a407981062a2c03c91eb199d0b1e9558591154a003a0cec6b7076a205c13e82c7033a0a0444787cd23ae284a163cd5314ae01cc349827d027a0dac3e590cb23fa0c64392424f849e279211ac2930469098ea5d8f1909ce0f4c1a387f90faa1d1c1f983f5147644bc078821904c50b0e0ea83dc815f0a2c05742c18d0e4ffa15cd1070dbe4d3a15bc01b012d0ace295926e8183030413b42ab875a37ca0b1d1fd02c65684153416382ae47f40b182a707c20f8c33492d70d52463c0b486cb2c3244f402b42a7801a09ea0b1c00d02c509c64fb8f29169d058e8fe827b07c20baa0abc00d23fa0a0444c87f9111e20d43e6829506c607647be83c902ae270c1518cb5288204c411e836b017222b42eb80571719055e14a83631efa0f2414088990ff2468465081571896550c55c41578502223c41a81630d22055c62d827115890a8e58d8b1d163e24f458c42a1826639ca14fcbd117e50a766fd8b9485370a04447887528ea1c5c69642818e22020c2b9870d0dea1bdc8ef8d132266445468e86690d52182c8bb427f8d66351a13dc29506c509d65838bef1942346c5f8426795322a548d08a6c84cb1f6c36686d92379000e00191868033000c00c411980060462131c0030f4109860018daa84ab000ca26424f800622aa126c0030e6d092e001876a8193000c064424980062032119c00323b5089e00187aa8423000c8e4420fa06e4a4c820419783d205d60cb91a11da5031694c806e818306d43b440bf9ab6153a05ec9512c3102ce0ac936c815f1a3c2a4408d827a0dac99a87c28117165405e40899a822b6c1528bc080cf04c403f40658442009a009c3191ff2352a007c9250bce42ba001c9730006223c0074003800625cc007d1df0e1a1bdc4ab40038fc21ee413280891d86000c00788f71136098430082550c55003e0098003018a1f84132806504fa003c8048260801f0314001801300ca1f84761800e80cb1f8476189730a6a212c3e68265011602341b5836502621b7436f86d3049a098486d871f024616d448a401380061f847618973018a212c045808d0026244c49085b702262452009c7e11d86000c4b9827d01aa0984007c28911bd000e062884b0f9a1ee4045808d0112093c001800f04fa0dac1b281310dbe4db4009826305f6092c49f40138116023447c826711f9003e001824f12e60314448884b0f9a1ee404480d506c650cc0078175113623e477a88fc801f08441324003818a1f34494800304fa0dac09883650dbe093c3dc808926da003c00988fd2b7223aa009c84b0f72022c04680890b6a1c7c2e782fb1191003e6f0829480070314132824f0f9a000c01090092866004c24e800f14ce05340548b131b3206e4107400f90961ee4045808d0112003a009c7cd2866212c3dc808b011a022403284cf009e4db4007c013113623f400788c88027022c046895d11b2003e2e785b480071f34062824904ca000c017802d0a56458c4ef849b0c1a103458284c90ca6119c69a40038f9a0314127889510ce099413d82e301020994171803119260d1c00780bf011602340988145023e04741b59361044e466c03380af0f4e53f48e880d100063ccc75d8daf1e86061c0604003823a047c13280130006022c34086830c564c2413f87070be23e744b4829b046602cc1408f531dee3d446d98f450aca0b2413a40b38da61b74059863a853724a4045838d07323cb47a383f11e7d02ce007808b04663bc479c8da91e763cac0c380b2850318d46d68f311de6224c7a0422784ca0b8c018811f15d6022c0448c891cd61a0434183b31cf246449848969071a089a13fc9730012242a13dc0c50f9a0d9c0988661049e25cc3e6836512ca468446d424f85b60992124c6ed068a50820bac08b011a250c133895c818b1f841328175018a092413d424b8e3e16d2124c175018a0994127824904ca0b6c24e87430495093e3f082651d860b6c487424985b6093a062c27f018a09f41408249011a022c425931b04fa1f843dc892901120bd419888e511d63b0c006825485031ee4494808911f60bd419888e684ff1ee4494808904fe0a0447d942d11cd0a0613f87b90112226c124c8f9011a022c425931b11fa1f843c8826501123b0c4de88f7039e2322062c79112e6022c04480d504921ee44948089018a56ec47340c5811a022c425931b12e603541328601018a092c006895a84ff212c3f08929011602344a7894326362574006897926ea24720bac8990ff225cc258817504fe1744140829b01aa241434888750e2625e214dc08d0116212c98d87e10f9a1ee43c88929011209f413188fd14763b0c4de836b11ea23dc8d588c885031f84761821f04c909fe25887e10f7209944b9894f01aa09f413188fb04f73b0c16d891084c7) (ReplayFast.packedGroup 6 0x26420f2c1f1194e0794140888f0f9a16642ab82118262068a0f8cca7002632840f280d303aa07c41088b350caa09d2108c14902f215520f8cca7002607540f7c2db166507966538013050222446508e7f008e22043468c8e83b70f3435d41d5a3423282009cca71cfe076c140888f11221f3400980a3155a0a141b581e5208a07520f2cca70502223c3e68aad2b6e028c0f2800d00d907965158ca70502223c55688990ff2212c64e8dcb187e47dc64d892503de54520f0c041256d004e30080131665076e6538ba10c02263c31541d580fa323a0e1c285155903a62e980e8835f010495b8016833b088c2b2821082df44d47708e1082d30a044478047025f21d438d8264824b1604039411f877e2e5c43a41178b2e0d82081c71705f103f637c86f51766280c5d180ef8b023ca2073d1e505010216042807281cb00a40c740cb941e1a2c4f340bf895a3d5a04bc09701aa09f4007804b002d025e04b819d199d025ea03800f008201bca0d87ce80f30a0406a888f04fa033a01cc3cd1b19005e00783ad003601041f38016802b0104483803901b208e411b8015012e006c8fe82bb00f1025e0208ed90072036c04b8447254e00b46b24097808200e41f58d4b120e036415d8239046e005472483ad00f309a41d44039802a003c020890722a6179c2f792db01ba13dc27d8949046a0aec00986e90dc629fc97983a90071012e0738280801707a400540158dd6004a007c00f0bce00340209365002a05a42e381e100961bac37187410c59012e0f080410c52546c5ca4015a6ca55048ba400f8082003c31340138082189a007c1fb0dd21bac37186030bfe003c1e382d3002600546b281e103b60574072918f009601e41818c5f012d01e631080148097006c072800d14e6035200ac6030bfe1114375800f05a61b8c3748041120e057400a8e970752006c6a58ca715c2344434b8bc6802b010469b40138dd6003c16183c6801f004c4a880db01a20f2437481fb0082241c2e0800f09de13e400a80a304b6012c18c8ca7215a01e405f92ab215d01e62c881510aa9012e02086930096020c03c8591025e1a9a03cc041120e02fc85782a11249012e2cc857d00960fa47c8404b863207a47c7401592a2010431684f909de034406e85ff0c061b8c9f2847f002a49e40de8c74801f1ba40fd85c11a7a004c4a880db07921bac2ff86e30082241c0078c9f09d613246b286cb0656188413e8d8b024a075408f8117289601cc03c804b085e231c165404b8d4a34f46a5831903e243a41f9822d0fe6432c32f400f8dd217044a880d10082241c27e850f013218b437480410b5a003a009c6eb0bfe1b8c37481fb0082241c928907f0b82012c80186cb00260f848bf918f01fa040c1838099001f079441e800f0a9e4aaa009c01b0025012e92880cd07c603bc009d0bb0025010616e816f0cca010471080ca8083010412882dd02a605bc13e86650096120c0d78d4b280e26bc0e187d10faa21bc390822d1a9e2f24667422d99c21a246b041c3a3ae30d461c8bfd17921a2411641af84fa325c073c88f019f1f340c740c38d2a01d2025c04b02de010416e828f0cd619941ae81af01cd012e128816f00820b740a9827d0cca012c35285e7019e070c81a90490186091466784b90f9d091604194f71ca1030e4d780c3048a020c7f8888d0972432c5ff8bfb251e2fe20e1c319010653dc728806e819f05bc02082dd051e19ac33280cf035f111c06e82ec82770c640418cd8819f010412882dd02de0a3c13e866b0d8606bc2c8813b04ee16b406782ec835f05bc1da828f05220acc575808080970104128815302de1894147829104fa19ac3328e611cc6012c56f88cd0b2204ec0d794ab25b63ec20d7c29d0b5a09da09dd2ab06d1012e22292a5088e00b41cb404185ba05bc312828f052219ac332804100960d6473182b702760e2483b8d3f15bd04ee0b782dd0082012c1ac862505220a3c15b86650cd6398409d8e6304a2054c15781af254a29c456f91cf09da29cc46687692552011c0398591038626a20d7c16f05220a3c73082dd02a619ac3328e4d0b9216449558da303c23b445ca8a29035e2b7a157c6c3055d0ade0b48a7103f50abe14e94af1d150a7672d85c0827716b472d93ac80970b7400d866527de0b32020c66527de0b74065816f060604ec02580d10cca19ac0b7844702a60b74255911b06821adc12893ef04fa0f0c0f2829d00e64aac36182af1b4a0adc8538f551d42421c0209096855f077c4928dd4853b05bc3128291051e19949f7866b05de356c15985532552248c12c857d055d079614785910b32356c159837b053904ee361816f0cca054c147825127de51aca3e839f076a05fc02580cd06e20a4418180d10cd6111c1b682dd0956446c13e82ef010216449558073027636940f282b7924a0c6474c88c7146107967758f8f1d424c1c791413b84ee27f2025c66502a605bc12893ef05ba19aca57804b01b652ac25582b707c6293c0728a9d1729012e33293ef05ba012c065c3ad003604ea025c16f05fe1b0c0b782dd0c4a0d642f381fb02a60944a5782d301be0db412d866b0b5a1adc33293ef04fa13f419384450dca1bc401681e528d6032c9548e8b17c2287c49280832a124f14098804a85bb0b6c0b7827d0cca01bc0c787cb0faa470c44c8c970692))) (q (ReplayFast.packedGroup 6 0x48140268183075a1da20c1c6b907224d5a08fc07f0036046433280f10c0218ac8678a5b04fa54dc0518013018e1d6408f81830aae15542b9851b0e16223c3e6884b240e133c24181a7147627fa0d3c05f0b9e16d40e3836b14a607cc0dd8d74830718040c0d4432409047e00983b10b320f5208cc18300fd03c60d7807e8193017c5ce89ad0ada2d1a03fc18d008731cc6a38bc107a60d1c064950100fe53a495193fd111a22640c0804281932f040bf859b00fe223444c8043a1961f5c021408d80322f02042cb752a862b9a021d2a30f2a010c1a386f91e921fe438994e91c9e0f4c456921104c6167c89784e7061e086431882a901e2092408c854280ff4d34aa94075ac3208c42e140178e26005a02fcd2d00ea0234695805f0036088469240759a56063402fcd2b00ea468402f80751a560234532822500fe34ac8038c6a80ff017c03a868b05de19bc695808d0536009c1128c1680eb01d40378085011a2d7402f866f1a560a0444787cd23ae476413e81311e9a035403f408580be1a1c6958281111e21ac5ae808d251601d43378713010a032406981a7183216ec759408580be1a1c6958281111e21ac5ae808d25160a6c8848d2b0486023203acb5d011a017c3378d2b076e0d6400780750e3e1a1c0e1826f015a0b4c1ac949b198e080c0e883e30cad01d66958281111e21ac046805f2a2601d4697928b0e060a6a03acd2500be34ac389808d01a6011c66d405f9a560a0444c87f9111a432c44a8867111e1f841b686f3011a07b40428227023e2c845858d9f23ea01d4a5a8219061e03c4273805e823f34ac1408227011a088c11091a1023d088e11380851a560a0444c87f90445089e042808d004e02340428d2b04422d748d08d24844731b460d8b6117c62b5a08fcc6b1382305a042c2371a4a0234042811f044609141138c6c848b02b48dd82d50e5608b42cc82d914cd089e0468b5f1835047e08f82db1a51047e08f8d2b200e01ba08fcd2b188e1a34884829a810b0234042811f00de088e16d81cd86b209bc3a1411f810a08dc6958281111e1c4c69280c905b6088c66240c997ea29dc6004085846e021202fc3cd28460ef436e835706aa07343c5878910aa089c06486a100be18ea042c3b7011a34ac140888f0fc21f348eb91d904fa04c47a68245010a047a122cd2b011a090c635868d188d090e140888f047f1f843e68084846f34ac140888f011a033e14980d504fa087c067422394ee33c203fcd2b011a34c48ef915b111e04c43f0807f1986227c34493fe83231a34389925b03222ca210fc2db001d084e1ac917f078e0b840e880de83fb106400941f9911e1f84a1141159b8607f200bc017022902366348a4b1a5607e400d8d3d1a520a04696867500de084c02380730266336c046801313363492109c01b149634a4140888f29de33040be8d250d0e3f2456a41f99a5a34ac10f8013266a07e4385857b1a0d07e65258d2b04261804315827d0c26087c009888f111a226433a87cd107e1fe4037836505b61b7436f8b5d1a0e07e42bd88dd22aa2b5439195428427084c525421f94964dcc69682139a4a084c8d0828116ba19d410f417d801e095c0be85df029601aa109c019063e2efa0fccd2723fa34920f8c66b0c4214449b894270c0224c426841e58d0e544a0e1c66f28ea1a2459e8bf5001e330a0d9c6a50536071416d827a80330db418f8c7306da0c7c6a3801907a60db400d86f90e1a0fa497b888d11321f5c3fc83f3061e139c1e9866f2856086407886a10fe22154125825500ba0dda00cc36d063e1be438688990ff222343eb889510ce0f4c1f4869d25ee2584528942b07e6090c11f80190ef62b6c152906d06ee1b741a98d790c75059e0b38bb083430a2461d419f8af226da0c3c1b303723b9c5c841558a5205520afc1311f35056e6eb8f5d030e3bf2001c3d30fb21fd4458912f228a057c1f98f1929760c4c07885dd0005045643a87211162098a00bc7210faa21d445887d90df617d46b194bb282a0f4c5f38f192496376c08a869f0d3a06042b082608027067c65080a3194e004c0cf8ca1002e011c0d090450bbe522409880831ab633640ad854e8343004c0cf8ca1002e011c65381a10502223c3e681e5208a2ccc2ef813103860daa0f2c047004e182431581db9c3e01ba00bcca70026005c73f81a10502223c43a8ca50d162cca0d0cca70026006a0adc27d058d005e653819f1942004c73f8017001e0a0444787cd10ea0684344815b01aa387c5f2415b80820a4c0ad81d5a71e205c2cc415b994e0a0444787cd195201b48eb827d250607544c9815a83ab28540618a2c8343003c0208bed2836475a0cfc013194e39fc00d82811122067c44086871949067e0cf8ca6810b367c11e81da8027004c6508ca7031a004c6538e7f050222440428ca903422204650868d0342329c1408899145630fc6478b2500de0d640068c9b025632720d0cca71942067e5058aac810b329c00981d503ca067c59982db03e202140d08c9c83e35244a2281f920dd02160238ca705020214447419f8426088c056872b05aa08b40568599033e299c3648202833f329c0cf85992a3212740f8422d829247ea111cca7166e09d48038b1884270d640f783e307c24754622869883df0f1c68781d104250796653801303aa07bc0f241f1876a) (q (ReplayFast.packedGroup 6 0x1fe444b8783111e1f343c891a1167e2c8c4f8899907ea0fdc006830d04fe017c37981370092002c0098587026a533c0ca811481eb03dc34680f50cde063414088990ff2223c41a86132342032407d805f167e2c8c47f899904fe04341e483e307c20fd41f992f707d2475412082470656176c349830f04661b2c42a86a10c5e19b4005819f00920f0c78581312a4d04361ac81ee81f71eb458740f7a34251d45b740f5831a0a0444791a101ea235c5b540f5804e468407a8a0481a3223441f90cb111e212ca1d85d9021a0c548ae40c981ee0324068831e81ef032407b821706c619bc00580fb001a4684009831f0502223441f90cb111e212c08ecb6f140a017c080915d16620c54a698b55021b14842b5915504361efa080c05f2b022dba07bc0c901ee017c38b831f0502223c30991a1140a32cc43a40f7819203d630982a68193032407a8613031a4684023828106b22d4ca3a8aa70f5a017c0958b48819305240c6802726da0d642f3823b01921e4c0f783e123aa1a62064c18d05022244447805f06b2468469c80c90e3e1a340958b3a81eb03d407b40ff93b2174c65e40f7863e14d4068c61301a103d60c691a1004e0a0444c87f901ea03dc02f81f715e20b8c0188147196a2c8a07bc18d0a6a011c2ce8b0f053503d60c68281111e20d40e7805f1176004c28892f1188a2a341f183c305c600c40b584ff0dd2094c51f40e58d1a188a06dc05f050222444d6829b104a172c5058ab281b308ac7a58d5e81a346840238281111e20d43e6804904fe27c44ec9474818b012452880292281026604c8206816355d4062409b990a47640e387cb0e92170a046c2d50a4501d609e8c8480d709dc23e801280cf0a0407e404f911e0a040c6402380ce4762005c023011a01d4058800b009e509c2c2870901fe0ecc12c801b0c024adc23c88b9288644ea027c023001603d45db808d00ea1edc385804f111d002e03a89cd004601ac005809b00bd01d603a944b0b1e023401191bb0f4e466c8e882aa80eb144450e82d90992008c0058a1d291201d42f3944b0b1e153c8b1806b095e44843998d710362006c54d9028811b1d84046409b80de2f1c6888a211aa50236005806b004654442f3807507ce023203ac075063102361d98b2d205101d607a887880d7002c035808d0f26026c03a80808137144ca8880a92b1208340e8825c811b01ac0058145029a02345338a7b006246ec0568027093631147bc8cee811b00bc03ac07505c653ea03ac0ad05c6009a035c00b0bce017c38b802300ea536418c808d0136163ca25814b143a153c16b851b00d6120c2d7884f11420b8c6ab409b876607a412c8f70811b008c0d781f080eb008c07a801b26e60232027c7cd1a01002e50b8df90046013c006800b0e5e364a027d33326da285c6fc91bb013623bc06c82ea8017006c1d9800a8047144401184d1028652f493a804f051a060423f80ff0ae602ac264815301a202049268131013604741da82591ed6036c24a800d11de01d406c819a81b7078c2f388ed063221e47398b632a2d03460a1802309a249d4027828d01fe1324a5e8ac926da2b240158b65015649d41da8259117205dc06d84af05b23102027c04f0046134405584c9297a050c5b281c301a2181c16c919081a3040493a9121095e11fc06d84f5023e03442aa91ef010103462a683b52646190c5cf404f8046134405280ab099252f40a1936d0a522e3c24a88730062293c1da807502e5008e011936d2376050c0069131013623bc06c82e880770a0444787cd01c9008e0a1844b007604340b780232376497c89084af194611fc76a80d10ae603fc334829501ee013c2a6916f028a04ea07bc1430076497c01184af01b6047c2aa80f7076a0c92011c7932376458c07f85730a56008c016816f021a00ec0a1844b24be2f64890829708fe19a409dc3b52242120c8cd8131029e009c36285e702760e545748d7304ce361418c413b8bce056c4768a6310f204eca048ebd14f1056e2f382950632252c0ad410d8d6e04320b7c14302dd04360a1810d02df49d48dd410d807611fc890925e807700ec2aa852d0dca132424b8143021a0204430819702de0ed4135416f85ca2e140b74197a2fe44d2086c27315f100ee26486830d02134424d81c3092e050c93a804f0332153c55b86ef0ae6060423f81f30286474408f804f01fe466c93a85350962112c903814f0c5604341da81971ed600ec7b641f38bce1bc49f7919b0262050c93a844b0a26084c903862b0d8a0ed457482671ae63bbc18c419989a2050c93a854d051a19a424041438b1e5444a2581430a9e052c37286ed03322c1428884d109920b7c34082d90f4e4744a7e81090519078e1ba94d91416493a0ccc51103c654442c791bb03322a820f1c58f2a22153c8b1944b1bf20dec0f1851109920a3425781b112ea037406d828683c7163c6fc91770a9e1bb437486e5056a102492f41c38dda32645bc418188ce478201dcdbb00763be41b68f010ffa1ddc4aa85e711d901d6294915300ea36f496f81e281ef03dc92f411fa42605dc29685548183004c2649105018104663338a1a81fb006c078c07f0232199480480f1014609f4009812501fa1c2c44787cd147604cc4ff4119a56e01fa078c07f002603c408c86650036180431590cf14b6047c0c090cf26da) (ReplayFast.packedGroup 6 0x2456d8aa301060194037834903f22b8a041c00915b6013c14080cf111d01b60f880fc809f006c01180338c024dc407e402395b60026019818d0502224401180090a52020a004c18d0012013c1b1806d0502224401981cb01073bd402f406d80da1554011406d8502223c3e68210809f09f4a1b8033806600246244033806600246684033a00e01bc019801b23be223c43580090046184c027806d25ee33342eb81e5267e06cc0698a6280db0024011801b23be223c435884b10ba0f24a3581c7199a537c0f2867704fa1c8c1b180d303b2343402f87032a29013e02783c90cfe51aa027d2f70bae07ea019c2db009d008e0c68281111e2174011827d001201cc0728c490012008c13e8281111e217403980e529be1f34027803319be475c0454033804601cc02380330012008c13e8281111e217403980e5106a1f3407f8a3080930a0444787cd23ae0a7a019c281111e09f43e6818f06b20a04447885d01ca22643fc8009299e04c465a81c880470124023803300260494140888f106a217420c802300da1644844406d8026013c092861306da0bbc36286c30cda0c1c3b38591202201ac712864f059207ac7f34033808e002401994751f922b2c43f8abe8067013c0048281111e1f340528087009e0024140888f0f9a01b405286870d1a00cc0598083189102ce55d82db1521020e027800906c60a0444c87f9111e1f3414494ff06ca04c41a28cb515b230cc72b8083057e0b641e88b92814b1a1c3468cdf157e369c045c2db17fd01b60048281111e1f34448861300be036c77a806d01162afc6d38bfe811701bc043c28126220d240fc8aa281072fec66f9311157501b6027861305b60712019c04f00120ed4023804910fe2a7c019806d0d8a0a247d7406d860e49d42ca8cfe8067011cab089888047106410e400980120a044478835022a004c0118033001a0532019c04f28ca008c0048281111e013c0198e9f04fa0b4c0af94ce8067013c00480330502223c036827d299e04c43c9936d0aaa53ec29680ab03fd01b6027802300120d6408a83070156029416b8c930102153c0a8861100260af49cf81b51a6a083c361876880470024140888f10d6013c04180870e3e008c2fb867b00da05c4059406d808e021a011c08700121c7c1688281111e282c38e80330fc21f340278023028a0024140888f0f9a01b48ec81310191008e0118136810f022c0438033181e31848038d208117002414088d7111d021e0048281111e20d408a8013264a00cc3e686130116021ca3a8073019204c48ec94ff179d03269b68082811700cc4d7408780660024140888f010e21d43438c36810f0024140888f05820024140888f0f9a475c144803315d9020e019811500260024140888f0f9a223402f8bcd0106475c043808b019218549be408b810e020c0198bcd00120a0444787cd23ae0a24019808b19b62b3a045c0090502223c3e691d705122b4a043c0090502223c3e6808323ae0a243f0804f0046017c019888d0b9e021c06480090502223c3f087cd009e008c521408780be173c2fb89e08107020c1448087009e0024140888f0066022c5e680e7152e1a1c06e40e780be173c4ea40dd81ce0022041c0090502223c019808300be0454009885d0962537c29c8c0f01a230da045c0ad01161e4ca7d408b815a04c4a67827d168200bca7d408780120a044478835022a004c02f88bb00662f34435804f180a3024343928b140e469a019c04f001200cc140888f04fa0b6c3e691d700db04540364033809e00cc043808b015a518c74f408780660ed408a8013021a2d9404380dd0286052c36385990f1d052e00985990fdd050e222910525ad03762cc82590afa33fc5dd4033809e0024140888f022a00cc086861310961f3416c917701ba120c24e849b00be078c5759433010216d42d78373038e39cc0de818681bb184c16c92d70cda34d400984cf01563b9c64986d7041d00ce02780331cda0b6c06e413b892e1aac28684fc81bb045400980090502223c41a804f0276127416c92d701ba02aca4d4033822a004c0048281111a12c40278e9f05b6049402381430296053c2ce8a8f093a0b6406e8fbf29ee164400f80331ab235ac7de909921463394141861518c6146c1a6873c829f045400980090502223c41a814d80be22ec024414b9d3e4b5c354849d0d96249c1834143822a004c0048281111e20d4309866d25ae127409dc05f117601ca08ac14b009e002408a82db00950456004804f2376052c16d80ab0276050c08a805e8287002c0a180728297052c09d800b00120a0444787cd10ba537c29c91d7299e2dc41b2800d0dbe017c00483590502053499e8d50829b04ec00580090502223c41a87cd1ce603fca0f8d02829704ec00580090502223c448828923da05143438047110105165638c7d13c1045616c811482871c5c0048281111e04ec1448c7d13b904ee999804e81170024045908f009104de1448a96822b077406ec2791cc24d849a98a0902f64bcc8a986e301ba05741d4410d848a013a07dc5c100bd03de9ba94b5038e175c2d180f59b7a017a064c6f718fd013e8d080c901ee2c5c07b804f234203d207bc0c900de184c0c68281009e1f341a491d703f20b1207ac7cd1b4e29f2064d1a101921c7c11740c98192184c07a817501ee1a340c682811132)))) (q (q (ReplayFast.packedGroup 6 0x12c03f801900ce007c9f780690d261ab4355805d04260f24066809d19d6051c8fd4069809601fc1ac8019000a019c9f7801b052a0a04447884b0cda008c004868509064e2401095a1078e017c1798879038e3fe499c8d14804300849cb83810e7e4b4c6ec4067800a006c025807f0502223c4258359003219b400480670d0a120c171859b00d24e5c0358d490062045c03c814080d7012c03f8359003219b4002801b00122bc4250897b1bda21e41c4905680d3568454683c700be21e44ef81c7113e16ca033c0050036012c03f829506b2006433680090d261aac109805d0792568488d8879166202e47e0405d850222643fc800907d201360428c808097028c002c04b000a006c16e801b256e012e00488b500360b6c0024049803200246d08bca800b008c02582850092001400480190a7a325ca1a8cd9111e059c3e680c480970124002800913e62d34794857716ad0126002800916ce001414a83630016019c44787cd003219b40048023050a56dc1b58049001a21e42f38fc0809304c43c9800b00262a146158fb708623032002c08300460a14024806d0502223c3e68005031d0126002801b06c63a8c0249355240901261b180050046020c142804700960a0444788910f9a475c1b28b5b0db201f4024404b803603f433580be800b008c0418285010e0a04447889511221f343d983650db2012c002804700fa011c1b190cf00360064011861b06620b3c034804d26e6004a026c44b14b6164495b81890d8e01aa002c08300460a140438281111e1f341b5813126da012c1b190cf003600649b98a5b0026180404393ef19a6020c01182850502223c3e6836b02620d9436f86d910961ee4448836d076e1a942f3920504da01f4313804d03061da403588e308aa0ed40d481bb00ba39cc451800515fe069c452939709be093c17a404b8036020c0118285010e0a0444787cd06d604c41ac8601003212c400681f100be004c025862b0aae15549f789e30dca14cc902920704da027c6f48196809704cc52c8023050a011c13281250502012c52140878066006a041c0830962006c30080190cde4dc40098c97111e223442590cb107e031c08e408386c609f400c8c97111e1f3441a836b0106021c9b9801a810f25f40988363219e006c00c801301e2296c93d859105464814026806b1b36127c8ab8189038211441f88a82810709f400c801b219e4dcc52d811326e6004c86786010202179c9028627009a060c22a4079808e120c24e805f10f22e0a021c05f008e21e42d895151701006600d86a923fa01e4021808302160062041c0091781010e00d860700f240548fe8009008619a432d407980f20d641a28281111e1f848fe80091842022c6a3407980f2024c8fe801b0e0e181c37792d70906146c140888f10960024043838700be227c04140878e0e181c377851b0502011c04380a50cd2055c3cb40a582c6314a03cc01b0c0e1c1c377851b0502223c42591fd001201e400580a480f3006c003860701261c1c3778281111e212c8fe800907ca02cc1c3807900be14b4003851b0e0e1aa496b893309062bec2d7809f0426493a059c01b0c0e1c1c377851b0502223c42591fd0012029602386a925ae3874241808300bd024e00d91fd05b60024140888f0fc2351c03783490117508c6394087911e212c004805f25ae120c041c8790b5d01e68fe800910f100ee005804103a9006e045806f0076020c043808b00f2006c140888f0f9a475c13e802301260104316409380360a0444787cd03e2004c0498125014a56dc8eb827104fa4a0c05989e913f6030c4fa40b3911e1f344c98072814b032c0778b090d163012049c01b0502223c3e685df0262046c1b5407980f2006a045c087010600ec007808b2aae003c00d8281111e20d40f8800d0026017c2c08f0b027a4d9a045c03b010e022c0be8072811700ec00795570105021e01d8087001e009a043c03b00360a0444787cd0526076c06a4083803600ec0118087044a0a0444787cd053621d4a3a82350105021e00d803b010e035413e81690116044c352408b850204bc447408780360a044478087053621d400689ae810f00ec00d8281111e1f3402385df02fa0842041c6d90e2a542c5be404f858e16643ac88170d860302025c88d2196223c425804b01a100ee01d80091a8d00ee004803b1a85012e2ec87bf0ce250ea01dc03b0096006c1ac800914a2477c44794ef1992342c006805f249e04aa025c009007629448ef88990ff2223c3f087cd00de02ec639403b809600ec02781cd0035013e02581c50012351c8ef888f0a8e006c1ac8875008e055444f404b809600ec0048d4700de477c447888d11321f8486587f90106013c63980f7008d020e0048e9f06564612027c0091a8e1bcc2a381c523cd012e13e804b003500ee00d80270075008e0278281111e1f3404180870116021c0278281111e1f341088023009e021c140888f0f9a076c330408b93ba024c0d140878106013c140888f106a277404380731aaa2b32043c02323fa020c4ee804f0502223c3e6808706c609f41b58131026a2634a25801306ca0d2c36986df0dba2b745668281111a20fc44a886706da15ec21891550c6e18ec2b78313055a1df445e40878046013c140888d107e002c8fe800d00262b7402f8ae314922b32041c04f0502) (q (ReplayFast.packedGroup 6 0x1fc1e48715017600d2000c2db00fe1c540008013004a003c07381c50bee007c05d8087082e500a00fc02b00be00941e1801d003e082a015c2db004a003c073807f0b3a03048068086804b000400982db078600745d2800d017e01fc38a800f0056039c3438881226e20dc03980050832403a00fc2db07820b5c1e1832110be22a405080a7171a0384731823901be13cc27b8ade80030b6c1e080010a2209bc264400185b601fc00780e70bee1a1c1e183210002007c05d807f24fa423434986cb0a2e2b945c680db00bd007e00082db00fe003c07385f70d0e0b5c190801d007e026c023801f07c6463c02c86ca803f40541d69225003d000616d800f05ae00740128001007f0c0c14c805301310006012866927de035c16d807f001e039c34382d707860c8404d8047007e0f8c1f583ad0002007c1448ae908e237f200fc01f0042005c03c403f8136011c18380a7001e039c05e807e804b0b6c00780e7017601fc34387150bc601f200ec22b003a009419583c928aa0b6c10f80e700fe2a0404d8687008e00d6874809c804b0c6c00ec081003a0ed400e8035078600940d6820c806b00fc1f0801d004a00d4073822b01423ffc16d8201014e02b412e807f013606dc0dd804705ae01ec0498481017b1adc06285d715e6033a049c04701ce03443a2407ba31e13ac0ef8012807f0eb400e4035843e020200ec22b26960074012ce8d239e036416d827d00fe003c07385f70d0e1c54426802f008d00761908025045601ec00e825d252e03e416d83c1043e026c05e8e5b008e01fc0f681fb1376017c049844b019e41248268e0d1d2212242438035007d007616d80250456094c10f903b12a20d6405e807b00fe026c023801d01a63b1402f80cf2092036e24380868127039c00980d1206240bc702903508be16a424388630125034e07385d71fde13dc06287690025031608480d7120221c403c401d8562007203dc02504563eb481d895106b201ec05ec2db04de546203dc22b1f5a40ec10f80e7037206ac0128557017a01ec06280d30cd2035c35b92d127de000477d81a11bf9034e23d80c588e205b205ec0d1255640ca012c22b020e097412d8081004a06ac0dc8321231e2b9483c8ec51622034a012c3210456041c12d8081043e00948c791d515ca037c1f684d306da02f416d809a817b041c948801301a23fec8169039206a0f54702830f1306097c0768f091d9a043c0ce408184564d2a017c09b005602ec03f803b01ce1a1c38a88810102027c0178529296e02ae144807c8103175c72680ce805f017c077807e805700ec03f80e70d0e026c00680bf019e179c0fd84cf015613243648081005600bc13680e2810301fc38a88751162002c0408c930262153c2cc8aeb01b62e2c062409b813602f4078c00d0bce07ec3a140bd813602ce059809c8173075c02f40b380de2d7c02b409b80fe00ec0738687013602cc04e809f010e015c001c3d91db6017c03483d903da0d1c05c806f0fbe08f462180028167021c04e809b00fe00ec0738687017a2abc06080f7016502f604e809b00fe00ec073868700ae027c03483d3002e030429488a903b239149b686e101e208a405e92bd040a03741d98d950ca102ce02e8017016503de03f805f019e491a078c8a91c8a1b8495e80dd07660584788409b80ae027c37e80f1013a03dc060806f0a520f3492c809a81ef01fc01d80e70d0e03c404e8715007201ba078c07f013e0d640aa805f019e03be29090e7010d00ee01d8de1012d001600293a68163001405840e7800a3512072c0051c95037600289cc81b70014a86403d800a00f2008c0050021035e0028d4a81ab001446240d3800a29aa068c005037d033e00283188197001472e40c9800a388a062c00517bd030e00294f48183001484e40bf800a536205dc005280d02e6002896e816700145dc40a5800a304204fc0051a2102760028c788127001465b408b800a2d12044c005197d021e0028cce810b001451b4083800a295a03fc0051a9d01f60028ae080f30014577406d800a2db2035c00516fd01a60028bc680cf00146704061800a30e202ec0051a45015e0028d5280ab0014682404d800a2ff2025c005180d01260028a108087001454c4033800a29a2016c00516b1008e0028ad080430014554401f800a2a2200dc005148d00666dc805e801314a402f400580360a0444787cd0012001414980d504fa00640c7401b803600cc004c0091a8e0064037800918e6007c4478281229a012200fc23f0009006600d80190442001200cc01f003200241d693ef0112000200fc00506b2006c00c802305b64fbc17182e1003e0764ad08dcf07920f8c01685d717aa171402b873f09464b4c7ff805524022ba200fc01f0032002400d800500420a04447884b05b64fbc1ac8879005a0f241e381c703a2010c9a18e112a22047a00fc0090036006400280210502223c42582db003e0b8c9f7835910f200b41e483c7038e074402180d719d500b614088990ff20024025401f850222643fc80090036001400f802d151a21e41e4804ba5ee0132010c01b05b6012c03f8359003219b40118009052a017437193ef004201841d485450a66166c0d28c1e8043012c03f8019000a006c02e860f27de183437482950cda008c004939700423de4090816b1582045a02ec0050036) (ReplayFast.packedGroup 6 0x5e0f680050a6a16640bf81491dc606f40dd81a91c623e2478e803701d60854087813f0eda1dcc3bb875102ca064c0384015801e00140058003015a295416a872b005608b435180c30b3215f484b400f80ae0274002809b01ce001c037952100d9000e0148007009202cc043801500ae1c7c007809f0052001c002800301390056043800f01ce1a3400b400f80520124002842b013605e400787070c0e1aa432c86692a65003e00280290092026c0bc809f2686027416c80e7001e0014014805900ae021c1e6807b1db6197c01c85d7017200c400a40598052001c03740498052001c037805701ce01b4145809d004700148eb87cb21960d241e69075185e071c01180398dfa452c2eb85d901e900a604e80590002032c014800d01ce018c019808500921a3401c406380b200a400680630002032c073806900ce1a3409687ce80d32c94594808680c7016400080cb00520034073804d0d1a178c021405f8e421fa444091370316492a02cc06d00ae1c4c01480c9001a039c00280590036021444388810fba1ef4424828b007a017c3dd84bb1135017e145819080b300a404380e7001a015c38980290192221c3de807d0a760272014c059000a002c3898717150200a406a40598096003407380af00d9012e02580010162039a025c057010201a2023c005001203d405385d701421ca4343807e807b0024a5b402b801202848ba802781420052012c28500d9006605e954a802b002407d4005813a001402380190e321f748e183492846015a002c005004201ba002c005003201cc0748082800b02740028021002a01dc0254015800a00840658019004a011c3ee88690056009c20e80e7008247f431692b701ae371403f901b02520052015c2932666033a013c0cb00ce00e40264025800a00840128019008e00aa012c02104a24adc01e4005804a01cc02b8713010601b40068019000a3f9472c82b901ce09f41ce40258002032c006801900de031c01c80268033006401280558d2201b2012c055010d006602a802500b2071400ac015012e00641ee405980aa021c34681e101cd014607d805f0132024c0464025800201bc02a802500ce1a3434480e703c201fa012c07300aa021c02880250105015603a807900c60164073868700fe1c7c1a4808f00aa51140fe92270a9600cc0988139015a0b5406e872b23f5023e03c83b700b2039c058807901030f3404e407b91621f8494d407980b2039c347806900d901d602c80e70d1e01b2031c05901ce1a3c036806300d300040374063813e01cc03193330105018e288805901ce1a1c03f871b00c631f406b87f50cd21aa404e8057168647d2031c3490a3a10cc4c94059852601cc034806300fe1a2c036809f002a010402b8083013a01bc07983cd1cca01d402c80be80d3018c03f868b000201b2031d3730b224aac0f08d910286018c02991fd01ae019605e809e80c74adc0508df080a7030c351909680630204018400185b62a04000821f01ce01fc343802f010601cc0558e58805f0b6c01740358122020a014c0a125ad009e0628054804b0274346868901ce01fc0518de3077100860008065000f00d4073800700c6009438b80ae800f0094061800700e6147c0238001004e00d4073868f00422fa496b402181ae001c0398047004a1c5c073803503ce00a401040078016009400080270d46001c69a813b0002009c171800b0002009c003805314ce2ad409085990dda02a40f783210459001e0058001004e001c17092d705c6126c53381210b3240ec5894063808e000401380c100124d0c03d807905c64394aae4035800201b2014c0250b961a3c01a83c90052005a01ac68f004a172c00b868f004a1c5c2e588870f7a0a2c014924b129a08f409883c3011e226a014c359004a172c38b800103da0f1c0e3802901ce1a3c145910b0d9e1f744438063083a107c209833310921ef498d889b004e137c04a866f2b2100a60008064804b01ec00080271bd6009404c80bb014e13ec71c40258002009c03c82e3004a0e040144025804a498405d40258002009c034903b00f20b8c05080d3020a041c012802986be00c45388018804b03340238001004e1cfc1bf900901ce0324340802501ae17d41da80290069009608483b500520092069c0df056208ac4af805e80f301e404080a680d301ec00480a705c64d0c0408120800301a410f80e705b601fc2fb80d300f61abc00083c701361bb402380a709064232069c069010e015c06982db00fd034e10f80e70d1a01a4060871321c6121c3dd809e817701ec05d406985b603c200bc057013a005c03440d1a6ae01fa067c1fd01cd031e0068a4c818b04f401940c38186015a060c5cd010d02fe0e3805e8027116c00940bd8862004a02fc5c300bd02ee2e2805e814f171c02f40a1893a017a04cc4a300bd024e0e9805e8103129402f407b83b2017a03cc52f00bd0166298805e80a71834188400d80a602fc05d8047018e01fc29485550262015c38f800d23fa01bc0ac80d7090613049ad886c80a702ec05f800d01ce02ec02380bf00de01f4484812300fd00fe888824c806b359c426402b80de00a43e7402580261b2c093807d0c9e2ba200fc28b01150076073800f8d1a021a000c00f00020c0416d83c104de526a007c00106020f0c00e820b05b6003c0e280010656))) (q (q (ReplayFast.packedGroup 4 0x12c00b80070006173400f808b00460132001c0570002009c2ec85210dfa012c00b8007003a0274389800301ce1c843ee8a5f23523ddc08187d5107e0f4c1eb801101ca0dac2b5857102220052013c04b002e001c00e8001001e039c044802d014a173414587ce802f012c03680290001005602d87210faa0a2c33c910b06ca061402283fd069600fc0b24001802a000400b800d004e027200bc005002a026c0008057013a01bc04f83cd00121bf400b827d00a2175c8f9401580da0054003809d00ae039c145802300dd005600680050012005402b401d801e0072013c02700560f3402b4027804e010a00bc017110900ae00680cb013a003c073802b0066019c346805e80570034065809d001e039c03480850d1a3632013c0cb001e039c6bb804c802f00f40e388b30071003e013806d001e005c014c717001a02bc0734027800202740138057079a01ba013c001002e009c02b809f1cca01ba013c00f0105005e02b800f000a005c0178009001a00560738713002a001200bc05700de020400780cb001a039ca768005008e071c1de87e9116e1c848a586870bae009c03f4015a65a01b2007c015001e001c002801700561aac1044017800a002c0078007002a0c5c0a18057013a000c35180c3207e005c029857d26761b943cb866d2135) (ReplayFast.packedGroup 3 0x1e0008005000e003c005806d0d1601fc80491fd0d46030c06b875900ca0004002800b256e046483d8e3100261b0c849400f80aa021a003c09f000e00840078011002a015c04380c30d46035c00b8d5d00fd005e00080d726e6286c05b80bd006a3a7200ad1fd00010046000802d011601ac29085cd0bb21bf45558f7721ce1a4c24180d0801f001c010800d00020014005871723fa05f406180d7201202d413e894d0fba04c441f85570ae6006404f4007800e0004002806100ba030c6f085210daa00ca003c00700de1c5c0008005079a46a402f8de10035001e006800380023784002400181ce003c04e80570002)) (q (ReplayFast.packedGroup 1 0x15c0368003000e1a4404340038e2601b4001800d0e421fe444387bd00fa00944a6833123ee0bf40fa8082800f001c0008005001215542a7800b009d) (ReplayFast.packedGroup 0 0xc000800500824adc01d4003813a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41865 : (runProg 6 (evenMask 217) (s41865,get4 s41865 0) p41865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h48 h52 h64 h84 h85 h90 h98 h107 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s41865 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R Z7693 u28 28),(R u1 Z3 1)⟩,⟨Z680,Z4960,Z680,Z680⟩,⟨(R u1 Z1672 1),Z5543,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),Z6838,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z189,Z3833,(R Z7808 u98 98),Z189⟩,⟨(R u26 Z869 26),(R (R Z5089 u84 84) u96 96),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1870 u98 98),(R (R Z5642 u96 96) u127 127),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u85 Z2761 85),Z6941,(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4226 u48 48) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u85 Z1105 85),Z5218,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R Z2052 u48 48),(R Z5777 u124 124),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3032 57),Z7218,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z547,Z4745,Z547,Z547⟩,⟨Z1369,(R Z5418 u96 96),Z1369,Z1369⟩,⟨Z2256,Z6730,Z2256,Z2256⟩,⟨Z3430,(R (R Z7466 u52 52) u98 98),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3670,(R Z7728 u52 52),(R u65 Z22 65)⟩,⟨(R u7 Z722 7),(R Z4986 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,(R (R Z5566 u48 48) u112 112),Z1734,Z1734⟩,⟨(R Z2585 u58 58),(R Z6857 u98 98),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨Z287,Z3874,Z7837,Z287⟩,⟨Z921,(R (R (R Z5118 u84 84) u96 96) u107 107),Z921,Z921⟩,⟨Z1909,(R (R Z5687 u48 48) u112 112),Z1909,Z1909⟩,⟨(R Z2848 u56 56),Z7031,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4419 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5239 u96 96),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u57 Z2095 57),(R (R Z5813 u107 107) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7283,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z578,(R (R Z4819 u48 48) u112 112),Z578,Z578⟩,⟨Z1389,(R (R Z5447 u48 48) u112 112),Z1389,Z1389⟩,⟨Z2297,Z6760,Z2297,Z2297⟩,⟨Z3473,Z7518,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3725,(R (R Z7752 u28 28) u52 52),(R u1 Z42 1)⟩,⟨Z764,(R Z5019 u124 124),Z764,Z764⟩,⟨(R Z1813 u107 107),(R (R Z5597 u96 96) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2642,(R Z6879 u52 52),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z309 7),(R Z4014 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z969,(R (R Z5148 u84 84) u107 107),Z969,Z969⟩,⟨Z1942,(R (R Z5725 u48 48) u112 112),Z1942,Z1942⟩,⟨(R u120 Z2914 120),(R Z7097 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z467,(R (R Z4526 u48 48) u112 112),Z467,Z467⟩,⟨(R u120 Z1224 120),Z5262,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2151,(R (R Z5838 u48 48) u112 112),Z2151,Z2151⟩,⟨Z3331,Z7346,Z3331,Z3331⟩⟩,⟨⟨Z594,(R Z4870 u107 107),Z594,Z594⟩,⟨(R u85 Z1484 85),(R (R Z5488 u48 48) u112 112),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6786,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3545,(R Z7564 u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3780,(R Z7772 u98 98),(R u71 (R u65 Z115 65) 71)⟩,⟨Z811,Z5047,Z811,Z811⟩,⟨(R Z1839 u52 52),(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2664,Z6897,Z2664,Z2664⟩⟩,⟨⟨Z334,(R Z4142 u84 84),Z334,Z334⟩,⟨(R u85 Z1064 85),(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u7 Z1993 7),(R (R Z5752 u124 124) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7153,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z503,(R (R Z4649 u48 48) u112 112),Z503,Z503⟩,⟨(R u121 Z1280 121),Z5288,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2202,(R (R Z5871 u124 124) u127 127),Z2202,Z2202⟩,⟨Z3382,(R Z7415 u98 98),Z3382,Z3382⟩⟩,⟨⟨Z644,(R Z4917 u84 84),Z644,Z644⟩,⟨Z1590,(R (R Z5519 u96 96) u124 124),Z1590,Z1590⟩,⟨(R Z2423 u48 48),(R Z6810 u98 98),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3591,Z7604,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3642,Z7701,(R u1 Z7 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z4970 u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5550 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z6843 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3841,(R (R Z7813 u52 52) u98 98),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u26 Z879 26),(R (R Z5100 u84 84) u124 124),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1885,(R (R Z5649 u96 96) u127 127),Z1885,Z1885⟩,⟨(R u62 Z2780 62),(R Z6994 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4342 u48 48) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1129,Z5225,Z1129,Z1129⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R Z5795 u107 107) u127 127),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R Z7249 u28 28) u98 98),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z553,(R Z4757 u84 84),Z553,Z553⟩,⟨Z1374,(R (R Z5424 u48 48) u112 112),Z1374,Z1374⟩,⟨(R Z2264 u48 48),Z6735,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3446,Z7471,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R Z7738 u28 28),(R u65 Z27 65)⟩,⟨(R u71 Z736 71),Z4991,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1738,(R (R (R Z5571 u48 48) u112 112) u127 127),Z1738,Z1738⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z6861 u52 52) u98 98),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨Z291,Z3878,(R Z7844 u52 52),Z291⟩,⟨Z932,(R (R (R Z5125 u84 84) u96 96) u124 124),Z932,Z932⟩,⟨(R Z1920 u69 69),(R (R (R Z5692 u48 48) u112 112) u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u120 Z2852 120),Z7046,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4443 u48 48) u96 96) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R Z5243 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),(R (R Z5819 u48 48) u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3234 u64 64),(R Z7292 u52 52),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z582,Z4838,Z582,Z582⟩,⟨Z1393,Z5460,Z1393,Z1393⟩,⟨Z2306,Z6766,Z2306,Z2306⟩,⟨Z3501,(R Z7526 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R Z7756 u28 28),(R u65 Z62 65)⟩,⟨Z779,(R (R Z5028 u107 107) u127 127),Z779,Z779⟩,⟨(R Z1817 u107 107),(R (R (R Z5601 u48 48) u96 96) u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2646,Z6884,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z317 7),Z4055,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z982,(R (R Z5155 u84 84) u124 124),Z982,Z982⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R Z5732 u48 48) u112 112),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R u128 (R u120 Z2924 120) 128),Z7121,(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨Z479,(R (R Z4561 u48 48) u112 112),Z479,Z479⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5268 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2161 u58 58),(R (R Z5843 u48 48) u112 112),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3341,(R Z7358 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z609,(R (R Z4884 u48 48) u112 112),Z609,Z609⟩,⟨Z1553,(R (R (R Z5493 u48 48) u112 112) u127 127),Z1553,Z1553⟩,⟨(R Z2347 u125 125),(R Z6791 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3550,(R Z7586 u52 52),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3801,Z7783,Z141⟩,⟨(R u1 Z827 1),(R (R Z5056 u124 124) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1850,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1850,Z1850⟩,⟨(R u120 Z2698 120),Z6919,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4154 u84 84) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R (R Z5186 u84 84) u127 127),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R u71 Z2007 71),(R Z5757 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),Z7158,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z517,(R (R Z4655 u48 48) u112 112),Z517,Z517⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5293 u48 48) u112 112),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2209,(R Z6411 u28 28),Z2209,Z2209⟩,⟨Z3388,(R Z7444 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z650 u69 69),(R Z4924 u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5524,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6814,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3596,(R (R Z7610 u52 52) u98 98),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R Z7708 u98 98),(R u1 Z13 1)⟩,⟨Z705,(R Z4977 u124 124),Z705,Z705⟩,⟨Z1715,(R (R Z5557 u107 107) u124 124),Z1715,Z1715⟩,⟨Z2556,(R Z6847 u28 28),Z2556,Z2556⟩⟩,⟨⟨Z267,Z3860,Z7823,Z267⟩,⟨Z909,(R Z5104 u84 84),Z909,Z909⟩,⟨Z1897,Z5659,Z1897,Z1897⟩,⟨(R u62 Z2792 62),(R Z6998 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4383,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),Z5230,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2068 120),(R (R (R (R Z5800 u48 48) u107 107) u112 112) u124 124),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7255 u28 28) u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z561,(R Z4764 u84 84),Z561,Z561⟩,⟨Z1378,(R Z5429 u124 124),Z1378,Z1378⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),Z6741,(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3452,(R Z7484 u52 52),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3703,(R (R Z7743 u28 28) u98 98),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z745 71),(R (R Z5005 u48 48) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,(R Z5579 u124 124),Z1773,Z1773⟩,⟨Z2626,Z6866,Z2626,Z2626⟩⟩,⟨⟨(R Z295 u69 69),Z3882,Z7850,(R Z295 u69 69)⟩,⟨Z942,(R (R Z5137 u84 84) u127 127),Z942,Z942⟩,⟨Z1924,(R (R Z5710 u48 48) u112 112),Z1924,Z1924⟩,⟨Z2863,Z7063,Z2863,Z2863⟩⟩,⟨⟨Z440,Z4474,Z440,Z440⟩,⟨Z1193,(R Z5249 u107 107),Z1193,Z1193⟩,⟨(R u121 Z2128 121),Z5824,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,Z7300,Z3319,Z3319⟩⟩,⟨⟨Z586,(R (R Z4852 u48 48) u112 112),Z586,Z586⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),Z5467,(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z2318,Z6774,Z2318,Z2318⟩,⟨Z3508,(R Z7530 u28 28),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3753,(R Z7763 u28 28),(R u65 Z67 65)⟩,⟨Z785,(R (R Z5036 u48 48) u112 112),Z785,Z785⟩,⟨Z1822,(R (R Z5606 u96 96) u124 124),Z1822,Z1822⟩,⟨Z2655,Z6888,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z322 71),Z4083,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u85 Z1050 85),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z5737 u48 48) u112 112) u127 127),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R u57 Z2940 57),(R Z7133 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z488,Z4575,Z488,Z488⟩,⟨(R u57 Z1250 57),(R Z5275 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R (R Z5849 u48 48) u112 112) u127 127),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3355,Z7382,Z3355,Z3355⟩⟩,⟨⟨Z628,(R Z4900 u127 127),Z628,Z628⟩,⟨Z1559,(R (R Z5508 u124 124) u127 127),Z1559,Z1559⟩,⟨(R u62 Z2365 62),Z6800,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3568,(R Z7591 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z162,Z3808,(R Z7792 u52 52),Z162⟩,⟨(R u65 Z847 65),(R Z5062 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1854,(R (R Z5631 u96 96) u127 127),Z1854,Z1854⟩,⟨Z2722,Z6925,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4182 u84 84) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1088,Z5208,Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z5764,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,Z7175,Z3018,Z3018⟩⟩,⟨⟨Z525,(R (R (R Z4666 u48 48) u112 112) u124 124),Z525,Z525⟩,⟨Z1353,Z5299,Z1353,Z1353⟩,⟨Z2215,Z6716,Z2215,Z2215⟩,⟨Z3415,(R Z7450 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z654,(R (R Z4930 u48 48) u112 112),Z654,Z654⟩,⟨Z1614,(R Z5531 u127 127),Z1614,Z1614⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6829 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3613,Z7623,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,Z7714,(R u1 Z17 1)⟩,⟨(R u7 Z714 7),(R Z4981 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,Z5561,Z1726,Z1726⟩,⟨Z2579,Z6851,Z2579,Z2579⟩⟩,⟨⟨Z271,Z3864,(R Z7828 u52 52),Z271⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5113 u84 84) u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1902,(R Z5670 u124 124),Z1902,Z1902⟩,⟨Z2839,(R Z7012 u98 98),Z2839,Z2839⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4394 u48 48) u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1161 71),(R Z5235 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u112 112),(R (R Z5806 u107 107) u127 127),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7270 u52 52) u98 98),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z574,(R (R Z4777 u48 48) u112 112),Z574,Z574⟩,⟨Z1385,(R (R (R Z5436 u48 48) u96 96) u112 112),Z1385,Z1385⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z6754 u28 28),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3469,(R Z7499 u52 52),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,(R (R Z7747 u28 28) u98 98),(R u1 Z38 1)⟩,⟨(R u71 Z751 71),(R (R Z5014 u48 48) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1790,(R (R Z5586 u124 124) u127 127),Z1790,Z1790⟩,⟨(R Z2635 u52 52),Z6874,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3923 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z964 u84 84),(R Z5142 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1930,(R (R (R Z5718 u48 48) u107 107) u112 112),Z1930,Z1930⟩,⟨(R u120 Z2910 120),Z7075,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u26 Z456 26),Z4498,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1205 u56 56),Z5258,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2141,(R Z5831 u127 127),Z2141,Z2141⟩,⟨Z3325,(R Z7324 u98 98),Z3325,Z3325⟩⟩,⟨⟨Z590,Z4863,Z590,Z590⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R Z5479 u107 107) u124 124),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2332,Z6782,Z2332,Z2332⟩,⟨Z3528,Z7553,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3763,(R Z7767 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R (R Z5041 u48 48) u112 112) u127 127),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1829,(R (R (R Z5610 u48 48) u96 96) u112 112),Z1829,Z1829⟩,⟨Z2660,(R Z6893 u98 98),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z330 71),Z4099,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u85 Z1056 85),(R (R Z5171 u84 84) u127 127),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u7 Z1986 7),(R Z5745 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2944 57),(R Z7147 u98 98),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4622 u48 48) u112 112),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u121 Z1274 121),(R (R Z5283 u107 107) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,(R Z5859 u127 127),Z2194,Z2194⟩,⟨Z3373,Z7396,Z3373,Z3373⟩⟩,⟨⟨Z635,(R Z4910 u84 84),Z635,Z635⟩,⟨Z1566,(R Z5513 u96 96),Z1566,Z1566⟩,⟨Z2413,(R Z6804 u52 52),Z2413,Z2413⟩,⟨Z3574,(R (R Z7595 u28 28) u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z166,Z3823,(R Z7799 u98 98),Z166⟩,⟨(R u85 (R u65 Z854 65) 85),(R Z5069 u84 84),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1864,(R (R (R (R Z5636 u48 48) u96 96) u112 112) u124 124),Z1864,Z1864⟩,⟨(R Z2743 u21 21),Z6931,(R Z2743 u21 21),(R Z2743 u21 21)⟩⟩,⟨⟨(R u71 Z362 71),Z4211,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1100 u21 21) u30 30),Z5214,(R (R Z1100 u21 21) u30 30),(R (R Z1100 u21 21) u30 30)⟩,⟨(R u71 Z2022 71),(R (R (R Z5772 u48 48) u112 112) u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),(R Z7192 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4691 u127 127),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1363 u28 28),(R Z5306 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2246,Z6724,Z2246,Z2246⟩,⟨Z3424,Z7460,Z3424,Z3424⟩⟩,⟨⟨Z667,(R Z4935 u124 124),Z667,Z667⟩,⟨Z1659,Z5537,Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z6833,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,(R Z7630 u52 52),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R Z7694 u28 28),(R u1 Z4 1)⟩,⟨Z683,Z4961,Z683,Z683⟩,⟨(R u65 Z1698 65),(R (R Z5544 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),(R Z6839 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z190 u84 84),Z3835,(R Z7809 u98 98),(R Z190 u84 84)⟩,⟨(R u26 Z873 26),(R Z5092 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1871,(R (R Z5645 u96 96) u124 124),Z1871,Z1871⟩,⟨(R u85 Z2764 85),(R Z6961 u28 28),(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4227 u48 48) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u85 Z1108 85),(R Z5221 u127 127),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R Z2053 u56 56),(R Z5785 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3033 57),Z7220,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z548,Z4746,Z548,Z548⟩,⟨Z1370,Z5419,Z1370,Z1370⟩,⟨Z2257,Z6731,Z2257,Z2257⟩,⟨Z3437,Z7468,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3672,Z7729,(R u65 Z23 65)⟩,⟨(R u7 Z723 7),(R Z4987 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,(R (R Z5567 u48 48) u112 112),Z1735,Z1735⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6858 u98 98),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩⟩,⟨⟨Z288,Z3875,(R Z7838 u52 52),Z288⟩,⟨Z924,(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),Z924,Z924⟩,⟨Z1911,(R (R Z5688 u48 48) u112 112),Z1911,Z1911⟩,⟨(R Z2849 u56 56),(R Z7032 u52 52),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4422 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R (R Z5240 u48 48) u96 96) u112 112),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u57 Z2097 57),(R (R (R Z5816 u107 107) u124 124) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3231,Z7287,Z3231,Z3231⟩⟩,⟨⟨Z579,(R (R (R Z4831 u48 48) u96 96) u112 112),Z579,Z579⟩,⟨Z1390,Z5449,Z1390,Z1390⟩,⟨Z2299,Z6761,Z2299,Z2299⟩,⟨Z3475,(R Z7520 u52 52),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3726,(R Z7753 u28 28),(R u1 Z43 1)⟩,⟨Z770,(R (R (R Z5022 u48 48) u107 107) u112 112),Z770,Z770⟩,⟨Z1814,(R Z5598 u96 96),Z1814,Z1814⟩,⟨Z2643,Z6880,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4022 u48 48) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z971,(R (R (R Z5150 u48 48) u84 84) u112 112),Z971,Z971⟩,⟨Z1943,Z5726,Z1943,Z1943⟩,⟨(R u128 (R u120 Z2921 120) 128),Z7100,(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩⟩,⟨⟨Z470,Z4531,Z470,Z470⟩,⟨(R (R Z1229 u84 84) u96 96),Z5264,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2154,(R (R Z5839 u48 48) u112 112),Z2154,Z2154⟩,⟨Z3333,Z7347,Z3333,Z3333⟩⟩,⟨⟨Z597,(R (R Z4874 u107 107) u124 124),Z597,Z597⟩,⟨(R u85 Z1487 85),(R (R Z5489 u48 48) u112 112),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6787,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3546,(R Z7578 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3782,Z7776,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z814 1),(R Z5049 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1842 u52 52),(R (R Z5619 u96 96) u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2665,Z6898,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z335 7),(R Z4143 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u85 Z1067 85),(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u7 Z1995 7),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z7155,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z512,(R (R Z4650 u48 48) u112 112),Z512,Z512⟩,⟨(R u26 Z1296 26),(R Z5290 u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2204,Z6003,Z2204,Z2204⟩,⟨Z3384,Z7416,Z3384,Z3384⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4919 u84 84) u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1591,(R (R Z5520 u96 96) u127 127),Z1591,Z1591⟩,⟨(R Z2425 u48 48),Z6811,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3593,(R Z7605 u98 98),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,Z7704,(R u1 Z9 1)⟩,⟨(R (R Z702 u94 94) u110 110),Z4971,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R (R (R Z5552 u48 48) u107 107) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R Z6844 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R Z7814 u98 98),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u26 Z882 26),(R (R Z5101 u84 84) u127 127),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1893,(R (R (R Z5652 u96 96) u124 124) u127 127),Z1893,Z1893⟩,⟨(R u62 Z2781 62),(R Z6995 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z386,Z4347,Z386,Z386⟩,⟨(R u7 Z1135 7),Z5227,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2057,(R (R (R Z5796 u48 48) u107 107) u112 112),Z2057,Z2057⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7250 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z555,(R Z4758 u84 84),Z555,Z555⟩,⟨Z1375,Z5425,Z1375,Z1375⟩,⟨Z2266,Z6737,Z2266,Z2266⟩,⟨Z3447,(R Z7472 u52 52),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R (R Z7739 u28 28) u52 52),(R u65 Z31 65)⟩,⟨(R u71 Z739 71),(R (R Z4995 u48 48) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,Z5572,Z1765,Z1765⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z6863,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩⟩,⟨⟨Z292,Z3879,Z7845,Z292⟩,⟨Z935,(R Z5128 u84 84),Z935,Z935⟩,⟨(R Z1921 u69 69),(R Z5696 u124 124),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u120 Z2854 120),(R Z7058 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4469,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R (R Z5245 u96 96) u124 124),Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R (R (R Z5821 u48 48) u112 112) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3235 u64 64),Z7294,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z583,(R (R Z4842 u48 48) u112 112),Z583,Z583⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5462 u124 124),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2310,(R Z6771 u98 98),Z2310,Z2310⟩,⟨Z3503,(R Z7527 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R Z7759 u28 28),(R u65 Z63 65)⟩,⟨(R Z780 u48 48),(R (R Z5029 u48 48) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1818,(R Z5602 u96 96),Z1818,Z1818⟩,⟨Z2647,Z6885,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z319 71),Z4067,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5156 u84 84) u127 127),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R Z5733 u48 48) u112 112),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u120 (R Z2927 u118 118) 120),(R Z7128 u28 28),(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨Z481,(R (R Z4562 u48 48) u112 112),Z481,Z481⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5270 u48 48) u112 112),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2162 u58 58),(R (R (R Z5845 u48 48) u112 112) u124 124),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3351,(R Z7370 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z620,(R (R Z4885 u48 48) u112 112),Z620,Z620⟩,⟨Z1554,Z5494,Z1554,Z1554⟩,⟨(R u62 Z2354 62),Z6795,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3563,(R Z7588 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z155,Z3803,Z7787,Z155⟩,⟨(R u65 Z840 65),(R Z5058 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1851,(R Z5626 u96 96),Z1851,Z1851⟩,⟨(R u120 Z2704 120),(R Z6922 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4159 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5188 u84 84) u124 124),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u71 Z2010 71),(R (R Z5759 u107 107) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),Z7167,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z518,(R (R Z4658 u48 48) u112 112),Z518,Z518⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5294 u48 48) u112 112),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2210,(R Z6695 u52 52),Z2210,Z2210⟩,⟨Z3390,(R (R Z7445 u28 28) u98 98),Z3390,Z3390⟩⟩,⟨⟨(R Z651 u69 69),Z4926,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5525 u48 48) u112 112),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6815,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3609,Z7613,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R (R Z7710 u52 52) u98 98),(R u1 Z14 1)⟩,⟨(R u7 Z707 7),(R Z4978 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1720,(R (R Z5558 u107 107) u127 127),Z1720,Z1720⟩,⟨Z2560,(R Z6848 u98 98),Z2560,Z2560⟩⟩,⟨⟨Z268,Z3861,Z7824,Z268⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5108 u48 48) u84 84) u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1898,(R Z5661 u124 124),Z1898,Z1898⟩,⟨Z2825,(R (R Z6999 u28 28) u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z395 1),(R Z4387 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1148 7),Z5231,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2069,(R (R (R (R Z5801 u48 48) u107 107) u112 112) u127 127),Z2069,Z2069⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7264,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z564,(R (R Z4767 u84 84) u127 127),Z564,Z564⟩,⟨Z1379,(R Z5431 u96 96),Z1379,Z1379⟩,⟨(R (R Z2290 u107 107) u112 112),Z6743,(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,⟨Z3454,(R Z7491 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3707,(R (R Z7744 u28 28) u98 98),Z35⟩,⟨(R u71 Z746 71),Z5006,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1779,(R Z5580 u127 127),Z1779,Z1779⟩,⟨Z2630,(R Z6867 u52 52),Z2630,Z2630⟩⟩,⟨⟨(R Z296 u69 69),Z3883,(R Z7851 u52 52),(R Z296 u69 69)⟩,⟨Z943,(R Z5138 u84 84),Z943,Z943⟩,⟨Z1925,Z5711,Z1925,Z1925⟩,⟨Z2864,Z7067,Z2864,Z2864⟩⟩,⟨⟨(R u26 Z446 26),Z4482,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1196,(R (R Z5251 u48 48) u112 112),Z1196,Z1196⟩,⟨(R Z2131 u107 107),(R Z5826 u124 124),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3321,Z7301,Z3321,Z3321⟩⟩,⟨⟨Z587,(R Z4859 u107 107),Z587,Z587⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),Z5468,(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2319,Z6778,Z2319,Z2319⟩,⟨Z3512,Z7535,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,(R (R Z7764 u28 28) u52 52),(R u65 Z69 65)⟩,⟨Z795,(R (R Z5037 u48 48) u112 112),Z795,Z795⟩,⟨Z1823,(R (R Z5607 u96 96) u127 127),Z1823,Z1823⟩,⟨Z2656,Z6890,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4093 u48 48) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u85 Z1051 85),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1977,Z5739,Z1977,Z1977⟩,⟨(R u57 Z2941 57),(R Z7134 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4587 u127 127),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u57 Z1251 57),(R Z5276 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2186 u98 98) u122 122),(R (R (R (R Z5852 u48 48) u112 112) u124 124) u127 127),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3357,Z7391,Z3357,Z3357⟩⟩,⟨⟨Z629,(R Z4904 u84 84),Z629,Z629⟩,⟨Z1560,(R Z5509 u96 96),Z1560,Z1560⟩,⟨(R u62 Z2367 62),Z6801,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3569,(R Z7592 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z163,Z3809,Z7793,Z163⟩,⟨(R u85 (R u65 Z849 65) 85),(R Z5063 u84 84),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1861,(R (R (R Z5632 u48 48) u96 96) u112 112),Z1861,Z1861⟩,⟨Z2731,Z6926,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4186 u84 84) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1092,(R Z5209 u96 96),Z1092,Z1092⟩,⟨(R u71 Z2018 71),(R (R Z5768 u48 48) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),Z7181,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z531,(R (R (R Z4667 u48 48) u112 112) u124 124),Z531,Z531⟩,⟨Z1355,(R Z5301 u124 124),Z1355,Z1355⟩,⟨Z2242,Z6720,Z2242,Z2242⟩,⟨Z3417,(R (R Z7451 u28 28) u52 52),Z3417,Z3417⟩⟩,⟨⟨Z657,Z4931,Z657,Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5532,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6830,Z2507,Z2507⟩,⟨Z3614,Z7627,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R Z7716 u52 52),(R u1 Z18 1)⟩,⟨(R u7 Z716 7),(R (R Z4982 u96 96) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1727,Z5562,Z1727,Z1727⟩,⟨(R (R Z2581 u52 52) u58 58),Z6852,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩⟩,⟨⟨Z272,Z3866,(R Z7830 u52 52),Z272⟩,⟨(R Z915 u90 90),(R (R Z5114 u84 84) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1903,(R (R (R Z5673 u48 48) u107 107) u112 112),Z1903,Z1903⟩,⟨Z2840,Z7017,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4395 u48 48) u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1163 71),(R Z5236 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R (R Z5809 u107 107) u124 124),Z2083,Z2083⟩,⟨(R u62 Z3181 62),Z7273,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z575,Z4778,Z575,Z575⟩,⟨Z1386,(R Z5437 u96 96),Z1386,Z1386⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6756 u98 98),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3470,(R Z7512 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,(R Z7749 u28 28),(R u1 Z39 1)⟩,⟨Z754,Z5015,Z754,Z754⟩,⟨Z1791,(R Z5587 u96 96),Z1791,Z1791⟩,⟨(R Z2637 u52 52),Z6875,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z305 7),Z3931,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z966 u84 84),(R Z5144 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,(R Z5719 u107 107),Z1931,Z1931⟩,⟨(R u120 Z2911 120),Z7077,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u26 Z457 26),(R Z4506 u124 124),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R Z1206 u56 56),(R Z5259 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2145,(R Z5833 u124 124),Z2145,Z2145⟩,⟨Z3326,Z7327,Z3326,Z3326⟩⟩,⟨⟨Z591,Z4864,Z591,Z591⟩,⟨(R Z1470 u30 30),(R (R Z5480 u107 107) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2334,(R Z6783 u28 28),Z2334,Z2334⟩,⟨Z3530,Z7561,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3775,(R (R Z7768 u28 28) u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z808 u96 96) u112 112),Z5043,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1831,(R Z5611 u96 96),Z1831,Z1831⟩,⟨Z2661,Z6894,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z331 71),(R Z4123 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u85 Z1058 85),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u7 Z1987 7),(R Z5746 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),(R Z7148 u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z493,(R (R Z4623 u48 48) u112 112),Z493,Z493⟩,⟨(R u121 Z1276 121),(R (R Z5284 u107 107) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,(R (R Z5862 u124 124) u127 127),Z2196,Z2196⟩,⟨Z3375,Z7404,Z3375,Z3375⟩⟩,⟨⟨Z637,(R Z4911 u84 84),Z637,Z637⟩,⟨Z1571,(R (R (R Z5514 u48 48) u96 96) u112 112),Z1571,Z1571⟩,⟨Z2415,Z6807,Z2415,Z2415⟩,⟨Z3575,(R Z7596 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z182,Z3824,(R Z7800 u98 98),Z182⟩,⟨(R u85 (R u65 Z856 65) 85),(R (R Z5071 u84 84) u124 124),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R Z1865 u98 98),(R (R (R (R Z5637 u48 48) u96 96) u112 112) u127 127),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2744 u21 21),(R Z6936 u28 28),(R Z2744 u21 21),(R Z2744 u21 21)⟩⟩,⟨⟨(R u71 Z363 71),Z4215,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1101 u21 21) u30 30),(R (R Z5215 u48 48) u112 112),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R u71 Z2023 71),(R (R (R Z5773 u48 48) u112 112) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),Z7195,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4719 u127 127),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1364 u28 28),(R Z5308 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2250,Z6725,Z2250,Z2250⟩,⟨Z3425,(R Z7461 u98 98),Z3425,Z3425⟩⟩,⟨⟨(R Z677 u30 30),(R Z4936 u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u1 Z1663 1),Z5538,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),Z6834,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3620,(R (R Z7689 u28 28) u98 98),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R (R Z7695 u28 28) u52 52),(R u1 Z5 1)⟩,⟨Z689,Z4968,Z689,Z689⟩,⟨(R u65 Z1700 65),Z5547,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),(R (R Z6840 u28 28) u98 98),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z191 u84 84),Z3837,(R (R Z7810 u52 52) u98 98),(R Z191 u84 84)⟩,⟨(R u26 Z875 26),(R (R (R Z5095 u48 48) u84 84) u112 112),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1873,(R (R Z5646 u96 96) u127 127),Z1873,Z1873⟩,⟨(R (R Z2766 u118 118) u125 125),Z6985,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4231,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,(R Z5222 u96 96),Z1114,Z1114⟩,⟨(R (R Z2054 u48 48) u56 56),(R (R Z5788 u124 124) u127 127),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z3034 57),Z7241,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z550,(R (R Z4755 u84 84) u96 96),Z550,Z550⟩,⟨Z1372,Z5420,Z1372,Z1372⟩,⟨Z2258,Z6732,Z2258,Z2258⟩,⟨Z3441,Z7469,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3677,(R (R Z7733 u28 28) u98 98),(R u65 Z25 65)⟩,⟨(R u7 Z725 7),(R (R Z4989 u96 96) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1736,(R (R Z5568 u48 48) u112 112),Z1736,Z1736⟩,⟨Z2590,(R Z6859 u98 98),Z2590,Z2590⟩⟩,⟨⟨Z289,Z3876,Z7839,Z289⟩,⟨Z926,(R (R Z5121 u84 84) u96 96),Z926,Z926⟩,⟨Z1914,(R (R Z5689 u48 48) u112 112),Z1914,Z1914⟩,⟨(R Z2850 u56 56),Z7033,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4431 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R Z5241 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),(R (R Z5817 u48 48) u112 112),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3232 u64 64),(R Z7288 u52 52),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z580,(R Z4832 u96 96),Z580,Z580⟩,⟨Z1391,(R Z5453 u127 127),Z1391,Z1391⟩,⟨Z2300,(R Z6762 u52 52),Z2300,Z2300⟩,⟨Z3488,(R Z7522 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3727,(R Z7754 u28 28),(R u1 Z44 1)⟩,⟨Z772,(R Z5025 u107 107),Z772,Z772⟩,⟨(R Z1815 u107 107),(R (R Z5599 u96 96) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2644,(R Z6881 u52 52),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z315 7),(R Z4042 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z973,(R Z5151 u84 84),Z973,Z973⟩,⟨Z1949,Z5728,Z1949,Z1949⟩,⟨(R u128 (R u120 Z2922 120) 128),Z7106,(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩⟩,⟨⟨Z473,(R Z4554 u107 107),Z473,Z473⟩,⟨Z1235,(R Z5266 u124 124),Z1235,Z1235⟩,⟨(R Z2157 u58 58),(R (R (R Z5841 u48 48) u112 112) u124 124),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3337,Z7352,Z3337,Z3337⟩⟩,⟨⟨Z598,(R (R Z4876 u48 48) u112 112),Z598,Z598⟩,⟨(R u85 Z1490 85),(R (R Z5490 u48 48) u112 112),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6788,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3547,Z7581,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3786,Z7777,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z819 1),(R Z5052 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1843 u52 52),(R (R Z5621 u96 96) u107 107),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u120 Z2693 120),(R Z6899 u52 52),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4147 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R Z5181 u84 84) u124 124),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u7 Z1996 7),(R Z5755 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),(R Z7156 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z514,(R (R Z4651 u48 48) u112 112),Z514,Z514⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5291 u127 127),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2207,Z6031,Z2207,Z2207⟩,⟨Z3385,(R Z7436 u98 98),Z3385,Z3385⟩⟩,⟨⟨(R Z647 u69 69),Z4922,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1600 u96 96),Z5521,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2426 u48 48),Z6812,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3594,(R Z7607 u98 98),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,(R Z7705 u98 98),(R u1 Z11 1)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z4972 u48 48) u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1706 u98 98),(R Z5553 u107 107),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u121 Z2550 121),(R Z6845 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,(R Z7821 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z887,(R (R Z5102 u84 84) u96 96),Z887,Z887⟩,⟨Z1894,Z5653,Z1894,Z1894⟩,⟨(R u62 Z2789 62),(R Z6996 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z387,Z4374,Z387,Z387⟩,⟨(R u7 Z1137 7),(R (R Z5228 u48 48) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2059 120),(R (R (R Z5797 u48 48) u107 107) u112 112),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7253 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z557,(R (R (R Z4761 u48 48) u84 84) u112 112),Z557,Z557⟩,⟨Z1376,Z5426,Z1376,Z1376⟩,⟨(R Z2268 u48 48),(R Z6738 u28 28),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3449,Z7479,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,(R (R Z7741 u28 28) u98 98),(R u65 Z32 65)⟩,⟨(R u71 Z740 71),Z4997,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1767,Z5573,Z1767,Z1767⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),Z6864,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩⟩,⟨⟨Z293,Z3880,(R Z7846 u52 52),Z293⟩,⟨Z938,(R (R (R Z5131 u48 48) u84 84) u112 112),Z938,Z938⟩,⟨(R Z1922 u69 69),(R Z5704 u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u120 Z2855 120),(R Z7060 u98 98),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4470,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1183,(R (R Z5246 u96 96) u127 127),Z1183,Z1183⟩,⟨(R u121 Z2119 121),(R (R (R Z5822 u48 48) u112 112) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,(R Z7297 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z584,Z4845,Z584,Z584⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z5463 u127 127),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2313,Z6772,Z2313,Z2313⟩,⟨Z3505,(R Z7528 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R Z7760 u28 28),(R u65 Z64 65)⟩,⟨(R Z782 u48 48),Z5030,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1819,(R Z5603 u96 96),Z1819,Z1819⟩,⟨Z2648,Z6886,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z320 71),Z4077,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5734 u48 48) u112 112),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2938 57),(R (R Z7129 u28 28) u98 98),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z484,(R (R Z4563 u48 48) u112 112),Z484,Z484⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5271,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2166,(R (R (R Z5846 u48 48) u112 112) u127 127),Z2166,Z2166⟩,⟨Z3352,Z7378,Z3352,Z3352⟩⟩,⟨⟨Z621,(R (R (R Z4887 u48 48) u112 112) u124 124),Z621,Z621⟩,⟨Z1557,(R Z5498 u127 127),Z1557,Z1557⟩,⟨(R u62 Z2356 62),(R Z6796 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3564,(R (R Z7589 u28 28) u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z160,Z3805,Z7790,Z160⟩,⟨(R u85 (R u65 Z843 65) 85),(R Z5059 u84 84),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1852,(R Z5628 u96 96),Z1852,Z1852⟩,⟨(R (R Z2716 u84 84) u124 124),Z6923,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z5189 u84 84) u127 127),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u71 Z2012 71),(R (R Z5761 u48 48) u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),(R Z7168 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z519,(R (R Z4659 u48 48) u112 112),Z519,Z519⟩,⟨Z1341,(R (R (R Z5296 u48 48) u112 112) u124 124),Z1341,Z1341⟩,⟨Z2212,Z6713,Z2212,Z2212⟩,⟨Z3412,(R Z7446 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z652,Z4927,Z652,Z652⟩,⟨(R (R Z1604 u96 96) u127 127),Z5528,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6816 u52 52),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3611,Z7614,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3656,Z7712,(R u1 Z15 1)⟩,⟨(R u7 Z710 7),(R Z4979 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,(R (R Z5559 u48 48) u112 112),Z1723,Z1723⟩,⟨Z2567,Z6849,Z2567,Z2567⟩⟩,⟨⟨Z269,Z3862,(R Z7825 u52 52),Z269⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5109 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1899,(R (R Z5665 u48 48) u112 112),Z1899,Z1899⟩,⟨Z2836,Z7002,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z396 1),Z4391,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1149 7),(R Z5233 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2072 120),(R Z5802 u107 107),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7265 u98 98),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z572 u28 28),Z4774,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1381,(R Z5432 u96 96),Z1381,Z1381⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),Z6745,(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3455,Z7494,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R (R Z7745 u28 28) u98 98),(R u1 Z36 1)⟩,⟨(R u71 Z748 71),Z5008,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,(R Z5582 u124 124),Z1787,Z1787⟩,⟨Z2632,(R Z6872 u52 52),Z2632,Z2632⟩⟩,⟨⟨(R Z297 u69 69),Z3884,(R Z7852 u52 52),(R Z297 u69 69)⟩,⟨Z958,(R (R Z5139 u84 84) u107 107),Z958,Z958⟩,⟨Z1928,Z5713,Z1928,Z1928⟩,⟨(R Z2877 u127 127),(R Z7072 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4486 u48 48) u112 112),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1199,Z5253,Z1199,Z1199⟩,⟨Z2136,(R Z5827 u127 127),Z2136,Z2136⟩,⟨Z3322,Z7302,Z3322,Z3322⟩⟩,⟨⟨Z588,(R (R Z4861 u48 48) u112 112),Z588,Z588⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R Z5474 u48 48) u107 107) u112 112),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2320,Z6779,Z2320,Z2320⟩,⟨Z3515,Z7548,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3756,(R Z7765 u28 28),(R Z87 u98 98)⟩,⟨(R Z805 u96 96),(R (R Z5038 u48 48) u112 112),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1825,(R (R Z5608 u96 96) u107 107),Z1825,Z1825⟩,⟨Z2658,(R Z6891 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4094 u48 48) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u85 Z1053 85),(R (R (R Z5165 u48 48) u84 84) u112 112),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u7 Z1981 7),(R Z5741 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2942 57),(R Z7136 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4594 u48 48) u107 107) u112 112),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u57 Z1253 57),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z5855 u124 124),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3359,Z7392,Z3359,Z3359⟩⟩,⟨⟨Z631,(R Z4907 u84 84),Z631,Z631⟩,⟨Z1562,(R Z5510 u96 96),Z1562,Z1562⟩,⟨(R u62 Z2368 62),Z6802,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3570,(R Z7593 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z164,Z3818,Z7795,Z164⟩,⟨(R u65 Z851 65),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1862,(R (R (R Z5633 u48 48) u96 96) u112 112),Z1862,Z1862⟩,⟨Z2740,Z6927,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z344 7),Z4195,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1097 u21 21) u30 30),Z5211,(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨(R u71 Z2019 71),(R (R Z5769 u48 48) u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z7182,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z540,(R (R (R Z4670 u48 48) u112 112) u127 127),Z540,Z540⟩,⟨Z1358,(R Z5302 u127 127),Z1358,Z1358⟩,⟨Z2244,(R Z6721 u28 28),Z2244,Z2244⟩,⟨Z3420,Z7454,Z3420,Z3420⟩⟩,⟨⟨Z663,Z4932,Z663,Z663⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5534,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6831 u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,(R Z7628 u52 52),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,Z7723,(R u65 Z19 65)⟩,⟨(R u7 Z719 7),(R (R (R Z4984 u48 48) u96 96) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R Z5564 u124 124),Z1729,Z1729⟩,⟨(R (R Z2582 u52 52) u58 58),Z6853,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩⟩,⟨⟨Z284,Z3868,Z7831,Z284⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5116 u84 84) u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1905,(R (R Z5680 u48 48) u112 112),Z1905,Z1905⟩,⟨Z2842,Z7019,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z415 65),Z4399,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),(R Z5237 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),(R (R Z5810 u107 107) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3182 62),Z7275,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z576,(R Z4782 u124 124),Z576,Z576⟩,⟨Z1387,(R Z5438 u96 96),Z1387,Z1387⟩,⟨Z2295,Z6757,Z2295,Z2295⟩,⟨Z3471,Z7515,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3715,(R Z7750 u28 28),(R u1 Z40 1)⟩,⟨Z758,Z5016,Z758,Z758⟩,⟨Z1794,(R Z5588 u96 96),Z1794,Z1794⟩,⟨(R Z2638 u52 52),(R Z6876 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3939 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z967 u84 84),(R (R Z5146 u84 84) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1936,(R Z5721 u107 107),Z1936,Z1936⟩,⟨(R u128 (R u120 Z2912 120) 128),Z7081,(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4510 u127 127),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1207 u56 56),Z5260,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2147,(R Z5834 u127 127),Z2147,Z2147⟩,⟨Z3327,Z7329,Z3327,Z3327⟩⟩,⟨⟨Z592,(R Z4866 u124 124),Z592,Z592⟩,⟨(R (R Z1471 u21 21) u30 30),(R (R Z5481 u48 48) u112 112),(R (R Z1471 u21 21) u30 30),(R (R Z1471 u21 21) u30 30)⟩,⟨Z2336,Z6784,Z2336,Z2336⟩,⟨Z3531,(R Z7562 u52 52),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3776,(R Z7769 u98 98),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5045 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1833,(R Z5612 u96 96),Z1833,Z1833⟩,⟨Z2662,Z6895,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z332 71),(R Z4131 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u85 Z1060 85),(R (R (R Z5173 u48 48) u84 84) u112 112),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u7 Z1990 7),(R Z5748 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R (R Z7150 u52 52) u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z499,Z4627,Z499,Z499⟩,⟨(R u121 Z1277 121),(R (R Z5285 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,(R Z5865 u127 127),Z2198,Z2198⟩,⟨Z3376,Z7408,Z3376,Z3376⟩⟩,⟨⟨Z638,(R (R (R Z4914 u48 48) u84 84) u112 112),Z638,Z638⟩,⟨Z1574,(R Z5516 u96 96),Z1574,Z1574⟩,⟨Z2418,(R Z6808 u28 28),Z2418,Z2418⟩,⟨Z3579,Z7600,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z185,Z3825,(R (R Z7801 u52 52) u98 98),Z185⟩,⟨Z864,(R (R Z5072 u84 84) u127 127),Z864,Z864⟩,⟨(R Z1866 u98 98),(R Z5638 u96 96),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2745 u21 21),(R Z6938 u98 98),(R Z2745 u21 21),(R Z2745 u21 21)⟩⟩,⟨⟨(R u71 Z364 71),Z4223,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1102 u30 30),Z5216,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2024,Z5774,Z2024,Z2024⟩,⟨(R u57 Z3030 57),Z7212,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4734,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1365 u28 28),(R Z5309 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2251,Z6726,Z2251,Z2251⟩,⟨Z3427,(R Z7463 u98 98),Z3427,Z3427⟩⟩,⟨⟨(R Z678 u30 30),(R Z4953 u96 96),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1666 1),(R Z5540 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),Z6835,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3632,(R Z7690 u28 28),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,Z7698,(R u1 Z6 1)⟩,⟨(R Z700 u110 110),Z4969,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1701 65),(R Z5549 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),(R Z6841 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z192 u84 84),Z3839,(R Z7812 u98 98),(R Z192 u84 84)⟩,⟨Z877,(R Z5096 u84 84),Z877,Z877⟩,⟨Z1879,(R (R Z5648 u96 96) u124 124),Z1879,Z1879⟩,⟨(R u62 Z2777 62),(R (R Z6993 u28 28) u98 98),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4322,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5223,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R (R Z5789 u48 48) u107 107) u112 112),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z3059 121),(R Z7248 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z551,(R Z4756 u84 84),Z551,Z551⟩,⟨Z1373,(R Z5422 u107 107),Z1373,Z1373⟩,⟨Z2262,Z6733,Z2262,Z2262⟩,⟨Z3443,Z7470,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R Z7737 u28 28),(R u65 Z26 65)⟩,⟨(R u71 Z733 71),(R (R Z4990 u96 96) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1737,(R (R (R Z5570 u48 48) u112 112) u124 124),Z1737,Z1737⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z6860 u98 98),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩⟩,⟨⟨Z290,Z3877,Z7843,Z290⟩,⟨Z928,(R (R Z5123 u84 84) u96 96),Z928,Z928⟩,⟨(R Z1919 u69 69),(R (R (R Z5691 u48 48) u112 112) u124 124),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2851,(R Z7043 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4442 u48 48) u96 96) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R Z5242 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2105,(R (R Z5818 u48 48) u112 112),Z2105,Z2105⟩,⟨(R Z3233 u64 64),Z7289,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z581,(R Z4834 u96 96),Z581,Z581⟩,⟨Z1392,(R (R Z5457 u48 48) u112 112),Z1392,Z1392⟩,⟨Z2304,Z6764,Z2304,Z2304⟩,⟨Z3498,(R Z7524 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R Z7755 u28 28),(R u1 Z45 1)⟩,⟨Z775,(R (R Z5027 u107 107) u124 124),Z775,Z775⟩,⟨(R Z1816 u107 107),(R Z5600 u96 96),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2645,(R Z6883 u52 52),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z316 7),(R Z4046 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z976,(R Z5153 u84 84),Z976,Z976⟩,⟨Z1954,(R Z5730 u124 124),Z1954,Z1954⟩,⟨(R u120 Z2923 120),(R Z7118 u28 28),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨Z477,Z4559,Z477,Z477⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5267 u127 127),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2159 u58 58),(R (R (R Z5842 u48 48) u112 112) u127 127),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3339,(R Z7353 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z599,(R (R Z4883 u48 48) u112 112),Z599,Z599⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5492 u48 48) u112 112) u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6789,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3548,Z7584,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,Z7778,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z825 1),(R Z5053 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1849,(R (R (R Z5624 u96 96) u107 107) u127 127),Z1849,Z1849⟩,⟨Z2695,Z6900,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z337 7),(R Z4151 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R (R Z5182 u84 84) u127 127),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u7 Z1997 7),(R Z5756 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z7157,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z515,(R (R Z4654 u48 48) u112 112),Z515,Z515⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5292 u48 48) u112 112),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2208,(R Z6363 u28 28),Z2208,Z2208⟩,⟨Z3386,Z7437,Z3386,Z3386⟩⟩,⟨⟨(R Z649 u69 69),Z4923,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5523 u107 107),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6813,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3595,(R Z7608 u98 98),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R Z7707 u98 98),(R u1 Z12 1)⟩,⟨(R (R Z704 u94 94) u110 110),Z4975,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1714,(R Z5555 u107 107),Z1714,Z1714⟩,⟨(R u121 Z2551 121),(R (R Z6846 u28 28) u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z247,Z3859,Z7822,Z247⟩,⟨Z897,(R Z5103 u84 84),Z897,Z897⟩,⟨Z1895,(R (R Z5656 u48 48) u112 112),Z1895,Z1895⟩,⟨(R u62 Z2790 62),(R Z6997 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4379,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),Z5229,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2062 120),(R (R (R Z5798 u48 48) u107 107) u112 112),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7254 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z559,(R Z4762 u84 84),Z559,Z559⟩,⟨Z1377,Z5427,Z1377,Z1377⟩,⟨Z2283,(R Z6740 u98 98),Z2283,Z2283⟩,⟨Z3451,Z7483,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R (R Z7742 u28 28) u98 98),(R u65 Z33 65)⟩,⟨(R u71 Z742 71),Z5002,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1770,(R Z5576 u127 127),Z1770,Z1770⟩,⟨Z2613,Z6865,Z2613,Z2613⟩⟩,⟨⟨(R Z294 u69 69),Z3881,(R Z7849 u52 52),(R Z294 u69 69)⟩,⟨Z940,(R (R Z5136 u84 84) u124 124),Z940,Z940⟩,⟨(R Z1923 u69 69),(R (R Z5707 u124 124) u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u120 Z2858 120),Z7061,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z436,Z4473,Z436,Z436⟩,⟨Z1187,Z5248,Z1187,Z1187⟩,⟨(R u121 Z2126 121),Z5823,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,(R Z7299 u98 98),Z3318,Z3318⟩⟩,⟨⟨Z585,(R Z4847 u124 124),Z585,Z585⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R Z5466 u48 48) u112 112),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨Z2316,Z6773,Z2316,Z2316⟩,⟨Z3506,(R (R Z7529 u28 28) u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R (R Z7761 u28 28) u52 52),(R u65 Z66 65)⟩,⟨(R Z783 u48 48),Z5032,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1820,(R Z5604 u96 96),Z1820,Z1820⟩,⟨Z2649,Z6887,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z321 71),Z4079,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5161 u84 84) u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z5736 u48 48) u112 112) u124 124),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R u57 Z2939 57),(R Z7130 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z487 u90 90),Z4567,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u57 Z1248 57),Z5273,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z5848 u48 48) u112 112) u124 124),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3353,Z7380,Z3353,Z3353⟩⟩,⟨⟨Z625,(R (R (R Z4888 u48 48) u112 112) u127 127),Z625,Z625⟩,⟨Z1558,(R Z5502 u127 127),Z1558,Z1558⟩,⟨(R u62 Z2358 62),Z6799,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3566,(R Z7590 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z161,Z3806,Z7791,Z161⟩,⟨(R u65 Z845 65),(R (R Z5060 u84 84) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1853,(R (R Z5630 u96 96) u124 124),Z1853,Z1853⟩,⟨Z2719,(R Z6924 u98 98),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z341 7),(R Z4167 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,(R (R (R Z5192 u84 84) u124 124) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z5762,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7170 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z522,(R (R (R Z4665 u48 48) u112 112) u124 124),Z522,Z522⟩,⟨Z1352,(R (R (R Z5297 u48 48) u112 112) u127 127),Z1352,Z1352⟩,⟨Z2213,Z6715,Z2213,Z2213⟩,⟨Z3413,(R Z7449 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z653,Z4929,Z653,Z653⟩,⟨(R Z1605 u127 127),(R Z5530 u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6817,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3612,(R Z7616 u52 52),Z3612,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3658,Z7713,(R u1 Z16 1)⟩,⟨(R u7 Z713 7),(R Z4980 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,Z5560,Z1724,Z1724⟩,⟨Z2570,Z6850,Z2570,Z2570⟩⟩,⟨⟨Z270,Z3863,Z7827,Z270⟩,⟨(R Z913 u84 84),(R Z5111 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1900,Z5668,Z1900,Z1900⟩,⟨Z2838,Z7005,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4393 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5234 u127 127),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u120 Z2075 120),(R Z5803 u107 107),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7267 u98 98),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z573,(R Z4775 u107 107),Z573,Z573⟩,⟨Z1384,(R (R Z5434 u96 96) u107 107),Z1384,Z1384⟩,⟨(R (R Z2292 u107 107) u124 124),Z6747,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3458,Z7497,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R (R (R Z7746 u28 28) u52 52) u98 98),(R u1 Z37 1)⟩,⟨(R u71 Z749 71),(R Z5010 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R Z5583 u127 127),Z1788,Z1788⟩,⟨(R Z2634 u52 52),Z6873,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z298 u69 69),Z3886,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z961,(R (R (R Z5141 u48 48) u84 84) u112 112),Z961,Z961⟩,⟨Z1929,(R Z5715 u124 124),Z1929,Z1929⟩,⟨(R u128 (R u120 Z2909 120) 128),(R Z7074 u98 98),(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩⟩,⟨⟨Z453,Z4494,Z453,Z453⟩,⟨Z1203,(R Z5257 u127 127),Z1203,Z1203⟩,⟨Z2140,(R Z5830 u124 124),Z2140,Z2140⟩,⟨Z3323,(R Z7322 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z589,Z4862,Z589,Z589⟩,⟨Z1447,(R Z5475 u107 107),Z1447,Z1447⟩,⟨Z2321,Z6780,Z2321,Z2321⟩,⟨Z3527,(R Z7550 u52 52),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3757,(R (R Z7766 u28 28) u52 52),Z88⟩,⟨(R Z806 u112 112),(R (R (R Z5040 u48 48) u112 112) u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1827,(R Z5609 u96 96),Z1827,Z1827⟩,⟨Z2659,Z6892,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4095 u48 48) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u85 Z1054 85),(R Z5168 u84 84),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u7 Z1984 7),Z5743,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2943 57),(R Z7145 u98 98),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4619 u107 107) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u57 Z1254 57),(R Z5279 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z5858 u124 124),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3372,Z7394,Z3372,Z3372⟩⟩,⟨⟨Z632,(R (R Z4908 u84 84) u96 96),Z632,Z632⟩,⟨Z1563,(R (R Z5512 u96 96) u107 107),Z1563,Z1563⟩,⟨Z2401,Z6803,Z2401,Z2401⟩,⟨Z3572,(R Z7594 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z165,Z3822,(R Z7798 u98 98),Z165⟩,⟨(R u65 Z853 65),(R Z5067 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1863,(R (R (R Z5634 u48 48) u96 96) u112 112),Z1863,Z1863⟩,⟨(R Z2741 u21 21),Z6929,(R Z2741 u21 21),(R Z2741 u21 21)⟩⟩,⟨⟨(R u71 Z361 71),Z4199,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1098 u21 21) u30 30),Z5212,(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R u71 Z2021 71),(R (R Z5770 u48 48) u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z7187,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z541 u107 107),(R (R (R Z4671 u48 48) u112 112) u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1362 u28 28),(R Z5305 u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2245,(R Z6723 u98 98),Z2245,Z2245⟩,⟨Z3422,Z7457,Z3422,Z3422⟩⟩,⟨⟨Z665,Z4933,Z665,Z665⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5535 u48 48) u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6832,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,Z7629,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,Z7727,(R u65 Z21 65)⟩,⟨(R u7 Z720 7),(R Z4985 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1732,(R Z5565 u127 127),Z1732,Z1732⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6856 u98 98),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z286,Z3873,(R Z7832 u52 52),Z286⟩,⟨Z917,(R (R Z5117 u84 84) u96 96),Z917,Z917⟩,⟨Z1908,(R Z5685 u124 124),Z1908,Z1908⟩,⟨Z2843,(R Z7020 u52 52),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z418 65),Z4407,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R Z5238 u96 96) u107 107),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u57 Z2089 57),(R (R Z5812 u107 107) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3191 62),(R Z7276 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z577,(R (R Z4806 u48 48) u112 112),Z577,Z577⟩,⟨Z1388,(R (R Z5441 u96 96) u124 124),Z1388,Z1388⟩,⟨Z2296,Z6759,Z2296,Z2296⟩,⟨Z3472,Z7517,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R Z7751 u28 28),(R u1 Z41 1)⟩,⟨Z761,Z5017,Z761,Z761⟩,⟨Z1797,(R (R (R Z5591 u48 48) u96 96) u112 112),Z1797,Z1797⟩,⟨Z2640,Z6878,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z3947 u48 48) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z968 u84 84),(R (R Z5147 u84 84) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1937,(R (R Z5723 u107 107) u124 124),Z1937,Z1937⟩,⟨(R u128 (R u120 Z2913 120) 128),(R Z7085 u28 28),(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨Z462,Z4523,Z462,Z462⟩,⟨(R u120 Z1212 120),(R (R Z5261 u48 48) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2149,(R (R Z5837 u124 124) u127 127),Z2149,Z2149⟩,⟨Z3328,(R Z7343 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z593,(R (R (R Z4869 u48 48) u107 107) u112 112),Z593,Z593⟩,⟨(R (R Z1472 u21 21) u30 30),Z5482,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2339,(R Z6785 u98 98),Z2339,Z2339⟩,⟨Z3534,Z7563,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3778,(R Z7771 u98 98),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5046 u127 127),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1836,(R Z5613 u96 96),Z1836,Z1836⟩,⟨Z2663,Z6896,Z2663,Z2663⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4135 u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u85 Z1062 85),(R (R (R Z5174 u48 48) u84 84) u112 112),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u7 Z1992 7),(R Z5749 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z7152,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z500,Z4635,Z500,Z500⟩,⟨(R u121 Z1279 121),Z5287,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2200,(R (R Z5868 u124 124) u127 127),Z2200,Z2200⟩,⟨Z3380,(R Z7413 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z641,(R Z4915 u84 84),Z641,Z641⟩,⟨Z1579,(R Z5517 u96 96),Z1579,Z1579⟩,⟨Z2420,Z6809,Z2420,Z2420⟩,⟨Z3589,Z7601,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3830,(R Z7804 u98 98),(R Z188 u84 84)⟩,⟨(R u26 Z866 26),(R Z5088 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1867 u98 98),(R Z5639 u96 96),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2757,Z6939,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4225 u48 48) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u85 Z1103 85),Z5217,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z2030,Z5775,Z2030,Z2030⟩,⟨(R u57 Z3031 57),(R Z7217 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z546,(R (R Z4744 u48 48) u112 112),Z546,Z546⟩,⟨(R Z1366 u28 28),(R (R Z5312 u124 124) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2252,(R Z6729 u52 52),Z2252,Z2252⟩,⟨Z3428,(R Z7464 u98 98),Z3428,Z3428⟩⟩,⟨⟨Z679,(R (R Z4959 u48 48) u112 112),Z679,Z679⟩,⟨(R u1 Z1668 1),(R Z5541 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2535 121),(R Z6837 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z7692 u28 28),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41865 ok41865)
