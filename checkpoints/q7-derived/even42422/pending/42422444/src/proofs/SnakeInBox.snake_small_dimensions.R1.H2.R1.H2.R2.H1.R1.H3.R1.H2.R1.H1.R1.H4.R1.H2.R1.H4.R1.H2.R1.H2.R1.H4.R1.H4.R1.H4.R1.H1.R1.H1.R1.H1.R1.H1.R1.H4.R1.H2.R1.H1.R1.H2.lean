import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s36731 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506547) (lf 57349) (lf 57349)) (node (lf 88521223397517) (lf 12482723880) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026937276964814980) (lf 1026937269984608340) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 15638241481) (lf 1044949472692011028) (lf 15638241481) (lf 15638241481))) (node (node (lf 7379382255801213173892) (lf 900819990092513334) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 30239321546787) (lf 7822338316140471222316) (lf 30239321546787) (lf 30239321546787)) (node (lf 8634058123378647646346) (lf 5460866824533992112136) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1859763) (lf 1044953871141240858) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 15301959780) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605713) (lf 128655075131446) (lf 35737416605713) (lf 35737416605713)) (node (lf 1531274456545771540) (lf 127552475971592) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 3227925) (lf 909828290939273254) (lf 3227925) (lf 3227925))) (node (node (lf 819742003734659206) (lf 7379535384781250838556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104751532957909018) (lf 112158642372672) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364418639) (lf 891789696731267084) (lf 69825364418639) (lf 69825364418639)) (node (lf 3547567) (lf 127558248497246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 4228112407) (lf 116556688949288) (lf 4228112407) (lf 4228112407)) (node (lf 1035937878814244998) (lf 116556689244244) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742821) (lf 972867689532555286) (lf 7315742821) (lf 7315742821))) (node (node (lf 81000834017446539126980612) (lf 1026922976333217803) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035927981061849222) (lf 94566053756972) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 6124985639985762959368) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161176) (lf 127555698163744) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812127763) (lf 85772107743256) (lf 1812127763) (lf 1812127763)) (node (lf 3959840787) (lf 900822185827434554) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 7969885227341442498568) (lf 1777753) (lf 1777753)) (node (lf 3522845) (lf 1071984265803972646) (lf 3522845) (lf 3522845))) (node (node (lf 88520954929289) (lf 7822320292945868685340) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576148527) (lf 1035953265466703936) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772459235) (lf 1044953870201716748) (lf 15772459235) (lf 15772459235)) (node (lf 3391821) (lf 8781560015069509140550) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 774704900767711243) (lf 10000343173) (lf 10000343173)) (node (lf 35736342732825) (lf 6863008545114027376684) (lf 35736342732825) (lf 35736342732825)) (node (lf 114912455614601) (lf 128657491050586) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943823) (lf 7969849206241004863510) (lf 16040943823) (lf 16040943823))) (node (node (lf 385041) (lf 1053952273028038728) (lf 385041) (lf 385041)) (node (lf 59926403964941) (lf 1053936878858616876) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972615) (lf 7305586267904576503816) (lf 14966972615) (lf 14966972615)) (node (lf 14093884496544365527102) (lf 12349374506) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5704458261) (lf 8634031073187070640152) (lf 5704458261) (lf 5704458261)) (node (lf 11437512784544503578662) (lf 954865384040333370) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311240331416) (lf 666609713483513868) (lf 119311240331416) (lf 119311240331416)) (node (lf 3195179) (lf 1071975465952673834) (lf 3195179) (lf 3195179))) (node (node (lf 6789122479188201341064) (lf 8634031075386093895708) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1597507) (lf 13422477384) (lf 1597507) (lf 1597507)) (node (lf 127558718603428) (lf 1044923084412551188) (lf 127558718603428) (lf 127558718603428)) (node (lf 3178841) (lf 8781623070961850581072) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1368199) (lf 1105960) (lf 1368199) (lf 1368199)) (node (lf 3422904355) (lf 981879282807078956) (lf 3422904355) (lf 3422904355)) (node (lf 58829174300739) (lf 15436071014) (lf 58829174300739) (lf 58829174300739)) (node (lf 130857454665904) (lf 7305631313796454940698) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1695879) (lf 116557561659476) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 109963377180726) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 1044923083607244808) (lf 5839167571) (lf 5839167571)) (node (lf 3293449) (lf 972886382169751622) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 85770363011100) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 1035930176930496570) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410684874907) (lf 7969687071156861091852) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506485) (lf 909831590682116158) (lf 3506485) (lf 3506485))) (node (node (lf 120409073885339) (lf 8634112140179386712092) (lf 120409073885339) (lf 120409073885339)) (node (lf 15369609411) (lf 112158642454604) (lf 15369609411) (lf 15369609411)) (node (lf 135805324288167) (lf 936849887495585812) (lf 135805324288167) (lf 135805324288167)) (lf 3457381)))) (node (node (node (node (lf 548869) (lf 3408249) (lf 548869) (lf 548869)) (node (lf 87971467575444) (lf 5771886632) (lf 87971467575444) (lf 87971467575444)) (node (lf 47834058006599) (lf 8634058127770183745620) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030211084331) (lf 1044957169273520148) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1138699) (lf 100064618856502) (lf 1138699) (lf 1138699)) (node (lf 56628540153895) (lf 8412634126500250615852) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132458688525) (lf 6124949611188743929864) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523817079) (lf 891802896910827552) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715081) (lf 15704580202) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681310224) (lf 1035927978309894198) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14564368533) (lf 1044931879700398088) (lf 14564368533) (lf 14564368533)) (node (lf 3277079) (lf 127555698212902) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346069) (lf 837755300651417628) (lf 48929945346069) (lf 48929945346069)) (node (lf 12752216242) (lf 704576) (lf 12752216242) (lf 12752216242)) (node (lf 122610177917086) (lf 1044931879968833548) (lf 122610177917086) (lf 122610177917086)) (node (lf 3227975) (lf 1044943977952362558) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 10805829783) (lf 1053962166686400552) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852103) (lf 15435874390) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693613) (lf 1044926383081701398) (lf 7315693613) (lf 7315693613))) (node (node (lf 95118293082253) (lf 102263642112058) (lf 95118293082253) (lf 95118293082253)) (node (lf 162730942472230) (lf 8634058105779951190060) (lf 162730942472230) (lf 162730942472230)) (node (lf 6375989323) (lf 7453151213295266594824) (lf 6375989323) (lf 6375989323)) (node (lf 1040507) (lf 1044943975939096608) (lf 1040507) (lf 1040507))) (node (node (lf 10403094675) (lf 7379472332187444281368) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 900822188511789114) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882121) (lf 1044946173351772168) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277089) (lf 118759604551722) (lf 3277089) (lf 3277089))) (node (node (lf 119307280507017) (lf 900805695837372444) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015911309487) (lf 128650914381888) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007363) (lf 7305586274501646270484) (lf 15504007363) (lf 15504007363)) (node (lf 3244369) (lf 8781623065464292442182) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 954848888546885643) (lf 11074117765) (lf 11074117765)) (node (lf 88521357631641) (lf 837764092986343468) (lf 88521357631641) (lf 88521357631641)) (node (lf 14564335817) (lf 8634103167064992415834) (lf 14564335817) (lf 14564335817)) (node (lf 131407411994831) (lf 7674737329858134196246) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647215) (lf 981896874993221643) (lf 647215) (lf 647215)) (node (lf 1351139265060642828) (lf 837769592020877366) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 1712209) (lf 1044917586049024008) (lf 1712209) (lf 1712209)) (node (lf 3227907) (lf 891809494249029680) (lf 3227907) (lf 3227907))) (node (node (lf 117108257235091) (lf 83570937479192) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957927) (lf 102263037804602) (lf 101717107957927) (lf 101717107957927)) (node (lf 52233044189267) (lf 7305577262904345001996) (lf 52233044189267) (lf 52233044189267)) (node (lf 3326251) (lf 127555698294832) (lf 3326251) (lf 3326251))) (node (node (lf 7969822190145161576584) (lf 1026906483659030556) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1663171) (lf 126457259802696) (lf 1663171) (lf 1663171)) (node (lf 61029808136231) (lf 127554355888148) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 8781650096957661364312) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40133852209157) (lf 900814492534374444) (lf 40133852209157) (lf 40133852209157)) (node (lf 12013854883) (lf 94566053576748) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 1053967665184194660) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 828753601236353050) (lf 974899) (lf 974899))) (node (node (lf 7600842271574581133446) (lf 9060679766) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 112162400469046) (lf 7449600047) (lf 7449600047)) (node (lf 5839151123) (lf 891802895300214792) (lf 5839151123) (lf 5839151123)) (node (lf 3244301) (lf 127557308809296) (lf 3244301) (lf 3244301))) (node (node (lf 47832447000599) (lf 774704903586414620) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 102263038083130) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410617757850) (lf 7305631306099873546252) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522871) (lf 936857586492899398) (lf 3522871) (lf 3522871))) (node (node (lf 8043492070650799079562) (lf 85770363666460) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13758963845) (lf 126457528238156) (lf 13758963845) (lf 13758963845)) (node (lf 135805726941383) (lf 1071957876316946452) (lf 135805726941383) (lf 135805726941383)) (lf 3359083)))) (node (node (node (node (lf 286739) (lf 3506553) (lf 286739) (lf 286739)) (node (lf 1302559) (lf 13422362664) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 128657088397396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288167125515646877738) (lf 7305604289999667413014) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 614411) (lf 918836583665713163) (lf 614411) (lf 614411)) (node (lf 88859811084653856798556166) (lf 116559775957036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124504285601153036) (lf 7453115184498247565320) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8523800679) (lf 7305658338692754096160) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027071633) (lf 983051) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 954865381221597242) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 936849886690279432) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162395) (lf 7969885243834116915238) (lf 3162395) (lf 3162395))) (node (node (lf 18143619751945) (lf 954848888547180572) (lf 18143619751945) (lf 18143619751945)) (node (lf 104466155454618) (lf 1053962166686400576) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610177917086) (lf 1071957875780075532) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408201) (lf 1044949475510583358) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597587) (lf 83571943604235) (lf 1597587) (lf 1597587)) (node (lf 12819095707) (lf 15435874344) (lf 12819095707) (lf 12819095707)) (node (lf 1477229061658452038) (lf 1053967664244621398) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 69826438324303) (lf 7674638250666331865110) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112710479093893) (lf 524299) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827831877675) (lf 126455380754476) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1044916486537379848) (lf 7449862223) (lf 7449862223)) (node (lf 1007725) (lf 8191327234213792120864) (lf 1007725) (lf 1007725))) (node (node (lf 12013723795) (lf 100065759117336) (lf 12013723795) (lf 12013723795)) (node (lf 20669939732) (lf 8633995063081749282874) (lf 20669939732) (lf 20669939732)) (node (lf 48933972287513) (lf 1044953869933281288) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227943) (lf 127556100014122) (lf 3227943) (lf 3227943))) (node (node (lf 119307817394325) (lf 8412634117704157593628) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015844192414) (lf 112163608428616) (lf 105015844192414) (lf 105015844192414)) (node (lf 1876069) (lf 7305604288900155785236) (lf 1876069) (lf 1876069)) (node (lf 3391829) (lf 1044949476315889738) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1351813) (lf 10470121500) (lf 1351813) (lf 1351813)) (node (lf 88521290514584) (lf 102266124582956) (lf 88521290514584) (lf 88521290514584)) (node (lf 14564270217) (lf 1053962168028708954) (lf 14564270217) (lf 14564270217)) (node (lf 16040927409) (lf 1044946174291296278) (lf 16040927409) (lf 16040927409))) (node (node (lf 1302673) (lf 1026932871938015243) (lf 1302673) (lf 1302673)) (node (lf 11611177100) (lf 837769594302578742) (lf 11611177100) (lf 11611177100)) (node (lf 1513254010252492816) (lf 6125039683181291503624) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3449251) (lf 108864000524358) (lf 3449251) (lf 3449251))) (node (node (lf 117108257235077) (lf 128653061865496) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505339063) (lf 981886981401952314) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608357357961290) (lf 8191020978444014092300) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178801) (lf 1044943977012838448) (lf 3178801) (lf 3178801))) (node (node (lf 85231410240267290920763402) (lf 119857237147676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 1035937873511891016) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238163494748198) (lf 1044926382947483668) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3244383))) (node (node (node (lf 40134926082057) (lf 981879282806915083) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905692565637) (lf 900814489246040108) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410282221763) (lf 128651317149802) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 972878684917268506) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 14630469643) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 116560447045686) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 828753600028393480) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 127558248333406) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546404981246148614) (lf 774704905868115996) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 954875276826345536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 90169349062668) (lf 6241869853) (lf 6241869853)) (node (lf 3522875) (lf 972888582535184458) (lf 3522875) (lf 3522875))) (node (node (lf 18143888236557) (lf 837769590141796392) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369674957) (lf 1026932873280389196) (lf 15369674957) (lf 15369674957)) (node (lf 9076870068535266394278) (lf 7674737328758622568468) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 6375612447) (lf 13690830888) (lf 6375612447) (lf 6375612447)) (node (lf 127007083520195) (lf 1026937271326900308) (lf 127007083520195) (lf 127007083520195)) (node (lf 15973834978) (lf 7305631311597431685142) (lf 15973834978) (lf 15973834978))) (node (node (lf 1155085) (lf 102260353220619) (lf 1155085) (lf 1155085)) (node (lf 127005875298467) (lf 954857687056285740) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027432077) (lf 8781280757807751200776) (lf 14027432077) (lf 14027432077)) (node (lf 7986798647) (lf 7305703374689027883040) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 125352782102539) (lf 1543675923) (lf 1543675923)) (node (lf 417811) (lf 1053944574500143162) (lf 417811) (lf 417811)) (node (lf 65426780905495) (lf 7969849198544423469064) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293467) (lf 1044949473899970598) (lf 3293467) (lf 3293467))) (node (node (lf 10330573015638421438472) (lf 1053928081825726492) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 35738356211759) (lf 15435874368) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181492323) (lf 1044943974596919308) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 7674755370644922777670) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 900803497418096664) (lf 872488965) (lf 872488965)) (node (lf 14966841503) (lf 125352782102568) (lf 14966841503) (lf 14966841503)) (node (lf 15638012103) (lf 128651317035094) (lf 15638012103) (lf 15638012103)) (node (lf 13503584176538449985582) (lf 936849887629803542) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7526974222789667537028) (lf 954873077803057163) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884532267569981440010) (lf 1026915281094344748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 6124994647185017716744) (lf 16040730831) (lf 16040730831)) (node (lf 69826438225983) (lf 101166211170342) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7748434236364146507923) (lf 8633977029991542095896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 8043735281518988918842) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307448473) (lf 5682263784414951669772) (lf 119311307448473) (lf 119311307448473)) (node (lf 3375401) (lf 127556905418794) (lf 3375401) (lf 3375401))) (node (node (lf 101715631349897) (lf 918820094346887196) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926223028272) (lf 8043735289215570313288) (lf 175926223028272) (lf 175926223028272)) (node (lf 23891640421) (lf 828750302298767380) (lf 23891640421) (lf 23891640421)) (node (lf 3359063) (lf 1044957172897398858) (lf 3359063) (lf 3359063)))) (node (node (node (lf 319495) (lf 112155286634507) (lf 319495) (lf 319495)) (node (lf 1335331) (lf 837764097147093036) (lf 1335331) (lf 1335331)) (node (lf 128107668906121) (lf 15301804132) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908945) (lf 8191327228716233981974) (lf 1908945) (lf 1908945))) (node (node (lf 1433739) (lf 981901273039798283) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 12214337590) (lf 3288719399) (lf 3288719399)) (node (lf 14027432081) (lf 7305631303900850290696) (lf 14027432081) (lf 14027432081)) (node (lf 3178761) (lf 15570763940) (lf 3178761) (lf 3178761))) (node (node (lf 954848893111279762) (lf 918820090991149084) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105015642841255) (lf 128655343566906) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825607806998102042) (lf 7674521151578461880332) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3375413) (lf 8191327243009885143088) (lf 3375413) (lf 3375413))) (node (node (lf 102815008792731) (lf 10469965852) (lf 102815008792731) (lf 102815008792731)) (node (lf 13758963907) (lf 8486457149184428113996) (lf 13758963907) (lf 13758963907)) (node (lf 135805726957799) (lf 7674638249566820237332) (lf 135805726957799) (lf 135805726957799)) (lf 3514795))) (node (node (node (lf 79791760605869320014209030) (lf 1053936880133685292) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 125355399856260) (lf 8486403088396713525292) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314768067) (lf 936830094608564244) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023651) (lf 8191210137324945391642) (lf 2023651) (lf 2023651))) (node (node (lf 5435957257) (lf 119856096542810) (lf 5435957257) (lf 5435957257)) (node (lf 35737416622125) (lf 100064014549046) (lf 35737416622125) (lf 35737416622125)) (node (lf 51133264076821) (lf 8191102041038283653128) (lf 51133264076821) (lf 51133264076821)) (node (lf 3293455) (lf 828759099599880230) (lf 3293455) (lf 3293455))) (node (node (lf 100615985504407) (lf 100066027552796) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515672) (lf 1026932871938015296) (lf 1515672) (lf 1515672)) (node (lf 1826911) (lf 972867688861466636) (lf 1826911) (lf 1826911)) (node (lf 3375425) (lf 127557308973136) (lf 3375425) (lf 3375425))) (node (node (lf 51129505521677) (lf 918836583665713192) (lf 51129505521677) (lf 51129505521677)) (node (lf 1026937276964864194) (lf 1053954471044661324) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 9076870067985174806694) (lf 8781541973183208931348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359091))))) (node (node (node (node (node (lf 90117) (lf 3539315) (lf 90117) (lf 90117)) (node (lf 86322065875085) (lf 1053944574500093992) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276964864132) (lf 116556286312532) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 128108541542600) (lf 8781587009179482718228) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 900799099506311300) (lf 954863182198259723) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 56627600613411) (lf 918828887755554860) (lf 56627600613411) (lf 56627600613411)) (node (lf 8634058124478159274122) (lf 5534653800828964536328) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1728691) (lf 747687708834709536) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 15436144742) (lf 10805715085) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 12214796342) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531274456747122708) (lf 828759097586614280) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 3162391) (lf 936849888703545382) (lf 3162391) (lf 3162391))) (node (node (lf 1253401) (lf 7822257242551085383708) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957843482) (lf 14227767360) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12913148743045081579550) (lf 127552744407052) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457347) (lf 1071978769453793374) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 6375596055) (lf 704552) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177416278150) (lf 14630469718) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315742797) (lf 828753600967917590) (lf 7315742797) (lf 7315742797))) (node (node (lf 81000834017453136398098442) (lf 1053944574500093963) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1035927981531652230) (lf 94566456410156) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6376005711) (lf 6493920521460625080328) (lf 6376005711) (lf 6376005711)) (node (lf 25233924214) (lf 7969849211738563002400) (lf 25233924214) (lf 25233924214))) (node (node (lf 3422740499) (lf 702645112806801432) (lf 3422740499) (lf 3422740499)) (node (lf 12550856883) (lf 8043681238323460374586) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603593) (lf 8191246156226359771144) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178785) (lf 891809487940616234) (lf 3178785) (lf 3178785))) (node (node (lf 101715631349911) (lf 8043681221830785957916) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823216705591) (lf 125352782102592) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 8781623033578455236620) (lf 15369789635) (lf 15369789635)) (node (lf 3490125) (lf 1044949476047454278) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074084997) (lf 819740897712504843) (lf 11074084997) (lf 11074084997)) (node (lf 87045020344130017658339344) (lf 100067101294636) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 128107668906183) (lf 14630715482) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943791) (lf 8191210135125922136086) (lf 16040943791) (lf 16040943791))) (node (node (lf 647185) (lf 109960223457352) (lf 647185) (lf 647185)) (node (lf 1351106279510458380) (lf 1053936879261270060) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714439) (lf 7674521149379438624776) (lf 16040714439) (lf 16040714439)) (node (lf 3162371) (lf 111061680865322) (lf 3162371) (lf 3162371))) (node (node (lf 5704491029) (lf 954846691940007960) (lf 5704491029) (lf 5704491029)) (node (lf 11437512784544503578646) (lf 12482953274) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564262040) (lf 6493920523659648335884) (lf 14564262040) (lf 14564262040)) (node (lf 3244331) (lf 127558247759914) (lf 3244331) (lf 3244331))) (node (node (lf 7969714099905612644488) (lf 954848890963263516) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 5033746499) (lf 119860189937736) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 101166076821524) (lf 1892455) (lf 1892455)) (node (lf 3277145) (lf 1044957173300052048) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1630343) (lf 1138728) (lf 1630343) (lf 1630343)) (node (lf 11208532131) (lf 11543248940) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 15704457322) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007735) (lf 7674566195271317061658) (lf 1007735) (lf 1007735))) (node (node (lf 1433759) (lf 116556688949259) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 7822338321638029361206) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 8781370829800298774536) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 127556637720646) (lf 3326217) (lf 3326217))) (node (node (lf 30238247673875) (lf 7379472334386467536924) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802505322647) (lf 1035930177333149754) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244874) (lf 1044919785340747788) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522869) (lf 972881985465417790) (lf 3522869) (lf 3522869))) (node (node (lf 120409073901723) (lf 1035913684658733084) (lf 120409073901723) (lf 120409073901723)) (node (lf 15369674947) (lf 119860458373196) (lf 15369674947) (lf 15369674947)) (node (lf 128108608413863) (lf 972878684514615316) (lf 128108608413863) (lf 128108608413863)) (lf 3506533)))) (node (node (node (node (lf 155659) (lf 3424633) (lf 155659) (lf 155659)) (node (lf 87971467575436) (lf 524328) (lf 87971467575436) (lf 87971467575436)) (node (lf 56630151028807) (lf 981901275455766612) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076604459) (lf 8781650059574266019860) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 106507) (lf 102263641604154) (lf 106507) (lf 106507)) (node (lf 30239724199971) (lf 918828890037256236) (lf 30239724199971) (lf 30239724199971)) (node (lf 59928551710733) (lf 6493884492663606050824) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147495) (lf 936838893184614432) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 15704342539) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 1053942376416755766) (lf 11879702701) (lf 11879702701)) (node (lf 118761551708308) (lf 855785093397463048) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293463) (lf 1071957877524906022) (lf 3293463) (lf 3293463))) (node (node (lf 18143619768329) (lf 837755301054070812) (lf 18143619768329) (lf 18143619768329)) (node (lf 104466155454618) (lf 8456421440) (lf 104466155454618) (lf 104466155454618)) (node (lf 14967062686) (lf 936849886958714892) (lf 14967062686) (lf 14967062686)) (node (lf 3260743) (lf 7969903271426765963326) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 12819112095) (lf 119854821228584) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453641) (lf 15704342614) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315497005) (lf 999881586956910614) (lf 7315497005) (lf 7315497005))) (node (node (lf 112710479126669) (lf 102263037575179) (lf 112710479126669) (lf 112710479126669)) (node (lf 162730942472200) (lf 981879284820557868) (lf 162730942472200) (lf 162730942472200)) (node (lf 7449731147) (lf 7674512142180183867400) (lf 7449731147) (lf 7449731147)) (node (lf 1007723) (lf 1044946174962384928) (lf 1007723) (lf 1007723))) (node (node (lf 12013707411) (lf 7822194189957278826520) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 7822338323837052616762) (lf 12550824083) (lf 12550824083)) (node (lf 48934106505241) (lf 8191291192222633558024) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326241) (lf 122058139484202) (lf 3326241) (lf 3326241))) (node (node (lf 119309428007063) (lf 7822338307344378200092) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015911309471) (lf 128651317035072) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007331) (lf 7674521155976508391444) (lf 15504007331) (lf 15504007331)) (node (lf 3260753) (lf 1044957172628963398) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1155205) (lf 85770967367708) (lf 1155205) (lf 1155205)) (node (lf 88521223381137) (lf 7379535393577343860780) (lf 88521223381137) (lf 88521223381137)) (node (lf 15638077641) (lf 1026940570264436826) (lf 15638077641) (lf 15638077641)) (node (lf 1076488969238724782) (lf 7969885235038023893014) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81605370723245044590002182) (lf 13691314252) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 102266795671606) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 5903651732698609958920) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260675) (lf 936845490522816560) (lf 3260675) (lf 3260675))) (node (node (lf 117108525670547) (lf 119856968712216) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957911) (lf 119859250413626) (lf 101717107957911) (lf 101717107957911)) (node (lf 52233044189259) (lf 7453151215494289850380) (lf 52233044189259) (lf 52233044189259)) (node (lf 3391789) (lf 1044939578966261808) (lf 3391789) (lf 3391789))) (node (node (lf 7969822190145161560200) (lf 1053928081825906716) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1728707) (lf 128656283091016) (lf 1728707) (lf 1728707)) (node (lf 65427854647335) (lf 828753600833699860) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490139) (lf 1071984269159415896) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40134925950981) (lf 918828887084204043) (lf 40134925950981) (lf 40134925950981)) (node (lf 15235080355) (lf 94566456229932) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 1053967665586847844) (lf 113813212455107) (lf 113813212455107)) (node (lf 1007715) (lf 7305658335394219212826) (lf 1007715) (lf 1007715))) (node (node (lf 1187857) (lf 9329115222) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 8412634131997808754742) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 972867688593031176) (lf 14698586323) (lf 14698586323)) (node (lf 3260685) (lf 999917875538673752) (lf 3260685) (lf 3260685))) (node (node (lf 47832447049751) (lf 94568469331996) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 918844280247222336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999919527894007962) (lf 7674566187574735667212) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3359035) (lf 972886383511928902) (lf 3359035) (lf 3359035))) (node (node (lf 8043618172539877081226) (lf 954857684640038952) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15369674953) (lf 128656551526476) (lf 15369674953) (lf 15369674953)) (node (lf 135805726941351) (lf 7969849205141493235732) (lf 135805726941351) (lf 135805726941351)) (lf 3391851)))) (node (node (node (node (lf 548883) (lf 3539321) (lf 548883) (lf 548883)) (node (lf 2214846491) (lf 109959216431144) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 14228062292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176132714901618730) (lf 8191048005539336503318) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1155211) (lf 918836587893719098) (lf 1155211) (lf 1155211)) (node (lf 88859811120685952419553286) (lf 8412670155297269645356) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027432139) (lf 7674476113383164837896) (lf 14027432139) (lf 14027432139)) (node (lf 8523800663) (lf 1044926383752790048) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027202705) (lf 1138808) (lf 14027202705) (lf 14027202705)) (node (lf 450611) (lf 102260353269818) (lf 450611) (lf 450611)) (node (lf 52232641470487) (lf 972878683709308936) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195163) (lf 1044943976341749798) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233365) (lf 85767678853148) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564735) (lf 119854821228608) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1044939576550342668) (lf 1859683) (lf 1859683)) (node (lf 3457353) (lf 8191327250706466537534) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597603) (lf 9060401163) (lf 1597603) (lf 1597603)) (node (lf 14966579355) (lf 15704342568) (lf 14966579355) (lf 14966579355)) (node (lf 1477229061188665352) (lf 125352782102614) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 69826438291535) (lf 1044931880639922198) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552835717) (lf 1138752) (lf 112711552835717) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 128654404042796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 8781316786604770230280) (lf 14027448523) (lf 14027448523)) (node (lf 893021) (lf 1044953871543894048) (lf 893021) (lf 893021))) (node (node (lf 14161207443) (lf 8486340027006813945880) (lf 14161207443) (lf 14161207443)) (node (lf 20669939732) (lf 918836586618650682) (lf 20669939732) (lf 20669939732)) (node (lf 66526426865689) (lf 1044957168468213768) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260711) (lf 909835981346619434) (lf 3260711) (lf 3260711))) (node (node (lf 101715094446217) (lf 8486421093999130017820) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015844126878) (lf 8412634141893413404744) (lf 105015844126878) (lf 105015844126878)) (node (lf 195720318328930) (lf 7674539170375017906196) (lf 195720318328930) (lf 195720318328930)) (node (lf 3424597) (lf 8191327257303536304202) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 1026906483658555403) (lf 1105927) (lf 1105927)) (node (lf 88521290514576) (lf 8486340038001930223660) (lf 88521290514576) (lf 88521290514576)) (node (lf 15638012041) (lf 119855224127578) (lf 15638012041) (lf 15638012041)) (node (lf 1958097) (lf 7969930271034297679894) (lf 1958097) (lf 1958097))) (node (node (lf 1433745) (lf 112159515148364) (lf 1433745) (lf 1433745)) (node (lf 96768634421388) (lf 837769594705231926) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027448525) (lf 720650709988802568) (lf 14027448525) (lf 14027448525)) (node (lf 3514795) (lf 111063023779914) (lf 3514795) (lf 3514795))) (node (node (lf 117108525670533) (lf 10201530392) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 981886981804605498) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 1044916486805815308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244337) (lf 1044946176036126768) (lf 3244337) (lf 3244337))) (node (node (lf 85232590831888008332066826) (lf 125354795368476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 1053952272021405768) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 127553281277972) (lf 131407277777123) (lf 131407277777123)) (lf 3277151))) (node (node (node (lf 79790579942186610048679940) (lf 11543085067) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 94569074278532) (lf 8043681230626878980140) (lf 94569074278532) (lf 94569074278532)) (node (lf 129206375243971) (lf 972852294557827080) (lf 129206375243971) (lf 129206375243971)) (node (lf 811059) (lf 999900282681540634) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 14630871130) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 8412670160794827784246) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 7305658325498614562824) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 130857454305390) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279848181766) (lf 774704906270769180) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1515702) (lf 112155958018112) (lf 1515702) (lf 1515702)) (node (lf 6241820749) (lf 792723703766319116) (lf 6241820749) (lf 6241820749)) (node (lf 3309887) (lf 999910180299456586) (lf 3309887) (lf 3309887))) (node (node (lf 15944730714125) (lf 100059853537320) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295867525) (lf 1026932873683042380) (lf 14295867525) (lf 14295867525)) (node (lf 8781695141208057757862) (lf 7969885233938512265236) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309935)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 2080595991) (lf 112158239719464) (lf 2080595991) (lf 2080595991)) (node (lf 127007486189767) (lf 1026937271729553492) (lf 127007486189767) (lf 127007486189767)) (node (lf 15973834954) (lf 7674566193072293806102) (lf 15973834954) (lf 15973834954))) (node (node (lf 42334217805837) (lf 981886979388424203) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005875364007) (lf 954857687458938924) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362968260748) (lf 5534689829625983565832) (lf 114362968260748) (lf 114362968260748)) (node (lf 7986667575) (lf 1044931881311010848) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 128652189565034) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 102262634971194) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 1044939576281907208) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3375389) (lf 8191327237512327004198) (lf 3375389) (lf 3375389))) (node (node (lf 88520954929301) (lf 85769960554524) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356211743) (lf 15704342592) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181459523) (lf 1044946173620207628) (lf 7181459523) (lf 7181459523)) (node (lf 3260747) (lf 7969903275824812474438) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1409359877) (lf 83571944112152) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140627843104918) (lf 126451891093544) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490512009) (lf 8456699990) (lf 13490512009) (lf 13490512009)) (node (lf 13503584176538181550126) (lf 972878684648833046) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7527046280383705464964) (lf 13422878792) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 1026915281496997932) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 675614713715015688) (lf 13893198023) (lf 13893198023)) (node (lf 14093884496544902529118) (lf 891803996690890790) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1220629) (lf 900803496411463704) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 116560715481146) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564360392) (lf 5903624713299868942348) (lf 14564360392) (lf 14564360392)) (node (lf 3457321) (lf 127557308121130) (lf 3457321) (lf 3457321))) (node (node (lf 119307817394313) (lf 116558702215196) (lf 119307817394313) (lf 119307817394313)) (node (lf 175926223028256) (lf 116561655005256) (lf 175926223028256) (lf 175926223028256)) (node (lf 15638241507) (lf 7305631310497920057364) (lf 15638241507) (lf 15638241507)) (node (lf 3408215) (lf 1071984268219891786) (lf 3408215) (lf 3408215)))) (node (node (node (lf 581639) (lf 116553870016523) (lf 581639) (lf 581639)) (node (lf 2886000675) (lf 900814488306450476) (lf 2886000675) (lf 2886000675)) (node (lf 8560262142083443769480) (lf 15301853284) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908913) (lf 1044953870872805398) (lf 1908913) (lf 1908913))) (node (node (lf 1695883) (lf 14228185172) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 1035927976698970166) (lf 4228259887) (lf 4228259887)) (node (lf 14027399313) (lf 7453205256490795139080) (lf 14027399313) (lf 14027399313)) (node (lf 3211529) (lf 130854233079918) (lf 3211529) (lf 3211529))) (node (node (lf 954846693886673028) (lf 954848888546983964) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841239) (lf 12483231802) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 1044917586317459468) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391797) (lf 1044953872617635888) (lf 3391797) (lf 3391797))) (node (node (lf 120407194837147) (lf 10470015004) (lf 120407194837147) (lf 120407194837147)) (node (lf 14295834819) (lf 8634031101774372962380) (lf 14295834819) (lf 14295834819)) (node (lf 131407277777095) (lf 1044931880505704468) (lf 131407277777095) (lf 131407277777095)) (lf 3375461))) (node (node (node (lf 110511187370117) (lf 837769595309211702) (lf 110511187370117) (lf 110511187370117)) (node (lf 1026915284114751620) (lf 8633977040986658373676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 101166210834470) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023635) (lf 7453376403172240179226) (lf 2023635) (lf 2023635))) (node (node (lf 3288604689) (lf 15301640199) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622121) (lf 119858981978166) (lf 35737416622121) (lf 35737416622121)) (node (lf 1531274456747122770) (lf 1044926382142177288) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 3326223) (lf 1044931881713664038) (lf 3326223) (lf 3326223))) (node (node (lf 6715326495144419672198) (lf 8412535038512355262492) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1531963) (lf 1035940071326974016) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 828753600296828940) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408193) (lf 999917876880851032) (lf 3408193) (lf 3408193))) (node (node (lf 10477894764999764770828) (lf 954865381221548072) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 954875284611940484) (lf 1053954471447314508) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 15638257893) (lf 7674755343157132083220) (lf 15638257893) (lf 15638257893)) (lf 3391859))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 88521223348365) (lf 102262634922024) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 116556688965716) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 8191327227616722354196) (lf 1925227) (lf 1925227))) (node (node (lf 900803497552822404) (lf 12214919222) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 30239724216359) (lf 8043699245025388494892) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 5682227753418909384712) (lf 1679437) (lf 1679437)) (node (lf 135255098540210) (lf 90170691239968) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 11879456909) (lf 15435874315) (lf 11879456909) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 12214845494) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564368595) (lf 7305703361494888349704) (lf 14564368595) (lf 14564368595)) (node (lf 3211543) (lf 972878685722574886) (lf 3211543) (lf 3211543))) (node (node (lf 18143619768341) (lf 8043618171436002656284) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104749883086422042) (lf 116556286296128) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913288357382577569822) (lf 7305703363693911605260) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162439) (lf 130857454469230) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 6375858207) (lf 8053768232) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177349128326) (lf 119855223881814) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742765) (lf 7305658333195195957270) (lf 7315742765) (lf 7315742765))) (node (node (lf 95117487743109) (lf 1053944576715079738) (lf 95117487743109) (lf 95117487743109)) (node (lf 8486322024707295297670) (lf 119858310889516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 828743704423596040) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161176) (lf 8191210140623480274976) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5570224147) (lf 702645113209454616) (lf 5570224147) (lf 5570224147)) (node (lf 12282388643) (lf 109963645616186) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 1044943974328483848) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211553) (lf 127555160375338) (lf 3211553) (lf 3211553))) (node (node (lf 119307817394327) (lf 109961632350236) (lf 119307817394327) (lf 119307817394327)) (node (lf 96111964126363120197550110) (lf 126451891093568) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789603) (lf 1044957168736649228) (lf 15369789603) (lf 15369789603)) (node (lf 3178833) (lf 8191327255104513048646) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122437) (lf 837755301926486044) (lf 1122437) (lf 1122437)) (node (lf 10625473221738958618640) (lf 819749698234925100) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 119310502125705) (lf 14630764634) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911055) (lf 1044939577221431318) (lf 16040911055) (lf 16040911055))) (node (node (lf 385055) (lf 109960223506504) (lf 385055) (lf 385055)) (node (lf 1351139265060642858) (lf 94566456688684) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 16040845519) (lf 7969669054559328321544) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 118758262374442) (lf 3187075) (lf 3187075))) (node (node (lf 83418980732527781374738436) (lf 954846692342661144) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544503480342) (lf 1026922976333447226) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311240331416) (lf 828743704692031500) (lf 119311240331416) (lf 119311240331416)) (node (lf 3260715) (lf 936849889374634032) (lf 3260715) (lf 3260715))) (node (node (lf 7969822190145161576596) (lf 954848891365916700) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11880144581317376917571) (lf 981894677983346760) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 61029808365639) (lf 891802896105521172) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359067) (lf 1071984268622544976) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 819749693805658123) (lf 1122313) (lf 1122313)) (node (lf 12013838499) (lf 1035922479140831276) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 15704506474) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 7969714100451206758426) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 119855827861590) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 918834385313693750) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 792723703497883656) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 972888581193007178) (lf 3178765) (lf 3178765))) (node (node (lf 30238650343447) (lf 7527046286976412385308) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 1053944575440011322) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060489244826) (lf 738678309214486540) (lf 122060489244826) (lf 122060489244826)) (node (lf 3359031) (lf 999903583229689918) (lf 3359031) (lf 3359031))) (node (node (lf 120409073868947) (lf 1053928082765594652) (lf 120409073868947) (lf 120409073868947)) (node (lf 14295867593) (lf 8634058123372137234508) (lf 14295867593) (lf 14295867593)) (node (lf 131407143526599) (lf 999900282278887444) (lf 131407143526599) (lf 131407143526599)) (lf 3539301)))) (node (node (node (node (lf 286731) (lf 3449251) (lf 286731) (lf 286731)) (node (lf 86321998758028) (lf 8053588008) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630687899719) (lf 125358553464916) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133265261609034) (lf 1071984264596013076) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 221195) (lf 900822189115768890) (lf 221195) (lf 221195)) (node (lf 56628540137507) (lf 918828890439909420) (lf 56628540137507) (lf 56628540137507)) (node (lf 51132727140365) (lf 828739306377019400) (lf 51132727140365) (lf 51132727140365)) (node (lf 8121147479) (lf 972867690203643936) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940553) (lf 983047) (lf 14026940553) (lf 14026940553)) (node (lf 11879686289) (lf 1053942376819408950) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 891813890416492552) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326231) (lf 1044939578295173158) (lf 3326231) (lf 3326231))) (node (node (lf 48930482233367) (lf 900805692213428252) (lf 48930482233367) (lf 48930482233367)) (node (lf 12752216218) (lf 14630469696) (lf 12752216218) (lf 12752216218)) (node (lf 122610177917086) (lf 972878683977744396) (lf 122610177917086) (lf 122610177917086)) (node (lf 3293511) (lf 1044946176975650878) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 14966595743) (lf 119855223881768) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964745) (lf 983126) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 127553415495702) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 109960223064128) (lf 112711552868493) (lf 112711552868493)) (node (lf 25841543503907) (lf 981879285223211052) (lf 25841543503907) (lf 25841543503907)) (node (lf 6375989319) (lf 7969660047360073564168) (lf 6375989319) (lf 6375989319)) (node (lf 1007707) (lf 7969930276531855818784) (lf 1007707) (lf 1007707))) (node (node (lf 14161191059) (lf 8043555118842196099096) (lf 14161191059) (lf 14161191059)) (node (lf 837769598262853778) (lf 8043699252721969889338) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882073) (lf 1044949471886704648) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162407) (lf 15570763818) (lf 3162407) (lf 3162407))) (node (node (lf 88520954912905) (lf 918820091662532636) (lf 88520954912905) (lf 88520954912905)) (node (lf 860289795624386718) (lf 8456699968) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772442819) (lf 1044917586854330388) (lf 15772442819) (lf 15772442819)) (node (lf 3342673) (lf 1071984267951456326) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074183301) (lf 981870486713761803) (lf 11074183301) (lf 11074183301)) (node (lf 725166411895472272) (lf 7822257251347178405932) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14027399305) (lf 1035947769519194202) (lf 14027399305) (lf 14027399305)) (node (lf 1958121) (lf 1044943975268007958) (lf 1958121) (lf 1958121))) (node (node (lf 1187979) (lf 13690830859) (lf 1187979) (lf 1187979)) (node (lf 11812577444) (lf 8486340043499488362550) (lf 11812577444) (lf 11812577444)) (node (lf 12396576851988690042896) (lf 7305604282303086018568) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3318163) (lf 972874287541846064) (lf 3318163) (lf 3318163))) (node (node (lf 86321931657349) (lf 125354526933016) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015777091751) (lf 8412697184591615311930) (lf 105015777091751) (lf 105015777091751)) (node (lf 52233044189211) (lf 7674512144379207122956) (lf 52233044189211) (lf 52233044189211)) (node (lf 3457325) (lf 7674737344151785357360) (lf 3457325) (lf 3457325))) (node (node (lf 1269787) (lf 85769960734748) (lf 1269787) (lf 1269787)) (node (lf 1859779) (lf 13422755912) (lf 1859779) (lf 1859779)) (node (lf 13208400242012121219142) (lf 7305658332095684329492) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539291) (lf 1071984269562069086) (lf 3539291) (lf 3539291)))) (node (node (node (lf 22541666230281) (lf 954857684640038923) (lf 22541666230281) (lf 22541666230281)) (node (lf 1017911383462019235) (lf 7527172396562072010796) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 120410416455883) (lf 125352782266468) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007699) (lf 127553683931162) (lf 1007699) (lf 1007699))) (node (node (lf 1140957193) (lf 8456421387) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 918834387595395126) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 747672307753074696) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 127557845680216) (lf 3293453) (lf 3293453))) (node (node (lf 84022336846697872777953286) (lf 8412490002516081475612) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 13422362688) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869909) (lf 7969714092754625363980) (lf 6241869909) (lf 6241869909)) (node (lf 3391803) (lf 127556637884486) (lf 3391803) (lf 3391803))) (node (node (lf 1286173) (lf 11543085096) (lf 1286173) (lf 1286173)) (node (lf 14295834757) (lf 13691191372) (lf 14295834757) (lf 14295834757)) (node (lf 131407143297191) (lf 1044939577087213588) (lf 131407143297191) (lf 131407143297191)) (lf 3441003)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 2214846487) (lf 109959619084328) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768226848774) (lf 14228111444) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962059) (lf 1044919786011836438) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1269899) (lf 954865381221548043) (lf 1269899) (lf 1269899)) (node (lf 88859811120685952352403462) (lf 8486457131592242069548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 8190984947447971807240) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800631) (lf 891800691847544864) (lf 8523800631) (lf 8523800631))) (node (node (lf 7674638256168252833928) (lf 1106046) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 483379) (lf 12482773050) (lf 483379) (lf 483379)) (node (lf 52232641372183) (lf 999900281473581064) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244315) (lf 1044946175365038118) (lf 3244315) (lf 3244315))) (node (node (lf 48929945329673) (lf 10469507100) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356244535) (lf 119855223881792) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 7674737324360576057356) (lf 6913040483) (lf 6913040483)) (node (lf 3490121) (lf 1044953873557159998) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7158066364012550996100) (lf 1105931) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819095703) (lf 983080) (lf 12819095703) (lf 12819095703)) (node (lf 14027399367) (lf 126451891093590) (lf 14027399367) (lf 14027399367)) (node (lf 69826438291503) (lf 891813891356016662) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112711552966797) (lf 125353386082368) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884478223274941366282) (lf 11543707692) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448519) (lf 5903633718300100444168) (lf 14027448519) (lf 14027448519)) (node (lf 208915397443676) (lf 1044957170078826528) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12013756563) (lf 10201071640) (lf 12013756563) (lf 12013756563)) (node (lf 2523156) (lf 918836587021303866) (lf 2523156) (lf 2523156)) (node (lf 66526426767385) (lf 1071984263790706696) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309863) (lf 936857579513495594) (lf 3309863) (lf 3309863))) (node (node (lf 119307280490633) (lf 8633995046589074866204) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015575691422) (lf 8633995070778330677320) (lf 105015575691422) (lf 105015575691422)) (node (lf 195720318328930) (lf 7969687075554907602964) (lf 195720318328930) (lf 195720318328930)) (node (lf 3490133) (lf 1044953874362466378) (lf 3490133) (lf 3490133)))) (node (node (node (lf 73735) (lf 1035913685262712860) (lf 73735) (lf 73735)) (node (lf 88521290481808) (lf 8633913990591875072044) (lf 88521290481808) (lf 88521290481808)) (node (lf 119311039013001) (lf 126459138850916) (lf 119311039013001) (lf 119311039013001)) (node (lf 1958065) (lf 8191291199919214952470) (lf 1958065) (lf 1958065))) (node (node (lf 1695889) (lf 112158642372619) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 954863182198341686) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 6493974564656153624584) (lf 14027448521) (lf 14027448521)) (node (lf 3547567) (lf 114361558663248) (lf 3547567) (lf 3547567))) (node (node (lf 702645114753925252) (lf 10201579544) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135802102669479) (lf 125356808634426) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 8781316788803793485836) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260721) (lf 7969930285327948841008) (lf 3260721) (lf 3260721))) (node (node (lf 85232590957989897410068490) (lf 126454307012636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 109959619477576) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 828759098391920660) (lf 128108608643271) (lf 128108608643271)) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 1026915279751708683) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125355869642914) (lf 109962706092076) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314784459) (lf 666609718919331852) (lf 129207314784459) (lf 129207314784459)) (node (lf 679987) (lf 127555698114586) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 1026940568519524363) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 954863185017077814) (lf 16040583343) (lf 16040583343)) (node (lf 981901281160872082) (lf 7453232278088559411208) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244303) (lf 101166210170918) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 6863008536317934354460) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416630936) (lf 981896874993221696) (lf 12416630936) (lf 12416630936)) (node (lf 6241820701) (lf 101166076755980) (lf 6241820701) (lf 6241820701)) (node (lf 3326271) (lf 127556906319946) (lf 3326271) (lf 3326271))) (node (node (lf 18143888187405) (lf 12214255656) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369609349) (lf 1035940072535146572) (lf 15369609349) (lf 15369609349)) (node (lf 9076843046387410583718) (lf 8191246162823429537812) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 4228112411) (lf 14227767336) (lf 4228112411) (lf 4228112411)) (node (lf 927851487757353094) (lf 1053958869091172436) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15772434634) (lf 1044923084546768918) (lf 15772434634) (lf 15772434634))) (node (node (lf 80999653353768227677749252) (lf 12483354682) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 819750800901554310) (lf 981879282807259180) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 5682263782215928414216) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 936849888300892192) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 9060728952) (lf 3422724115) (lf 3422724115)) (node (lf 3691405331) (lf 102263037624378) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151126) (lf 7453376393276635529224) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3391773) (lf 1044953871946547238) (lf 3391773) (lf 3391773))) (node (node (lf 84122774184073) (lf 85770363207708) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956087) (lf 983104) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181459491) (lf 1044949472155140108) (lf 7181459491) (lf 7181459491)) (node (lf 3293515) (lf 8191264204709729747014) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 10201653272) (lf 1409392645) (lf 1409392645)) (node (lf 1318945) (lf 128650914381864) (lf 1318945) (lf 1318945)) (node (lf 119311039013063) (lf 125358956118106) (lf 119311039013063) (lf 119311039013063)) (node (lf 110621361574202983892762670) (lf 999900282413105174) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7527046286980775231620) (lf 13422911560) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 1035922480349102124) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 6493929528659879837704) (lf 14966972619) (lf 14966972619)) (node (lf 14093884496544902529086) (lf 936839992964677670) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5704425491) (lf 112160387203096) (lf 5704425491) (lf 5704425491)) (node (lf 65424633159703) (lf 8634031091878768312378) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311240331416) (lf 738671712144621580) (lf 119311240331416) (lf 119311240331416)) (node (lf 3522857) (lf 999917870841004074) (lf 3522857) (lf 3522857))) (node (node (lf 119309428072601) (lf 8412670146501176623132) (lf 119309428072601) (lf 119309428072601)) (node (lf 1441187619047604256) (lf 8634031099575349706824) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789605) (lf 7674566191972782178324) (lf 15369789605) (lf 15369789605)) (node (lf 3424599) (lf 8191327260602071187536) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122439) (lf 9060401192) (lf 1122439) (lf 1122439)) (node (lf 3422871587) (lf 918828887084367916) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 128658296356966) (lf 1663051) (lf 1663051)) (node (lf 15638077617) (lf 1044957169407737878) (lf 15638077617) (lf 15638077617))) (node (node (lf 1302663) (lf 14228217940) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 1053942375476887606) (lf 7449485359) (lf 7449485359)) (node (lf 941365585509941392) (lf 7674566185375712411656) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3227913) (lf 972881984123240510) (lf 3227913) (lf 3227913))) (node (node (lf 954848892909928580) (lf 85767678656540) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 12483280954) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066907) (lf 7305604284502109274124) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424565) (lf 1044957171152568368) (lf 3424565) (lf 3424565))) (node (node (lf 102814874558611) (lf 8634103132980131954716) (lf 102814874558611) (lf 102814874558611)) (node (lf 15369576643) (lf 954875279644983372) (lf 15369576643) (lf 15369576643)) (node (lf 131407277777063) (lf 855785094202769428) (lf 131407277777063) (lf 131407277777063)) (lf 3391845))) (node (node (node (lf 110511187435657) (lf 837769590141796363) (lf 110511187435657) (lf 110511187435657)) (node (lf 125355869642884) (lf 900814491527741484) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634004080183119200394) (lf 972886379418288198) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023603) (lf 7674737332057157451802) (lf 2023603) (lf 2023603))) (node (node (lf 5436088337) (lf 15301927012) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605737) (lf 8412697182392592056374) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544200349672429731860) (lf 101164196904968) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3178773) (lf 855785095410728998) (lf 3178773) (lf 3178773))) (node (node (lf 711652314142883974) (lf 819740902544556060) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638576050203) (lf 1053954470104891456) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451407) (lf 7305658327697637818380) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440961) (lf 127557845844056) (lf 3440961) (lf 3440961))) (node (node (lf 10478164980977407000588) (lf 102260353220648) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026932878649868420) (lf 112158642733132) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 128108608659657) (lf 1044946174157078548) (lf 128108608659657) (lf 128108608659657)) (lf 3424627))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (node (lf 720662262378037388) (lf 102263037575208) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 47833655337027) (lf 119860995244116) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030211084363) (lf 1044953870738587668) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 900803498022609030) (lf 1026920777309929483) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 56628003282983) (lf 112161729380396) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388921869) (lf 5903588682303826657288) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 792723705108496416) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 15704342535) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 1026920779055136822) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916693) (lf 7674638242969750470664) (lf 14295916693) (lf 14295916693)) (node (lf 3227927) (lf 999900283486847014) (lf 3227927) (lf 3227927))) (node (node (lf 13745439023113) (lf 102265050841116) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276699) (lf 116556688949312) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967062734) (lf 8191147079233580695564) (lf 14967062734) (lf 14967062734)) (node (lf 3211591) (lf 7969885257028256448574) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 10805829787) (lf 14630469672) (lf 10805829787) (lf 10805829787)) (node (lf 1646665) (lf 15301640278) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 7674593214670058078230) (lf 7315693645) (lf 7315693645))) (node (node (lf 112709673787525) (lf 102263642062906) (lf 112709673787525) (lf 112709673787525)) (node (lf 26940786663433) (lf 8486484153190006341676) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 7305577260705321746440) (lf 5302214727) (lf 5302214727)) (node (lf 25233924184) (lf 1044939577892519968) (lf 25233924184) (lf 25233924184))) (node (node (lf 10134659219) (lf 10200875032) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 900822188109135930) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 7674755336560062316552) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244321) (lf 114361557975082) (lf 3244321) (lf 3244321))) (node (node (lf 101715094462601) (lf 900805695434719260) (lf 101715094462601) (lf 101715094462601)) (node (lf 96114251522628260181950494) (lf 126452293746752) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772475619) (lf 828744804740546580) (lf 15772475619) (lf 15772475619)) (node (lf 3211601) (lf 1044953874094030918) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 918820090991050763) (lf 10000375941) (lf 10000375941)) (node (lf 10625612834976808763408) (lf 819749698637578284) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 128106595147913) (lf 8486529214475047567450) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911023) (lf 7453376400973216923670) (lf 16040911023) (lf 16040911023))) (node (node (lf 647199) (lf 954875276826345483) (lf 647199) (lf 647199)) (node (lf 1351139264859291660) (lf 7822257256844736544822) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 8781650092566125297862) (lf 8191029983444245594120) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3195139) (lf 101166882258992) (lf 3195139) (lf 3195139))) (node (node (lf 86321931657363) (lf 10201251864) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015777091763) (lf 102262635151418) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 7010429357724455305228) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 972878686393663536) (lf 3309867) (lf 3309867))) (node (node (lf 7969822186296669536392) (lf 10469687324) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1630403) (lf 125357748158536) (lf 1630403) (lf 1630403)) (node (lf 56631493189671) (lf 936838892379308052) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391835) (lf 1044957173836922968) (lf 3391835) (lf 3391835)))) (node (node (node (lf 22541666164741) (lf 837764092583575563) (lf 22541666164741) (lf 22541666164741)) (node (lf 15235063971) (lf 1053936877918748716) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 1032312) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 1044923084815204378) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 1106006) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 8043699250522946633782) (lf 7449468967) (lf 7449468967)) (node (lf 5839151171) (lf 101166076723208) (lf 5839151171) (lf 5839151171)) (node (lf 3195149) (lf 972891879727890512) (lf 3195149) (lf 3195149))) (node (node (lf 47830836387863) (lf 7822194192156302082076) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 1053944575842664506) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489179290) (lf 6493974566855176880140) (lf 122060489179290) (lf 122060489179290)) (node (lf 3408183) (lf 127556101013566) (lf 3408183) (lf 3408183))) (node (node (lf 6862900449933387776138) (lf 1053928083168247836) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15369609417) (lf 125358016593996) (lf 15369609417) (lf 15369609417)) (node (lf 131407143526567) (lf 127555698065428) (lf 131407143526567) (lf 131407143526567)) (lf 3457383)))) (node (node (node (node (lf 548875) (lf 3473785) (lf 548875) (lf 548875)) (node (lf 87971467526284) (lf 918844280247222312) (lf 87971467526284) (lf 87971467526284)) (node (lf 56630687883331) (lf 126458065109076) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288176133265261412394) (lf 7010456384819777716246) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 352267) (lf 900822184887795723) (lf 352267) (lf 352267)) (node (lf 88858040197222780681601030) (lf 954857684774584364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162573) (lf 7305541231908302716936) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121147447) (lf 828753601639006240) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879587985) (lf 1106040) (lf 11879587985) (lf 11879587985)) (node (lf 97318457409680) (lf 100064014827574) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775720983) (lf 909828288926007304) (lf 52232775720983) (lf 52232775720983)) (node (lf 3522841) (lf 7674737338654227218470) (lf 3522841) (lf 3522841))) (node (node (lf 48929945346057) (lf 918820090991345692) (lf 48929945346057) (lf 48929945346057)) (node (lf 12550815898) (lf 1026940568519524416) (lf 12550815898) (lf 12550815898)) (node (lf 14966964382) (lf 127555697999884) (lf 14966964382) (lf 14966964382)) (node (lf 3342663) (lf 7969930293024530235454) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 10671579287) (lf 15301640232) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852041) (lf 1032278) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324327) (lf 7305703369191469744150) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95118293049477) (lf 1105984) (lf 95118293049477) (lf 95118293049477)) (node (lf 32438747504683) (lf 125355869110316) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731143) (lf 8191020976244990836744) (lf 7449731143) (lf 7449731143)) (node (lf 1007675) (lf 1044949473497317408) (lf 1007675) (lf 1007675))) (node (node (lf 10403111059) (lf 774702706844860440) (lf 10403111059) (lf 10403111059)) (node (lf 2523186) (lf 112162668904506) (lf 2523186) (lf 2523186)) (node (lf 66526426865737) (lf 8191327221019652587528) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211559) (lf 130854232637482) (lf 3211559) (lf 3211559))) (node (node (lf 101715631349909) (lf 112160655638556) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015844192430) (lf 7822338331533634011208) (lf 105015844192430) (lf 105015844192430)) (node (lf 15772442787) (lf 8781325800401094754324) (lf 15772442787) (lf 15772442787)) (node (lf 3375445) (lf 8191291228506517274698) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1220741) (lf 10470088732) (lf 1220741) (lf 1220741)) (node (lf 725166411895472272) (lf 8043618180232095678508) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15638143177) (lf 1053962167626055770) (lf 15638143177) (lf 15638143177)) (node (lf 16040927441) (lf 7674755344256643710998) (lf 16040927441) (lf 16040927441))) (node (node (lf 1187975) (lf 13691347020) (lf 1187975) (lf 1187975)) (node (lf 11812577420) (lf 8633913996089433210934) (lf 11812577420) (lf 11812577420)) (node (lf 1513254010252525584) (lf 738678308946051080) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3350935) (lf 104465954013246) (lf 3350935) (lf 3350935))) (node (node (lf 117108525703317) (lf 126454038577176) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015777091735) (lf 8634058113476532584506) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 7969660049559096819724) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522861) (lf 7969885249331675054128) (lf 3522861) (lf 3522861))) (node (node (lf 50031738724379) (lf 85770363387932) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 13422805064) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 7674593213570546450452) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3162463))) (node (node (node (lf 40134926016521) (lf 981879282806915079) (lf 40134926016521) (lf 40134926016521)) (node (lf 125905692565667) (lf 7822320301741961707564) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206509478091) (lf 126452293894246) (lf 129206509478091) (lf 129206509478091)) (node (lf 1007667) (lf 7305703371390492999706) (lf 1007667) (lf 1007667))) (node (node (lf 2214731789) (lf 14630838362) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 918834387998048310) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 6494001586253917896712) (lf 14295916691) (lf 14295916691)) (node (lf 3326221) (lf 1071975469576732760) (lf 3326221) (lf 3326221))) (node (node (lf 84023517438318590189256710) (lf 8633850931400998748188) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651826838) (lf 109959216431168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869901) (lf 1044923083875680268) (lf 6241869901) (lf 6241869901)) (node (lf 3440955) (lf 936859785516154954) (lf 3440955) (lf 3440955))) (node (node (lf 18143888236565) (lf 94566053412904) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369576581) (lf 13691240524) (lf 15369576581) (lf 15369576581)) (node (lf 9076870068535266394310) (lf 7453376399873705295892) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457387)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228128799) (lf 954875276826345512) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 8634103163766457532500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857656139978) (lf 828750302432985110) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1663115) (lf 954865384912748602) (lf 1663115) (lf 1663115)) (node (lf 100617059360931) (lf 8634031084182186917932) (lf 100617059360931) (lf 100617059360931)) (node (lf 13758980237) (lf 1044912088490803208) (lf 13758980237) (lf 13758980237)) (node (lf 7986798679) (lf 127554086584352) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 1032203) (lf 1204243) (lf 1204243)) (node (lf 417827) (lf 1035930175722225722) (lf 417827) (lf 417827)) (node (lf 65427317907479) (lf 127555697967112) (lf 65427317907479) (lf 65427317907479)) (node (lf 3277083) (lf 7969930279830390702118) (lf 3277083) (lf 3277083))) (node (node (lf 48930482233353) (lf 1035913683047809052) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823350956091) (lf 15301640256) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181475939) (lf 7969885229540465754124) (lf 7181475939) (lf 7181475939)) (node (lf 3162443) (lf 1071984267414585406) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 702645113813434392) (lf 1089541) (lf 1089541)) (node (lf 14966579351) (lf 1032232) (lf 14966579351) (lf 14966579351)) (node (lf 14564270279) (lf 126452293746774) (lf 14564270279) (lf 14564270279)) (node (lf 13503516619794991923246) (lf 909828289865531414) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6346382602072256233604) (lf 9060679744) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884532267570048622602) (lf 11543756844) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966989007) (lf 738672811387830280) (lf 14966989007) (lf 14966989007)) (node (lf 69826975227999) (lf 1071984265401319456) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14161240211) (lf 109961363914776) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 954865381355978810) (lf 1499191) (lf 1499191)) (node (lf 12691760790363645214744) (lf 5534689831825006821388) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326247) (lf 127556636950570) (lf 3326247) (lf 3326247))) (node (node (lf 119309428007061) (lf 918820093944234012) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738356162593) (lf 918844283200045128) (lf 35738356162593) (lf 35738356162593)) (node (lf 23891583074) (lf 1044919785877618708) (lf 23891583074) (lf 23891583074)) (node (lf 3539285) (lf 8781623067663315697738) (lf 3539285) (lf 3539285)))) (node (node (node (lf 188423) (lf 109960223064104) (lf 188423) (lf 188423)) (node (lf 88521156264080) (lf 837764096744439852) (lf 88521156264080) (lf 88521156264080)) (node (lf 128107132035209) (lf 128658162139236) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040730801) (lf 1044949472826228758) (lf 16040730801) (lf 16040730801))) (node (node (lf 1302667) (lf 116557292945492) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 100061330014262) (lf 3288719403) (lf 3288719403)) (node (lf 14027432137) (lf 828750301493461000) (lf 14027432137) (lf 14027432137)) (node (lf 3383707) (lf 118759605174360) (lf 3383707) (lf 3383707))) (node (node (lf 7822122132367603810436) (lf 83571340410904) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669463) (lf 126456320278586) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584816600607743361050) (lf 7305586270103599759372) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3309873) (lf 1044949474571059248) (lf 3309873) (lf 3309873))) (node (node (lf 87421711769747) (lf 128653330300956) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235375299) (lf 116561923440716) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 7305703368091958116372) (lf 128108608643239) (lf 128108608643239)) (lf 3342687))) (node (node (node (lf 79791760605864921497911300) (lf 1035922481624170540) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1026915284114751620) (lf 8412616112101741101100) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314800843) (lf 891789700288266252) (lf 129207314800843) (lf 129207314800843)) (node (lf 13651140118577370775602) (lf 7969849208440028119066) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 3288473609) (lf 1026940571136852058) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 12214517814) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 7674593206973476683784) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 127554489237542) (lf 3260687) (lf 3260687))) (node (node (lf 100615582834835) (lf 819740898383806492) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416630936) (lf 13690830912) (lf 12416630936) (lf 12416630936)) (node (lf 6241755165) (lf 936838891842437132) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 972891881070067792) (lf 3350935) (lf 3350935))) (node (node (lf 51129505521685) (lf 102258876825640) (lf 51129505521685) (lf 51129505521685)) (node (lf 15369674885) (lf 1035940072937799756) (lf 15369674885) (lf 15369674885)) (node (lf 9076870068535266164902) (lf 1044943975133790228) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 6375596059) (lf 116556286296104) (lf 6375596059) (lf 6375596059)) (node (lf 8486430125394151096454) (lf 1053958869493825620) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857656139978) (lf 936838892513525782) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 81000833945388945089052676) (lf 12482723851) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035923583015338118) (lf 11543429164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 5903624711100845686792) (lf 5436465227) (lf 5436465227)) (node (lf 16577773750) (lf 972878685319921696) (lf 16577773750) (lf 16577773750))) (node (node (lf 5570207763) (lf 8043483061248158040088) (lf 5570207763) (lf 5570207763)) (node (lf 3959840803) (lf 7527172404258653405242) (lf 3959840803) (lf 3959840803)) (node (lf 103367511405016791359471638) (lf 7674737322161552801800) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3440925) (lf 1044957170481479718) (lf 3440925) (lf 3440925))) (node (node (lf 101715094462613) (lf 7527172387765978988572) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956079) (lf 1032256) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504023779) (lf 8191327223218675843084) (lf 15504023779) (lf 15504023779)) (node (lf 3342667) (lf 1044946177512521798) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9463472261) (lf 83571944390680) (lf 9463472261) (lf 9463472261)) (node (lf 35736342749213) (lf 8456699944) (lf 35736342749213) (lf 35736342749213)) (node (lf 128107132035271) (lf 126458467762266) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943847) (lf 127555698081814) (lf 16040943847) (lf 16040943847))) (node (node (lf 253969) (lf 1035937874518523976) (lf 253969) (lf 253969)) (node (lf 59926672416811) (lf 1035922480751755308) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714443) (lf 828744803935240200) (lf 16040714443) (lf 16040714443)) (node (lf 14093884496544902398014) (lf 972868789983707174) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1946361877) (lf 116558433779736) (lf 1946361877) (lf 1946361877)) (node (lf 11437260579116744491030) (lf 954865383637680186) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564360344) (lf 6124985642184786214924) (lf 14564360344) (lf 14564360344)) (node (lf 3162411) (lf 127557845057578) (lf 3162411) (lf 3162411))) (node (node (lf 119309428007049) (lf 8486457122796149047324) (lf 119309428007049) (lf 119309428007049)) (node (lf 175926222913568) (lf 954873080219074632) (lf 175926222913568) (lf 175926222913568)) (node (lf 15638241445) (lf 7969714097152671875092) (lf 15638241445) (lf 15638241445)) (node (lf 3490135) (lf 1044953874765119568) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1237127) (lf 119852807553035) (lf 1237127) (lf 1237127)) (node (lf 6644097059) (lf 954857684640202796) (lf 6644097059) (lf 6644097059)) (node (lf 58829979623499) (lf 15436021862) (lf 58829979623499) (lf 58829979623499)) (node (lf 1712305) (lf 1071984264730230806) (lf 1712305) (lf 1712305))) (node (node (lf 1433735) (lf 1026937269984591883) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 100063611715638) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 8191075019440519381000) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 936857585150722118) (lf 3260681) (lf 3260681))) (node (node (lf 954848893111279748) (lf 10469310492) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 105015642742935) (lf 8486529196882861523002) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 7674539165976971395084) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473717) (lf 1071984266475061296) (lf 3473717) (lf 3473717))) (node (node (lf 120407060603027) (lf 1026906485001322524) (lf 120407060603027) (lf 120407060603027)) (node (lf 14295867587) (lf 13690912844) (lf 14295867587) (lf 14295867587)) (node (lf 135805324288199) (lf 891813891221798932) (lf 135805324288199) (lf 135805324288199)) (lf 3424613))) (node (node (node (lf 684626317392527492) (lf 100064618348598) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1368103) (lf 900814491930394668) (lf 1368103) (lf 1368103)) (node (lf 8634058124478226456714) (lf 972891876976427088) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1859795) (lf 1044943975536443418) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 15301640203) (lf 5436219409) (lf 5436219409)) (node (lf 26941055115281) (lf 125356540198966) (lf 26941055115281) (lf 26941055115281)) (node (lf 1531272257522515988) (lf 891787497708011528) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195157) (lf 891813892429758502) (lf 3195157) (lf 3195157))) (node (node (lf 819742003801809030) (lf 837755296893321244) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11585104751532957909034) (lf 112158239719488) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451359) (lf 1044926382410612748) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522881) (lf 1071975470918910040) (lf 3522881) (lf 3522881))) (node (node (lf 88521223397525) (lf 981886979388424232) (lf 88521223397525) (lf 88521223397525)) (node (lf 1026937276696379524) (lf 14227783764) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 15638257865) (lf 7969930269934786052116) (lf 15638257865) (lf 15638257865)) (lf 3473779))))))
set_option maxRecDepth 524288 in
private def p36731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1042241c0970905450e03082eb01d1450610e808d22811cd619d8734a283048489fc33b21c544f601c80a0a273127c02a83c3227144ee02a91398856104a89bc0cb0dea439c03b46fb8df6032a1d3c6b9074d14f6284853ca26b01540c5816ea267182c2345131a1ce1ea2897c6f1019544b61be8a48a25709f414847fb903a1fec33b49f1872e27c2864c49909b942660c580f5054e0b6439a4309876e0c2239ac05521921f5439a828f0022001c84c50c980aa1b8438590c8a17f42fc14950a38196428c123511f8242086c047837d0676074488f87070e29429e00b80cb214e1b1a3a3c7d50e8d44a6093805f046e05f23c7c7770f1d1cb639680ca8de71bcc06550018196134480086f0a24f041418750b184c642c2892c1af06f1448e02a80ed013a01d4890d0e70dd1447e090816c85670df4159508580c2421288ec23122370bb41d95119811e0aca88bd0ff05521cec407511585fa0efa889c39707711db640e876ca2231c1c393510f8fe21d12886c7ad0eee1bba20ec063096a0f1c20e46ed8e8e1f54376510b820a0b2c18750d38126041416590d2a213202c3be510785d60a72882c6a322071ad4404881d10351cee3fb873aa203138c299856d20e91b4e36987b4a10b0bac84250ff8d121a8a87ec82b0f8f20743e3505f8c5a17c23b5d05f0ed5202e406880a8df31be406547b1903a1ec287dc315066143e618a832ea1ef0c6c1d18380904f20a44139070a1eb0c541c0876b1052201c35150f38212068403f50f1898a1632367c1010d9d43be1318272a1bf0c5486f473380b21bdc39980cb0c660a52876c2b50e83032c85387408e7f205439f5039808640e2875c25b0b920a52398c8050e6143a639390e7900a1b72845c059054e422a872c18b0485438e02b80cb218205d2870c0ff0195437e197905307014376414876aa1b7044412a50d9865e435e83786a2a11700ec03946e7902e1b9a7f8d08b06091b5e33b86b51fe21fe235fc6d70d7d435636b9070a1a7012405b50cd902e1d0285fd0bf0e6142e602c90cc8e5b1bc440a86e48d9f024c01f80b68d9b1e3c06586cf0df51b1639687350d8a1b3436c878d2171434637a80caa17342e403b50cf900a1e22866c25b0521432e1e18515082d4326039800502d9431e0219008a18b025c25980e8a187430406550bda17a032a383c8050e0d430638390bf900a1bd285ec6f7205605b285dc0cb0df20c1c3abc6cd0ead42e600484128e07205438150b780ae427a85ac18300fd42ce03990898196422436c50b185e201841a6829ca15f1fc438b5095a12a1cb2856c21b02d942ae40a872ca153017403f4713902e1c4a3c2c8150f09429e40b86f2a14b032c851d0890e454286068830ea13f032c84ec6f10d8a426e39182448e131c243f88732a13305b403990978e06425640a86d8a1271c9437fc8170dfd407604b901ca1231b3439a508f90561fae40e87ea84fb1cd406586cd0df109d613a801f04f907ae04a81eaa11b096c14741eb825e07aa845c0cb0ea2422640a86f0a10f0184178908584c60a72042c05d0109420e34486bd1fc33f84350508180c60f1c210507f804241f601982729ffb01147fe507b8d7a1b5e41386d71033206435a5079812a07aa7f1c52915450ec63448fe2875f0ec407183ae8ed303941d946d58daa1da2829d0530ed541de134826b0d0941d627e86a58f6a1a94369c6d3102141ce34586a0a0e31a2482b504da09a1daa837c8090eb720743ad46d190161b443be83b8a0db0bdc1dc506b8d8a1e9426650698222094a833c697081a146a832c2390766039c2c75063a04200d2830c6950d7d417e36b8779077541761dd834320b71de43b2c8290ec94166125814f0411415e35486be8ebb1d741dd86d10ef94156413905390521d62828c33120471ad4811875ca09f05a41a147fd8ffa19da3d9c80d0f651ebe3d787c590521f12826c829100d412e087830e8f7320a43dc50498e3e411e406875ca08b1a541ce8340a087148c820c4e109f540fe00e803107f540f6132838ea0770174085807ea073017422c80849fff0f3c7ff5037812e12ec1e78482a06b034406a8588a06710a4692503180c61072817c009000a000425084290a2210440b7902d8f1640ae3f88708a05317542ef8684a04f036c0708034a04b1ad43ef9023901a207a810c26504ce1a1280fc0630976107280ec4bd0905406e26280e8a03304b427a5017845a162280ac49f099d404e018815ca023042411481a1049d403e084805d037201fa806c10900ba06ec22880808f9f20543e7500b8336049c0ab4257819e0374129425184ae0344128500980ba115c041500781c6094a802c05d0216020a801c05d08a6020a800c8150f493ffe04b84bb08f50936116824c9ff3025c1e48ff88b1712d40318435078e107a2c3c58b01ca161a7fec05d021a11340414ffb80ba043422680809ff3124c259847a9fef12d4220841c9feb1ad41dc881b103a1dea7f9c56f0d5a117c31185510d6a1f147f8c82910313fbe3518fed8b6a20243eec81d0fb93fae356856f0c563fa61628fe78d6a1d343fb88209fcb1ab42b7845f0aad3f8e35186bd1fc3201c7efc829104d3f7609b81e89fb71a3c3524fd989da13bc01a4fd78d4a3f56334832e9fa71abc18d839506fd3f465c4852916d93f3e57b852915c1) (ReplayFast.packedGroup 6 0x47962518796a3c7017c11a80e8a3c3448404f51df885e01d48eec6e30f5a13428edc10b2319426e381909aa31b01048c651d9a39a0eca8ebc2ef061d459602f9164a3ab121404f51d385c643428e8c30f01ce13728e7c37d043a07428e6c3b523970c8c1c751c985da08e48ab51c78472406a8e2c5a70c39470e32080e8a383049c0c051bf80a20fea8dec245013e46ee3738724a37344d41ff51b786c60d6c3424783898210921e2c3c50f05406e17a901aa36b168430e51b38e021ba28d8d0e9048946be1e391ad898240c289dd0e70e021c1c89d8074a35700e4076913ca3530c541bf51a788a637f28d2c451010940260869008a34712d481851a1865e1d6c3bd83b8a33f10e4818519d8bb610928cdc3c72061466619b8372a32f00cc1fe51958f2e1bec36c878f00ee464e0048410a223143c122911102dd46460b787030df9463e28a8174a31b06cc854518b878e10928c4c4c30845461e3658758a30b010c854518384e6099c30e518185ea0eca8bfc3c708720ffa812d0250b6945a62df83fe8ff31efc3fc515b8242084c37486e50e0e1c440b681d1066e45661bd83aca283041c24c80baa27b027437682b4a2770514291816ea26b0f341e58684a267087c3cb512f85ea0ed2895c7650eb1448e08481ad221f010485450f78222137287ac12702f943ae0c590ac86df109c2a1436786ce19f41b750b7843e42da396c08b0e59437e02c912aa17f016485f46bf8d521afa86ac68f21e91cce1738732a027013c80946cd894e1b32362c05b0d89432e170910e8567023c159509989461342184c2db0611420e0489132a0c30b948a0503380b643aa7e8c4a9219520a635490d4904b022c89143b18d520ec2411cfd11739208610a9168903f018c8ad481d80c6456240bc2152269205610a9098901b128489d4805811644f2401c6af21bd1ff635790f68fef1aa484147f58d5241823f9c42f206501de02a807680e70154039407580aa01d203cc05500f1184e35586128c1f1aac30746118d561842306c6ab0c19156635685588aab1ab42aa45518d5a15420e8c08d03a10a3e02c828e8143022c05042b5811e0ad20e9c08d03a5075604681d48827016c209409d81160272232c09108c9104602d8410882f016c20b441580b6105214ac05905290a4602c829085270164149417580ae05d20b7c05702dd05c602b817082e7015c0b9416d80ae05b2231c09108c5119e0488466813f022c04f40a38116028a15cc08f057111a604884688d771aa435d437f8d5e0dfa2abc6ad0aad154e3568552870b1abc1c243838d5e0e0a1c0c6af07011af635486bc8d831aa436042b7811e0ada03fc05f00fd1fc640687fc8f7b20343de47df901a1f7a3ecc81d10051e8640e87a08e9720743a5471d903a1c72364c8050d911c0640287008f2f205489746c3902a1b0a3c0c8150f2d1dfe3c0877e8ee31e043b847638f021d8a3a7c7810e9d1cf63c0873c8e431e04390470f8f021c3a3e5c7d90f951efe3ec87be8f6b1f643da47a38fb21e8a3cac7d90f290f163fb83c48fdf1fdc3f747e78fee1f9a3c9c7f70f251f863fb87e08d9720a436547e990521fa23bbc7770fe91f5e3bb87d68f5b1ddc3d647d58faa1fca3e9c7f10fa51f0e3f887c28e531fc439446c7902e1b1a35ac8250d69206e41186b49007206c35a480190421ad23ffc81f0d6919de40186768ff3200433b47838ffe19da365c7f90ced0f163c183c4802f1b2c00b46c98d92005a363c6c7002d1b0e3618016a2fb0df410e82e10749423602c908ca15b048402b90aca2e3084c8b8517b820200fc854510780c2441a879c05d21e545e602890029fef018c7fb447b812e11ea05ec093017902ee04980ba853b018414e447d812e11f2240c09709010a9603082a485430184150429f80c20a7a151c0610545107e031841e82f7017c0bd418180be0602040c05d0101021e02e80868173024c05c40b7812602da0bec05f02f9020e02e80829fbb02547ee41e9812a07a20f3c09503cd108603184208847018c211501f879e407a802c0432009431e08690c6a01b0114806517780be00fc8795175832e09128b9c2bb04e545c6046811b03de07428b7c5ad00691d4e3af874d8fee1d3236ec6dd100a1d4c184516d854e0c22845c0f7211505fe02f817ea21f023c10e837d221e074285ac03f0202017485a4307876e0c1a8b5c7a5099d10960318424a21f1c5c15c50e1845a163a38bd10f0e2d1dce3ea87729c6f3c0419d8e368f3f1ddc3cf503b808640ea03fc04100fd1c4640a8710a13b03ec048909d21c145a608c818502d9459e04a823322ad459611480e8a2c7098c13c516182ee04e28afc74105713fee0228ffa8def0174021808281971bdc06550e1893e43828aec043201d447e02c911ea2b7111c0415159822612d40745157822625fe25b80e88e5b1cb4050497592ea0e744bf51558342017c0be801d21e501fe0ce807ea2a70aec1825151876e090a89cc08f21c541ae3c286d88de3032c83586f08d9b015404886cd2271453e3898786a29b40dc2fc5133878644ca8a5cc410c5e30fa85fd0bf0195423616f908ca2931e9426851478f0e1e6640b879888ff025c23f514580aa032c37888150db201dc003912aa1830c340744789819643040b746f581961bc437a8815100a1b643c480750012)) (q (ReplayFast.packedGroup 6 0x3742c7538d907a239c29588baa717344c0c68cbea70f4e149c38ca500be01749c4c185197d4e1e02f938500ba335a9c2d385031606446d353859b72061c70b5383852a1c240ba5381804600640ad537f81ba033c12a537d9e3e3eac2e48fcca6f70ee49bcc77f105d4dde0f08208a6eb017c9b9c18b032236b29b8c7b721f54dbe0308eb8a6db0a9c763536b80c601849b4c59f0be93b460318ed0a6cf00640128278a6cb1b7c3c5842b0822002403a536385b2437a362c6c50521417610d821d20b94d8633f868304d94d7e09a812b04114d76191838aa6b70b9c1485359807e04040405357808a46929aad027083d4d4e261841ea6a3178c967534f9d360a9c749534d81aa034c325534b892e4d261e4847aa68f043c129534585ba03c486853438aba41e29a0d07705391e7623286370faa1e7299fc54f03a90e9e11282e9074d1bb616b86eca67b086c0908174a677015c11186f8a6730f5c3425337833605f299ac2df05294cce02783fd0802142422d533182660602997c20302bd4bf6080808285ff016c2e480910c16096c17f829125fa1cda17fc2ff0e930ad43a492fd8eee18da17fc2ff25fa18da30ac4bf0c2a0f5c23e532d839a11742b3532b90021fbc30653298c4e16ca993c6670cd24bb2936c5c100a249b2992c5a10c314c8e237849aa64302d4167531f87ba0fbc01a531d8c524c6e17e82c8a6330e741dd5317809602f298acef51e02182c7854f619ec201da989cf2d1b1e0af47a45311812e02542b3530f85be1e5a986c1691c794c2e0a083310ec6204c35053098126006c015930784f20b42982c093059d4c0e2da93018fc21d7a97fc31306614bf63ea86f8a5f70e8c1d85271a4e21ad297cd02321f14bde40492f58eb643e2979c45f0aa14bc627184fca5cf025c04a92e6a09f1a6c82752ef89c2149c27e52ed89fa4bae19887b78ec61eda974c093012a082a973c4eb0ad1174e2e98684a5cb006c01582788dab0d0c36a86a2a5c71abc3ec50dd8d5e437296fc68f25bd4b8636a8342a5bf0d0c35086d58daa204a96ec03900ea44844024d5f83ea07bc6af52db8fe220b296cd26909f535b60f98d6ca5af0bac96752d5809602ea969c6650ce2146a86ec6250562206486e837ea5a3023c16b86f8a59f098c14f5147894e0f0c20b914708d1479e1e391e6a59b12ac1e185c9082d4b2e2e48414a59304843c452c7812212a43cb52c585ca089486852c381e203ec64352c18d221af295fc10f257b08ac07452bb821e4ae611680e8a30b04248c252b79b1e00f46f352b587763f5e3bd877d0eb6202c7eb52b380860202413c827100d4ac67e58f1d0b923e9a957c5970b694ab607492ab812a0e3a905d20b08214aa66a7818f1a6d43f687e8552868b04440818d4c867f0cfc3348344a54f00e4243809e8ddb0af437652a5809a056a376c09d0dda4462951c5ed05494a8610d812103a144c689884cca3ab03b401c906909ba07b48ea529f81f2127c3c4529d9ff2352a94dc2f105394a6608c81211a714a5e09a9078a52b1b1c36d478980ae1e22949c2bd2523096c88c528f80a216fc13c528d80a200d2945c5a925131a743425287815a0b3a942c0e701aa0a7c00f8082a50708bc0978180a4e712ec93950c3842a430c0b9528187260e2293fc105017549f6823877ca4f70c8c1c4457d8afa18c435d5279816a083a93bcfdf0d7549d62ca85b482bf04a40f3415982be00740ac5273879e107a938c72103f9100e33985b487f30fe40108402a4df012c24b926d87920fea935c3130ec60cba934c7b51035499e275850aa44b188491252658ae612422acc57b0ab1498e1cb8382a4c302d40f0820ca4bf189440c87e90c1d4976189839d0685496e40087ef0c21496633f85c100a20f2c1fd525783c2495623a8568a4a71dbc82390faa0eb149483a52518b42185a927c3930715493623a8562a49707842b2524986220cc2923c5a50069491640886a0a4871a2435052418b4a168c01a523f89d6158a860c30b2181488e2b69222a47b44241dd523b829e142a91cc14303f948de292922aa46b1fbc400523387260eea918c1b7041148be35a86630d4148b618a8384a44b02440479224a457440c35052298f92489e40586a0a44b165c308522389c6155a910c0590f1a433c848921fa1a20034148521d8126040c074521b803a09ca90cc3c7086e40c28ddc2432376027273cc04b0171384e02682789c1f383c10d92189c1f384c70782231cf1384e110821d044a384a90cc21f043a390a90bc41320d601da90ac22d022225fa909c0570a2a3f448168174a42300f402b80ef241e208438186e4a41f07d404e520d8b4e185a1d2c2db076e1be43b983a4a41741ac03a5209807e02e2903c22f025e079a902c55d1fb9480e176830ea403042c801c045200547fe3429021006a168c13d51fd84420cec0b651fb854e0b7c12d908b0db242ac39f908d05720cec40151f98b7e0ff4200844f0a1544f616f825b227947de1028250a2df11540434faf8b5e45ba7cec5470b113e6625b858e8bcb179425184ad1f3117967d784a11f390f4e2f285e90d090f461e983d10d09457e04782e106fa457a8fad0cd05713d8684a82909c6f38dc7b051f3a26a0fea8f8c43d206147be3f887c90aa147b681e8278a3d7425414751e98ea60b128f3c439083d) (q (ReplayFast.packedGroup 6 0x4414690e28e5b1964242803901da23a46ec80611b9e037c0678053061e194415d8e0305ce1cb2474c0ed007201846e780530032009416c872d1b8e0aec2df82768e1f097c256806100be38046e88dad092612641118dfd1aa6024401c80ed0e1e4b3470686571bb60a9c16c9375275e3702387c0ed012201846e88053219e434416f8dd284bf0174256805f1956326c12f84930932088c6548c81196201740308ca100a6193c32e8cb319464b34867934484bf022c0488c81092e32a20ccc5f708561e4402e885d0862017c64d8515090a12b402e8cb104be017c64d822301c2014c0cc8c9f01fa133c3d287cf258e1e5c2c18ca90116151c9a58c808333148411e81bd107623a40cc870f10261a9a2fbc43100c6370c2fb8df100c601746538df71b9a017c6d48223094603e42138053004e00646eb8ddf0df61eb46e283fd1ca712142674def851e37860c1833706e9375e0318df7084e009c00c8dd707fa37162df8dc49baf018c2bc84851bae352424b856309d645a46e24dd780c6017c6d4805d194e373411184a301f2014c045916a9b9b01840318dcd05b20b9c6eb86511bf1377e0708063011602446a4934b1bdd17de3c885f710b9375636986a69b87109c42e84310af2038406784dd092614ec282856311ce23bc2bd89148f23018c6f087910cb23db2419c76306691e4621388330f22017468b8861a2d2339a3c8c431095a37842138027003220cc1fd849909262174030805f00a6370c4308f751c7e3c246c78091044614540768dd51e92365c0c187909bab0184784805f1c7e009c00c83fb09263dd402986571f0a4e0417392cd03061e52430cde1084e20cc8b4865d26de21826e1c4271066379c8b48dc29067378402e885d0862018c030805f0a1232946ef8da71b9614546f38e531b724dfc32e818310663752729c05f1b4e0174652823d0316070441d4de190ba018c02e8e530a1232946ef842b1bc1394e2138e531ef245a476a4e538862394c215805d00be4f7465f4e5380c63da402e80631da23432656c68d0d41217621893e110ba32b47298ead27be4fa4756c06300ba017c9f18d209ca7394c0318caf004a4f32729c06100be10b42158f171ca63d54756883290bb4f84218885d27c937ce351906f0661217632c885c906712b402982230a2a20cc6cbc0f7054e0b643cb87890db20014039485da7ce018402f8d971eb63c7442e8e5a9b2f4f9c21380e1019e1374242806300c2017c0298023003237cc7a78e4b1e2203dc11182a705b2124c24c8f9b1b2e4b1c01c86e50db2027c03981ed030605529f3c8e7085a018c030805f0a1e38bc9e58e2490bb1454153885ca7cb10c49f293e727d3143447353e780c6017c02e93e2a7cb017432c8d309bff4f7464d4cad80c632b46ff8df3085e37c26ffc42d085637fa656c06300ba32b465353e39982143c47353e180c6017432f865b27b632bc69253db80ba4f649ed84291a594f6621693d8a7bf017c02e8cc527bb145447353db80ba34c29ecc42b1f7d4f5e12d90de8b734c042dc50b985be42e29ccc2a727314f5619b83b4a79f209c87f53c5831a08541234ced80c2017416c82d719d945ae3cb916aa78707849ae52f18ada4bc2768c42700c610ac76847918a124e022fbc5090bed06de28481b702b517de0db9380886310c42fb8427277d10c621885f7278610ac2168791271d4f0e07080dd00ba4f4429ec58f1a5d10c62fb806300ba009421884c90a7a14249e893ce8a7b1324487806300ba009446d852f279e109c031853d1da33db48b48ed08f23018401293c527862182218c90f27a210c43c887930eb6203c35093d38cd20cc29e8c90f0a52239a9e7cd21195e4f369e293c0a72f018c0308f11272e3c3a9e0cee1085e3b7a657cfa3085e3e9a41fc8090f62140a2fbc5f7278220fc32c8caea7970a9c4304caf88564d9c6e3425f80ba018465082e705b232cc3288ca284bb097c12e86ca995b32b42148caa907f01749c88cae8f2b1e2c867902b21a2002c0b745cb8b2e18842da45c78b3e17020b1c7951021048e16c80530de61be49b186c72122172c2e38123024a0a3c3658163100e1a8441f53c98f321cba9e3c2e50e693ab602f8e5301ba033c0c1818b04aa3ab29e2c5bf1c254f0e75f8ee7054e1974766538f885a03849c78fc6a7834e44704537580a64dd410a90b29beb1d6c19a45f781c203740318df48be717dc33c85f2a75f037406793aea2d3009c00c9168a6df4db49b753bf8a1214ea9dec14509ee14ea9b3c5bf26cd37d62c78df4a36716fc16582769cc307d48d94d5d9aba39840f98d689abb07d40f78d5ca777018c02f8e19030e36ea7f6cfed0d4d4ee634486baa76f11d430b53b580ba018c9c88d22a767157c2c653b1884e14ea29ec1b70a794ebe0de8254a75b0e5c83853ab8786118a964c21b25914ea64048ccb8eb60cba64ecc85193e32040f88c9c990b321464381f3199532160fa81ef19094e1e06e80cf030609549c351b3813e46cc0a253a790661e229d2c05d1a2d4e8e02e8cb0a42f00540039216a743017c02e8cc8a73f0174670538780be01749c3416382ca058c853539d80c601747d5939b885634ca8d0c31323414e6603180611d754e5e031806100ba10a42178cf29d7b018475e53959176148c4735393a6020cba9c8c0e1271f) (ReplayFast.packedGroup 6 0x3c0c4108215023205bc2038409067b0cf4363436f80ba048c09d805f03820dba1e2c223077b14540b7433d85161e5a181c09f04af07b412b4163867a018c181805f1c6a0f1429080611dfe243c0b183bd07260cec1b38884877b08f44578fd70779058e0b18063067a01849e58efe878b048c02f833d0606017409d81c726fd0cf6181816300c60f14273833d1e9e10bc7a686591ea10cf627383030246058c03188d711ca018c21380e1019e0cf423048d791ae061c21380e101ba033c031806118ee32bc6cc8f1321161b6c37391d49947009c00c8c9f89263fe4647d26707f531de03188e58cb24d9c9e048d780c6017c725842f191e3922380c22302d9139e9d7830288c3137465743c58cb6018c9d7865f195d0cf624c8cae8607018c181833d1d32196c754433d8246018c18180611d2204ec0b193bb01ba008c84582d90db21cfc19e81ed078a35a46ae81e71d2a0dec94943c58246058c1818063067a07b409d93bb00c23a4484586e10eae0b6415380f7019e00648a980b6867b018c02f8e19023204ec9dd80611d22422c36d86ff0076051427b8063084e3aa48b48e888607048c0b1803b084e018c030805f01ea06444728303067a0f1406280c7042a085c7128e491c5e10bc84582a70db21b6c37190ab0dfe1eb423084f7028a004408e828f25be243a230c0270032394c1fd43c582c6048c0c880f50076109c031806100be091439390e70e0201cc46b8461211638941e28f1288c3018c02f8f511c5e0f168b4811909ee051219ecc9f02c60c0c091819101ea014c19e8215048a1c9c383919910410cf6031805f0cb6393219cc119032200ec36d86ff27790c0e4728163024606440678063003207b40fa81ef0606365473e80b705760ce48698ede8673008c06e81e706f6018c0308f0f1e9a32a484586d90e7e4a4479a4303824607d40f68163032203d403180cf00c2017c0298019067238946ab8e4d017202dc24b82bb0cb6391c7178ca90122127c84582a70db21b843cb8757047e0c0a19cc02303da03740918163194607a40fa88e500c6109c067806100320ce49cb8d7d1e2602e405b84970cb6038406e82cd22d214142c7856286730854091811903da058c65181ef03ea064407a803b00c6014c6538c771b32196c6c28ca92116205436c86db067a0ce438188171b02023c8fd885d0f2e139c230859b0789329e0b18123194e434c031865b1dc5329e01180dd03ce0dec0318ca9199a32ac6598ca7093e3e7a666c0cf0032125c05c4cb39952037401181e706f6018c6558ca7094a127c3268fa09957023c0488f329953018c16c82df1e45329e0678019016e0aec10a8119032203d401d806300a61e5c37990bd0db24334039908b050244647914ca383de07b40c880f500c6033c030805f00a600646ae8e6b1c2239fc05c8215092e39ec32d8091093e39bc84582d9211132861cb93ce8f7f146c3df9244993f058c09181910276017c02e883d838220f264dc6e701392396472821500be018c647c6591c9923960b18123084e038406784dd11ca23a424280630cb2197c0c8803b1b323d4441d8c79a242422a474c0e1019e109c86448e581c2033c21384dd02c6018c091806111ca12646be48e580be018c0308e250232038406784dd090a064407a803b03ea20ec73086e909ee44ec29d8f1091af4e640318ec8906f037c067830e82c70174031805f1982048c6868163106e336410a8119030a05bc38387270e0a109c46b8d1f01fa09140f681f5191e017403180cf003202dc15d8cff01fa0174031805f1982085408c818502de1c1c3938705219a018467980dd00460b7c12d911906f609140f381ef1999235e02e806319b2038406784dd11ca00f446b48e5890a1b9c02e806311ae20ee0fa883a91af1264647485d811e096c363484b807a20ee077809e906f018c02e8837275e348241bc427272a0174031805f19820624290813b01ba008c46b885d191e20dc66681e9040220ea41bc05d00c6017c66081890276235c42e8c8f0232038410d816f0e0a1c4c4748837109623940e7934b1a3a4cfc80b8d22906f0174031805f19820624290813b19b2070c0f7883691d30174031805f1982062408c821b02de1c14389885d191e03840f681d3269634742a788e91a4520ee0e1883a91d3038406e858890bb0174031805f198204644748ccd0436464442e48e9807a0174031805f1982046406f80dd004607a40f681450dfa1c0438186e902de02fc10a809d19b233fc15d82bd2096341246bc52124ce235a42ec03d03e605123c8c1f523791cb601e870f81de398228bc6570be5058e02e806300be330438793b50a2e243c350816308651c3e294890e8bef0cec40a4431901e1a9a0dbc5830fae1c32091c85d084e03840678027003217dc09183fb0a1206dc218842b09ba3802218c427004e00641fd8509274506de42e8427004e006409183fb0a120ff42fb843101c2033c02f805d0b7e13746ff842b1b8d048e3c8885d004600640db8122851b017c02e8219044632d212fc06100ba33dc07e8cd083331dfc1dc4123833217dc218805f024614546d586591b59048e0cc84310bee12b43c8885d0a42018402f825f0e1e19646d58dcf18f2088c3968d4d092e37ec1e1865b1bb2024416c82a701ee014c6cb90d1030601a48678123082e)))) (q (q (ReplayFast.packedGroup 6 0x64473840d0a2a240c19c848507fa17ec2c7939c8673058c091825709ce0a04204828b106a03f410a84a100a645ac48782e510790a2e21381bd03060174013801905160ff424284610d921ba46938cdd067203ec3c84339823201743c882150786129c04880e101ba017402982d911ca0ce428a8799109634aa374c427030606f414580270032118436483fd090a046407080dd00ba014c19e8c9118ee321a364c06100ba33dc19e8c8888c30064213802707fa12141ff84f70232018402e803d08c21c3c668446181320064213802707fa121407080dd00ba014c3648cdd19b60f0c23086e919aa4b0c42e82230dfb163c66f46e980ba1974670446185b20b9c66a865719c50a2e0de81830232109c030805d00a6009c00c86e9011600f42308d2719ee337425383c3042a07d407786c9090a0fec27b8145106e1bf438186c305162082230c42708c20fc49d8485d80a61b2401e808b0232017419c885d19a51b2601e808b0232085407786c910751ba60de81830232109c07080dd00c2017402986e9067a11846488c871912121463bc091094e0f0c10a865f191603ec16c88e5067214543cc8c9510973e7423146e9837a017466e86e90f23341c32d8d2c8dd3017469384a70122018467b818302320b644728515272234aa204c019084e009c20483fd01c211f40b1806300c2239c20689030bf618fc2f94409884e139c63b828104ae06f40c181230232058c030805d00a6121424b8409190a32643c88cf719ba08540fa80ef10961b2637486e70e0e0ce40b780c9080e1b223c8c123007a0a042738257037a060c079865b273e08543c84c998502139c12b81bd02c6018402e80531926321c64484a101fa085464b865122d60b9c64c4c8580ba022c32d8c96881320d4273828104ae06f4204939f00ba4d9c6674409892e121421384e718ee0a0412b81bd0306048c08c816301ba018402e8053004608546538c931912322c25080fd05b223942048515048a32540f68c851953157c0f44ca7842a060c0918ca3807a03bc3c84c7789261182472c21501f61e2219cc70506721bca46bd1190e8e4b4241bc1190f2e1bf49de44098e4e1c8c3838797067310240b7428583ea03bc8dd4281884e0a0419e828509ce095c0de806106723a4c9b38e8286730a0432f828509ce095c0de8123067203b407b8d66867306f40c183391d364d9c7434339a1160a9c16c86e10eae0c1419c8d6f26ce359219cc2bd1d0a4d9c74b42858502058c0918183067223a421380e1019e13742428053050a00ec41b87050dce20ec32f8d8926ce35ca41bc42701c2033c26e848500a60a1408c80dd078a205c20384090d92163c6d2865d1b0d0ce614081230306109c10a80f500760384067806109ba121419e86590f2235fa140c1630856048c2738257037a060c03088d705020ce478c93671d790ce62158053050a0ce4472842b1dd10ce6029828508564d9c7ab82cb106d0a1610a80f50232422c15382d90db2439c38190ab102e1034204921e850310ac63b828126ce3672140c42b00c20a049b38f18850307d404580f50076109c0298019004a0ce403982810e0a1b9c8b9809c8503085407a803b0232208440b82850502101c20490a698ef10ac6518c771dd1328e2158d7698ef10ac75e842708560ce484588e58cb63b2a19cc1f50671235e2158eaf26ce3a2a430c7b109f520c627a86848a7b07d40f78d6089cf14f432c816327ba4e3c273453d82c6139c215842d27b6048c09d842701c2037447385151f7a162493391691dcd139e27381630a22239a273c05d01ba038429e93dd02c50c0e33d868306e1095e12b812302764e1a12bc1630246017c02e8019004a0c0c65f811909ce344425093a511ca088c28a8c771a06095c01e8c8d2366339a12bc05d0606109c09188d70e0a1bfc41893a510c2017402f8cbf0232095a63bc05d00be32fc0308cf105b203fc9d348e58606018402f890f11ca22141b3839310792396487805d00be32fc0308cf1067620f246bc30300ba058c091805f197e04640308cf123fa0f14487883da79e2452418c05d0246017c09d883c89cf048c02e805f060632fc08c8163084e0cf4646803d09ce124c68783c311ae1c1441882232722345246bc06100ba33c4029885d19f920c6181805d0246017c65f81630232038406e816f0a2a163c68a46c9807a022c08c8215107603bc37486e50e0e1b243cb828b02d9139e213846181c2033c26e433d81c2033c864430382c6109c07080cf08560c0c076833d1ef243246c7433d860603dc0b1842b0cb619647a2430382c610ac1818f7926ce3b52181c12300760c0c039833d0cba4d9c9b7433d8606048c0308f092116197c7a4430382c610ac091803b084e0384067806100be014c36d83031e1238fc7bc811909ba124c7ba83c310ba3cb2181c6db067a1964230812302c610ac02f8e390232109c37f86e70076009c00c830307f6095e27b825702890c0e24284970606362a230c12302c610ac02f8e390232018478186db0076014c7b783c310ba3c9a1b7cf831ee6182c795433d8db21c0c36d81230076058c216813b084e018402f805d00a60704418846106de3a7c71d8f051946208410a81191ee2129c1e1833c88c30174091813b00be070441886d90e061b6c0b1842b007601840298e9d1c72) (ReplayFast.packedGroup 6 0x440e04b8fd90a160f240a58034a203025c1e48509006a077410650ef8d2615ec35f50d5812e41d2853c0e5076942666319097a0922f2a845c22704a6420e0f480d50062120a83ac3c9006941be6318c2b1882319434692290ab1414e00e802103d20394241504d8ede1a2491350498a5230aa819c0531189406e02988ba9187014c4614fe180a622b2460c05311813f5e11883b29fa300c4010815a9f071a247c14f45804e3d127d0cf9b1e9f138c7a74f9b8a4a309a7c1c14122013dce0e692229edf19d41974f698d2a0e7435e4f55849203a27a7c6a110121ec43e384fd24463d3609d81cd04193cd605a83e11e6a3d1607084829e6b025c1f083f5090600d406a80e503ba0834105814704a93cce35585990d161fec7684f27a0a646a23f8c6ab0b321a443f84f23872e43fc82691a89e2f43ec83790fe9c8f391c4164f118a5e2f2a787c52518553ba6117812f03d120fe41f86a09dbf4ea43534ed58d5238a24e5c52513953b4640486a299df1a2467787ec9d7b1f643ff8809208e3aee9e986a29d5b07341c54e9d82860cd274cd2690a013a5e3ac832e924b050c0a089249c9f393c60a4e959bea20223d7c4e324461ebc27d4e918c5e0ec2744ce4f1d120ec49e7862f187e3a2e2bd8c289d132f346218c2d18be148c2bd862f1f91393e6228c67185e393c4ed4e858726392273ec99b133a3a144cb4e49982239246208c631cfa30aa742c62f0fed39f62bd93ce9c9331442718e489cf7014413c4e6f8792120a727c4e31c9d208e0e085431046322449a4e6b804209e238dc71b2472274a38dc71b0f8a39969118c3c9cc315ec98647f18fe2394a413c8270d41395620685cc9ca71664317861290231ed440892429c93279c0a18e489c9f050c6f44e4b8d4a13ea724cc3918e237a634690749bcb1d8c1984ddd9bba37a435c8de49c8f202c87f47f18fe21fb271cc22701d138d62928b429c63014c1f388ba9c5f1ffc82392fe9c531f64713c80921fd38961cb88029c43196c2e04e1f8a761fca70dd049066938660e28451038138460a187b78a061edc19a4e0d82520572701cb570c5e2d726ffc8fd1212213c46d86210d5637c26fdc6ab0c4237ea6fec67506611c7e405871e9bf7165c92d4df1828649c26efc6a90d1248aa6ecd1030d4d375e11382528f3b12ac3ce42ff85ae0bfa6e7c05123f1373610c91109b8f08748af4dc58d5e435263bc0f918ed1e4607a87909b8703e49b246ed81e21bb26d5c08b268936a602c92c49b2b03d48ba4d8b8446484a366c0f90d9931e60498c789b0f087c99f4d85895e4b2a6bec2ed257d35de01e920e8ab313942ac42b385c20aca6b6c0fd21310c2607d83089ad3129c8414d6785c640ca6b2c05b1fa1209601c88248f0308cc3c04d61846632a241dc03d1075356611493369aaf0bcc9514d27873a1fd2690c239225d208602b8820900b03b44024c838466320a68ec03f25f9343e11992049a0f0f2423e4d0581ce11f2681c5c90d8933fe0f0856699fb078467cc56519ef1a0c1c74cf5811a023c9164cf389824862677c80b0d4533b60f0886099c7098c14e4cdb82824bba66cc7df0b693356314927499a70bac1514cd1805e007413c46f58dea000c007920a999b098c1504cc58d0217d265ec5a10b8132de07b86c499671a0c1b64cafa12e01d2655c04321dd329e0bf91c103951b1690b86c49933131411c858c992b096c99a4c91809a0572645cf751f0a182c796453d8a7a35b47324c89a70a344a643c6970d1a1a4c6374c858d3a167c2f747f3990a34b43f98d30990b4f646574c83826e4d0a63cc05d0202406a63bc42f09a123a6080920890c313ac2b2485d8466057a42ac685226a212e2d5803485031a24140483d8bb64d4a41bc1370ac241e241acebb054e3b223c8c21b0316426c8754781897a4eca387c10f04a91bf65c1852517391ba6175829e8d93012c05b428d8a4e14b46094081808a114c040425f8d1616547f7425791b6149447341638c4e3fba091c5c926b5014e02f816304be014c091842d1cb64d9c710412380be01749e88cc480a7017c02e825f04ae058c0298123275e32d2091c05f02464ebc32c8e1c824710ac02f93af1c35014e02f825f02c6048c09d8061047a0a3401d842b03221b242428053041e1ba47138e571ab2196c41d8c791c611ba602f806300c219643298d5b1c52397c2f981f50b922152029c6c9084e0cf4242819101ea10ac02f80e101ba01840298e271cae125c32d8e4f1c62024425383c305b2422c36c87810f2e118c10c85470b1a3952364c4270856017c07080cf004e006426e8e5707fa16fc70f428d8246097c02f805d051a320c0fa823d0276083c427428d80ba097c02f80611972058c4748cc309424e8432d890f197a0b6414693a100ba017c213802700320ff42df8cb6851b121441a80fd047a014c8b58915051a085c9e744e7840202e2204c56d09c613ea19cc809051715b4271886085033f8435d425f84ae0de40b1812304ae139c14084090516128426481bd00c2017419c825f19ea33ec04886c90cb633ba364c05d00c206f46688215030604643648ced0f111b2602e806101c2037428a858f19f1118636886a686730ce42738257037a0a040b1805d01c2037447385150df90ce6091816304ae139c14084090516109c07080dd004e)) (q (ReplayFast.packedGroup 6 0x1bf490289cb0aea306c55a86a908ba318c31286b510021d8c3f792ff24522c0c8ea8c5e9837319460d8ab69d0b1aa47425205828626c44e583e70aea393c8fcc5250a5e2f028eac59f0d3a0c8c60fc38f0ac21a124e5cc1f139633f44ec51b38e3646cc3af4c1f9396307c67e89d6a2a7454c7ed4c1f9396307c67e906f13b61a248ccc6a11be34a4c4044c1f99fa274a5bcc1050cc1272e37e89cb16f2050c2ba8c69158218a49348c7096f3050c2ba8b789397272c4efc9df18b1306e35585750c4a4732544c1cd249d279e35581430aea2bfc55792ff0c4a408a4e5c9cb13bf15d40a186ab0c4220ca4e5c1430aea3e6c72749c18d3244124dec68b0d4526c667e89b1137a26ec4d891f9137b33f48ea49b199fa1bf44d889cb138a1aa44e089670c4a247c22e88010fde48a44df89df137a0f2423e84b3097e49aa4efc9c10c4a1aa48dd49cb8dfa26c44e58a9717b6026c60f845d0c561aa490249cb9362247c37e845d0d56272c1e4847d096612fc9358c1513be278631288010fde48a460749df8d562a048cc8a94939726c437e89ca817b012405e49cb939645d460c49cb93962a243558e28939745d460d49b585ee19824d8ccfd123e1bf46f889b1136a279c4b7862b0d52277c4ee83c908fa12cc25f926b13c2279434589e5139648aa4efc62b13ca1aa440d87ff0f6a1f7c2da8671139613ea4d8c6fd19fa37c448f89b1079211f425984bf24d6277a8ccc62324e1277e355845d12d6189440087ef13b6272691489d4936333f46f889b10d5626dc92d89de936333f435591991362496c4e4866693631aac8cc87ff0fbe172c4d852938fba172a92dc623237537c637e925b18ca1aa45598cf917d60734315809b1be14a461ea9338a4d31aa4419525b923e1bf492d83c924d211f25fac6ab15162ff45fa928b8c4a49c640087ef245149a625984bf24d61aac934862510021fbc938809b1be2073467c527188ba2fbc9148be8a4d717ec7ee85f30cc2321484252698d562a1c31191cca4b71bf43558a89239949160a18dfc9513188454452298b3218bc306522782260c3a90fc3930719485e93586b4951318943118a88a42718ac04d920590361e8c248471f8b8218041fd46fda40a11b423886fd1d221acc67c81e303c2484c04b8c1511b6304460986890e3e483c60652138d6615d404b884f13ae27644ed871f0d12274c907c5971fdd482602480b8a40b33f437e91fda3aa47f24c8cb710aee26428fec9bb23f315dc5eb51d58ae615d44d75083a3f60ed238dc313065d1bf637e8c110e361bf460986ab17ae188c717c7d9101243fc60a4de98fc61f943b191d48dfb33f437e89d72106318a5bccf0f1c9d1bf638d8cfd0dfa1aac4ec89db135e1a24311906f245520fe311862116f11bf641f8b9d0286393c37e8b88907f1aac38d8143107e2fb4311883390661ad241fc1430d5637a4344883f0a4a47e45ef8af70c4638ba8fcc6ab06460e3c1c48bdf039a0e4c3118df123f23fd26f4c1430d562fbc31186b50ec60cc433a8de9185d47ee06980e7061611f41678021017147e604c82f7059d475619887b50cea14028e6c6b5028620ca8dec6230c422f9a5f8c6230c422fc28ddc80123671f842e54667903648ac3da866709f546663118621136146463468b8aa20714ec782508b8286393a841cc650d123c3c0a1883ea0a7167c2fd85c104e20f24813847c9fbb167c2fd85c09d2313cc0f28564939314944e44e898ec21d8c3da86b50cda14026fecdfd0a013a1693485029c9f4c9c41f4e4986464a2a48fc3cf097611f2411c68307151c6e67e8019803246648d983930e36464400c8f45206e208c608891f1c921984186830b235200741f380830a761fcc5dd4e49812e12fc17a9102923f17ec7278c0f1d22304a411c0190e3646448d9882307263d1404b845d1c920c8c1d4838f220646a40e690532106422c70684bf025e3a1433082f707ce020c29d81c307721dec3ad87c7066a488c0a18141123d3a1604b8f45220612fc1c985fb0c023a247424e49872644bc1da830b0cc217ec3008e491d1314ec7444823a3661c6c00c91911fba0c8c19583f5225e0ed40c0815d01a60c2c12982cf0cc218041b98d1d10453f761c790531fba07a48458e0d006204bc24180e7076a125c16782d107ce16f4802868506a2208a8d9c0191e8a025c1c4838d06520cac8299074a35307a48e6471b8e3600648ccc0e51cdd44ee3448695160541be29289c690530c8c1d583888e37006438d838d071e0ca419183b501ce0c2c2418e6b05991c6e00c81cd20a607a4195838907261c6c6088c07181a304c60a8bff0c4215ec414471b805e117483786ab233244ec17b827905a202647fa86210e3546665c68b89172e2e7c2bd8693233141be8378f0f18c5466631086bea27733441664e31871e37fe1c4823103d1006604b847108da33e40f281e3003238c438fd0c1227609bc1664019803230448ba8c0c803333e40e6871f003202646ff4019803200949835191892a457e32f82ce8e3f025c2368cf903c6073486082cf0132457c8ba89d318b61c7c62c51758d5645ce2cb91698c4240928afcc6513ae318c38fd2390e3e43fa8a9c313275144ee8608035224302cc16751198d56165c310932aa207430494380e8a10703448415101a202440a888ce950d41) (q (ReplayFast.packedGroup 6 0x2c1c97f908f1fb520fe6768f4f107e2ddc2bb8994907f11746768f4f249e0c8c74884eb012e20fc45791190c5e3cd45cc483f907e0c8c27586ab012e117445a88190fd248a479a8ba0a49f2e044ce8ba30aee45d27a7cced1e9e1a2492786b3241f483c94552a3943215dc4af528b97ce15dc4e9524f8d121aac8de922b0ffe14848239267243f04ec19a51178d3a2152847c13b1fab14842854f4f9e9e3dce5f7857713b53d3e4b983230d561f643bd838907260ee417b82cf1cf203546834f358d3a3924342847d0b56035401a8a899cf201441684199951241c200cc19900323042605c2fd1fe9279e3179229211e4b024f0cc0b0ade2f7237ecc070ae226ea368c6d10d45006637e8ff90dfa06644f3926913c2006460949e1a06e49ac25f83e10905006679a819908ba00643598c4d181d0066355819908ba00644f08a909e6b066460a49078c46241a4f3c19913ce304c60a8f118d1228ca745c39d23412ab619583889467188490749e783323032483d229211e45ca3d7c56d0f5d1df61dc877d10161a8c63147cd8aea2ab235bc29d0bf1066635b89e70dfa066481b8e8b0792120424184d3097e12743e68c6513ae3104631926b08ba1a245598c5d1736241c33082f714664b143504a3388ba202440987c70efe488c1dc81cd243d241e48386890c0243fc5198f111012203c40982fd222e3d3c3a587c70e761dfc1df83b905560a0c04c922301ea371c1614e8b8f9a315c63286a915663a163148de98d6a20043b187e10807100c1974bf38ec63f520ccc6fd0d6e1f347b986fd0d6e1f340cc92688f9b15b462041998dfa0f2422e86b713ce275c05a8f45012e4b0c17b82d119a2014401a8329207a0e240e6839318822e6c91181990f992ab62b689d092e7188c3108bf28d6f279c37e86b71e6a40dc1e48483097e1204269926b08ba25cc55686b30ada30fc6218c4d99de48a2556c45d0d563a1422e86ab155a138c62686251002206c3f787cb24523a2c2a84c4d8d122ac4713859909c61aac3e38de90ff52ab63558aa5251630fa535c39324f525ce1e48483206e12fc24084d324d6039407386ab08ba4b7c4b98ac518a6189440d87cb259525ce96f89730a5e0f9c5e7497388ba2ab44b986ab2456206c345868f0f962c2497e922292e711743128abf14d625cc3458e4f0d4204ec40487c7244607341c68209072608f495a4aad8d562ab462686250d1648aa79acf350d6d45ce31786910d753cd64f386fd22e615b49778f3513a145ce37e8f729f43138c96c4f73a4d2006600c86fd1e6b3cd405a8dfb84de0b42636c57b184d1ade7d089e70dfa11746368dfb09c615b43558f7318b218842cb911910321f142a892230d6e07349514f738ada1aac8b98aaf0c4a3e6c6ef4dfb9bf61acc621924f187937ee3559173187937a61888f7298db117462292df0d5637a463686210ffe206482387c50e36488c97e8b0e9bd3138c96f86ab06f6316c31091191bf637a43ff881905c604f440587c50aa2488c258821f03a21c643ea89bd0c754bf60e691caa5474a8c36b52cba44607348ec838ca5874c8400c4fa18d56279c37e845d259649a47d089d9173a316462186210ada138c88c881926421f1417b92c30aa13e8637e86891f421acc2b6920f18793e8637e845d003202d48ba86891f4230f2977c56d0ae62f8a965c6fd25964b7e2b68c44a59745d462d52c78a4a30ba6fcc1411c9d279e37e89e71bf20f242408c63028615d472792c587ce3c426fcc9e70dfa37e42ba8143258e315c35492c515654b1e6288c6b15861ab4962c629106537e637e857503da006493449e78aea07b496280190d561bf481b845d13ce37e41e4848309a612fc9358c671d0b2ad431288190fd2382e9148c5e9bf3279c37e845d02861aac2ba8c590c421ffc40c90470f8a0ccc188838f039a488c62149e78dfa279c25f8e6e9b5f040c05b49e78dfa40dc2ba8143258a07b400c8de90d5611744f383c90906039c07284d324d64b1c6d7862510323a143f4852f24520f9c5e44daf83da050c81b8ab10c5e46a4195838f025204bc6fc8e0b1b5e145454f52c78d5615d40f68ab70c4a20643e291a906560e3c0e692231889279e22e89e69ccb0c8c1c7882903d1279e355857513ce0c8c557862510321f141c781cd1cc94b1637e9268a5871ae47fa52bf8c462fb27b9cf73071d4a8e188838ea4e31aac8dd51a983d246a2934c3c9090146a68d4838ca4b74bac2814de99bd2172a919c0d509660c3c33051d5881a14a4350880f0fce17324e5c23d246526c618986990d95213e2cc862f1ca91bf64e5884f182a304c37e8a91182226c41f3862523a91d3e3bf874f0ec60efc92d82c8a48f17041fa9246a3ab47545dd852917fd41b61c9906ca3ab1a2422e86a110121d6c3f5871b24522bc48ea8c0ea4b707d419a49cb8dfa213c60a89cb0d6630446068c13249f165c82fc6891fdd306e98083349397304454886a90c4a20043f089710b9630624b8c6a90c4a38a2427c6fd1362272c67e80971d220f9c60d847108ba276c4b886b3109e26944ec89d70a5e1a2435088090eb61fac91489d50b3e17ec1fa871b065e00d44bc867305321a7482f860c92e325c4927852f134925c635489e5134e25c4312881b0f6a410c4e6524f8d121aa4915920592d618944eb4c1b8286) (ReplayFast.packedGroup 6 0x485a2bfd0ff1daa201c7ef854b22e515f631286a9151215f458189c9242d15f631286a90d120fac62685490d6a377c3b1832f06263f3a2a4c6a90ade41248d488cd06260e7438d91a10eb20bf41808fdf0eca15f469390450afe152412e93629513483c48789c915120f8c1f583f72589483e31283e307d60fdc80d92c5189a483a962c3230bf6167c34e838f0d0a02547ec8299252717d42f89235898640c2907cbe9220315bc76a50cb98c62acc1f88beb0ade18ac6ef83eb212d41d611c838ca0932bec2b78ae89fdb40841394fa1839a155a7a2c6a90d5a314279ac13b047a082275dc68f24553a563568fa08f7b146c3de87c89bf71a243478b0c98bb1a349154b07a1fe27767f788090ce6332a3bec66927251ade35b877d24d1242674a86a68efb006435b89091e6a07dc63281f718c6242405a80190d6e0fcc0fb8f450d12440419482cf07120bdc1c9877d173524267f681f700321adc4848c6518c61a243548c4113ae15c44ee8b069213319463189090d122acc62b862918ae3174290850b07ca053c5e5853512a1317635088090fba1d6c20149099e8a025c1f98fd904b2318c48489dd0d121aa4583cab318ae18a491549099212277682483e517952426359868903da11746208c2b160e2424350813b0132202410687c7039a1562484c68918822acc61586a10af62024403874b0eb61f1c7ef82c7065e156482b831921951ade0fb801919da27747488dfb18c63a44676809709d631945f58c5713ae242435486890c4e15dc35b922b1602148412f832324ce317402791169bf7025c1e483eb07ee11f4460803501aa39e46fd8c6318ca2fac4eb8ab30d5215dc3158eba93bb07dc00c8e9107e241d24b7c9dd0c5225ba83ac3e5118231946318c570d121a8c404875b0fba11c4275809707e600d4194905318ba4b0c38d8b00a0a716542db4297852e0ea41b34b07a41e318a365c4e50aa107de0fb86cb24d12726621856f17d91b2e9498019139207dc7a280970d961a0c276848301ce03941f98fd9246a2c1c1da8388960f18842768483097e1a0c81b845d20a64b12365c6ab20ea0fc462c86210b2e2c1c6218b9d18ce2c0c1ce83130d2a336438d882d0eb2415c2a486caa0eb0c8c83a83f125863164310845d258b4a0463389e718bd4b0e34e85ab0d094a4e4e481f7246a49248ba524f8af630b2924cc430ae2276291ac01913920fc462c50538cfe19ec8294e6586463994094838ea0eb3d14191838f03ba025c1f99074a14f039c85349c983ee272493452338d1247ea907c689222147ee5f7856f188946a65bb856f171946465f3856f1879272684789c8a2331a248c850838d12420a847ca330d122fd2841c68d18493d3e7f78bf58d1a30ba4e4c1f7139200645fa8f4ea0bf16ac34e905297eb3d1481b809707e20fcc1e484970906039c07284bf22020ca462d8bf50b5621541c4867b076a414e14c85f890ab00bc194885507121a741da4f4f87e2274a4e4c9c903ee45d42cb86210ae2417c62249c983ee49a40f6801913923cd61f883c9092e120c16880e701ca2fde66891a897eb31545fa88071fbe2fdc8b94e0b8d020e225fac9bd18a9272600c89c907e2316c70583e50d562fd25fbcc6d18792fd63448bc71e9e48aa4e4c0190ae20fc461e46b78ffe411c34492ff211e48aa0fbc0191d2233b40fb89c917ee2e845fa86b708ba2a263558a8917d92fd648f86ab08ba0f2423e84b3097e49ac5fa8a898c462a225fbcf3500312a2691a8a88939307dc00c8bf707e22722677c6891835272600c8ced123e11741e4847d096612fc7b9926b20a633bc7b986b31391414e3598577189a2fa27f6c3f100312fde00c8bf71e6b0fc40fb4bf7803207dc3558bf71d77247c3ff904710160f2423e84b3097e49ac79a852124ce04ec75d4f359bbe48ac60dc68b18c12fde3118b770c4a188c54386231d221adc3a78bef17d21a8c3178623100e3f7c7b492c114d62ba23a7c6890d162fda35bcfdd04de414a0fbc0190e9e07dc67689d883ef1adc3a78c1b18b22ad40fb8b9c9c93407c2f941f7a5261dec0fb9115146907de0fb81f9066a1d7c3a6931d1469306e8ba8c590e9f00643a78c1b19da274a3a7c74f18362e5a3a7c74f1837392400c86b3183614842cb8fec8e9f006467686b71c923cd41f28aaf178e1d3c7a7c529184d1d3e35986a710261d3c17e8a2e9e6b4a2c79a8c1ba4ce04ec60d85ca9e6b4a2c2cb86b30a423fb2724c6b71c9200624b6c6210c4a25b2724c6ab1c921ffc3ef92af09d63d3c09d850b0a423cd27a7c6ab10653cd66ef8c5a9c931884705c625155d20fe07392328d6f1adc41f801897e30c8c1d48388907f11b4275856503c6025c1f284972036430416746b780323a4467686b7107e2e864ec857717d920fe5f8883f0d562c1e90b8b02907f1aac5f888190fd2117441f8a899c16319a41fc32309d61a74724868508fa16ac06a8a89204d1ade00c883f0d6d25ce29c850a8d6f006467686b70d663dcc344920e916b12cc25f86608d6f0064275856503c633b435586b7116a18846ef87ff0a42411c8419267071204ec92448b58d5646f457f8ddf0ffe0c4c2909047066204ec93346b7923e0064275856503c633b4355845d12e61ffc823880b116a44644de862d23f6420c1c4867d0d020ca435b8c60916b))))) (q (q (q (ReplayFast.packedGroup 6 0xbf49bd51019a4e415682a871a94cb18bc532414d83c2440492540b1829a02c410652ef87e60f7c98352afa7264aba0cfc19f03460822948c4bf2522120a975c3d1084948de0a092eaa4630bcc9a04f8380a209ca7b7c0e509b915fe2bf8c4c989f012c1064bdb80a241f41fd4ae1869a0e22542d33f0ad12a06017803309e915260de923085f30c0417c80ca827b03542c740198032152409e47a38fb220ac35d459b8d521aac638454983c233f41c786830ad20f24248c4bd08f904f600c813d1886124463184e317da319c9278ff289231524609413d803204f42a481d1150a3d142a48c070f46308a09ec019027a166c24847a38d1a48da2cdd3970a9207442cd86ad0f46149435687ff208e1c6c57b49e186260d0a3d1cebb1bbe2c122cdc3230a920744356939710361f2c2cd84e3273a2fbc6ef859d8a4a2f7a2cdcc650a9207449cb8f0f1bbd12462a48a810d5a07445eb881b10321ffc3e587e9208e30542a48c1108be237446d9229181e3f741f783dd265640f40e68f6f1fc907469779394827b278400c8549189e07b49cb92ef1e8a0dec40d87a30f6a1f2c5708b0317da319c488890d23f2310c63193a106261a547f986d708be12447c1821f0b3a166c01e813d03a242bc00b4ae1a5de3d1435a876317b61c6c5704bdba5de206c3da8ebb08122bea540ca810c56188c54b4a8197b618945404c4fa72a4d9460949e18032278462753a197da47e46218fe518c5313e1918c4ea73f082410681030175313e4e48bf9189e206c3e5854917da47e46218c63273b3f940e6838ea733007c01983faa72b2f5c2b78c0693c300644f0854927322a349ce49e18a9200644f09365a72a3052944c59f2511278600c854926ca0fec025804f13c14d962a48323226a1a749b24f458d563d129ced2ef179e31142978e94a45f48bc3b1832f0cde19a49155399a5de4e5c14b8dde95134e5c76a4a859512188c3128a84a72f4e5c3118625150d4e5e5f5862b15654e5676a8bd70c4630429b2d28126c927864f08a912352083c87f823d10261dfc88a8a1ca6b73dc47bf84ab26b54e063538d751e6a4e02725c6750cd2392a298c53117994e3e19483889aeb375427f46ed9d8e3b046ba8ce700721bb29b2d365182a303c3178c10a70f15b462153819012204c3d8877f09f615b41dd8b8ca6cf0bf41dc5365876230528fccc4309c6304a7c1cc43182615b42804ae195e214bc5704c898ada2e3200cc01919fa078483a858f08da215667b856890732f346338c63185a317c206862f1f510dd69838388852f0a5c8fc9364852f2ffc6098529177500662a483e70a760fd414b8f8306ea0064011805d00be033c06e938d00a6056c12a8c891071006697485870a9200641fa83e707c24c1c995802f0b4a13d40ad868526ce4cdc34f924703b2098c1c48855225e039c9b7d0310be53e0e14b85870a9200641f3853b20360fd41f383e11f064e04995837326dd4e0604a80d701b20ed41c6536f86524e041c79387250607229b3c3f507c217ec32c869f09362fec049932a9f074c04983932b005e169427a86850d3e3f741c7928306e64dba14bc3e720364d9c19192ab0b0e152400c83f507c24cac017815b06f20f9c191933703b24e541079359005e05f41f083f509ea445c2108587052e4e3c7c153958402095426c849a9f0714ec10784990fe624dc5e78bbb179a3e0c5e1538f8cb21934263849b015603a29b3c5870a9200641f3853b20360c8c95583f507c24d9c995901917f64dd49c753918cb2126a9c7c32325560f841fa932b17f64e049c3838906c607229c3c38f04063ff424d538183fe0e3a9b3c32307ea0f9c1f09301265600bc2d284f50d0a4d9c9bac35107114d9e2d2832326ce17041c4836326df071c97e86f6a6cf196424d8d1d0396071c100836307194d965e6852318594d6e7bd8f7f1c763dac7828f471e523dc411182fe96131a24347868b16114d160be8366a68712f48655059829e416496a820ca67f12f42c7533986f20d9c34f5337a58a0e2c1158208a66b02541c652e9819a035c12a92e8a6574c1c01a932783ba0e3a986d30d0a5a14d45e0530d926e14a44a3530786520cac01a5301812a024c106529f8a2a0464048929ea5fb092c107810103854b662d2826c9d1b3a341db8ecca5971a84347868d15ad4b16104820d02060952627c6ad0d56313a917c813245d483e346868f15ed424e0a29093048915262a48ced89d633b40f091018ad212f483a858ea1970fc46834bfb865216943424a8d97f6188c3128a8c97f72b0c3158bfa9fb718bc94092c097f32fe4311862515152fe6560862b17f12a26554862b17c915262a48c65156e1aac31283f107d647ec5e78c67185e23c63468529245523be9bd86bc8c631a4c616457d8af64ee22a4c6a907e215246208aa5171a310c5f188ef0c4a15f41f183eb07ee18c461f92c515f6485c38d84890ebe1d643a68fdf058e182c7b446318c5e0ec41c9839d24f62bea2becc430d122e346208aa50c4a23bc47881ed07c60fac1fb8bc3189a30fc9628afb06260e7438d91a10eb21d8c3ad82fd06023f7c3b288130ef63da4693904506863f6c98c863104324d8c29a80111b9915261f890cb0a922a1c55a86232201152635486250afa117c5f688cb0d120f8c1f583f70afe2fa49628ae90a92) (ReplayFast.packedGroup 6 0x499a45bc8b7258938de58d83a315bd2b765828add1c6d4fce2e093f18cb60b329f7c5790ac51b367bb8f711e0a3d8c7b58d131efe39c417385c9043a1b329f4d3e300964f6c0548093059a0c2c9f383e3029e197c32d85c10cfe16949f4850aa7d700d49f693eb098d4fa621093e90af2131c80d93ed806a03a412481d704114fa6290842127d240cc02988c3253e22b29f4c03527d24fae2c381df0ad14fa62638f8101d2075c2a453e7859a012c05a83fb0b4638825cdcb9b0c5e2e6258ccb1927ce2a7418a8b1aa7cf0c5458b46318d1218c294fc281279e0e5c7014f8f8b0e4f742c74add98ca2fbc22f8c4495b70a049e78adb07462c5a56dcadd0c5e2b6a58ccb9d21fe0a04404876d070a2c5e58c862f162d3e2e87f93cf100e0e5c1ce8fdf159e45cc5664f878c5e318a701ce0316b137ae7c58f871f1e39046f5929f1a314f9629d8839261643fc40487b109f610242708c22a7c74f6c99253e1840204bc0e053dfa49e310a9eec1db049208229edc65505993fc61538ff0a7b3345c7a493d3854e3c229e8cea11a2e38fc7b38f490bee3c229e6cfd9006a052c28553cb8a5e2c925cacc67172a3052960d2c118bd2cd659a8bfd27830c5476f53bd816a126a591c68306d12c86591857b16412b261cb839d159141ce5ce8b830a5e2db25cac52f179d0ce65d68ba7170e2e5419c9072a68b3d8c7a383b71d3d4ce61cb837ea6172ffc2bd8c069297252c2bd8946a5df013c0ad4ad596220e8c56a4ad1873a0e5c56852818d4e20243ad87b121f64a0259bcb370af62ce2940cb291692410c5a0488d872e223282ac12b025a1a127aac0d501ca0952793c50b037a083a5dec08304960212569c24b1ea9247611583b2916f08b410448258a760a5c3f98d31104a3682454cf6d1a2e3de46c7842b1049229e87c83971e4d227618a83131595222e38d8ad2911318b472385a10c3a025c25f864d0b820f24028826f0c7e190c14f8bbd08f6195432982cf111202a401a80e903be13cc2b291c7046e08b49af82090d0a051c99c488981ba0ecc4448fe306f2014c031805d1152222c44e88c3114e116c1cb8549039a200a44ec3b1072e2272445c8b71116231697b90fe9153018c02e891d118a22a422d83150a423b7a444c37310f521fe82a8f6890f7017c7b38f091c7e0cec43d887f072e22228ecc289208946ee34f8684a30f163c2b250ef872e4b026e3c25b1b8d41ee58a90f90ec6204c35190ff0d162e9a828c56f21dd3f8e02f80dd07660d9a7cdc4f30ac93b6e1bc934498371a8c87f8c1a9da70e5c1d84e61872a4682723c5a10c32391c0f08cf9071a0bd411c91d89c8f25042d08619177b19549904a9d9c8e4ee2539c38f0712076489749498e7e1c8a4a0c5a10c3a186425f9348925b2a74539852b125914c6260845a8a472524298852292573f8c53f4929925614bc2998928925729bc29a892a927325042978533127125065de8535128129c6730852f0a4a29c2730ca8f0a5229ba601cb87222a28824a4cc03128614ac5df45239276148c4a445b98b720cba434c05310d130d60f0856895431a4461a4a4581a603441da492f95422b145228e61125d3b067628ee50c163bba676cec11db6182c7694c5d8ade377a480c2ed07691f6e34e85f08f970e741dc414da21a133a058c69320f5006600c87db18b21f2c058814d10362f9c2b78ced1879206e6138529250105368c380b18f961f6c00c88fd120202c440d92ef17ce15bc0a68c3c903700643ed8c5918b61a240588ced187a309c35088071fbe1a242bd881a81631f2c3ed801911fa240462c8c0d18b615cc2b6868917ce30f40f08c5d0d060c442b480b12616253262ec7db00321f2c606856d274e30f23e5cc5d0a421f6c00c8c570d562abc3128c590f961a0c188905102763e6c2858c0c8f971f6c00c8c570d562abc31291bb19da30f462d8c270af61f2a9d4c94d0a5a309a940c3e5178d46ee62e91878fb6006475dcc591d5b3e6c6064c5d8fb6006462b86ab155e189462c8c5d184d1df6189877d1d751f6e3ed831106463ab46318b01065e1d8c409868f0d453ab68dd87db06463ab47889186a3771f6c8dd86210b2e243c48986ab06560ca48128ead13920fcc1ef8034a3774ea475691ba9e9f2bc42b68afa8efb14843be850a9d5b05343ed484b8ade2faa3edc7db156618a49e08c628efb04ec82845b58efa16d23edc7db1e221f6c2cb86211e9d16a62d4884a8fb74ef46768c43185a319c92786930b961f6c7ef881ba502415a3e5c4e5103643bc3e583931d5a154a9ded3bd156618a49d493c198ca1a2458353bda7524e9c8ddcf110c421aac96f91baa77728742928a22a58f4b1c60a53b583c20e2a9d8c57b153d4ebe2bd819892ab14b44aa51118f5a1caa0ccc809100e1f1c7ef81990aa5209e34488269e6b4ad479a911088071f7c8238402a753006462c8c6327520c8c8d98b02a753318c9d28c130b364e9c9c391baa74f07841c7414d8d0605329d2c6290c422b023f0d10d099510c63f0843091af0b5c46b4a978c52188454b53a38a6614944a353a181961f4c2c152dfa5be305287ec69309ca15ec87e9056a30f31142cb86ab160a30bc18984e50d36461c38d539d943215bc51340b183c211c40589306a72b0bf450e5393839a08229bdc32b071d3fae17e8feaa6cb)) (q (ReplayFast.packedGroup 6 0x1b3429d9065052e10841c98d1d236a3b5c80d834706a209b4342803509be13cc09b864d1dd62afc985938110712afe19c8a2d0d4e2f5451f82fd157d28b640488130f621dfc1dc82fd144210245164d2d81a603441d94a53809614ec52983e1052e16fc2dd8d1d01263b5c1bc901b129609b401a814702ee29641b882010cf604e2672c94b06d1320e88a8a3694a7067c29d85bf236a0aec96a934d00960fec1e38a53052e20e2529c2bb25aa4d3402583fb07960f1c06a80d1207e1b3464191350d0e1a8c14b858f1db6202476b85630f620d5c0e8907925fa383c09d8a5299070aec96a934d00960fec1e583c70d9a320c14b8ed699070354068837906964bf414b858f183604ec10185631012383c0e887b114a7294c940850326152afe7658ec90856339252dca9d253e2e6a1b7cc7105622da20cfc04b033e1b341b782f7020a02ec18783f107c2039c55f8a5a98733eac9cd8fc294b7107c68e8e1f14b629fc53c8a7d14961a441cb86d0957f196c1b749ef8a76072a1b7c19f0d9a0dbc3308abf24de125c25f86152696170427592d501a603441d9804b04e600bc13190210d0e1a7c68e89ef1db6320c0a78fd493df29a456289ef1872295a641c6a118bb20243ad90f914a130e61cb8a24957f067c1b786cd0cc2012c8da934d01760fc455f46f586e61bd255fc6cd0096347461c85c104e600cc55f4c398d9a34742d18abfa6a614ec3f98a7486df067c2dd836f14cb49bc24b92d501aa432c52ac64d0c3124ae495828094a73f247de84a51e3527f6179826c92970c944fe48b580c2037c7f146cd809645021b7c64d033e21a445a85bf0b76012c68e809306de121424c83f107c214ec3668a5508420a5c4a582010406070c0e5812f25060d5c1a58353006a4d84342494b9252159c529894b06e5294e7b58f7b1ce23ca46898f471eee3dfc02d84af011a087c17180f722d5252e5298393068e0d4434284df12962ad49c0930a92532a6c49484e11545295668e8a550402080c64181c303964a0c1ab834b0d091b361bc86cd1dad295614b858720ca15a426f892914a73bbc5328535072e3b724a5cabf156a24ae5328ca10a6b294c3178a5486df19340cf8869116a16ec025809325aa034c06880d502060ecc8f38c3907c631749fa93cd0b1a00bc83c905906f234a4496909912560dbc4a5924f0a6a29d2495c92b158934a673893451e5244b47b14c5d98724b54068810301aa012c29085090a0a4e7c2c7856320f24d7c34286871a524e5c55a8aa518ba2a1a694cf45158a2a348fd922a98734b5406880d500960fec1e5858f0ac60a5c0e88ab727ca2b0e55b8ac314ca4a7c560862f157929965328a6695870a0455a4abf956a0ec4528839714c529660bb81c2925329645628ac3157e0c5479948b58c9a4942366c9290a45067e36685bf059616f40cf926f111222d48654889911218625f0c58709d64f9a50acfcb1f2a1ae47e34a098c463a524fec32700690bfe25b84dc833f1b348da85bd059616fc13780a9016a012c049819f07c60bfc2778fd9204e037c19e85498c96198217fc04b012610849f382ff06f2150c9e6805f00c2037c070938d0c964d6a17fd3e70842012c68e809303da060c0a7850b0a920cf426e84b9006a039c072849d053e0ecc17f93e1041206947f88a0885ff14842b18373035606f419b83270d0a1a1c6998a1513fa28dc35c8f4b1f1a3c347c48f311d4e086417f49fd944a1ae45cf89fd1eba4fa41db934e944b3d2c68d82a71e1927f67a291fb13f928567cb8f211ebe34d475b85f71cbd152629093e708423474330862d27c6152437a4a099e563c1c71e8e73223e3d9237acd171eda3d247c08f791e123fc421582a70726284c3fb8a148a934f8c29081830ac634741b981ab0a9206f419b86f51a6527f661c8be08deb073419b93e30c5a108468e93f30dea27f42bd8a2693fb28944fe8ed314111bd637a857b1eba4fa45c68b4b269e0edc40146f59a523c647898e931df633ec77b84a301f210ac02d821905ae1bd2694c05927ee0b641538d011a5233246968ce1011e12a407f90c2a7ef01647a98e331d3634247a88f571e4a12a411180fd08560b7c37a53f3a7c63d142108d1d012640cc5cf91fb146e00d459a832703ae1a148c0868718723d749f482a7269e0edc78653e9999214546924f5d9c6614547a84c39987630e4311922a9a6734cc72e8eb51eba205478f49f7873a0e8c4fb485780a6215a9f1c2f3053d3fc668b8f751e5a3d247b38f0900aa03dc04884a905ae08947f8419f8d9a16fc165826f015202d492c819f06f21514710c2971ef9067e02583fb078e40fc68e853b052e4f9c2b18e2109ba12e407380e5093a0a7c1d9907927c6067c70793e89e373d6479e8fb31f4a0bfc78d53e99eb63f2c79f8fb51f4e0bfc78e4e21852e14ec33087f30c5a2f3c7108b2116da0e5c3fb924f17894f9e2c3856903b6163c26284b70cc14f8e7388f291ee23d1c7b58f051ef63dfc10f82fe9c430a045e646bb8d761b043488b61072e2e926cbc0591b2d1b3605a804b01264f8c366926f0792432c24080e1097a13ac2b281df006a16949f946cd859a197c166830b27ce0f8c9f4804b27b6347404984210a86388410183790cb617042d293cd053e03749c683b30d993886285867f1c414fd627585690406) (q (ReplayFast.packedGroup 6 0x2de2504c5fb1fba02a413782cb15ba191c322838f14e60764956869d26d50d1e33e936b260d0cf645683e307e2067c19e801925aa034406a834708f646d21a3c1e109d6461a19ec8ad033e391c19e93430d6d0cf60cf8e47015222b41f183f10096024c2f48a0904de0b2c1a38661067a13749838fd9177d0d1e1a3838f071229cc0ee83a9204e192a1a3c32b068e4c1a504c5e9033e02a445683e307e2012c04985c10cfe1a0433c85a5177e1374166838f07120c2c32a81d923c60ed414f8a0906d92efe070902716434f340a581dd027208240d293369413012c04983790842282480d93cc9413053c282901b27d524be71d8d131e8e3c1440a8e9e915b067c456801924de46d2456c19f009602d41fd85e9115a27da496c53b1ef922b61b9832326ea44d22f4c5bf27e1092634492e1248508ee0ec83ab049205e411d419f833e17ec7ee804b1a3a024c2f482bb0d9a22b449683f107c64b5406780d101aa040c0828d2d279a1984017826504c618fc86593f520f24e7c82c850706f24b0c0c093d0925b012c49688ad0bd20aec0cf8fdd0b3e17ec1398263052e4a4c34e83731ef9229e15888a6925b17a415d819f1fba012c83e45e9833e17ec7ee804b012622b450486cd0bd20fc41f192d5019e034406a8103020a34b49e68661005e099431f90cb27ea163483c939f20b2141c1bc92c31a520604496930d125d17a64568a090d9a067c2cf85fb1fba012c139803307f602ac590830f0bd12c8601980e70c8e40c493545e9809609cc01982630bd21bd633d92928bd31b34330862d009609cc1318265005e00949378d1d012647fc96185e9052e4f9c37a4a09833e17ec7ee804b1a3a024c05a80a904de0b2c56e864509ba28241f193cd00c61fcc45d4a09833e17ec7ee82cb015202d41378add0c8a1374316859f1112012c68e926f07f649641e387f3052e4f9c2b181d114120a5c5908bce94132efc5e98bb714122f12590c28124864bdc59048ad833e17ec7ee804b0a760fc428488ad0d9a4b5406880d5020a198431f90cb273e09cc017907917c248fa456c53b0a120f8c1f8819f0b3e3f7402580a904de0b2c4448add0c8a432c4564d338d3a2cd64a5868495bb17ec33084dd01ce12d42f98c85053922b67ee826f0152024c3238645115a230c9f6854295a32b4471b48ad8bf63f7416580a90c8a191c316826f0a42024c5f08543247e4fb401180dd26d640cc02988ad20f21a1c1408b0d1e6927c61d78adc8de31edc6104347a04e037c325419f868e067c15d86cd00961bc41f883e325aa034406a81050cc218b49a686050b4246d42e0934b04e613ac12c902113e2499c101918693e30aec0258509273e0734290868701322cd44f88b5b1c4a2e724f8c5210d0e1a844038fdf0d7a20243ad850905764b5406a841f020a03ac3668d1d0132380c409877f13e20e5c1cf8a0105720bf488a87431a123d5c7a88ddb0322439c2158ce7807601d259aca3718ce1a84404874b0eb62cd458ed0f916392cd659a82fd0c560b22378c347033e0aec02586f1020a02ec18783e101c6039c17782ed0a760aec366841f1a3a1fcc14b858f142a2f3a532c37313ef14ec71046f1868e067c15d86cd0cc2012c93791b5269a02ec1f093531a3a406c4fb8a650de214843f98d3317991bc615d804b04e6098c9a680bb07c24d4c242862d24de1b3468e853b0fe62f3468e868905021a844038fdf0d7a08943784b0d96da0e5c59046f19f6a34c47df8f1d1eb6024424f805501ee0b943784a659a3a024c2e092470cfe1a0414b853b1dae0de41b9814702ee2964100813893ef0aec025926f236a4d3405d83e126a61b3468e853b0fe62f3a1a3c65b068d27ce1ca82b116190d1e2dd819f057629941a349f190121db44f89263140127c6404874b14410d1e2df819f057634741a383af06e6339c1f892d501a60a8c55f8a371d9e27dc4f889f299cf0d1c1b985bf052e14ec76b4adb9f162b6a55fcce726da3ae21a3c347033e0aec1f892d501a203542c7923f157e46d45ce8e3d13922d6c6318397062a437271ec36f17fa2eb451f8feb18a52afe1a380930096067c15d83f125aa033c06880d507c6163c91f8abf0a424f3401790791c1f41649864abf868e012c0cf82bb07e24b5406880d50b1e48fc06985bf157e0a7c017907905764e7c82c850906f23b5a55fc09300960f8c0cf82bb07e24b54067894b0b76306c404875b01a203542c785bf01322afc8da826d1fb2158c7018c1b10121d2c15d93971bbe4c6c9ce4e03a1f22c5255fc2bb07e24b5406785bf0b76012c0498abf26c23f6255fc2bb0d0a158c34391fb236a2a347a2922a94430bf416143478b76067c15d804b01260d1c0308abf129628841b082f10d0a3f5c1d9829f047200bc2b384f49443012c0cf82bb068e2afc0498061129646d413f85bf0b7614ec14b8ed71dba0de41aa83530d0a137c5108c671aeb2d6c1cb8b9c9443347460d8a210c9a380c7774b11980643e45884c03872e27ec17e82a89443204c3bf8a211aea04ec0e18a37173e08f488a4a2190261dfc407873b180628845c383b7055134ce87f88090eb643e49e58d32967f2e141cb8b3e9c07380c1cb8b9a9a6743e459d4abf80660f8414f80d325a9294e1b6883982661a121a3ca530126012c0cf85bb0b7e0aec69680bb07c2) (ReplayFast.packedGroup 6 0x6480d819f07ea16ec2df80350fe216644a5853b11163bac35c8eef13fa192a445c6a710261dfc44545998d4e20243f583af15b60dcc767839d072e1ae4567859915991fc600c86a710261dfc5288e73047a083c09d8f16857f152c35388130efe20243d885fb0582006413f87f10b7e282429d82bf047a39cc88a89ff081227ea15fcee51d1a0afa504c6a7100e3f7c40487b113f2293c5538c8721dd27e62048a90915b0e5c1c047f1858200641e4848301ce039425f85bf076614ec7778edd0d723baa2a5c2c1003217ec2a547cb8d4e1fc416087cb10121d6c32688ac93e727e42b989fa8fe31f2c16080190fe21a9c409877f0bf6067c32c864d14124a7c2bc93110ac6159c27881db13e60e4c445c88b077527ce210853b00324a7c80d8bdb07f6011402789f3041d28262fd87cb0c9a0b0400c87f10cb2067c50481cd142a2b0c27893ee9413159c2bc8a08942b02540e681db084214ec00c8ac320362f6c1fd8045009e083c4f9839317361fda4f9c579098e38dc1bc81a30306092c07482d513e61ae477749f39bd6088c72047cb85821a9c2fd819f0792341c19c8b9f156e1f2c445c23d041e04ec48447cb90261dfc6414791841644941064339803212fc35388130efe2f6c1fd804f041e08f419c929f07761ae429d8eee8673006453942c184fe067c2d0858b236a17041e4926d1e823d6424984750cc218b431f935305820e4c1c483391baa3b7c18a879086730a0429d833904162c347b787f2867341e406886f70fe62c32160c7f725be0ce43538edf145a0b023c8cb5308122d022f2c1b306f1168e87c8a488b17168452a44ff88fa168c936427f9eba067c2f28a1504fd0b067258a9a84ff17940cf827f0936044c18782eb05aa3f0c32e8f5f033e126c2c584850a763ed47d38f3f1f963c741e1860b0b921e7213fc6a709fe09fc7ae8fc30792120c939801920363d7c3c885e505ee067c40488130eb61dfc1df823d05824b5c87c8b630a764ac227fc79105ee067c92188130efe0efc11e924310121d6c90f820e8583025c92381df041509fe7ae83c91f86120c04b845d20363d7c3c885e51a320bdc0cf86a707ea20244078813240216ec2df875b0eda1cec3bf83b9058213fc13f82a9146d13fe24180970032163c7cd8b11006a0734136832511160e5491689f3148d0b0635388130efe0efc11e83b9101e1cec40487b10032406c3e583970582252c2c78f9b0a76388401a837904da09fc1a9835503861a1409d84df09fe300c52642c195b60dcc5208acd159e1ae46c88f2f058231323c8c5e51eba067c3c88a159fba17ec1f083f504e6098c9b7865709363f741fa827304c617ec32a8e48925b445c1b9892c8f232e7c7e18f5f0bca3d7400c8f651a32067c3c8849b0cba163c7e447919f863d7c00c8f5d1eca34643c8810f04aa196c50a4b119f3615949b08034942b163c501ca15037a3e047c286b91ecd1e467e18f5f0bca00647b28791033e082c3c08fc8906f197c24d45e5906e3f0c00c8f5d1a0e3ddc7af8f6305ee067c353880910261d6c3bf83b9077e1794456c0190a762f6c76090f916cd179610b929f073e15e435c853b0846280c6d18fc11f6e3ea42f2808f01de121c02d916a906f3f0c00c88ad173d1e467378fc30032067c2fd86510cba1a9c24d83f510120f242dd85bf24021d6c58e86a7101e1cec40487b10eb6025c7f080191eba3d9468c81ed1faa0cdc4a5853b0b1e3e6c01a826d04fe38dc1bc835506a61a140e184df106e04ec3c884ff1622297a7cdc1df1f353f5658a8b9b25f62b62737cf5d1f8600647b28d19033e1634737849b07c2044c32e8657061e0bac9b783391f9314ec50a4f5d81ce3d723f8c1d10fe13f0e2d086550c313e5e17786189f2716847c5c63f0c312a265448b949eef2f6c7ee47f18bf61fc27b7c04517792a360688f6e8fe31fc45464ea3845e05f273bd0331fc2230c02983b1073a220268cc0e321411e467518d191c821e4473b4f659a5a480a7b1c11323a13d7e9a691d69ebb03541874f5984ca3e0a7a0c02f24353cf6592852f16751fc69cb8ddf18c62d6c55a91f917da317c62182b1062a1fc238fc01f00661c7a3bacc210f5e314a31cc6390eee1dd279ac16f00161e5a799c11902dd179625485e48fe3117c3f84f3187aa11ea444c5a11111397e960882f0efe2e7472f8ab49e5721a442b93671fc11d763ae832e917f18bc45f4f218c5a1862643caa90c5e2a9a550cc8715413c6e1b481ab06e13bee178829e96330bd43254ac395862c6452d8ba905622c6a76dceb31a623d6c72d88151e39280e7a086b91e790dbe1b78ac48a9741ec5ce42bf87624f3c15f8ddf0a96452a15fd0ff10261dfc1dc88090eb60ec43038edb26ce0afc7918a029db743e429a4ecb8a2a4b2274acb69072a2c3a546cb95151938f61cb8b5a951b4b7c7a28ab7151a376471e4e73872e0eea738c39d159518369b3927d21f116662cc86250c19397e9b38a348a933ac47c983b71eb1037e813803509ba037c2a44e379ec638867bd86b91efd380e27981df178a34a62488568978b158c2b2847d03be409a5bcc71b2256497258bc1db0ac929ce19e86a694131a9c14088090eb643e458b48ad973a43fc19ec8090eb6380a0cfc0930096067c45683f107c60cf42fd83471412006436692d50c7e)))) (q (q (ReplayFast.packedGroup 6 0x83c1138fd9061a0c2c32f86550e1e1a7c21093eb0d0a168424040df804a1c7c3d7859906464aac723802707c60fdc2a588250046033c06f48259fb22c8401a454b804e0fdc1f180250e3e1ebc2cc830d0616406c2a547af8b4a09bc2e0454b86464aac2a58fd907562efc9564599804a391c2cc83730e3e009c0cf83e307ee1ebc97482d104de4caa2ccc59920651ebe1fb83e3004a391c15d819f03da060c0a79301041a083c34f842103ba4a0c5de824b038e14145fd80df0cbe22a227fd01f1049009e012819f059e009401384ff0cbe209480f93bc804f13fc0128fdd04e20fec1e38027005a17ec2cf9259207e1ebc4fb48258cbe195493547af86e61a7488b83490be913fe012819f0f5e13fc16888251eaa0b3c13782710e1e197c44480dd045a4ef486a83e11f36120a27fc7af06f200940cf82d1104a3d5427f82ce8a47089c83c44ff804a09c404282bb033e07b496b865b0caa222427f8522904b083c10581292549148e2a288250a46322c49c48259e523dc47828d8d1a263dfc16f825b0c1646aa40cce9517591ebe01287af033e0b3a3d7c025033e1ebc16881830b7e0f842109005057607b432f88248f97134c99147af8306009415d819f05a209c438f82cf200a197c0f683fb078e209238fc19f004a1bb62df82d08c1b169438f459980a639dc45f88c08a9700d40ee838c86df051c8b040e1a6d63f62012c0e10a960f8c1f88fdd00a2167c2fd802504e6098c7c585990dda00647a287cb17f22e741b787af0c191f2e2909293261a19ec91d45bb872e222a19ec2b10589038640c80e1067a319c63087cb0d16435a19ec0e1067a20fc2dd433d8a960cf427580e1033e46d423b883f173a215c10590e10ac9215e0e68e2516b520fe19e854b004a148442b92668a970a5c012433d81c200940cf8941107e0cf470783f707c6025429090ff10261dfc2a593cd005e41e4113820f10af053c986483fa0e6074454487af111903860708819804a0fc414b40e1833e20640f080e09033082c1068019009e46d41e483fb125241649bf40e1804a006414b8929236a03849a447f1a70a335c9c48ca48c1b2a2c52b8aab21f215bc811436f975a2b1451f8b6906de0bf48f490f8867b2fe444687f1067a0e5c3068a1b147628f4515845f13cd0cf65a88b330ade0cf23f8c6a917522e9458d8b7f17260ac4317845f0ade497a360c31511590ce62068c3a804b0ce40128c6700321b023f4c6af0d562d9a012c339004a40cc1f8892918ce1b0635388090eb61f2a19cc025067217ec2cf83f11f16166436086ed89d648fc2b4823317c23d742c746c18032215c00c86a924861a24404875b0d8243e4376922b169615bc59746ed8c56189459846c198ba490a19cc02507e20ce219ec6a916ca2ccc5a8845f0fd10ce619c8019067a16ee3f8888c8b33432c25f883e8aff3d74330433d804a0ce419e857f247e15e400c8a5a8aff006492188090eb643e49cb8b59169615fc5ab45358c5618945be433d8672006492188130efe152c01283f707c6067c0f6845d012e432c240849101aa12fc2598f5d09d62f142b280830cc209642d281cd0b7e0cf429a85990b76252c284826d0d0a083c1aa823d1ce61bb229ad24310121db44fc87f70a6a168e18a8380867300941f88339004a230c4948b9d0b4225042758b5b072e389487c81cd0eb218642b28fdf0c5a15e43604339804a0fc48da80972486204c3bf819f004a0ce42a588190b42250423b86190c86195449592670b46053c1bc492b8a12083c5698542867324a48da80e106724d2411e81e1041524a61fb83e3236a025c98393a7128120662d08a631282186431682810fee15e467e89f8840f08ac6968254804b00941038c668fd324a431288190ffe1fa4823922921f22d82494ca3d16ca0e5c306488d94ae29a455e8ac1072e1a44317888b8d7a21a697a882a840f0094103801910af2ad43f8cb9d0f5f2d6c4538c628eeb0e5c9b346f1982615cc5f64207804a230c0cf85a10b1646d42e0845d012e49b423a846f1eb2186431f86430f5e308496f86f10eea04ec0a081cd040e2b4c4ab47af8c5a1ebc5ce8e3d1cbd1ebe1c4838f0726073496087f110ae4d945c287af1725215e50f87af14551fc654c87af1555168e7948f47057a36322c6d34d0cc1152e7f08053111a3caa19ccfe110d2445442b42c1982a15cc5f742bf8b1a1e0413fc2390715009615f802504fe3f747bb83f504e6098c0158f591e820f842cf90330b4509fe01282bf058209fc0cf89290a95009615f83391fba3ddc1fa827304c600ac0128f591e820f842cf85a38dea24b219cc2c100320afc13f819f067215e4494892a86731fc492188130efe0afc160801904fe067c19c85630a7649647e38da11efa222c242837914c629440c18e7313fa242219cc2bf04fe067c49482c100320afc19c924310121d6c13f89fb0b4527f610c8ca293f7124c330862d0fee27e61cb8a5086730f2415f82c1033e0ce427f47f184fe0b0415f819f00321fc4494c53b11173d6c6d082bd1e7d1fc692188090f6228244fc8a60857f0b0435388090eb60afc00c87ca8b7716ec76647cba1f22d722a5c01912510afe16080190bf6152c15f8579253d0afe3e5819f057e4e422ddcd79057a3b1215fc7cb057e11b42fd83c908ba3e6c988854b0582) (q (ReplayFast.packedGroup 6 0x300a428c8510aea2372467c8cf0ade23ca62ecc5d1a4d3dbe04b809309353d9604982d09ec70b844964f5f8cfa1a042f74d5d89ca154a5fdcd5d17f5331633e8cc49e8f02548e54f2f81e63cae24384cc9e53025c30e4f27812e025477585669e2b07c41224eef8a120ffa775c0db01ae163a6b2cd65229e361a6f2c6ab0c4615dc3ec47e58b9628cc3f286691bc93b9634691989dbb261c2ba8b3a962300c427885691622158a768c2ed071e08c407449858d6616d24c1c9850ae215b44c14985930a15d459c4ec5969615c44c34ec1806a07941c64ea38aee261a74ac5a100620cac30c91b5071e12fc0f2847a9097212c6204e77812e46d2737c2cd05a239b608280b89cbf0bd430c4e4f8af24932665c7dd1996392e33985b69c93157c80b4e418c4e16d271ec11902e138de34790d70e3538862db8673065d383e8358a089bd718a42da4dc38db201ca6dfc0ad05a536ee24c8e789b6b1b9c04f4db184423cca6d1c6b70ac5222e347888a9b2327640a18c12938705044e14d7f820e040422d4385862a0ac41c243d587aa156c241436d86d20db411a8a5302f921762b4885d0ac517e634285f920ee35fa6c6c01f232d35fe17883590539220626288809af311d467f4d77898a12f4906427f846609fa6b0c21b043e3972660c05500ae016c6604b078d1218a45834d5982320854849471f807e1c7a1bfc3a306360dfa681c4e525e5337e2d38f8a99b704a40968564964719ec5914cc7811e02347364cb784c60d7c94d4caf895e340a643c5110f99320e076807698f3085c07e86fa98bb4de498c4c4d9e2a3e7c2e48fba97f72fec6a448978286225a601cd4f1b6a07c46df4bfb9b7607c46d84be183ea07cc7334bbf854e35fa5ded38b032e062c71d4b9b85460a7c1aa907696f300e404e4b67824205ba5b2c12103a52d8e25e855f26912d8625e934896a7160c08b8b518a8e07a21e6c3cd07f92cd62eb8684966310d420e4b218786129c2094b1d807201d258dc4b31a0d2b7600e8adc87030c6c1c04b118466079a586c23702fd09ee2de827a95bb00c41fe4adb821a45ba567c22904a92b3607e8244958b434c1364ac399c6010c06990a8957b4b141148208955704bc7514aa782120952550c4bb079e109254dc00f002a437a54cc42909952a2e258863c8b6b277433285b493bb27743514a89828615d472746d38da632b213dc05104f5204614c827289fb1384292881109f90f5e33f85650ad20f5c2484a73a5b6415a534c4bd08f5296e23c856294af15dc6ec4a5580a24352526c14f1f1d22be29288af2485292634a8b789483153c7344a3d8b923db251dc2d9196d28b611381e69457015489b4a1f8076046c0f780f503a617ac03a4a158446143c799497f821a017411c897e9413129c1e18410940710d48d749ff8236084c0e949fd843236524fdc12f1ac127e6111918e93e3115408682fe91fb23f43bd497381ee01da48accdf1042331a487c0f5104200ec65749038b4e1862411c1e1104513a608c84e90a3923f63b685a291cf053c4b948db8aea140a465c5151e0d22ee0c3818519c1014e029890e910b145440b425786360e541a04053910a240c3458ed10f62014c45d88cb04ae23f2465c8e70fba014c45d88851206165446d932913e20f9446548db8b2a1ec43ee80531176097c99486b3119641041f288da84af239c1f383eb1196236c12b8573208122be40487b120812216031806100a622ec2ff85f30c5a24541d8839313f222141ce88ae93f3018c030805f0d3a0374340837093ef382c30c49f184ae243a461c65505a51f360c288c28dfb1f3437e49e7847231e24abc0ef1aed1fa635487e89273049c6ac492d80ae42f2495c21320b90e9610b83a49253023485b479580ae1e52461c2151e65205e0c58dc3085640ac40b8013000a482a460c04320c522fe2b787fe916b336c18a92369153050c87d488d8ae6410a445d23d0d45220617792ba90f7378c68981871c7520fe0228084904b0d443424791862a0e5c3ae471f820202ea376d0d50ad10dae340867906d517ae38986da8a971a2455044ff8bd61a120cfc4e30a01038611c83b281bb1a742fa4027a60e2092012c02707e2152c01280dd1fba09bc01383f707c617ec0cf859901c213fc3768509279a230c029938d22a622d444046ed841a083c1138255061a0b3a27fc19f004a009c06e85fb07ee3f74137859901c2152c1f1859f09fe22d434e8fd9166913fe06e8027004a067c0a7820f1ede08342fd83f71fba09bc2cc80e12506071c29084ff1186014c8a9888089ff009c012819f029e083c106859901ba3f7413783f707c600d40ef84ff0c8a191c56944ff804e161c06e8025033e053c1078f6f0bf60fdc7ee826f0b3203841069283038e14842a583af04962b747c9908509fe280c4f840e186f20dcc0a7869d01c21c7a2a5c02501ba3f74137802707ee0f8c2fd8599068e406c41240df89d613bc83c40dd81be009c0cf854b0dda008c06e88b506f21e440a7907909d61c7a376c025004e16640cf83e30dda1ebc1fb80df1fb200d40a5820d025e1c7c41f885786160b3a41fcfd7053e0d9a38fcf2706f1152e01280270b32067c37687af01be0dcc1d782a110f6152a2ccd301029e4ba22a5c025033e0b3c01283e307ee067c37687af006a052c106813503be) (ReplayFast.packedGroup 6 0xc246a683bd1a6e08bc69c808d04224a3c69f8059045234ec07e82351a8e0b9411b8d51084e40021dec3091a9a12849478d3f04220ef46a787511a7603f483085151aa208e41198d471a724a64172833b011a24b40c1818b190211448a7c0d1010d41861848d4d0ea234ec25080fd102e32041de8d4f01a2453c6a9475186123534250928f1a7e403c113822d0456320469c8d511a8e03e428a9060877b0c246a684a1251e34fc28883bd1a76403c113822b190234e46a380f920c10ef61848d4d01fa4b440c6928f1a7e05cc1de938086134d3c6a9844b061210746a443098612351c1188d39011a08e46a882351a6e4e0c6a9928f1a7e084425685151b2e4d7a184cd5326be4d1469b82291a7603d41178d39011a08dc6a88d53251e34fc153928f1a7e0b9402c82110c9e0c246aa8fd50ea14d169a2928f1a7e354c9c282a726bd4e169478d3f1aa608449e380f726bd4e0e11582351a76062c69b4435886a407a9c0c33b1a8d4dfe07d80f726eb34ec8078c80877b084411a8231047234dc94c83bd1aa14dbe8778d46a6db178c14f536ba04e42a29b2c70d0f1e10529afc65d1a854d6e2578d54a4a7494c14f534f9ffa32029a2d3451a9e4aa40cb82291a754d160c18d53089e150a994d3291a854d0e25784a5095635246a68d4b087a407a99bc51508294cae6718d3ca65319746a6528fa51e34f2991c08f1a814a3e6a98263251d49f693e8d48a5fb0cdc14e52fb8bc6354a979c5ed09854ba611a8180a5c3060c288816d1a9e08540de8d3aa5bb08848e852db81fa05cc968cfe30f5a1c328b2c10f22c94b161e18412a5830114854463b8b8635041758d4305e6355402b82d525a21f5431d80e701c61ae493752b19a82023c1758d4305e6355402b82d501ce038c07f84a50df61bcc3bb87130c6e18ec30586b91a9635442c885470abe34e494c92ad86fa0752952c22100ae0cec00590d121c61cc400882948017002c0069382a53f0bc469f85d91a794a3614a870926794a061af8181107304c441c527da432353a937c58f1aa1497e6a58aa11a9149760bd8d36a4a717746a950018946400291ecd4d087e354a91bc4a51a9948b611c858ea43f111c6a9521b9a8a42c469e520b8cba354a901cff71a993cd63d487a50e0e3cd28ffc6511aa547e602e810b01d147d669d805f0306015403280eb1a9e072c1a9834f1a7e351c17282170f2e000c7e04da99aa236a42868ce51a9d47a61bd81ed03cd36a66a890590f0a017c0c180eb0822003c0048d4500ea0d4c1a790e71a7e36a46a351df842e0b6c3cb51d1811e0b84868405f80be33948ef909583463512672c1ab1a89017e0d4805e80f712e42c7405f8342017c6a690951a8e0d6c1b1807b1a9212bc4bf82f51aa901ee1e88ff680bf069c02f84a1093e12946a48d4b1aaa025c1e78aa1203e474434e85ed00f633928efc49d03960d5c1a5834f1a8e42546a68d53094212946a48d550bb64baa8ebc3450942128c6a4907b1aa1425669d9095022604346a18c8103960edc1a98d3f054e282a84ac17900be060c19b8d4f204e32040e5835306ae0d2c69f90951a920f4421a91a2a12b030c064849d085a129c2578d4b1aaa025c07482ef1a82350c12d82a7051e425403c51d1893a025c25084a3094a35246a88d55079e40c403e91c6a39735141a98d3ea35744d49465197825e05f28c7c6511aa9461e3d28d6ca2df42dc9ab516185ae35028aac0450852353c21390b70109453e85b8080a29740c406a808292ff12b44bf8d50a28308a48aa513781f201da807c045201e3512896c0ff09a144ae2158429190240346a7512586a6351288fc1a91ff51d26171874887ab12f41ea50ef869a3512872c43b1ee1437e04793d6a1bb084410c90c39f3235426e1c293217e42ac0018dc2a0d7431c6a949fb854e354c69e8c810bb2431c6a645d98b9212bc07f8d53214232046a285d922ba353c69d8fe308521ea48678413082a0f0c835850d1a9627ec6a850bd8b9212bc86787310826005409150b7837e3512850c0ff05ce0a9c2158cae9637124c58d50998c9e354a4bfc4a70942352c6a6809712fd424e16c90df04b635027b0c003001a3d8283ec1331a6541ee11684c10b1d41e680f8d4a8e6b34dc954873493f708f410a82131a6e34e410789faa0e712148398d47043a1e0469c5073897a02fc062821116320ecc302837b099a35048fa87a6a0d7003c16e80ff0942016c800505d82fe41666a29043834e06ac640842d1a9d40ce9008d52a04f069c6a25023a4a6168a2ecc1bf2071174e2ec85d2a03710e441e50178152083a70bc50b2476057a568ce9f19ae063c70b481995a220626e8cdd115b20e8c58a4ff181ea43925c2cb850286266a4a2c92512893fae0798487093e1f8404e4173842a14440b94fe3894210a42684fe1823224b27b1c08f1ec53f5625887969f9303b496e415d809e05727e0c0f923bd130e26184249f771e243ca8fb7802610427d4ccdf19a536261c7823107112efe6c48bbf192d39c69a78ce09ba30e5c7384b8b9bb632c41538dd095eb2bd45a08395170d2be65a48af9072a2e2a7c7c62b058d3e2e3138a6c9eff189c3ec4f7782163dc60228082980749b41fc4bd98aea15dc5ec487981b2035c7a383b5266921de310862910f2337c43b48f38d5e1aac452453d8a7a))) (q (ReplayFast.packedGroup 6 0x12d46a88d4b1a9a088c04887510bc21e24210841f1a6d17860368d3709823544018850f084210dc6a745d380da34dc92981170062174c24e84c1097612d46a88d4b1a9a088c048875121c6143c6a785e1086e10822f0c5d3098235440368d37093a088c25a8d4d0ea2045c92984bb1a960244871850f1a9e24b40c1841b0a85174e018938b2061130e25292f31aa9110e2218076888b0a9c4b98443800e0a3a20fc41f19024aa42218d52883f403c222919f1a750f4e3848c9487230bac01792fc85670cdc15041238e321dcc3a387150e62096c19d82b3051e0bf48be406d806201b46aa81230eaa00741e980d300da35541778d4305e634fc20f82f51a8e4dfc9298d45098632041c881832086068c03c86dd1a750e461e9806d1aaa0bcc69f83911a82007406982ef1a86107c8468337061205fa261c1a72151107e153936b19010e461e9806d1aaa0bcc69f8059025e34e417a8d471a820df412d82ef1a864dfc31e80e7011a494c08b80310e5e1cc4866871321a20ae40ea84a70c0a174a091c06d1aaa04cc09884c280db18f41e9812f1a720234099813124a6107c6a182eb0bc201b46a9812320523522091cd3f00b212bc3798751268a3532036c5e10e5e0f4c20f8d4305d634fc02c812f1a720bb46a38d4106fa096c09883910c7a02349298d770de61e6c6a485c9024640cc6a28c8101ea01b469d81a312651e6e1e980e7006210922f0c12f1a720f4c20f8d4305da351c6a0837d05d634fc12d863d01ce494c08b8031219a1c4c15c81d50c0a182c2e9c5470906352a20fc41f1a7e00bc09881331aa635141a982a10bc22cd220fc3d301a6007420f82a713f632046a4881f1aa5107e9bf863d07a6039c92980310ba63544258879b190217646a48a8b0b86487c20f4a8ba6fe437c6a045d99a7a17648358d4c8fa701e421390308ba7174c25284af1a9a280c6a445d380b24dfc31e83d3025e34e404681330262494c01886f92122174a3cdc63d00b204bc69c808d24a643441e980e700620c243cd8d490b9242f485f833720b91e6e21290310b86109c8a245d381ce350412d81230ba6352231ec3d301ce034c0978d39026604c49298031004600a418480bf043e084c10e8d511a76351c8e3900f1afa0bc46aa8c811a8634fc15385d31a9232bc850842d1a9a4b446a745d39aa640a421243d387a6351c18483b508d30d3c6a243d3825e34e408b863d07a642bc23484c5097e2c346a844698c7a04cc09884690987174c6a9446987a642bc31e8745025e34e410e936f1a7e045c018879b151611a46a587d3203a35042a392ac88d300c431e8a8b098635243a2812f1a720234929821d26de34fc02c879b0df61e7c1e1864b061218147ce8468951718f43a2812f1a724dbc69f803102661e6c1e990af022e35445458b0d9a96361c1be8d40951734e43e9856509051f4e02c86051b8e35023cdd3cb1aa212b43aac4c31a910f4e31e8745025e34e410e936f1a7e016404681330262494c06587550942127c6a48d4b07a62a823aac031026204cc31e812f1a720874046925326de34fc02c8745019600a40118309093a03a43cd8d510eaa35341a29157021a34ec6a1916d19011e6e25184ad1a920f4c91e93528e8b008c014830901d61d4407484b91a9918f60978d39043a008c01483091aaa18f4075875101d2353425a84b7096635246a88d4b0d72153c3a2879b1ad235023a2c7511a9a12dc6a884b31a96153c06187d30b0918f66aa863d025e34e40469253043a4dbc69f80591aee1be43ea8031161a35443a285c9271a35223a2c6b924a62a2c3028744961b35dc01887831a9235149b78d3f0b9201640978d39011a494c10e90d121ce433c92f8b0d0306069c82190611901497e9b78d3f0b9201640978d39011a494c10e86f921220cdc64a8d409aef12bc255925e8c7b35549b78d3f00b204bc18487450c7a1274258926e8c7b18142e18d551a72087404692530df21f5431e86b91aa235dc9e5c3090b1d1d160978d39043a4dbc69f80591a82096c1be874505660aec7a08d3c8e8b023492981170e8a433485786f303aa12bc25585471a9240dc6a5536fa24a4dba9d3c02f053d4bce01892f2a6df00bc14e5253a7360b54017829d2736494c6aa82e926dd4e760ba902d1411455621591551901494e9cd82d5005e494a27fc5e709fd16462c88d50a73734fc16f8d40a723088c10f82191a6e34e469d812f061242540be538d88424e2e21c8d52a003086480053898c1635029c2c62d006616ac9c2869d053217c49c48d3d0b7e10e46c6901f09354e2621f91a2a70b00bc1848180a51b0b9c28a85c92519207625284af095635346a48d4b012e20729c1d1d11a814b2625282e921a125ce1538972a13b060c12a4b538a1e063402c80910432128c3a8830905b2427437d92c90f1207b43eb8b531a714e0617a937586120ed29afc0f5269f065c03a5345880a18b432e85f2a5a3069486d47958f2a104294cd0911929467e0c68d4e8613354c1848d4901ca463e1e3919ea29f463c6a9475181f203f49ba43bda3ce354a184c3091a9a4a3c69f805904220ef469b8235045e08dc1148d471a72354469d82e5011a03f43a88c8108564002830c0750012104a3a8c3bd1a6e1d4483081a9229d41861848d4d077a34dc11b8d511a9e10a42868bc08ea3) (q (ReplayFast.packedGroup 6 0x34fc0618d49217e0a5400a8d53082634f40388519a072320213ec27d083e34fc0058d51024634e40618d4900da34dc02b9253022e008c2e4851921a224b485f90cf0e62060c4fd82951a8600548b384131a7a3534215903b190114660058d51024634e40118029061202446a584bd0abe40d4074427d801635440918d390612039c13e80912766352a13ec27d1a86034c20f8d3f00da34dc02b9253022e0074868892d0e62060c6a0908d054e42a4640427d883e34fc0618d4900da34dc02b925305de35546a085c9011e09f464a441f8016354420f8d4105e63554047925305d6350c9bf806d1a6e015c1788d4704421bec3cf848301ce0c242c44483824634e40618d490a8e157c6b48d4a883f048c69c8137006200740118029005e0a7414f8d330bae354a1e9c4c521c10e4625e8e4884bb008c014830901d61d4407484b71a99002e017800b1a7e097417892fd001634fc12e82f100da34dc11180c31a921454929811707224c8c8714391805e0f4a12ec00b1a7e00bc6a3825d07224dfc6a182eb07a7107c2e1829e8723351c0618d49022e01b469b825d13f21c1c1118057270509760058d3f0722350c9bf833700da34dc111802f054218ec14e400b80da34dc005833b0a32351a005c25d1a86030c6a484831aaa17241e9806d1a6e088c28a9253022e107c00590e28a3309746a180c31a92120c6aa85c907a60c249ea43d3818635240368d37022e0bb46a08d4706760f4c4fc44c383061c3a241d32304ba350c177874500da34dc11180c31a921454929811721c60cdc19d93811a8d105e0c1818d234a353a159c5c913f6075212ed37f264601b469b9253044635140618d490a2a045c3c48de121c507569108a9b082d048e091825d1aaa0acc69f806d1a6e086c04680c31a92494c08b802300520c24177874503aa03a48fc810f0226320469d8d4d03161284765892d1aa20cdc36e41d584ba35540368d37043602340618d4900ae494c24e84bf098a12e437d8d4b1aa235343c783c30a2a4554208412380da34dc1598d3f03aa0cec6a383371a86048c9ba41d59a86048c1598d3f018635240368d37004600a418481d51a8e120c24e84a112fe03a41a28c81102a34ea241cd4326fe09746aa806d1a6e086c04680c31a92494c08b830921c614546a8837d898a163a0eac12326fe0acc69f84c3018635240368d37004600a4184849d094203a46a6810d068a32042fb8d3a82474dfc12e8d55056634fc0368d370436030c6a49253022e0c2407382f51a8e350419d837d0246120c0ea84ad0a8e164212ec2b31a7e01b469b821b0186352492985c9095e09742a08d4326fe176428c8c8106761c546a3454184ba039c0618d49056634fc0368d370436045c18482ed1a82351c12d837d06764a346b38d510e5e1c4c7ce81d484bb030c6a482b31a7e17240368d37022e008c014830904ba15040758751083e03a46a6833b096e12cc6a38d511a9645646b2454180da34dc1598d3f0a320cec6a3825d26e914660618d49095e01b469b821b24a6023402b86fb0f1e1be484882b31a7e172408b892d217e0a544fd80151a86104c69e842700e24014640425d8186352425782b31a7e172403681cd1a6e086c046805724a6045c63a8337064e04e426f841f0df21bec49690e3217e42443c7851913f60a5400a825d08261ce403882aa883f030c6a4806d1a6e045c0118029061203ac3a880e91a9a12dc2598d511b16352a159c02f083e0acc9bf86e91a850ace0e6841f0a8200bc2e982f105d635046a38d430566120a2e9c41f274d15060618d4900da008c014802f0612127425784ad1aaa354417982a501d20c9c09c84f32069107e017841f05e243bc14e441f9aa6107c3a8937f2651107e6a38d530bae177420f80c31a923554257806d1a6e086c0469253022e00c400e8023005200bc49690e3030614446a785d31a86441c6998fd9089e15022e9cd471aa617746aa85d7083e030c6a484af09873504241c06d1a6e023410d811724a624b40c180570de61c4c8e7837d03da0e941288d3a883f030c6a48d55095e01b469b821b011a015c9298117006200bc18483370722350c9bf829d0de6039c6a0871306fa07542a386190906352c6c385908187130c640841f0b86174c0368d3724a600c401180290c7a34fc19d8d47018602fc111821502ca354469d84c11afa35046a1825b054e0a4485586d90fa5030e0368d370ba618f469f833b1a8e130c64080c3083e170c19b925306120ed438ac2ed1a8635049bf82a721bd18f697d841e8987487c018801d2295030e06184c31a8d030e0618c81018e107c2e185d3066e01b469b8031005e0cec69f829d2562480a261c0c319021274018802300520c2426180e905ea35547fb92368987487c08691af1a9a128c6a840c3893a174c19b806d1a6e008c014802f0612130c06192a903164d0c69d8d551aae34fc19d8d4705ea475c07444c3883e354c2f185db1a7e355415384a51a86482c6a640c38986030c24e80310fa5130e2e9833700da34dc31e8d4d094a128c6aa8d51098634fc36ec33b1a42351a31ec031093a045c063806d1a6e1b64381816f20620c2421e8d4f0a1e49ba2f0c06d1a6e008c01483090bc1107e018841f084917868e481131a8e450c19d8d3e883f01b469b9253022e00c424e84c10976) (ReplayFast.packedGroup 6 0x4a3c69f82a726fe01e4213919a8047008c0638d4907a64a3c69f82d903aa3204153937f00aa0f1c03390d10122352c0b385c31ec205d6213901e82cf031c6a480911a9612ec1de4067818e3524033903100ce008c0638d4903aa32041e9928f1a7e0a9c9bf84bb1a96024421085c32125019e0ea8c8107a64a3c69f80c71a92109c21b817a8047008c0338d4c80470acc6a883d3251e34fc16c937f03aa32041538167004605d46a380c71a92018c252849f1aaa352c04b91c680cf031c6a480671aaa12ac21a8d4a80cf0acc6a883d3251e34fc16c937f03aa32041538167004605d46a380c71a92018c03391c685670f4c9478d3f05b24dfc0ea8c81054e059c01181751a8e031c6a480630612128c25884a91a9a35546a582f52189008e0638d4900c60c249a18d550046354425184a91a9a352c21e90c50c8e49ca0b3c00b0612059a063c00b0612110c06382b302cf05f402f818082cb0cdc00583090306059492e41238306002c18481670245110e9478d3f0886353428c81d519020f4c15382d90a824dfc362842d1a9e002c18490dd1a76164469b82231aa2174e25b90e08b2306940be4541a51e34fc2218d4d0a320f4c16c81d519020a9c9bf800b06120acc0c0817d066e060c6e145198b921462159c4431a9a0acc28cd0991aa9120e256848285670f4c9478d3f1a6e110c6a682d926fe0c2425782b30a2a430a241c0231aa1116602a879721a228ac8ca86d90e62001c03c8169051d110e9478d3f03aa32041e98d53214219346aa443f806a0f7413c43d387a6350a20fd1d10e62325220bd08505a1103e215913687a7196c6a94283a0ee0a7a0eac1d51aa509f616e90d084bb10ec8d741d5850635540ea8d49088e0f1c41e41d5a402350c8b0825d1a6e09f46a6900f1a761d440078d4f08b242dc41f400f894208540c684290a2207540078fba850748046a1916104fa35343a8900f1a76097469b821500ae12941418d4922de353c0c68fe30a223cd20eac18d08520752141c447050635141e98d3f088e41e49008d4304fa353412e8d37201e34ec5a9883f037e353a1e9c4470bc64a142114283a35e354213ec045201109760058309204e05f20eac2150a221e520bdc2a705b24dfc005830921ce1cc403c844503064aa419b817a82eb34dc1108734824705f469b40c3835605f203dc3c7203501b60118d51095a35242548d4b079e12748f88d3b1902062c0b081c3124d019e005802b003600b404b8d4b1aa6129c6a485db087e4d52011c309093a163a005c0c31a92048c69c800b095a129c6a887811a95002e0918d3900da34dc9298117004600a4184800b1aa2019c03d81751aaa4c8c26280e903aa35341a29167021a34ec6a18c81031623920eac25d03aa34ea12ec27d00f605d46aa93230016354412e8067083e34fc0618d4900da34dc02b9253004600a48078881225632046a1919505061e343c790910dc611140b280788507030c6a4841f1a7e44ac014802302ea35540058d511102350c13e900f190228ec2e1806d1a6e494c02b806700f609749919195098a048c69c8031141210446a580150abe41cc23d427d82ea355420f8d3f00163544011802903aa34ec807888119020a9c6a141d580f64c8c0058d5104ba019c0618d4900da34dc9298117003a085440b8789082e32020bac00b1aa201ec12e8067024634e40618d4900da34dc9298117003a008c014830902ea350c8b38d4d03aa34ec10a8817190247e408584bd2152352c0c180910f11075603d800b1aa2008c0918d3902ea350c8b38d4d00ce107c69f9253018635242e48029257644ac25e8d851a961e343ea93890c6d05d60618d49083e34fc2e4800b1aa201ec12e806700da34dc9298023005227ec0ea82151a76403c90a8c812142353203dc067083e34fc0618d4900da34dc929807b02ea09f46aa85c9254a351c1768d431a8227ec94f90b91a9a1cdc3c792cd253905d60738067083e34fc0058d51018635240368d37022e02fc3a8937f1a9a350c2f082ef02ea35546a0870b0b924a6213ec067083e34fc0368d3724a6045c17a8d471a82088419d913880f7019c20f8d3f001635440918d3900da34dc92981170abe352c048807b04fa355417a8d47044244fa13ec1231a72002c6a8855f1a96151c033841f1a7e030c6a485c92712451a03dc0e700ce002c6a8806d1a6e045c05f875126fe35346a185e105de05d46aa8d410e0a1e642414067883e34fc0058d510186352418480670ea24dfc12e8d4d1a86039c2f082ef0b1235546a085c9192a4f242414067818635240368d37083e34fc0058d51024634e408b80230052019c10a816b1a76403c1e98c81072235546a585c9078601ec90a8d4d214220346a1878b257640ac7aa92e11a8901ee07390e080cf107c69f80c31a92019c6a3807b05da0bd46a18d411aaa023c12d85c913f64d8a03dc07b066e019c9ba8d4680f7019c6a380c31a9201b469b85111a9e002c6a89253022e008c014830904fa3554991807b07a6471c49691ff03064d5c08a4067818635240368d370a22353c20f8d3f00ae494c08b833b26464344379892d21ce1cc40c18541081a103c6a980670886146469e40678306107c69f806d1a6e015c08b801d05061b1c03391a5190115060368d3724a6045c496818300ae434439890cf083e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x239a3e9c29904d91e7e18d904e8f371a4c1cb911326f2415a3cac13b27251e3625c8068854b0a941c447738286236a376c68306460c940f386ec8eab086410b88268ea32e1c0a1899c8e8b026c2bb8fe705911ce60f0939e865b04c41964737811e43b239ac04f1ddd1cc67478e23031633c2152c2f105490d0682d83408e2b1abc18d87fa8e1f048c33f92548e170b3c13a46e19f5e187236ec21504891b1e0c98acc8d8b064450f4677864e0c9498f466b8b2a1a5c33b45b9862a16e231ec04f1fa20ffa1e8c3d1206118ee01780332732491c1ff45f78aea38422f1c04b237117863008cbc8bbb18042e045db896611ea2ecc9fd21d24d7a2d9c7ff0cd616ca2ebce951c8e38c22a0cb190711146609481e88a0704a411381e88977011c05c44ab87a21082241cac915ad11fe30e82d1097e4d2a234d3df18cd11667438ccf054e3a0a042c0430109111618a90d88887190c8e1441f8cd63fba146c28d083e14cc5ff443d8966125423f4435812e12f495c441f851a30b21e9c3d312a5103e43d840f1b4e065465f440f831e062465243d3a74624fa1e6d3e30c310ef692883cd0c2d0d165de8ad0861315d40a193710a050c16316932485b313949d742b3a5ee490a14acf1d0676396a149c3430a1e1fd2124c3a3063605a4296824885230e749b3427d87ce00920eac4e10a4a15cc27d4181a49630d413f933e82f70fac012416786a20ed20b2c0350b5e048e23a861c819f27642ba8c1280db4e1c609406985ea4af2033c18302b21fc202fc0fb04f900de07e91e48047098c7c1400d81ea2212005c49725a9001e003928f2735001e01180070016475c01b400b801a350c0ea8c81054e002c69f4037800e07540068023022a00dc0368d368017001c0058d3c801b001c2418d49004603540698309022620746a6849f1aaa352c1e7919d1aa5002e131802301a60a7c6a993510bba4d6c6a44007801a001c90d8d3e800f34f4034805f00ce1b6400387370e6242443c7932303aa320401180371a6e062c69d8345255203ac02a90d12676048c6a88cf31a9210ac8c9840e800f01a401180371a6e0754640805f031634ec1a280670db201440038def1a89001e0ea8c810046033c066800b04b2001c01a840f078e3522033c1d51902017c034802301d6015485593230f2e05940c0405f80be350c034800d006e34dc01181d519024c8c0338223042a354469d834502f61b6485581671a9242846aa8d21066e06068468d4082cf008c03480d5019e03340058051078e00d412c8167052105ee01180371a6e085469d83450446354407581d5190201e4895842f1a9233cc6a7406780be350c03480371a6e008c07580d503aa320402a879721a242cc6cb86d90e62001c03c8291084e10342e184231a91017e0349323006e34dc011810f1a7608540898d4d01d603540ea8c8100aa1e5c36c807900be019a034c0371a6e008c07580d503aa320402a82a71a86354c089810f1a9a34ec0c5821526461e5c86886d9219e01a40048005125a0a24406918f1a9101a601180eb01aa07546408075085e019e215927c801b00dc69b802301d603540ea8c8100aa351c110800d1a86044c0878d4d1a76062c1498d3f0676019c6a9400d801a07546408069054e05ec69e82631a7d01a601180eb03aa320402a80371a6e351c110932321a21cc438387970e461b6406a82931a7e0cec9e390bf088a06042e18069081e462c6a44293801a008c069932a82f7008c06981d519020a9c14e8d3e801b00340bd8d3e830300dc69b8221004603ac0ea8c8100aa002c1848d4d068a044c69d8d4321d60edc1d28d3923d23fc20bdc023019e03340058d4506920d5469e80c784c646aa006c337006e34dc6a38221004603ac06a81d51902015400693c7054e354c6a181131a9a019e991879721a224b436c8731000a004403a82950856170c8f38d48801b0cdc01b8d371a8e088401180eb01aa075464092a9031634ec1a2810f1a860a9c90c8d4908561164001800d23d625ca02fc42f032e01e201bc00b061206048e580671a8600dc6a4800b061206040be8183004603ac06a81d519020a9c02f85191a9a10ac03c86d90b1e36a202fc0671a860b640ea8c81054e00dc6a4800b061206040be805f004603ac82c86c480cf002c184818100ce11a46a34067806e35240058309030205f402f833700ce34fc06385c9229d031e01180eb03aa32040878d3b042e015420f8d4080cf002c1849125030100de005830902fa33940058309030205f402f8183066e008c07580d503aa320401b8d4d068a044c69d81cb1a860d4c1a78357069634fc6a392eb054e0b6410b85c31b8500de0058309030205f401180d503aa00dc6aa80671a86043c0e5835706964bac2ed8d52806f00dc0338d42806f07546408d4f085e002c184817d0306060401180eb01aa033c066810f03960d5c1a591f525d60f4436c9385006a00dc03a406783aa1324005830902fa008c17b90950229008e0638d490046019c26093911aa1019e011830902f634dc10a8d3b213a031c6a481d519020f4c9478d3f054e350416c937f00ce1b6437090ab0eae42e418285c3057634f483f842482f7031c6a483d3251e34fc16c81d519020a9c0058309030205f419b818300ce1b64855829302cf170c8c54067818e35240ea8c8107a6) (ReplayFast.packedGroup 6 0x98c52a80c71aee0cdc6b3845108763ff4213804306ca42a40c1843f012a036496785c301463e8c7d884a702e5028e0518089012a010c8548183231a031c6bb83371ace114421d80fd1b023db2051c0d9259e170c06b8093012a010c8548183018e35dc19b8d6708a210ec7fe8427019205cc7d180a3057632aa0b9cd850f1640ac0b990ad1d01361620a92c50a223ed2051c0c11e6e36647cf8e7f05c2121c0f88f8922b6028a6c0c2150942003c49681211d0135a66b48f5086cb010c131805d1b01031e021826300ba031c1b2807f024e3606066843e86cb38cc8ed8e3e869304b416dd28904f1031e6bb82db018e39148588e3e818f017406342db9aee017416d80c780fe049c1ae8365019a031a16dcd67076e0b6c10b80fb1aee10ec7fe826300ba395c72684a100b638fc6c08e13231a4b3c1aa83490b3e033482a80c69b03010c06990a900fe38b40c1808f214535de7fe8263210a0a7417986609ad33d5c0078f5a9acf448c6b381b31d41359e21d91231d523ff475784a108a23acc021826300ba40ec56190a922f63a6c19b80cd01a603ac6b792cf011610fc08b8327024e04a40968e1d1cce13fc288821b1d6e0b748714bab975635526b2c5112739355e6f68e071c0237dc6ed82db001d35560219162975710ec6424353834e0d4c56145c78b8e167c5d54d539d6e3aa42e48e929aa3141c80c4d4f8c3a12fc30c4d4d809209e26a5c6a90d5e2da26a4c25b05be0ad22f5c9ff0bd601ca6a3c0d501a2163a6a2c43724e5350e2d786189a8315d48e6406180c200d414f829d09e64a2269fc4bf27c64d2427984fe9a7b13cc09c498b811a44ca4bac50f11b5250e4ba8943131531b66368c5a9a774bdc3504d398d6e48fa697c219044638724d0c5770ae62682200c0450801340e7c28a3d1e1101a6084805d039a340c697809700d234e42b2867f0c3134e60e6805d0212340c115858e9a6f3cec6ce82bd1ead20964a588249a5f340c2b4867f0c3e3c9c0344d0381b611dc2b38569238e339633f861680e700ec07a819100e5333e04782d721a132fe9868bcc9967023c0458d80995f18045bc46c98d92126a634d3a5157218946344ca58ca24c92641c475241923f60e688fc86830d041dd476b872a1dac1c04c818d1e37ca63ac9a50ae22f0a628c1090ded312e1cb894491fb23f41dd4c25a026070a4a2c3bb221243fa492c925128a04fc4e24bbd93860cd25d5d05500992de63d7931e9387262c0a18b4092fb01442df917e92eb25d44a1c97d128626724bbd03f02b9250e1d189769247248c09f89c29247250c0a1892287030e541c0497d872e0e544be4995932a0e5c76e4b679b8222ec70e4a2b862a28aa4cacb830aea265258ec327263d29ce6068621182123c65b88a89131d1fee82686c08f7f2e8c3108baa85cb0b941708ef486130c244cd47bb83de39ca28dc13125d1105e7d98fbd1b3e34bc2438fc8868f13942bd851a80c714e480f8421238a0d1c29c901f2062130491f80db06221014031841707e20fcc983894b0f76318c61686ad09ca1ef45ad846918ce2e7462c83970b2e29ca3ded13b0d362c3a3ddc5210f7637ec35088070f7230ac272851b0af631923ddc5210f76309c90791988f771ab4290868d09ca32b440488070ff61ee42cb92d30af6316a20bd01f2062130491f8521080a105c6318c2d08d2319c5f686930f79105e2908405082e3194615857b0d1213943df4417880a148458e903101aa036c21092352346105c5ef8c2f0ade188c6ef44178d5a1484188840500c61a3427288f117de15ec28d87bb0ff6165c20b8be691e31ab42b7862311e11ef627287bc963b2f345e08bcf17962ec434484e50af61ef63de8b1c882f1a0433e83f11fba00942fd83f7017217c4330894b082e008a1a3c3470a7240c406d901f098248fc2109235234614845b38c231886471491f8c41177a31042fd8b7905012ef67728c3c96f33ee43058f4296cf018c6128c530a421a0433e91c518a23b946258fdd0bf60fdc2f88661129642121a3c5392062036c80f84c1247e108491a8b79238a14846228c41177a490c4048be30c462d9c01285fb07ee27441a3857725c62d2a5ded3df18a52e1e0a4815100692de691f852107e248345b3cc3d08d2308c7728c40924f084c493478d82221e32362c2130d892d4e2569336801f03f40074173831a05ca59ac0fd1fc52c462388b10867b189419e4b1d8ade340a586c22d04a927e601789f88deb19fc37a4ad78aea48e2568c4a727552a6e11492d08b2308a42c8427b84ce09ea545c0ed1639247601c8c8285db0bb448e4a15831228524ffc1ef13fd140e0ff850283d708bc0f54a53820e36ea460c05d11811aee9dc86ba857f12f415f4a3b864e294a515c621255d287e313927093f71a348ea43a581f60e924fcc01d1c051bd627886f492ff189495749738c520b1a49fc325258507de30281f6836f06dc799441da03e107424d4933820639e2273c10309cd01360269062924f03bc78a4155809e055246dc21b16cd2216150829f066e0b544964881857a2de243dc04b0792125c1fe483d8abe4072413c18d1b99207e33d8cb288371354322841b24d512ae33c8681095520760a9814b0b510a8e17882a28f3f0e543cf48178d3610342ca82890ba120568909306901b462c22d47f589d6)) (q (ReplayFast.packedGroup 6 0x1f6a386c83902f91ba673881f5177d1b4e25084108beb151c23d45e78c4644122e3c6ad117d156e1898c8089ff02d416940bf817e01d227ac5250da610562ba8414894b0864122443f8a124bba21ad3b70cfe493220ac52520810f4e0278c4e86cb0e3c1c68681064608e4897861886bb1a0433e86830bea48c47af43319d120cc433786751d310d56316887e86a74154283804c8693169413185c085e72a7c2928a908107121c402400d9f023db42568f6d1d423de471f800d1a2d0106020808285b70b6c0f981f11b790b6e00381ef1ad509ce4e889c70af6276a0dbc0951c7106ce7578d9d24223802021ce5d1d6a36949088e088017010c131800b200a09cc68e82ce831b156c25e8f3082c3073c87e412d82320632064c49f090e132c88680a081470a341e940618d0a017627984f10069002e229800a8047086c6b2400b9ffa002c0118e571ffa0d4c7bc40238086098c13c83eb07ba098c0d993e30b86008c0b084270876028c005812d0942017404a809300c236b47288e331c5a38546ad92c501fe00f415e81f319361e1a030c04300520bcc671826327c6170c8798cb706a60d7427f84f50a8e3cb40648e9b1ea63d2c07e82e100c1032607f82d71eea01860498089012a128402d92c50f0e433c3cc90d115a2121c6c9821d1ac501761ee81b305e6338c13193e30bce008c0b0843b001604b4021805d163a4c7c83e83dd27c6179c2e182f30942016c2138e511c6638b403080c901224b1407f82d71c2a433c868821121e235820d9c0231ffa19820b0c263008605840d9829d01ce09e40b9c3c902e506ce1e4826300862eac14f80e704f205ce1f38171a64a11f20b0c3c90086017413190d5012e0bcc671894b1a7e0f9c6aa402384c6010c02e92d7210a0bac13c8bab07ba0f9c0b08043001605c484280a304c609e401182bb25ae2eac2f382cb084e01740b990f31b5a356c72880c9007a38540f98fea82e7109c6e08d6f1d56032401e8be11fd505c684280a30086098c81d827907ce0f7401182bb25ae2eac2e182cb084e10ec228800b025a12843228cdf08fa05c459a8d6d1cb63f1c0bc858e82e3109c3d487a7219e1b9c96291a712ae366a096ce4d06a63db2063c4a509a1002e051845108763ff421382630016031c842829d1586421c66682f3030604b4754915d1ed904b62e1805702e212840b981b30a22105486781b71ba6376c0968dec836f36c4753915d1ecd06ce759915d1ef905ce250870d0e0e1e3c0b98511082905c67008fbf1f223f142888db1095e4d92063c0a308a210ec7fe84270086098c02e8337018e38047df8fa30312144471e82790e1a0f741f3878f14123ec404b90d5163a34fc64293251a0a0a7a063c33708a210ec21382630086017406386e9053e3bec9f180d901a6039c854818304f20f741f39325263e11f408b81711f5a3d4479b8f89094a03fc0c6c2211ec505c60c6817102da14441108f94831b128402b870d0e0e1e3c0b9851114123ce47a9812d1f1905ce02b8f5b1e7e3e54096c0ff25b9031e0058451084e01742e1829b018e1284096870d0f1e06345a984150a223acc7e38109086904b65d585e7066e002c05184510086098c02e812d02e646140c18279036638f428880c91d0106ce0648db682e737047598119031214440b8412da15a4cf40c18511230a3aca063cbab0bce0a6c2e183370016028c228843b084e010c131805d1d523e9c6fb818904f20f741f380c91cfe058410d90ad0e1a1eb43c78f9f093e04647d3818900ba031c287812c82c3025c25f847b163a0182063c1191f4e062402e8f9f018e04b67d584c5025a08b490e81b301e63662096c9e71e5e3662063c189018d03261ee8095263e04dc69940c78a9e06da005c4271ffa10ec22880c900160cdc11e81610146098c021812d259e170c5d580c72076060c13c81c507ba0f9c85886451f2611f40b98e0725b637da0b9c0fd042a04640b940c7818e32aa0b9c821205a06ca063c4271ffa10ec22880c9001604b496785c3066e03f410a823d02c2028c021805d02e642a40c181c52162355c08c88210e1a1e3c06381b3831a3cdc7c48f9f093e3d8a0c6c4a11b0905ce08082ce825b109c7fe843b08a20324005833701fa085411e81610146010c02e80d305aa0bcc17882eb215235a46ab8183018e04b408c8fb51f4e3cfc7ca84a71ec5002e07e821500ae098c842829d210e333406982d505e6170c6b4812d1f4e3cfc7ca8fcb0942023c1db92c92176433c15d82bd1b0a002c6d0412d81fa085402b800f1e6e3e247d6808f076e129485293c481930854051845108763ff41318e011f7e3e8c0c281190a220324842829d1e763d5c16a82f3011e03ec3c484af1f8903267fe842708763e8c2288fbf0a22028c7008c870e1a1e3c5048fb1047a0584021805d066e031c81d917b1b3a34dc90840c784c643541938279038a16f41f383551a7e1a1499284f324d1028e2288ffd1ace35dc06380a3005200c40968173019206340d98f78831b04b41938263008642a406982db259d05ce021826300ba060c0c690a91efa034c70992cf06aa171a064c0a30252045c6b380c7042a35dc19b843b04c6010c0b687070e4e032473f8acd124e07b46cc810109760f9c13c40c9822e085407e8129064e010c13184a10692331c44240a380ba) (q (ReplayFast.packedGroup 6 0xdde71b837715d62a5c4e2904907d60f8c69481cd03c23f3c56c8acb0ff62c12575ce3715d21aac3118ea686ef38dc1bb8aeb152e27140a78af70d1a4124933852123322bfa575ce3715d63c527a5d20f0d452bae310862315d5275e608857513ad16ce35188090fba202c2d94f3f9a3a33c2125c24b202d13e627c8c0c9e772e0c3ec857316ed3cd665780249e5f30342b68c3c919f4b9c4674f1d8a522f7a52bc62314ad26c62b98a86873703e403a434389ca26c20b5c39b02d60d0a78dcc270a522f1a28cc38f1b121462694c4eb1a5221821bbc3771c6e24c278ac6ab1d4f483c882437786ee38dc2968af69bb7271c2b88c228a67188c76a437786ee454c5804377a2a624c46ed91531e2a14cc1bb82511d4e09044bc4ea79d3e3a9c7504f15a2a62b62299cddb22a605ec2998eef84fa2a5a6edd1531bb62bfa772d01d0d6d3b461f5853e9d4f18042a14d5b9aaa4ef252ec62314b9220605480e888af115c75340c781fe031a3dec68d0f790d1e34983468c7703b4440441f8cc6107a015c02b0c752a6607e8a989aa30f846ad47db8b561f6a586c3cb1aa127e60888b0c8a3700c44fc435b86b6146a149c693052511fe23f86189d97015485946ed864e1bb2760c577242508d611a92809ad3024c6b4441f8d62107a31dc01f0c75385e07d91de806f086401b40df81be385a6b3d3351acd2a662508a989be31abc97c4a7194e22ad250fc573143d0dd699a83749bb737c4353485d9096172c8c8415f90ba11f4072815f1bb53ade0518f7c96fb2df42bb8998933b26742bb8b809d6b14fc7be4df993ae15dc5f545338a6624c46fc8af09ba715cc2ce4bd99ba628724eac2cb24fd26fe607857513a926ce4df8bd913653abe4e9857118793aae0e5812703913aa6118912e9d4f110400585f29d3746f462b4e9983c615aa74bc1e31d2e159c341827e9d2f078c2b44e938d6e126a741cd891a0914ce498853315e126fe5ec89be9c2b1aac6324cad83ca0e3a60bc1e526f52f760248e14952f2ba42b98af0952717cc48f85630cf632b24e2c9790aee2ba24dcca93138a15cc4dc4a938aea15dc5ee4991932215d42b9898e92df3a0c578496d92da25ba4adca971526189460b495992b615d44ac49a193423032703ce0705992ed62ba814324b529ee42e926694db2ed4536862314f52ed6312862b1769380e1658e028cdb1a2435e46678cda199a744c7590eca4112336c66d09f53a1e2ba89da9d0715d44bc4e81952215b45524e7f95a6083a733c59f26d20f1c9494e5d834e3c6c4064dc787c6371a307c2b1070a4cb43074e5182ee051c6cc4e4980ba158a4adca170aee256a4acc57312b10bae175829e9b8f167c1fb8dc69c8b14ec0e34a5f96e218ac52f42eb85d60b3271ec1050b1938e69f1932494b3051c52c46478d3a191c14d85f09c63188c6a04e2da0de26ea70ac0b721a616324a7c9d50482253a709c9d50aee2fa2708c4910d6d2a3654690689c0f48241674e0394a61982628c1c718a207125c3c5a5170d2e6e1758b9a9c03136426980e89bf7035407282529bdf04ec4e549b38ae626ca4e5c9cb278537b66a386c89bc30f6c6b1456b80ba15aa13bc033004209da636cc6d1879376e43084bd10bb13ac42e4dd38ae628626e6c4eb0d09371e64d8d3289b7135426d80e8834f0da40d383709b870ea41d580e89b830f1c91a4dbd8b0e163c11985689b7719fc40e850a9b6f0e5c5924dad827e09046dc470d846e1c32053c49b0ac6029c02e4d4d859a353416745e38bc6126a5a5c56d169536a6027850a92ab25546174da7896a0f426cec23901d1272e4e593768e8b18ac3a241618ae20582656c67f0be106662bd84e50a4a15b40cc8cac9b370a6406e4d9983be34f26cbc4eb127e0fb41f283db006a34cc2d389f88297052c01a4c6b8d521aac6354baf89c2050c97649a18aea274a4c6c98d0aee2daa0abc12902ad07e60fc82c8933f267c4d08bae9b2715e467e4d59830a35626c5cd771799361e5e1857b178135de5e788c51649317605a820a8ed731743b58579039a21821a9c353016a35da6c2cee906e1055666d81549b0326942bb8bb09afb034c8034d77a4ce142c27785238a4608321a9d2670a1613bc27683fd06a6012c291435387a60ff2029c05306a506de02981b680c3014c030405d80a60172026c05300992e1e0298b86995f014c657482580a620925bcc05316f12076029881c8ddb014c376478d80a61e3240ac05310291b8602986e08cef014c33b463b80a618ea2d4c0530b51110e02984429adf014c8624d6b80a646aa52ac05314a935a60298ed09a67014c6994d6780a63b026b2c05324810dd6029837495a7014c569402780a6009a6b1c0532799252e029894a9ac3014c9834d5b80a6491a6abc053222d355602990d49a7f014c98f4d3780a635f2682c0532181338e029921c996f014c90a4cab80a6471a074c05301d100d602980349937014c7ec4c87910a1862640c6291f15267e2ba8573133d313e1dc82f726412f862ca831313623a5a5d5c5a1024505961f9816496a71aa45e74b1d80a649540f2924d08ea1b8430d91c709b2029c24d4ac39c16187252dc1e10719208e4118c3493cf014c02e8a5b0069059602983fd24aa07940b248bf84b24a52442c0531f5d148e291820e907302d416847db8532) (ReplayFast.packedGroup 6 0x163a175d1111ad9075e23b86b683573f740d541b99aaa39220d5c45907d606ac0dc84591d4617743068f65195e19fc34085350a42152405182d10bba19e4340867f1eca32bc300817706de075c10082eb14b20dc42269181223a19822a4c1dd06de028a29ac1ab08b206e47b28caf0c1a18042ee8ea30a9219e4340867f05d614d40bb836f06e2447416645498bba1a0433f8f65195e18040ee836f0a6b0de475a41b988b20fac22c83ef035634042f0860d0d0219e429a81d1037114d628d8f2712c5116601281aa819303cc06441f98d0a2e1c28541ab8b1606ac1f581f90a6a1d3c3e986a908b24e5c8828f1d1b0114d60fc81ab07d6162c67787d30d461aa440490970c4637948828d810a52271a0fcc58b03f233bc7b98bef0bce31920fcc1ab03f211661fb8e6e83f3162c0d583eb19de1a8440787e7101214d4409877f0e96285c9cb8ed51bf24a8c709884f03f2116229ec1e512dd14d667785351daa25e45be45358a6a297453341f983f2271a22cc96915062a8c2bb8dde83573afc0d5439f967a188c59541ab835647f40dcccef272e33ec88241ab835617841bc82970a8a3b5a0d5c5e103560e4c8fe82970d4e202440987b10efe199c4ae839f14be4d9c54841ab8b421784306903f079a06ac4b38045052e1aba0d5c5a10c1a0f342f091fd197a0a5c29d8cef0d4220243d8866712ba0e7c52f8c150356196c2c3930b138a3b5c0dc8548835717847518323052e33bc35088090f62199c29d837b207e32f40d58f71240201140848aeb0c5a47f41cf8a5f182a3a343fb439fa0822a244b4862b135906ae2f0829719de1a8440487b10a76168430683cd0c3e06ac6be8a8d209631cc3b989c51d6e18ac4d78a0e835733bc2f082970d4220243d8853b12ee168430f91fd262e32f475189ef0356070c7cb92270ca20d5c63986170d0a3adc2b084df0a7a13ec446862b13550c660738768835733bc9cc85a1079a060c30f93170c0a0c64359899112b2267c4dc89b30d422afc22c89c51012204c3aa81ab0e961d6c3d8877f19821dcc9b382fd065e0e7c6b98ec9058a0c5c15c808b01de102c3a0431999de1a8440487b10eb64e642d083cd0c3e1dcc917931712ba18ac22c832f11e20cd433a831905fa13ec3968d728ee722343b98a6f151e2a544f5840d106a33a20afca7b24ce0f240af40df89d6037a3e9cedb179d054e00e81530a45057682a815c864b0c943e94a1794da285a76dc529185d037e06f8a849d5708dc4304ca58fee1a84404876d0b462d72357c53b1d5632f465289c512b21a9c35788090f622572766cd61264e00d2755c5a11a01179e35585e698ff114c22781cb1d56057263ec10b05a51abe76a8dd90d5e281a639cb5318e631f42158c7e9d7f39bc759c04b05a1285e5a98d811bb1199e8fe86671bbe30524aec6b3142e41043b9895c942f27ac3158a169d470ddc2c5c58b1979397e2d08e770c3a11ec06a80e51d0d396e227853a9b0b36141c54d018bba00924b3d3991a011026297840892cb3a8c59749639aca0182446c96712ca25a4446896297272dfc5d4845f1725275602489d48dab1a3c18d86d4958311748da46e99e1e30420dfd3bb146906f60de81bf0dd12546615852d12a10ce619c8bd48a6314c440640e18cf219ec72f80e095732b048ba8ab89a63186430d85ad08f5062e7598d311cb636840c58fc8808f39bc02382d0906344d44184eb7a3fa48aa753c53f1d6d3a1e221861881c33f5c07085649c6b00d423c86e096cf4b9c5b34e159d0e3052600c4e3180137b667583809ba338d459d4121842604840e987171a91361e2b98b3a9a37189c35a4ac99ba22b22675c1cd0e1d32066c389d898a71aa43568c52976718a43138a8696cf22146e64ac78af218b421a4943871236241da448392862b1c24184f5103112ae255861e96172ea41ce8b0a91772d9c45d8cb096273e646f64af983c213c423c856895eb16b46754ac996ba2e7c1ca8b0489072be424183a315922c4a3d1c6a90f4529de6408bb30c5629da56acd1b1f2210ac7c44ac795ea2b541cb839d158d361e1208b9c9a6b3ca42218aea9a134d4c939861a9a03355430e4cfb8d523852664c587199133ae239861c99c312f430d4a85950a1592664c4691ef532fe8c487f293273eb44c98d34992f3c941538ef696cf4dcc5b3433b9a3633246588c9719c20cec90846e98dd22e2a3a4c25b0e912dee939935324a12dae25684a31a3d22ee45d8cc8852b3e5414a8eda91af34046928d09095a235a19dccc9067633ea30fd01f0c3d2c465888cf08a5732fc986852a9603161c580418f9e0a063c711461fa312187a588ceff08563c0a580c99d1ef52bae30c861b012e22124e2cebf19d60a9c76649af99d63b9c2158ee0933b361c5e74007807600e4003499781ea091a4c9c42b1f89182e7d68f9f0c163cda295c9530a5630b24c6cd171ef210ac7b64979933a26344bc85771326213c4cb45718ae215bc2bb89d08ae326bc2b88be292f32e045b98b6b109e2dea0fcc6b3222a0bf40fc496f89d634a41e485688f770c8c588894a8d831b043dd90fa86ef38dc1bb8b008ff725e42b88afa86ef1fec71b8377138a0fc4777896e938b1fec3598e370b6a2bfa3fdc9c50ff60ddc71b8af115ee13d413e8978938b0ddc1f887fb9c6e1aac57f86211d4d)))) (q (q (ReplayFast.packedGroup 6 0xd45e28253022e336c09783eb200a17841bb88bb066e3d7415d833b0366010c00380f91a5e1fbc03a86d90dc61c0c3d6816d1ada38723f7c0f913262b5421582e9196624b472645e1a00a2f3461c899315aa1ae463345a58382263449d430f82e2158417b83c9012e11742e08fdd035632f42d2847d01aa17841fb817b1aca359c73c8ba1025e0b441878bf90b361f64400877b0fde2e645d48bad24522e925cccac9077117862e083c9197a11f407285a502e215843c085e1207e009435b81e68bc332f406a83ef178a39e41688f5c86d74104609430f8cf21a042f0836a82e30c3c0b843d79c5a2762187c5a107ad05c632a83c9012e05c499280e701aa12f44b7856524da13cc5bc830e970f47f45ad8ab51be22e063158bec865b0994196461780a24b54904826f0c2d296652c8b1a82ab150c0aa412d83060cdc2848b8b1e4a04b47194b7d96e634ec5004b73947e28347128a04963f3d4469282a71e2526064018a4b13023b0458f4b3f8d0a408409a8a5494b3194c99249b3953a4b1a184c39706122cfa4c8c1032411253e5e88bd50c5e2f4a43bc05b0122129c86845b38306253c5cc429999be0ddc34e8cdf053226142d9481d80a23aca2d9c5b30c42199e3138bea8b53193476c44319e8e264214cccdf053213ac97383f306ee2dcc14c92e719be0ddc52c83f30d0216a440e89b30cce150a14cc2990b2616646dd8521086216da14cc5b10b860a641ef887707e634cc1a14b7387be34ca14cccdf0b621a0c5b983f31ede0d0c64d829916fa4a448a64b7d87e63dbc64d93bd04ea0c925b9c6830b62170c26b8da707e62dcc64d8877a5ca20e443b85b496e70d0c82f82990c9e03725b8c4371ef92cf6012827496570e3c340861c963b4c941fa8af506ea358417a894281e303c46674b05870e4a5a563c08f261d2ac638187850a2a12b47db83c4955b45ec63e808685b7327416d842b17f524ee5b789a71b5a24ea553c05500b63432397c0ed1b6a1cba551c38f2235083e107820d044e2a9a335c7630cd52a7e86b833486db19ec1b64a7d9916246a3a2d11b059d0b7e4d38a7d05fa1d1212dc25b05be1cda16dc2db1cc60b6c6af8db2952b3bec1c44a8f8f5e00d41388d50836706cc72b4a8d87ee326a408c69d0bf63f74733805110212a0e700849a94f704440e04a6f87e206aa536c4eb00a23fb2533c5a1276d07e62758da907c6252c0fc43cd84c60f3252fc3e107ea252a52ec6031db127964f281431839287650e856d144d2966275893f13dd291e1f2889c94872a442ba896a8ca326945e08b250ca22eea50bc5430a563f1a2a5c54b20ad0db633f868306d9283e5558eab1371009e1f980268e9f13943a749ef87be0fcc6b149eb864e39424d8c9b11521279e6e18aac938b0ce463749b989d62a124d9c1771b3116762ce8bd6935f1acc4d581231e7526b62378dc2935732245c1499f86fa00624c8c3231aad240e0ce8366828f051c3a0489d8fea239c33f889c82a702bc0a94649920618743248f308497053c125464b803600b41ff44ff81c6039432544738ae62e0a1a1c37705260d0c05a8473059e0c2c32a89430d021862239c293068611cc32f932088e70a4c1bb83430b6213fc32d830d277a11cc2378373132235dc7b89031131926461a1829306ee16c427f86551a860fa413c883889ff02d438584fe931f337c301434386ee263c66f829306ee0df47a58343100d263e2d883af06e609d45648ece868737ac1a18ab68f2b1d6c3b6879492f311242258f7c86fb495c33f837c8c2f3e6c30b43438d520d0a1bec475276e35e474b837c92cf3e6424d489d8c3a186425f8f308ff700cc7354795a1f61e542d146d19f12172478645e788de186a241c2cd05a22bd404980b31ac20dd485385e68527259c2d88483113a4c2414983770c1a0e4c66f8b090d4620243ad8af512f21b4417b82cd059e012471b8d61160a1fec57d82d915ed183657a89f707120e3432a860c92f31c6c56c489d890622745828ac913b62d744bc8c44913b43fc404875b113a0cba4bcc1cf1b892056168881501663582241c29306ee3c9c23a848309d648fc92a82331a8e110c30d448386ee0a4c23a91c516121a8c404876d12d2120c4bc8123279e19fc727497986ee2e7c582855b1bda270a4bbcf69158e349a4b3c9671bd62ada4b3c967160e1a8c404875b0e36290a4b3c6890d1e259a4b4cf2712b10d0e5588a43153e0d0c55249679bd6291a4acc4750c3a2b0c33f8b1c85273904574871b0eb2454c1898b7717de0e741498bde906b25640d5883517cd25660d5883512b24a2c4b4868d12ce44124b4c1ab106a25649458ed51865259e35488350356316a478cb9718b643fc47889d292bb117430e49598c5620d40d58ebf155d0a4e7ef8765052523c65aa888d9012204c3ad876d0efe1b0227ec98f16e22dcc27e8b80906b16d475f8bb2902b0e2483682cc8fef0bdc36847738c4e16ce2d986650cc640921a1c59506851da60718e8689fb050c27e47559d7a198c3378df28ca30c5432843258b560c92307c6250c1d1d3e35691ee8e834c0473f40a7819a029a396c0fd20011abe06b8e988ccf4b9c6cb46518aea2eba30bd31113cd183604a88148bcf04146b4415582aa499a2f0cb9b06e1162e297908a8a9315cc7bf45358c3a353c23d445984fe) (ReplayFast.packedGroup 6 0x328a1cfc3e710210dae4d58f4f1d164b7a1b3c8a90eb21f14560922286cb0d9467e434d84fa250215fcc99057e186a19ec8392642334432a8051190d0cee19d813b21f61d6c3bd8c4e867702d493c820d047a23f2187c397016a0c3c3bd875b0eda43ec7a685a2861f39cc11e8c5d039a3892184c1e51c690be607a909e85c30f9c68342df8b7e0fe216dc6990d222c3a15ccbb90286268a156c03b1f810a562af8a6885031bac244848b0952024407789570196090c15682f91fd109a625b8d9c84b70bc41a6910704d2250c1d741398cfe1a0409c4225811e474a107c1d30417151c2c341f785d212c41d386b90c71079e7688542837b1ad45f9910483671fec23d41b18b42391c23f81231d7d069e3d8875b0aea49120aac2fd02a905c634e8dc7064647ca0aac33d0ea643e209ac3930fee3532096c42b000d030e061800d035618045e641158efe1d8c3b886c0818716fc006c3c9001a2504240400d879229640068661097e185423e85c10c7e0f3406183c914b2003433086150b8201441ba8ac901860dcc7b340c38186296400686610c2a170402883c9097e11f431f862d022a04d40aa809712960dd423e845d025a0de4591415594b20034330862d097e18541e4847d0c7e030c08a81350b8221841f58a0f1a8e43842a192b3052904d62e08051012e0f24550894b06ea11f422e815510c226e41f58dcd0af2351c8708a4d046e3dc43438e791c0e0a54284817105b6069c1408961026a278a0d3c9e9131216ec4cd417196a605c45b78bb705be284a0b8c28105c105562e0805106ea0fec096867b1cb904b62b286850af2351c8708687025a082c44480ba825b47f4703812d05020c22096d1fd1a962ad45f6862b1d821e8c4f44115812e296400686610c2a170402883c91296030c1ba84bf08fa18fc3168521025a04541fd880d034e01f433d8e870aca08dc2bc83671366179469e93dd00862e1a08ac521154221841f592670af2351c7b8813b0fe60cd43ac8fdf0d762f3a061c115018604b629583eb0145030e08a852107922964006866103660b3c25f847d0c7e18542e0856101862a843c0805106ea190c22e812d004a1d0491d81b1101904b629081cd0b823d040f380d1025a05541f587d30dee1fcc5ea4155a58e2e1a096c5210b821aa409683eb07ae2e1c1798ec10b3904b637b87f3041d04561e48a59001a19840d982cf097e11f431f86150b82158459f80c315421a1c3c081cd00a20dd422e811507d600940aa920706ce3d040f38a2d01a21bdc14a850902e2083c61c8b7d144a14246608337037a2efc58f8e7103ee022c25680ef025a0acc1d2420f8d52096c4c04171857205c40de89a8822b1704028837507f60b3c0e686610c8604540d882250e82083a112d1fd044a0c26187833b066908968fe82248363179466d890325dd045616785c100a21984321863f101a14fc18481b119b6383408a8b171a690c2629f81cd0e8247f41b5822586120e7c5ad41b394b2003433083c9097e11f431f86150b82158459f8aa10d0e1e040e6805106ea026430b80d101d60404997822507d635fc290836b0366222418489870bee2cea184c2b30612200a0d9c40b05661bc40d9440b8d522d6c35088090e960e7c35989f3135e4c6c4d8439f94a2377c3158b2e86d70b040b88b8b067622240d98b6916922d046ea9040836737c487c876310261a840d9433b938643e4187c7610ec61ed440986a106d630ea112ca590cc218542e08051079212fc23e863f15421e040e683750c0a18b49368025262e142c90382bb0a4233041128a25194a2dca112c22504b62f54170cd3b1651096e6db8b6c844b30e415c82251aea0b8435082b31012203c3ad87e7065e28043398317163e173c46b840b04b6325a170cc5f05662d5a15cc171026a31820b8cb731a76281a09acb1f081a271469d8b48818729640068661079212fc23e86150b82158459f86610c7e1a7a006c3c9012e05c43c08561061e00342cf80511a6642147c9847d097e2a4a006c30f02e21e041e48097001a3e6c0218f5d1f8611f2021c27104de00d2006c043061e4b5c0b887810792296404b91fd001a09c41378375061a00d470692070caa375c09a9325123e1fa406183710d0e0ae488286a310121d6c3d8832f21f219d46e884fb073d0ae68fe822198c62d6c95f8df083ef266c712898881870dcc1bb80c3200a1692061ce1912463774633400d861e05c40068d191e82079a006c043061e4b5c4ea81710ac21e0452c809706f63a440f18c910d6e07dc7ac81d70b423e5c07491f90d0a49b40288d55209603ac2138259018600341bc81830386351434f83370676001c36c86e30e7e1c0c3d682b9044238245588df684430464380882102da088475242b99c3a395c6b68e2b1c860b8415c433b99620cec3d487a50e0e24546608b6b0e0232d465d8cb904322b1a380c1190e010cee3f78b6b067613443918cc31562347a3f7cd231a56178625084d086772dac2688cdd192608640fa8244801b462c00640c3884e05f40c1880d1a8a030c553833b000e1b8c3d68f791f0235b4750433b99ae342c68a8c8d1a220b94045872c800f001c03a41b397022ad2021c30f07921954992847d008609bc7ae404387920c3c0b88655264a11f424e80e501aa247c02892d713aa15843c08a59012e)) (q (ReplayFast.packedGroup 6 0x14c78184a302aa03ac16e80c70e5a1ea43d28e8f21ce1e5c4c58109044639a46788e2305822a2a01bc0011dfe3c1c0298f030946055407584d102063a3c0808cf100b6014c78184a302aa03ac3d280c5006d0006000807b1af6031608280c480f73c1c000807b03e333c408580c583e23be203dc0c502aa03ac0f88ef9021e3a3c03d8dcb032207d48d88a8a83e30b5c77a407b80a63c0c251815501d6477403d40cd83e239a203dc06502aa0344545818321ea1cc203bd3d3123900060298f031e0e128c0008d7b020204140818ef900ee33c402a8e8f00a63c0c251815501d61e9401bc0031316060c3988aab1cd1000e02a87a90f4a439c01b800300e901de0aa8053225a3c0a000c0531e063c1c251815501d6035404580011c46015c11187970df61e943eb84cb090a121c7808fff0a8e160c28792191e0900060298f031e0e128c0aa80eb01aa034c06680011d1e04248b28cf11df2015401c82af131639a403d80770dc61eb4896407b99e23be40aa80531e064f4c1608a8b0dc61eb4063807a8583060c55542af807205540298f0301d61b643d28077018e4f4c03dc07b1e15032667880391df2014c78181550191000604580531e063c1c2518155055e00dc02a800119e2042c77c82c11e0203260648301857a3bd2160c055056733c480f84471e110abe0aa80531e0603ac06a86d90f4a132c2438f012432407c782843b19e200e49a7415580a63c0c06a842702aa3c14214919b1dfd05560aa80d524310a460fa909b0f990556213805316223bfc0aa8f0884ef06a47114155820235ec02280531e060424747815504ee1bbc3d684a101d6133a13bc0531e0612142438f01079207441fe4155808a09dc2438f010792055213bc83b1d72372c0da903882ab05540e8c5bf1d71044e2168f0900f63bfa050c1ed03e239a40948ca880a7014c3298f0a80e72a2c0c18731032209da029c1131df20b740868cf100aa041c6bd80390116044474780eb16623bfc25780731e0a10b49af86d91c2e1e5c77e8219042608547838e691c463ae4086811100a6072c5554053825e043408880d1019a329c1ad83631ad644d4133902100a61574540407396623bfc25781131df20b740868cf100aa041c6bd80390116044474780eb01a211240e88dab0de6439c3738eb901423b2c03981830e6209de87a8dca8143014401c93d30b7e055413b82bb0142255c2428dcb0a120b7a0e8c1111d1e08646a38f0682ab0ff439a84851076372a090c7a518ed033e1bb8a3480db033c159833700da0ddc09081551739033e0678121057601b400c82b3066e0ddc5ad406d83a20acc19b81210576033c148899f055e3cbc1a1806c855f033c13e81d08523074415980cf05220abc160833b04fa316a160c2c1055f0a44159812113564b7c1cf8f2f072a1a5450e82fd060a23ba148c2b3066e048406781ed074626ac96f839f072a1a5418d829106fe0e0404782af12560dac38d875d06021d648808a4910fe1d94258854d00ae24a43cf93a0852326ac15981210eda1dec1488a1c87470acc0e8812108ea4714160833b173e31846f6876f0fbe335219dc475074618b430d42c1856607440908b1514022d74148937912ed0ace16081d1019e09f419d80cf03a2048415d899f0566033c0e881210576267c1d28b5b1aea0c54401897f039a1c3c63143a59bd60482159cb5518b23c5c27c82b2867704846338deb18b50b1630080248583287403689ab03a2121409080cf03da0b020aacc6302aa28d2160c6b305fa0b0435189bd0cd20cbc3af873b0e9a0aa415582c50592325401c872e85830bf4359880910261d2c3ad83a5059107460e882c1152d0746090842b17b20bf40e880cf1cc246841d3839314b50b0621581d1019e10d440488130eb61dfc19a90f90276272c1d34121819e0cec37881d1024211cc9e182c10726364c9e7447386760e9c19d92f7086b1bc435186a70d1a374c5ff4121867607442a3842b0de2033c0f68377152e181434786a31012201c3b6876506ca0e9c1ca86d51fa60e0412b812111150d960f08364867710d419d847b0686033c5ce8b0308e62c0c036833b019e0df48d98c6288f710d423f8b9d090211ec5ad448198ce2e7418780ce88ff10d44c2833b819e09f45cb8c590676120423f8b548903033c13e8f2f03c24f0c62e8c5b072608f44a2447f819e09f475693c08677033c13e8c59172e3cbc1bb8aff06fa0cec5aa447b8de201b406781e124c24f0c62e813b072608f41dd8df50ef511ce5ad833b872a0cea21acab5019e3a044d8899f14a2298c55b83970d1211cc2bc83b10c5a10d4559827d14662aba239cab5019e3a044d8899f14a23284531442b88e62dda205c26f04e2258a1d3cd87165d0e7e5a58b3a819f0e7c1d389a10526033a1d1c69507461af4415876d19d61ff21d3c39f23fa1bf40678bab06ed0e7e70a80cf21fe1a244038fdf073e15e41d39056873f47f4067840b148610ac4eb847b0c5e26fc583839f134111ee21589d70dfa033c87f88090fd61db42058a4308f6183c76e447b819e29ac1d8442b8dfa47f423a924d0cfe1872205c40b13422614067440b8dfa47f44288bab13ae102c4df85fb0b3e0f843d783f500ba34ca205c0cf1c2a18bc1d883a7872649ec4ca43a5866a0bf43bf873d26ce44541558191042e) (q (ReplayFast.packedGroup 6 0x140aa8f050026144483d8efe80270014027804100e63bfc009821b1cd207fc7064073810200e621c8f08802705547828f030102109c032902f00121b64009839b19e1004e891800582aa3c147818081084e01940008e8f000a10ec03f8eff1c461444250821500121e9459a40098f0a1c0c208801302dd00167818e8f01fa000c783804f02aa3c14040842700ca33c400280091af601e4545801503921b8c11b87ad01423c0424f8f2a801303f400080930976121424b8f010122127c26587a90f4e439c3cc935f00123ae423290d3262a3be465580731df900166788f031d1e000c7838081084e07b400a80051af5005607e806500722a2c36d86df0dce1ca404f92a7124e121400a400583da33c40018f0702aa3c147818081084e01941018e6904262b34393872521ce1c4c9af8005041d000e0aa8f051e060204000800303da0334711807f19e2055c0a48e8e82af01040668e23024f049c027819b02b5052621382eb13f9033600181ed1e06128c0aa8f050102109c03282230a1e052467880cd0e06055c0b78e8f000a17620a4c1551e0a143c00181ed1e060204213806508763bfc0a48947035a3a3a001cf0309460554782804f0102010403280031d1e402c711850f02ae05fc066c4270199055e287822300ca1c0c3e789750b0639a42a38502819b03e4251914880073c0c0aa8f05010201940018e230a1e251c711823d084e01940e4843b1dfe2ac48c34079808201940ab80cd1241000e7818081084e000403f8cf11ada086407e80650f521eac00190e70e522a2c03c89971af60bec75c90d31df105fe67881ad128d0556058808082a3442c76c414981fa2ac439186dc81bf0c4c74492fe8103010414b9102808304ec03284f700ee3c0c2848f0502fe037c77f80811c4605240208cf1078e24dc0a781c9134a08f40a885370f821f0c38186df11b62a2c70d81fa82a3143c8d68f06808305fc000804082930004217804119e102062848f0500ee3c0c0008149085e3c24678819d010105260bf80df1dfe46bc0328937029e407c7808f07247e2f0c7748a4081bf142478280771e0610a40bf8bc10a1a14440aa8f071c4605440a4814f046e470445e858709d61bb46ab8bc90b1e037c5e784bd098a3c2c3178bcb12b20ef20bfcf09084e142478280771e0613dc032800107ca141c1ed8453087233c477f817f1af612ec4738155128d05fe0328a8b0dbe1b8c39487ad02fe14342888f071c4624e47478927153239a424382951e0105fe0328a8b0dbe1f0c29b417d89463f020aac50d0a223c1c8948e228243112c78441058cbe3be2080c42d1c1e2a2a063c5871e0d01de32c8f0880cb0194747810119e201dc06340f18cae3be203bc0651d1e060c128810503da03c46bd810119e200e40768055011601dc78180651d1e060c784864f0cba3c2c77c82dd0242027437290db13f208447ea8f0682430aec59e8eb8821f2cc477f410580ee112478140f180ca3a3c07882051b96041467881871c460654782807715363c0a082c0651d1e03c410082051b9601dc781818326b211547828189157a388a078c0651d1e060c000824f216a33c40328e8f030608a4711818723ee372a03bc0651d1e060c128807700ca3a3c0c18001040a372c0788cf1030e2b3c71140f1a16a01de078807701ca0404678818f243203c40808cf1031e388c0328e8f00ee08b478384c91dfe2c4428a8f09089e2f02080c18300024b0203bc07700ca130c74740f180ca3a3c0c189391b9603c467881950202150c78240f183060194747822902fa0074078410180ca3a3c49c8dcb032a3c14058c44f1e1101de0328e8f030600049608cf1018e00040c192c10992019474781051c4608a403b842716223c241e380b1084205fc1b6902880ef3ae408081ed1af600040c192c119e23be40878f010792048403b86db0dce18ec77a412180a2113c2df827526420ff2087c10103da35ec0008183258233c401c8487093e0312082c10103da00040c192c119e2061c6e58f090a1235ec67880390992113c0828eff162212840e883f9090a0312082c97d1d7104060c1806504a23a3a063cf05031e065449c8dca818b03cc0624065830600040328cf1018e388c0c2910f1b9503c600090a8818f01946788183018e372c0c980c9a6ae3c12043c001010d031e0328cf1000201fa032c065047a065c78281911b961cc40938183087d03163f0809e816304c42c8407b842e085477e835b1c4501ce02a8e170241014e24f8f00806f1eb459a40159cd22d8c78040019a8e3c1c0008eff006e35ec0398e8f0212043c00a80c91e0100560848cf1021e3be40298f0309460554075801509961e9c3738301100900560878ef9021233c4045805b00a63c0c251815501d6035406884851dea0f249a482d708fa181400a8743219a1d1c87386f326762a2c10f8e230306465c7344015857a0b5c1e4805b056a096400a8eb914aa13cc03d80f1043e088c734812f1c4501ee86790e7082201dc28a8dcf1272388a039c08b00b6014c78181550e5a07c410c807b0c5a014c78184a302aa03ac06a8c7b00e61ea43e884cb090a121c246848f1e024d242a382e50b0a02c42c1407380ca08f40aa80d100e501ee785807b1df2042c678810f1d1e05540298f0301a235b43d48073a1ce01ca03dc08b00b6) (ReplayFast.packedGroup 6 0xc6e582e9018a35ec01e80ef00d20204050811d80aa0472040c0731e0a3c1c213811f19e210b4040411f818a35ec0348f09218e3ae2062c0731e0e0004062842701723c0c25b90c8818b01ec77e82e9042e01cc78280071e0202440018dcb018a33c402a803b01ea0476844935e818b01ec77e82e91e0e000412e8eff00b6031478184b70932113426e40c5842e001c780809100ca000407e8c79213e1eb4029c1ed00a639e203dc07b014201ec0398f05018a10b408740c58006372c01d8f0700f63bd40398f0526be1b6c37380c51af607d431d8104818b1b6439f90e701ea01540008ef50726001c04986cd195609a415d8f0b262a0b5411282b70426200a03dc0731e0a000c6e580651e0601ec1568cf080f73c24229806900f502e67828427085202068d78efe80e73c1c67980b100e601dc0348b1100f734746bd40739e0e02c40018dcb00ca00040e88cf1007603d403a86db0dce01cc25b84dd090a12640c8407380ca000c6e58f0703a233c401d80f500ea1b64388870321ce001c7808cf31dfe129c02d809100d235ec03d8e23023208540b6879700e608cc11c8e691dfa0e848b8407b9e0e01a46bd804b012602c45e08cf31dfe001c78084a7078601940018dcb03a233c401d80f500ea1b643c284130d2e439c02d85210122000463d823700e6084c03d82171cd23bf4097928319560d8c78591350b8a00d412c86c3023a047c3fc84e880e7024c0038f01094e016c04880010f2e0b5407484c51e16089477a40698006372c0fa8014809f06ec56d4007809e000c6e5806500d235ec0e28eff018a3c0c00a80f303ea07cc7478e69201a33c458880070db201cc7118ab102e901ce097859080d3013c0588001092e012c05c83c907f605ec43d404f8006013c6bd8121007e01a424b843b010101a60398f071e0a3bfc28681210006062478180691782114c784412180e63c1c22e812080e7013c6bd8497097a01cc0278d7b0006000473c90e1041101fe6b0838e80e7013c6bd80731e0e12f42af934a80e701cc781804f1af63c14032812d00fe0804747821901fa091439587ad00d235b203fc04f1af6117403f8120825b013c6bd845d024207b403fc49711d101ce0278d7b08ba12540398f0700fe07b4474812080ff01fc2b0804f1af601cc0968b1714a504b6000804f1af635bc529807f009e35ec0398f07092a12cc04b845d04023e6c7478219079211f4090860505aa00fc38f8035057609646a18ef5056a25240c7407f809e35ec259934a80e712542af8233052a10f42d690f10c31013e0278e8f025a3c1c039804f1d1e000c6e581f5002a046c109816f02fd013e78280970006372c032814d19e2013c77f842d1516063473481f300fe056c00a418d88ba0534090817587223c1a027c45d029a04847838cf1009e0e44734404f879e000c6e581f302ea013a0a6c14d02fb0004872414d9e0a000c77f81891e0610a477f80031b960194781801501e607b40f98e692022388c1c88f0709422ac48a440878342021a096c45d0242000c6e581f503120052090cf051e02000c6e58cf100760194062817d1e05031600084b30926048426e409f9c1e01d2040c3c9191e3ffa034c42902ea3bfa00acf0301e6000c6e5803d013e01a41e381ad1e0a3c0c0018dcb007a01940ba80151e0e128c0628fc1090a33c47ff80450876323a00ac06902ea3c0c0408e8f002a0aca040c06902ea0f1c0008081009f025c0018dcb007a0194545804f090a3ffc14a854700fe39a2034c1ad1e0a3c0c07980031b9600f404c80651dfe10a425080c5090a121c7808097079205347478197052a06345b084911cd2142c2a3806919e201fc096406987920114034840107f6180400641979e063bfc2508f05085201940008f071f82134467887a51562065c711414d8942000c6e5803d085203142438f01090a03cc0328b350f561ca41228927043239a414a8f06813f3c04243849f029a027a0d6c1ad03a300042288f70835b3c0c0018dcb007a019467881ad1516013c37184870f5a3c040e28eff01e617820e2c437203d06b62138b1100c73c2484085df0baa0f1c29d85430a0a018c342407f8006372c0f9811b0db21b6c38886e703a6000c6e581f3043e08747838efd097a34dc03f419b800209520cbc1a12581005e0018dcb00ca388c10a8017090a328a00bce23002e08f402bce2300063fec59881c51dfe27c44654017842a000c6e5811900ae07d401e809100ca000463d87cd0e0a1c1c81586e70dfe1c9c41d8145090a13dc022844d07f60bfc1e08f070502005a0cac1ed03ea064e5298d7a82df1c94389816e82ff000c6e581ef1e0a05fc0c48cf0832320ec6bd418f80ca0bbc17a8ef902ae3bf20c4c3c9008a113464f417f8006372c10986c71e0627f47838a031ff23bfc2a3842d0d8905be0e9815b8a8e3fe20abc0fb22a10556711811907890526286851504ee3c12093c485090e0fec076c04b1af5033632e8ef881433ff46784081a1ca33c2029c485092e014c265401581da019454580150dbe3c1c39484a480ff3bd431d8ef880f3086c03287030e221e5c85692a105aa0e8419b837b075a3bf2039c7811cd1013e54580ed23c101069ec81be800b1c8c17d8246800702040908f030102010400281271c46000c250801380723bfa001c0031e0e))))) (q (q (q (ReplayFast.packedGroup 6 0x30343158bd700aa304c54e8bab2615015602b8053182218a4606862b17ae0f9c6098055066e01b4316925114ce11746038c15004a1a2487f89bb1012204c3e3877f272a0ee41df81f70aaa15440f786751be5015e609806d1daa305202ac0531822304c66f8c0f0d161112029c6ab0c4a01b47178c12809f08748e8403f9a664d0201ec09706e60ddc7ba88f91236117c469403b86ee00e61b9801790323d9a00ac68b05b5001e001800680273c647e285c91f45000e51e8f848003000401c80031b96001c678803b000201941e38b3120623c0c24e80131f823c12009c0630001001e0be800180263a3c00b8001000e06847fd40078002004c747801704523bfc6788007085a4b4478240078006372c000803d000e3c0477f806514121e3c3718ce701ee0412000c00100263a3c00b8427010e2c42000c00100263a3c0f680151af63c0c00b804f01f200fa027c0071e0200f477f8a090f1e1b8c00080131d1e07b400a8d7b002e000c6e5806519ce00fe8bb8cf0800300f400b8eff00263a3c0038f010006372c03280011e0640446788b11007603e404f4001807a004c74780170452001c7808eff00ca0004808824f19e206947828101032500f60098e8f002e08a4000825300263a3c00b8229007a0694009819b1d1d00f60f68eff1e0a1434783803d009e03b201eceff00263a3c00b8229000e00f499892830ad23c1428680c6807b004c74780170452000401e8eff1e0a1434783825519e210b40018dcb007607b40038f010786016c048806502ee00fc0278d7b01260804734811b1f323c0c07c83cb00ea22fc01a404f80263a3c00b8229009d00fe77f8f050a1a3c1c0f680131d1e005c114803f1af6013e7cc8014807f004c7478eff1e0a14347838007040215a42c3403d80263a3c8a080179dfe004c74780011c4600f400b85150a223c1c78281bb049a07b48bd80131d1e35ec0278014802f001c7808eff1c46005c01f8a09084e00f400086f71d7100fe0018dcb0232001c78083c3094e019400087870f161e648158465078a236c6d88f071cd23bf404a8cab262900f67118eff000e3c040018dcb00ca33c401d803f00a600f4504405380ee2c4201fccf1002e388c77f80131d1e1454783822d007e3e64588403f8006372c01d80071e023bfc2538065007e3c0c07c913100e900fe00985d31d1d00f63c5878f20561b8c05f8f32802f388c00b80771e05005e24280071e02004c7478001090e35ec025893325aa139c0f68e69002e03fc77c82cb1d71005e10d80031b96046477f80131d1e001c78080170e0a1c1c389887703a60b542a78f07045a338c2628072802f086c26480031b9604640038f011dfe129c02d80131d1e02440328f33078a14447838f05045a40346788b11007601d403c86d88027000c6e58065000200f410c80171e0601a407e8d7b00a6121473c81ed048a1c9c38380131dfe00fc0aa4013807a005c78180fd00d235ec0008053090a39e40f6804b0176004c0498579047a001c78080031b960f1c09383fd09ee48fc10480551c46356401d8f3e80ab07ac0978d611d9a010c96c4053802e01a46bd801300a6015479f4053807a005c78180fd000e3c042548219012245ac00980531c4601ec01f8dc100e500fe009801700d235ec7818eff00ae2c44214803f26b1015e0038f010786439c86780171e0603f40018dcb00ca1b4c02b8ce719e101ee00b8f0301fa001c78087a92029014e0018dcb0232005c01e8f0301fa001c78084a90432019426787a90f561c1c394816d142a0f1412383371e0a3bfc1cc9219214e3bf2009c013084e005c0348d7b007a3c0c07e8219000e3c040328001078602c4782850d0da61e2c86787290f52014c1224057807a14340a480c8807f06a47824017807a08f40018dcb00ca00fc00b842700ae388c08c807b0f9a1c1437f80810182209c7828ffd19e2070401d814509ee1512040c03d00ae388c03d80031b96046400b8427000e3c042548219012201943c488e501ea3be47bb8cf080f7145408740739e160b8c77a40579ffa33c478480571cd2015401f80071e0200f425482190122019417c822f012a000416a80e909723c2c16e80cc80af33c407a80031b9600ec02a803f000e3c0401e84a904320244032854f0bd627fc85787110dd6032c39182d504860bec77c865d244e054415d809d1af5005e01f80731e0a005c02b911f19e1015e01e82190006372c032803b01ea46c403a4017807a000c6e580651c46005c678803b01ea01d436c8ab1021d005e0398f05089208f40038f01002e35ec24c8057178101ce01f803d0432000c6e580a100764d7c8748d94807f000c0ca8dca807b001c7808f07007a129c24f8eff14063c0a01ec0731e0e00fc01e80b91e0500f601e8f0b00e63c1401f8113014100fe03d8efd042e01cc78280071e0202440018dcb007e33c401d80f505ca047201fc03d1e1601ec77e8081018a0b9401f40c59e0e016c12e8efe810303f407d80c4807f3c1c01e8f0b098a01ec77e8217000e3c0404880031b96000437c87970eae1c8c0408d7b012600fc07781ed03de02dc73482bb046603a417783071df103be10b80071e0202443cb872300ca055c56680c59df2195c7814081842e000c6e5806503ea01a40ab80f0807b01ec77e821700e63c140038f010122) (ReplayFast.packedGroup 6 0x1a9c404875b16b602b42cf80b30d3a02dc19783111b9a3b141f88cdf16ba2cbc2998b58816f009405640b396b602c48a98aca81632d6c0588b24815b2c945ad80ad016314a45a140ad96aa2d6c35388090fba392c76f40a7881a2d0a04fc539013e254a050c0031dc9027e1f2853907d62534720893c813b13ac92c40819b860dda03dc143066101ce28a829080cf225c422404b80a21702022c3231b0900ae5e0807317a9007631587fe8027073c1b340039e4e000c1f983df002613ac1f883e502ca35844cf8d39010209fc589400380da004c0338003005600840288045009625a400e86b7107a0e3c1c6832307260ddc03d401d92d23c9c74b849b106e194c7008bf106ee00741b982f1010f4f6451a402b92d2000c033808700660ffc26b802b0b560204009899f013d00ae001808700660ffc26b806700561014009899f013a366c040809f893638f4364409d8102135c1948013133e1b240698942810f305c7938d5503723a5c009899f1625000e033802b080a3c9c1f083f51ac2000c6568d5080073c9c1fa83e11ac22eac1c785bd03ca00d41a48375010e134c26c86531b8617cc1bb83730005021e0408013133e1b24009899f148a03745ee8d471d25019e043865900ce126c0258013133e1b2404e80b1014d02760098659133e019c36480d51d2e163a043c0130cb2267c03386c901aa3a5c2c780130cb2267c03386c9148a0c8c1c9849b02061b3c326802b080a25a4053856320be137c72d808726c22b841af81c901463b5a043c06d0b7e01ec04e8cef0d4620243d887d900da256c04382f309f5019e326802b080a11d423880670103027c35b406787ea0fa430186b7107a0f541c7867d0d0217e41c6402b80da004c015865b0c9a1964033802107ea01441f4804b0c06126c64186b7107a0e3c1918377019e0dcc55c8b9d05fa3b1a033c0a112d21adc79380a11d2206e419489690056019c32c8013133e158c24d86c90cf619fc6d780d51cb602b40588393148a02cc13685bf010102ce570835f0392028c7b540b180660dd2056c43907a102860158013013e3a5c32c899f027a1b2204fcf270141019e32c8013133e1b3c801849b08ea351c35b402b8026019c4cf8f271a8e00ac05b809f014311d42368471107a48b46b0838a813f3a5c4b340678026267c7938e9112d2019c67c81e3005606e4019832904c609ac1a483ff06ea135c17883b5064a0d8460f849b0d92449c2c6402b87d2012c20e802a810301b403d809d013e021c04081bf1bb1027e17986a710121f7455785cb1565027620f8c6a8103021c0368080810f25b44ad86250c5213d46184081a20a302c88c407b98d22ae42cd8b9d181628d2033c07b00263c9c13a80810cfe1a0c03383e904da0172040d24d1b4501ee5d583e70d6e158c033c6f5210200ae14b853b1f4d00761bb83731d9e33b45858c668027007403c802b002602d442a8d0f1b79004e793801d00f2019c16580b310aa079432d8d5105ee00ac26084c509a6127407380b51a1e3a5c056825312d215e42a3848500f61eec2188389072602740408f77084e004c62f93cf18c1004e62680131aa603f426687a70f32119c568860a81030e241c9857901020f942988e0d0a4201b47798dc9010e166c62f8b85189a3fd430389e4813b0d84141408187120e4c040852107120e4c779808718be3e1c6334087a79e1a9c40484610fba1efc5d39275174502063f98ef31dda253c9e787d280f73c9c0f28d51076a250c1b9837506ba0f6452e40678056131400e84d301ce01e40598e970cc20b342df8067076a1fec1ba40679e4e007403c80b310aa02d40158d0f01ce134c2628661059a02b48bc81e51d2e094c3dd843107124b3c19b85bf04f21fec301902104ce20941f2844f06c631fc051892e803b11b4015855f012e007483a8d04800700040018c5e803b0074015855f059a40f452a401d805611c4236802f003a48b46b3402ba622256435b8e91262233fc74b85670ac648fc33d867f0d0613c403c80b3015a0dd401a8dd700f619541858d050cbe196c1658ac5098e250c12d802b046a10dc21d8337084e019c0e48e0d014638ec74f8de3121e344a03dccff0ace158c278931100f202cc1ba8393015a375c7488035247e01b4341867b09be3a5c4ac82cd1c1a09bc03d85e30102021c330862d0c8a02741d892c70d4e20243d884fb18290276036859b18be027404f805713be0f5a04fc06d0b36317c04e8d910f6d027660c8c1d0b2a45a2043c64d0872131a040c0e91b860bd41b983772662198470c8e5b1246028c6f1407b80f233fc5294079906e0b3a03bc3e7035501d62d0861d04de09c474a8479006901ce5b7879b164d01a64e6840d134d0196442876880c702bc16740578dd2318a02acc1300a638dc5784053982a015c59d80551822304c036868921fe3b54407880714e61f9c7ef8063181e18bc8b983b107264d740298a9111ba2ffc985884f03ca32bc5dd4063a1fe0c8c0298a9111ba01b434e8fdd251209bc6b584f317fe0b646034057970601546088c1300da305476a8f230c123b4a02acc131706305402a88c5167501560298a9111ba01b493d8c15072643fc76a83b1102618b43bf93250c360ee460682f70c4e0b3c5eb80ad1359014e5c1805315e238dc6094053982a014c60880570c52)) (q (ReplayFast.packedGroup 6 0x488c242876d0e3a043c0458cf515ae06b447a819b06ca214a0d6c10f011201d405341a5890a1db43ad874b021e244404488df03560684436871b19ea220c03a88948343022c0478f8e833f1e840cf88e312221e840cf86270eda043c458808d011e498c44a81a11daa15dc1b288488343189c40585c711b1064e2b78556821f043c488890b03264892087c90b1222043c0c9c7ed1016064a087c91111620ddc0d289050d3a1aac0468091011e06840d6891911a243fc31188090c221db43e385930ce2498c7f288a111ea0c8c6e6810f11bd06b648883770b3e17ec32381ad0122023c79c8cc71fae00320d6c5fb12220ddc34e8091011e0c8c89a8e111e71068648881a10cca19cc86c41a1834a2414048808f0c2618b447f891106ee1a74044859f0bf6191c02585f10fb6321452f806103410696048808f1ca6245a0d0c091011e40dc9b68f38833f0244045862724c9066e67a88a083330234045884315ae220a0cbc8670f8e1d6c3a5808d0122022c04782c7065e1acc312862b0cea228c4488557236a11d444d419591220fc444a419381fe1a9a0c8c891016223420c7c51b1e690626045808f1b05033e0bd806c813f027c313920f13b9027e6f58343150e027c1a183770b622b746c68189019e362a0c4c16910f62954168416995862cac754861a81ef19fc27584ed0a69033e1a1920f0d46203c3f38bdf15d2064c40b8a18813f027c0c780cf068606445bb409f831e033c1bb83430526027c296889d1269027e0c780cf06860ddc149809f235206243fa8ad9014e24d41248b9e813f033c1a18b77019e4b2c403876510121f1c0c7834306ee0a4c31388b315b2227449a816901ee4b8c1c980a71586296c22e8b8d013e13947d0418f9712033e0ca8af7032a0d0c1498377031e033c0c490490d1a22745748afb1262189c356852d245506560ca829306ee063c1a1889d1c8224f42969152832b033c1498377031e06241a18bdf1846189c356856f13821df4614867f0c91027e1f6838d071e0e4c1888329209e027a0c4c5990311033e720834303262f7c05389bd100e1d9440485950d160ddc302829303da0d0c6f58ae90eda0e547e9838104ae1c5436a8d4909ca1c5c0674193831e0d0c149829917d1064602a868d03aa1494352418f80da1dcc1a18bef068616743538809031e0ddc149836506863b7c71b831115c62b940cc8ae6831f1d6c1a1818f118a2cba0c7c71b15dd0636203879c83130fb457c81e100fd05fe2758af903c206041e98d6082fb3ed46d084871f7d05d601985af0a6905be5bf8ba9175a2e4c483416b924636e20b2cc8112a5057e89d87bd1875056e1328dff2079055e66982cc829b01b46f44149828625ea07fc1490dd2053475681570d5603fc0de4157852e188c1f3859c829b052484786e882930ddc0ab814d029204ec07f875507ca04f20abc3eb029b052409d83350ec6204c87f87d28293053429092671e8a03fc0de813d07ca05220a6c52102aa0c8c9338f4501fe29bc0a681bd272e3d1c13783eb1b8e425c67786230d461f4c5ef82d917c505560538151a1f223143b1881317ea1a8a0a6c0ff07ca0fc40a4d09722ea3c6a09ece9b237a199a093c4ef09da010c53740a38146049c9d483eb2619049e4a8862101fe3b544aa4121926e14b45e040ff8242049c090806d0a424b9c933813b01fe14ac84b855b1f9e1f9478d81f90d0e2a7a07fc06d09d6499c97383e507b60fac07f8df9106a14f4945804d0d0e28ca090c06d0a420484933813b029e4c344a883eb0fca4ea2090c12100da0f941f5884b246628cc8c8412da1f6029a090c127024201b4290852b212e1f4c91d84df09da13bc3448a3300da04b4064813d14de010c00c8145918a029a09ecc3d1fe62f9a096c3f11035049e6ed852918ea15c41f2806c824301b4096812100da148409380c9027a31b4537826f04e22a346f0923b0a5504f609392331466212a093c06d04fa049c40d8c2f1e2230aa090c06d02421f4c1f291fa8243389c090813d0032029c03687dd0eda05142948127133a0fac42e4145984630ac2a68384827b01b4096c5711bb6049e29483e5133904869d88aa4823f43e4053411d87c21fea08dc1dd15ea22141ba8ea90c31027e04f8de0822749441d7800c821f15cc3ec4105813e150a080c59526061c6a07fc3e502bd03f63108e2881ef1a3c4f040b19cee02c2050c0a11c2103ce07992a681eb0c9c1b740f1897a075a077cf291d0d03b60958c9081d316ac6cd40d38ada067a067c21b16c903361188b048193233c03640c7a62206e2062c69b02d501d619180750bad030666881e8817f168473b861d14aa2c7474a40bb80da162c02a4085810a2ab205ccdc324f502de34b8e548167257476040b180ea06c2056c3e1151d029e5ad80a700da01545ae88af1685029e03880a707d62d52053cb5b130a2d6c03883e50ee62cba038c07116b63cf402a80ad004a17dc4c34071964a28045ad80b1016602dc5ab868b0d42203c39d80a7055601c403782a9050e201c3dc88090eb60cbc19a86730cea1a2c19b889f1686103483380b913f5029e5ad8b25140202c405b8b570d161a8440787e710121d6c1978673014e2d6c59280b1016e2d5c34586a1101e1e4c5a1840d0865029e15380a70ba102e628f84b104463f8205bcb5b0162) (q (ReplayFast.packedGroup 6 0x43e2c3853b00da2f044ce8bcf1c0a0b6415c410d82120a5c08480ff1cee019c2cf869d06461a14093881080cf04340858fdd04de167c075810f021203a4404875b21f23cf434e87b1065e0cd433a831100ce01844c185fb138614ec2c38fc709f62cda087c109102203a4404875b21f204340878e7707e223cc4528893108a03fc52b410f94de09bc6e3410d82120092085c81102130fac03683eb01d220243ad832f0cea1ec466f80ff09f6015207cc0e910121f6476a86ad188903ce1918f4706ea00cc03040eb84e20fd40d540e98d4e03fc351868b0d1a43fc66f8c368197292c5938bc7160e2ca2051c1bd0cc619bc86c409ba20229242898be08113022484f405f8112017a04ac08911c9020e044933a80ef022437d40738112032a02ec0890de5013e0448732807f1fc40e089528047167c2ee80730bfa167c02e80dd1eda00fc01183e7084e170c0058d17009e12e41f589791a0e3dd4590878f0dc601dc04988eb11c2363c2938a8a80ef17f402e8f6d084e170c01f804f097201cc1f38d071eea2c843c5902b07de0f742cf80dd0016345c074869d1a7e0424699404f8b3e17f402e80dd001601cc7b680e9007e013c22d407381d6017621b85fd0b8610ec68b8427007e17b400083371db20fac7be859f0c8e0a340df93d91e5a442c64a8d8f21561b64545403f804617f42cf869d0be232143ed829b00e610642cf85fd0be20f9c73b9251009600fc02e8ffe80e710641f3891f086e10ec2cf85fd0be20fbc53e803f1a7e04cc82a840f038e254a011c0730146167c03b85fd01d203747b680231efa03ac027c5fd0016345c2248f79009e3dd425f82e0809f03e425085fd00b6109c2e18b2107861e1c3c590cf0f321b9c81580830cee0d6404a8f2d1ece013c73a408387d617f42cf869d2512042469f88310126151c6c784630106026c0794109866e045c099813720aa38fc73a8de70436061c0b640eb8bfa167c07483e70d3a39dc02583dd0cee018429a40238bfa167c06e807700160a6c7b680e907ce109c34e83370a4203fc22d8e7707ba0fbc33b803f1a7e018408b8133026e176c71f8e7500463dd2051c5fd00e618b434e85ed16e203fc73b83eb0cee0da41c983b1258d01ce2cf85fd07ce1a7464287db16e203fc73b925107de19dc0308ffe806f0d144a980a31ef9003e66681568013429c91640059ee203548cd8f6d107e3dc40868f7909420424750810b1e9203ac68e818300e63df42148a11006e067471f8511001e08540048004806f3a846c78de72626255c01b86ee80e702247b88183021a3de4250805b02123a840858f4901d634746c781a9036a38fc6f3821500e63e04989810f2422255c1db83370dca3d9c3cb8d2105ba3e12039c21500e5043e0c18d1d036a363c95b82851bcd038662a8a2f05122bfa05bc309071d024613e833c811f0de4046407f83c2006457c82c50b42012c03f408d82b209440b2816a811711a49be8c5e811324440448809011502260448911011743fc351868d11d902260c8808b011212143b68cf509ee1d6c3ee832f0ce606542db819a8113022c3b68cf51222064440387b9101e1f9c3e3875b021e1814044808d012222440478867066a0cbc38d813b0ce619d4188887d1c8222640cd85a103560fdc1378c9b0d0a4a244828e391156156444d926701c20fac2df861f0a42223c83380b703ee1b42047c74b0341022e0c98163122206443a5808b011e06240d588ff12e621ca0c4c75b0e96043c13d8051066a04ec665819f07c6062405e87390a6906262df8188833f21d40d088d08327058c0c8819307e209d20c9c193092e02440478ec28327022c0478d7082c722c40c888130efe1d6c087808902c62bd440a810f011225644588199066a0cbc09d8311071e0e246c48393077608f493c80c082c7043c3ad8191122206644038fdf0112064c1b2883500a20cbc33983110cd20e3c1c481e50726321c316866d1232058c46a4193821e1d6c0c881990f8e0cbc33a8193119a39044884193811a0244468819311e90666197831107e2065e05885d683231db40878911011206640c888c719ea22544ac819711be09f41f38849017622e20cbc19111b21f1c3ad8911011a024419785b50cea1acc2ab41918332065c3e3871d011a0244045808f244606440cf81a515ae213405a93210cb6360a0d2c10f011225643b6875b0fba0cbc725819a833f024404687c724461db438e810f0116232467a8ad711220d944234191812202343e39223032e1db40cf85b1021e232467a8190833f024404687c724461c74045827d033e2b5c426419f9756043a0cbc19f034a06b4048808d0f8e488c3b6874b1162022c04782c305fa216442f8cf50006065a0d2c74b1162022c04781a510d9067e3a588b10116067c0dc886d263a216a0dcc19f0e96022c0478973035b21ac048808d0f8e488c438876d0e3a043c0458cf515ae219c1be8840834b288442d419f8f8e1db4458808d0122023c46f88d1244623d4001891924c622820ccc8130efe067c0d28199012202343e392230eda1d6c3a5871d1162022c0d088710e3633d456b833510ca219c6f788408333024404687c7034a488c242876d0332043c48881ab106a23d41b2819a83331db43ad871d021e06b438d8cf50332221c723887c835b0694048808d0f8e) (ReplayFast.packedGroup 6 0x19c14f84ff06e20c0c33c85c12316380c167865f0ad200340b990cb090a1bdc29d87f3031500ae2c3802d01ae042c00585e90f5e038c11c823701ca008c0158037053e00e41818b1b1b7900de2f487af0b3e012c0308a5316621a74167829d0a2d00ae2c3802d01ae002c2f487af004615e4015859f00960184343869d1032319c82b8191105500ae01680e501ae00ac2118783006232ba015c5e9005a13fc33082f701ca317c3d7800b01c60a7c2c38239046e08cc06880230af2340c1b98371060619e42b485c102e6432c37b8e1f005500b6011800b0bd21ebc83285871dd6163c7cc80e709821314935810b053e00b433f8679150a481c1b8803a805b17a47cc858f098a198400580e70b0e3bac08584bd0b82442c24d815517420882011ceeb1a8e010401192c1005a0de42f481e7006d00b6340867d0e19008e02085871a8e17a434085c10096002c011802d1ee200f41968237235e252c7cc83e3021626340c4403d83924efc0e0402d995e04ac0988e188047008c33b837280473dc42f486810096042c1b9834b12960f8c0c7400b807a17a40118eeb0b0e0104005802d008a015c22c84c502160de46818c5f01fe3a847538f7d0b66041202bc0230b0e00f42f487af1dd61a04191832b0b820ddc0048a550086208c1f1808e8017008c775800a807b008c7758041007a002e02b8681065632bc00540578bd21ebc13f84591f321304262926b152901061168d470b0e3bac0858252807b008c2c3803d1dd632bc19584f303ca09fc542403d8bd2008c01680450b0e000c01e80db0081011666285f3098a1162020c0230b0e000c6a382ff0bd20274016803d01e2131461a86610ad23ddc0f280410d0219e46b2840b03560fdc29d87f3129e3bca020c1e50bd21704025804307c6404c0c7853b03964a0c1ab834f01e500f62c3809d1a0e36f2016c5e90982163c22c80d70cfa0cac6578e672101008e2f4808b0046002c0168e670cfa1a7401e83c72062039c4a1403d86e60ddc95585f30c8a3a0c0028086805b022c01185e9007a00b402083e314c9010699a85e9009617041c68d61008604dc8dd402d807a0ddc2f480232102022c02585c10d6e1ebc8538a4516323dc40168041076a240442b90c90cc101068538080805b2914853802d00620f8c08e92e909ba1984012808f1a6e063a01ec0230bd2022c2e0832324f601041f183cb226a46dc1a880250a76404c628883f007901061d583231e8e17a402585c100860e3c0ee8137025e04a441280411ee205940ac80ff0382079c7be4041861a4d3470182ce807b094401b400b8bd21ebc00582a106462a52005c5e900961ebc005929b07120dd41e3835c801717a42e0800b00961ebc7a383230d3a03ac9448dc702e235ac82a8137026609f41c590b11c8a0232011c5e90116012c2e087af07ba00f41ba8efb210e42c4011403d8bd2022c02587af007a3a44063403d820e17a404580d508360f741f583e7084e170402586b705763d1408680dd166210ec01e869d01d6008c0ae804508d2023c1a781c3030601544c88057082d00f61bb8373007a33246b08e830081037606e837706e611a47c0410da43211442f980dd0caa0ddc1b98086820f022c2f483dd0096041a06ac5e901160f7402580d5020f21e46578d61264d03562f4808b07ba0f9c02586b70f5e041c06a90a7148a109473c8857076a020606b86af1ac2020206ac08b0bd2012c35b87af1e8e32bc06a81e50ad503567a3808b020e0ea41d584db195e0c8c2f485c1021a28ec342813715460354330410d8bd2022c1f583e700aa3d1402b8f4707520eac26d8323084e012c35b82bb06c604341868e831cda19540ac84c7086e10ec0be818a821b163470341078bd20f74025837481ab4d34086408b9c16022c32a85bd0599022e33f86b70ac63d1404580e507261a04955859f0bd2035484084b507ce32bc33082f7154607741f5805500ae041c2308a89024d041e2b88f4518be11a40b78ff50772064c3bc8fdf0a95035606a84c70cbe135426980250b7a39e4169408b8d024aac2cf86790cfe1adc2f487af0a824bac2b180811a0a19840458dc3020e16f4169408b86ee022a040c541255603441d5808101170a94045419397fa188c63841918eb6047a0c7c53b1849062614b8650830f38147588d9f242239620b6c6911e4216ea0b5ce771639059637b8253007d058e00180a10d6e11ac13f858882b335f46fd81b7071d055e1868dbe824f39f44cc41198c46318a086c119021a19341bc81271c0d015e07f83d700ae38c45f64127a60a0c8c056817713ce0f9c6fd86f70a7614640e1410d821a04661f88e06821b04340a2811781d220243ad90f9177904364ec8c4300aa050c19a87610f6a034a085c27d031d04262d08e95236a2de493640eb80ce167c34e83230d0a03ac0858f47024e2a32075c10910220434033859f0d3a0c8c34284df021203a440487b101d63d1c09380610bf601b429d9259161a00942c3810f022e13ec7e3930b0231049e13783248233273c5448c04822f161c036827d02ba0c8c34284df06f603a440387b910121f1c19b868d022e3114093851d1c0a154c08c821b124a07340c1935d02da1d441c98705256a1c4c8b8411784fa045c093c0bb04e5045e34683230d0a03a44038fdf20ae0e4c1c581371061)))) (q (q (ReplayFast.packedGroup 6 0xd3204dc6a90165014e0298e9d13a502560a1902281173d1c93d80b91956338201dc37719be021404a808b00ce01045848bab0d4200ec0084095810a168404581ab05be300c8da408b810a022c2df8a6e8117022c66f8376811702141bb83f112820dcc0164085813e2bfc78d915280b3016457f407d95764d9c51c40778022337c016c5a10c3232f42d083cd005a0bd403b83eb175639dc3208655245a022c04282311fae110c0588387030202f404a93d900fa3a9a04ad31313d9022e2b28cf7075e46041b68179103d00b65d5802c810b15848da4077a64a168430f80670ca600e2039d22d0462159202fc07b059d01763549216809f01ec1684011988a013c02f8c4300220ddc1a68c3c809f310c04f80119886013c6f58011009e310c02f8971019e013c008805d0562310c7918b8e80bb0044027862505761814621805f01f200640678b4c809f013c04d80a6809f2a9400886050016013a02dc163016a20dc990404f8646310c07488071fbe00447ed8689009e28cc623404f987a004462186a900be0a6403680fc8023310c07488130efe201c7ef880f0fce20243b683370d12017c0f6805b010a01cc530886f149e312c8898ed3275a086416e80fb0962013c02e87370e26004413081d3115901ce62180e9010a017c03b834d1bd601ca03bc08500b6310c07488130efe01da042c05b00be006402f805b18860d345528deb187901de5c88b4f15521dd4514407390121d6c87c8b4c80b7025461e805f00e60254621829900b601dc042808b1721021605a83e5018e1f2c05f8543016a031c3e580bf07ca4c2403389ef1a860b3c30180850cae32fa045c05f061e2d3a03bd30901220fcc1ef807680b70254045809d00b6310204ec1451885022e6218b750c4e46a407c4073971a025462180e910121d6c3ee80731c42017c47b8091189101ce04d8095188603a440486a9187a01cc02d808b17c901ce59685491671016e0ba8c430d1204d493d404f872e4ce41c1867306420c7c0e98719215e1f5402780730c6e016c2e8409b82a2310a04acc4301d2202402f808d81060642045c5491811020e723800a80ef02d46b0816300f1017e5c689d11886017c7a28c4101d220246f28be3188a01dc03680bb01fa019c1f38c3c80ef274462080e9101237945f183f1211e30f202fcc4518862744045805f00ce420c03b86a10a52308a03bc9d11886022c04185b100be019c4048807102622343ad87b90efe029c38d832f03322bec3398675154a308c03b852913f6419c51386b926cd020e61e80e910121f7466f9053187d017e4e883eb188a020c074888d014e0f9402f408b80aa13d4611408380b20a4c57e4077987e03ac61e405f906a0c8c93d838f0756030202cc337052601645cb402f8b5e00bc1948045024637fa02cc3370526316c02f839d066e0ddc34786a307624f3c40388130eca1dfc1dc82dd09620e743029319043203ec31b87770faa01dc0418059067d017e19b82930d1e1a8c409877f100e1d9440787e7073a0ec431993cf11f6274c98c83b9048208fc02f8707145e0a248ec833f0ce60c741e285d081130524579408789d60602040c39d0ece1dec4159045209e03141dc8d271ed20b9c07d8581011100f6348803d05120c4c1ce887f14923a2c04d80df068218d43198185024a025203dc0a9015e49ec1918dc3071e353c0ee888480cf01ec5e3802500f62f1c033806d07e23602033cbcd00ce02045a980e910121f645e5862514e9020603d8bc700ce002c6c5407181d220243ad90f900e101ee0338bcd16a603a4405807b0ffe18845e5407b930a2f32033c067178e2f3404f8067179a2d4c074880b00f62f3c04087ff178e189c0408bcd01d2204c4d28b6d17620454053832300062f0416c8bc281032f344c28bc680f72f34033807b0102022c3258086807700ec404408b811a027405a87cb018e02fc04540c786164c82045c0b522be2f340908543277a11d404540bf829e1d0204ecbcd14fe2314065408d90f2021e0488a748103021c0408bcd06ca150c090808b86f22c02040c087179a019c5e38081053201ec07488090eb6022c2a18353027604b2045cbc7011a2f32043cbcd00ce2f1c040829900f6021c045808d94ee097c53c408b829e092c9848add01164f74221881d15d5022e0a7930915ba148c0a9887b0dc1021e0408bcd00ce2f1c14c807b0c0a21e40bf8587133a08ec53a824b24f605d42218dc3131e12ac7a18efb1f9a127478f937d0e9102065e6806701d2202c5e38b5300da1ffc3138bb080f737ac5e34067979a2d4c074880910161d6c03d8025066a02046c0806681032f3407488090eb643e40128081000601c2040c9a5179a03a44048a1110261dfc3e38bc318ea2db488a8bc1133a07bc6ae407b94ea2f3407488090eb6047c2f48e77179a03a4404875b065e0c4419a813b004a06640848003052e043a033c01d176101860f0896e80af15d403d40178bd21ebc00b80bf0361012e074880900da1f6435880a2808b0ca41c740418a5e015201ecbe10d62040201dc28b00a900e6002898c806f0ebc016c00d236900ae015800b02a900ae015811917d900ae5d0800b1be2029a00bc00b06e60ddc2f483af002d008e2c3800b0bd21ebc01680e3047208dc119822d01ca034406b80230576042c015837701fe) (q (ReplayFast.packedGroup 6 0x416030807901ba02240828107a2ea040203cc10501120404030800301be45d2030c061016a041c00185870d6e01e2083c061010f021c05d40d783be0042043c0a7061e016a030c089020a0404310808700c202ec061809d00b602065649051002201cc56481ed0626035c053876b047a1e540404061810e022408281010c42016c039805d00c20382043c0890186021c0828101011228ac05340878646021c00880eb09ca3fcc04e410587e205ec015400180023642080c00118b1023e000808e807f000401f40ff8002254a07ec00102bd01a6000806881f7000462f40f980022712079c001067103c60008c5281d7000423440e98002352a073c0011709038e000924e81c300044e440df8002492206ec0011741036e00088d281af000448640d58002244a067c001168d030e0008c2c817700045ce40b180022bb2051c00116fd02760008bec813700044db408d80022762044c00118c502160008ade80ff000451a407d800228fa03ac001156901ce0008b0280e300045d6406f80022ff2035c0011875016e0008c6680b30004610405380022cca025c001133501060008988807700045024039800227a201bc001143500b60008a0c803b3e6c008400f89d60042006c6431a61001605a88c30caa1c2a000c155009600040028e471cee01fa000c00d001e000400e804b06e609d402d8037005a1a042d48618805b0e241518abf08a63b62000c01d00963ea402d80b10001003e00e805b0162003c000c37301c2000200ec0e910121f1c002804b001a00e407488090f8e012c191800d000a0e3c1c481cd03ba07841c98011003a18b430d802d15d500e67a3832306ca01ec1c7801110520b3c0e681dd1a0a1904643861b005b0fb422e922300a9003600281ed00b6012c01b80b100ce0034301808501d20c8c7a3880f0e7600b415d836500f649ec16782f705520aac037806b0c0a0afc6368f43227a3692016c02d009600ec2d785ad000a003404280e910121f1c7a383230162186c1c7845d039a0784008809d18da009c01c403b809600b430c4039a3221552016c0050096003404282751e8e0c8c02d8603016218b432080b9003a0e4c9da903518da3bc200ec0e910261dfc05883b100fa2e8a006c025000b012c002801d1cee003441a802d00ea005a016c071003a0014006804b1cee17a41f58109028a001400e804b1cee0fac00685e90212045a006c01d07ce019c025801d07e2016c60d88090f6216840068054803b02c447880b118b6012c00e800524f60e4c07488130efe02c41d8862d1a86353417b83b9172d00760588058801b10240918010800b003400280b100b63aec60d8e3712122024044875b00a500360028275106a0f9407488090eb6016c30180b1009643e4006800318da161c778400d87be0f940338d0916be3b8c2068b44800b03a4404875b023e00e407488091026202c3ad877f065e19bc01d800500da0074036883520fe012c01b84fd26ce0e4c00680c32369003621391be800b00ec41a907f005a03a4404875b066a04ec0258e7700b60fac0338b7b008229b4275805124ce373c0f39183001a11dc1a88363000a370a020c03b106a41fc72f804a8077121400183e70022019c1f880bb13b601b4051804101d202344e3402d86e6012c02d809b007618040168940807300e41f383f114e20154544896a807320d401c80730096109c8da80c3264a0e4c31683b1156d01ce5ed88348073016c0258c1b10121d6c19a813b1e8241fc2d08e7707d6019c01d8b7b019e29b4275805124ce373c37081e7001a4c9423b807306a246dc22180058072001453d40cfa0fe397a04ec01100da31b42a98d5d1801016e66f804b82aa0274025805b0016033c9cb800b01d220243d883e70006019c008852f25e2050c90240cf80b6033c1f88054819f016c00593970095027602d815500160062025c05b0096033c051404b81d2202402d80d501ae06ac83f804b25ea028c4b2809d0ae1035e074880901ae03e43ec80030fd1035e062805a81ab03a4404800b00561fa43ec80c587e201b204ec5bf1a52078c2758e111a7236f47cc84c50afd02364038fdf10121f1c046809c80b7016c0588c5a80b702c402d8c56811b15ec36586070af9016e02d808d06ee0c8c05889d321fe20246f28be7184e000c0088eaf05b10236058805b13a643fc409877f10121db43ad80a70d822e5a02dc155011a03141bb832300b503160aa813d0162316c87f880918d60ddc19187d900da021c8c8408d8032055201bc08d01d220243d8895f006e015420a8a22806f00dc06280eb018a02344af803701d220243ad8335027e0fac033832f062e19a433a86731462288c07488070f72203c3f383370a52103483385cd0ba2147c173828f0e121c02046c0e910121d6c0588a2f10c6023408f80cb80fe0062046c0b1145e03a4046880881370f9c01d4037941600dc1bb80c50bd200ec00b83e7146e27d41aa8112806f0ddc06285a1006e00ec1f38a3713da257c04d8a18806f03141bb803b058a0f9c01b40c5816228ba05ec421203e4712045cf4719be02e40458af51a1202ce237864109a6131a058c0e919962022057c4430bcd02a62b18010813f2184008409d900e1ee47ef88090f8e15f42bd809d05d241c204ec4e5068e419c0c686ca806f39dc01b807f80fe) (ReplayFast.packedGroup 6 0x30c02a80090202188404486b3002222d407f808d016a031c3e581470009004626b80090202188404486b10022069c07d877b0bfe18fc05d805b136a444a008c31509c219ac454400589ae00149de83e91a863552004c27d00aa00bc01680890c4a01d406180230bd2035402d808d0176029c056839702c202540048010805f00b40448625000201d2016c3e70a760a5c1f080bd005e00b466f803181f6013c061402f807e46d2016c06304163e92010c00916f2496200bc02d006900060008cfb0042005c08080890c4200540468d4100a90056082800180024cd400b802124f62b0c4fb8389071a1904341867d065600549ed803d044e08bc017806515ea2304018403d93ee190499a84431a0a00f41674015802e040466f80fb0b2a000493d801507120cac4fb862d00422b0c99a80450906011a022c13b0cfa0c44341845d00060134199802d0eb201ac0319276807b0e24195838d158603440528b51005a358200bc017000249ea013c03f2389007e03a8007820218a400340198c4e18ac311810100ea2224044400d804221e4065800b801a002c0808079007a1ab4742400d801a01540248078801b0f9401e80210032082c0069081016600f4031820b07ca008443c8019004e007c2d780450c32076408d8bf101de193405580bf142d009e1ef8879004d00360108cdf0031002e03680210032017c064800d07a60034005804502964e7a03cc02100e9012601e856d0d5a0124039ce85020101260108879019500f6006887900420064039803d0092010c2628ce480e7008400c800b008a0f4c6b0803508b20072005c00b005a010a038c09311010086010800d00020e32010c021013a020c08086270042017c000927b00b901ae031806b01fa1d3a024c00d00910086000860d271e21e403880b510ae01cc0b186b701420cac3c080211ab632dc62e407390f202d442b827d1506126c07281d909ae083462e8ad30c79017602d805d00e501c6000860d00f1019e270850080cb1fec2fa406381c6016a02fc56f013900460e6801080a300fc024404f881a019a008c565002101262b38010808715a4008403f88ea004201ec477002100de0ed8010805f078c008402d88f20042006c1e10021002e2788010801313cc00840038006031406e400381ba037c00181010d66001e2dc80a6800300040828001000e002c66f80fb00123d1c1d58323071e065c0e681010b2a0034167830d1a0a110c30d845d08ee004407080eb0aaa33643e4400d8002001c005800906460e3c1d483ab1e8e01ec75f88e90596012400681e5016e2d9c575826302ce19349ec807e801b0004003800b00123d1c03d8ebf0646065c1d483ab17ed002600080070016429c5228009001a00b41b2934902d100b69048ebe801b000485380070016215c16889430d020e1c30e8861002e06ca005ccdf01f6000c1f2800b01e2022c0b48097002e04042ca809101be4092003c001000e0f94016800b011605a404b8017012200bc73d400b861a4a1a003c0070646065c01d8100800f337c35880fb002e040431380a300de00dc01e80b080030004003800b0bd239dc084400b801a0404005803b8c4e0272006c6a900b5002e0808cdf01f616540369024800f0004044800b0202027450f80548003000c0038001010631749909309019a197c01d4001800200340059309000633443fd815b00a200d2006c0010112002c08085970c42000c00886ad00da0e4c16682d105ee026402a84e3001a00fc1888ff50dae01c434a8084807f0c2c4a1400d80da0e4c191838f0d6a3fd40e687210096039c0fe400180020f9c984800d02ae120c1d580af0171003600083e726122bd4003800d0d0619f43408323065603b430c8d4f148a230417a91e300630dcc01f400d87ce000c6c480c1071d000600180070576000408085e900160f848da8cbd1cee05ac992808f00860cdc73281771932125c14b853b01d6061a000c003002200340448cdf01f6165402a85b70fc61ed400080d2805b055c0458482801b181400180df01121aac0058079020218843ff90470f6601540008dfc800f08ac00389010456001c186800d05ee0e4c9a3802d06463d1c2218d43071e013c30d81dd14a900b60418101011233ec030862100da3fd405d400d85da001e115802d00c600b4003822b0202460407493211a9a350c09e80610299001e11580070106017a003c5e9000e08ac03e811104aa094c0d781a304fa4c143c6802507660ebc18c8745195e0bc49928351040200c428d8139004617c421280eb26fa03ea003c22b000e00b403e85e9045600b400680639afa0eca006c0d9001a08ac0169305040e0ecc696806100c6019444e8adc81b300b411583b3264235f2006c02d001a018e11583b300c635f2006c06d020208ac01683af040e0ecc696831901b235f48ba808900ca27ac006407da3021982016c22b005a017e03e8252805b00b4115805f04aa01f608182ce80bf4c1456990a700be020c044806100da041a01dc09102c64ef2016c0830075001e115811104a6001c041802d0077215c1668063040247b2016c22b0222094c0038083260a1e3426d8e011ade0fe430d8060800f001c115823d07660bc432c93d9005a01f43c8803a800f08ac0888253260a1e341d9831905e24c8416690f7218e115c220800701f5))) (q (ReplayFast.packedGroup 5 0xfc40024009800e05ec00240078012040401d8005000e000402d80bb0202029c06183970019001e03a801d0016001a006c8030806073441680208013003c03a8009001a1ab400c400f800202ec007805b072e029a007c001001a003c02d80c302c2029a007c0090119003602d8009000a003400a801a801b016c053803d001203a400181010c62001400781cd0b461dc441786b520ae18842bc800d0111002600880050012004c32085e6801300141f2801115ea02f4004820b00c6337c3018faa8023016c05d80050112018400580a7114e01d2004c0110016007c043809d002e016c3598009018600440058005010202ea00bc09d00120404313805c8013004400f8005080a018407b80090d3a47142d3863f127e17bc73d85ff0cb621ec1694009800a004400f8061018610140188a4707da02ec00480330b5e350c32686550ca61904321861d059e01c42fa917b006e4ccc45b809e8013040401d800500221664011805b013a0e5c43490510a9600842bc80d7002e0022011c0110016029a00fc0110016007a010c69320ae15e42bd809e802302ec00e80010022000c0808021013600940204021803a00440018021000203a4080802300de00963138df08047045468d809c8043007400080e90022000c08080530c4e37a200ec05b003701d43548019800601ca008c011000a0f9435486ad19f6009c07c40118022000c0808e8500e9004600c8010801f0014007809f008615e401f86bf0c42022200cc003003203ec0808df10c42337c0444019800203a400283e5000603cc0278069019e00145c483970b86040408a882f0d6a152c31085790112018c0064013801e00fc6de800d807e002600780a8800b0024002800d014d0016002805500ae0232004c00500da37c2002c009000a18ac03a4005800a0272004c0050012004c044813d0c46036c011802b003a3cd2009c01100261acc18a832f0ec21ed406180550286019a009c009000a006c00c80a30026012a00dc01b00524c1432a8aea8033001400c809b0072189c08085a119be05b407d40198012001404e8013800a189c08085e9004a008403b8b7906f20dcc06b80f4801300040538055000a0274313862302020224009801901190016016802f000a0024080862101121acc18a803500b22e545da925b007204ec0a080b5018e03fc3e58740806b002408086210112011401a8cdf01f50116017803d872e02ea01ac691005a00bc00481010c42022401a803d10d2415a01ec1cd0af202ec028830f039e023201ac803005f00240808629002201d2016c009020218a403a4005801204043148075000a004600080a6800b) (q (ReplayFast.packedGroup 1 0x20ac05383971c4a073401040038176016c03a8003000e18ac04e40038d5201d400480030d6a1dfc400874d00fe20cc17e9115059207d40464007800e) (ReplayFast.packedGroup 0 0x176030c00180010322000c02d8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36731 : (runProg 6 (evenMask 217) (s36731,get4 s36731 0) p36731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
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
  intro h18 h26 h28 h30 h48 h52 h64 h84 h85 h90 h98 h107 h120 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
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
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s36731 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3840,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z680,(R (R (R Z5108 u48 48) u84 84) u112 112),Z680,Z680⟩,⟨(R u98 Z1763 98),(R Z5755 u107 107),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R u120 Z2704 120),(R Z7165 u52 52),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z189,Z4322,Z189,Z189⟩,⟨Z919,Z5258,Z919,Z919⟩,⟨Z1922,Z6713,Z1922,Z1922⟩,⟨(R u121 Z2962 121),(R Z7393 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4652 u48 48) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1196,(R (R Z5490 u48 48) u112 112),Z1196,Z1196⟩,⟨(R (R Z2161 u34 34) u58 58),(R (R Z6827 u52 52) u85 85),(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨Z3415,(R Z7591 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z545 u107 107),Z4967,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1470 u30 30),(R (R Z5607 u96 96) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2418,(R Z6975 u85 85),Z2418,Z2418⟩,⟨Z3620,(R (R Z7766 u28 28) u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z722 7),(R (R Z5156 u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1815 u107 107),(R (R Z5788 u124 124) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2777 62),(R Z7211 u18 18),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z270,Z4399,Z270,Z270⟩,⟨(R Z967 u84 84),(R (R Z5283 u107 107) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),Z6735,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7451 u28 28) u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4744 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1254 57),(R Z5523 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2242,Z6865,Z2242,Z2242⟩,⟨Z3458,(R Z7632 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z577,Z4992,Z577,Z577⟩,⟨Z1564,(R Z5638 u96 96),Z1564,Z1564⟩,⟨(R u121 Z2538 121),(R Z7032 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3672,Z7822,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4055,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z770,Z5208,Z770,Z770⟩,⟨Z1851,(R (R Z5819 u48 48) u112 112),Z1851,Z1851⟩,⟨(R u120 Z2854 120),Z7261,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4498,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1086,(R Z5308 u124 124),Z1086,Z1086⟩,⟨(R u71 Z2021 71),Z6757,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3235 u64 64),(R (R (R Z7502 u18 18) u28 28) u85 85),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u26 Z456 26),Z4864,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1363 u28 28),(R Z5550 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2292 u107 107) u124 124),(R Z6889 u85 85),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3519,(R Z7684 u85 85),Z3519,Z3519⟩⟩,⟨⟨Z593,Z5017,Z593,Z593⟩,⟨Z1659,(R (R (R Z5673 u48 48) u107 107) u112 112),Z1659,Z1659⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7080 u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3725,Z7845,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z828 1),(R Z5239 u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1883,(R (R (R Z5846 u48 48) u112 112) u127 127),Z1883,Z1883⟩,⟨(R u120 (R Z2927 u118 118) 120),Z7300,(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4584 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R (R Z5447 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),(R Z6791 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3357,(R Z7548 u18 18),Z3357,Z3357⟩⟩,⟨⟨Z493,(R (R Z4920 u84 84) u127 127),Z493,Z493⟩,⟨Z1385,(R Z5579 u124 124),Z1385,Z1385⟩,⟨Z2339,Z6928,Z2339,Z2339⟩,⟨Z3569,(R Z7735 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z635,Z5047,Z635,Z635⟩,⟨(R u98 Z1744 98),(R (R Z5724 u107 107) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2648,(R Z7132 u28 28),Z2648,Z2648⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R (R Z5118 u84 84) u96 96) u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1770,Z5764,Z1770,Z1770⟩,⟨Z2723,(R Z7170 u52 52),Z2723,Z2723⟩⟩,⟨⟨Z194,(R Z4366 u127 127),Z194,Z194⟩,⟨Z926,Z5262,Z926,Z926⟩,⟨Z1933,Z6718,Z1933,Z1933⟩,⟨(R u57 Z3019 57),(R Z7404 u18 18),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4658 u48 48) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1207 u56 56),(R Z5502 u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u98 Z2177 98),(R Z6837 u52 52),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3427,(R (R Z7595 u28 28) u52 52),Z3427,Z3427⟩⟩,⟨⟨Z550,(R Z4977 u124 124),Z550,Z550⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6990 u52 52),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3645,(R Z7780 u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z736 71),(R Z5168 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1823,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1823,Z1823⟩,⟨(R u62 Z2790 62),(R Z7225 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z287,(R Z4418 u127 127),Z287,Z287⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5288,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1992 7),Z6742,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7472 u52 52),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4772,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z5531 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2250,(R Z6872 u52 52),Z2250,Z2250⟩,⟨Z3472,(R (R Z7648 u28 28) u85 85),Z3472,Z3472⟩⟩,⟨⟨Z581,(R Z5001 u127 127),Z581,Z581⟩,⟨Z1590,(R (R Z5648 u96 96) u124 124),Z1590,Z1590⟩,⟨(R u121 Z2547 121),Z7046,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3691,Z7829,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4083,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z785,(R Z5222 u96 96),Z785,Z785⟩,⟨(R u98 Z1855 98),Z5824,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2863,Z7273,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z316 7),Z4523,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z5422 u107 107),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨Z2030,(R Z6762 u52 52),Z2030,Z2030⟩,⟨Z3321,(R Z7515 u18 18),Z3321,Z3321⟩⟩,⟨⟨Z470,(R (R Z4874 u107 107) u124 124),Z470,Z470⟩,⟨Z1369,(R (R Z5558 u107 107) u127 127),Z1369,Z1369⟩,⟨Z2296,Z6894,Z2296,Z2296⟩,⟨Z3525,(R (R Z7695 u28 28) u52 52),Z3525,Z3525⟩⟩,⟨⟨Z597,(R Z5023 u107 107),Z597,Z597⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5688 u48 48) u112 112),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2632,(R (R Z7093 u18 18) u52 52),Z2632,Z2632⟩,⟨Z3737,Z7850,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z156,Z4206,Z156,Z156⟩,⟨(R u65 Z851 65),(R (R Z5245 u96 96) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,(R Z5858 u124 124),Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R Z7322 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4614 u107 107) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),(R (R Z5457 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),(R Z6799 u18 18),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3375,(R (R Z7559 u18 18) u52 52),Z3375,Z3375⟩⟩,⟨⟨Z503,(R Z4928 u107 107),Z503,Z503⟩,⟨Z1389,(R (R Z5586 u124 124) u127 127),Z1389,Z1389⟩,⟨(R (R Z2346 u110 110) u125 125),Z6939,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3579,(R Z7749 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z647,(R (R Z5056 u124 124) u127 127),Z647,Z647⟩,⟨(R u98 Z1751 98),(R (R Z5733 u48 48) u112 112),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2656,(R Z7136 u28 28),Z2656,Z2656⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z705,(R (R (R Z5131 u48 48) u84 84) u112 112),Z705,Z705⟩,⟨Z1787,(R (R Z5770 u48 48) u112 112),Z1787,Z1787⟩,⟨Z2744,Z7181,Z2744,Z2744⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4379,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z940,(R (R Z5270 u48 48) u112 112),Z940,Z940⟩,⟨(R Z1949 u34 34),Z6725,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u57 Z3029 57),Z7416,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4667 u48 48) u112 112) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,(R Z5511 u96 96),Z1235,Z1235⟩,⟨Z2198,(R Z6843 u28 28),Z2198,Z2198⟩,⟨Z3441,Z7614,Z3441,Z3441⟩⟩,⟨⟨Z557,(R Z4981 u96 96),Z557,Z557⟩,⟨(R (R Z1499 u85 85) u125 125),(R Z5628 u96 96),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7000 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3653,(R Z7789 u52 52),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3895,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z745 71),(R (R (R Z5173 u48 48) u84 84) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z5803 u107 107),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨Z2839,Z7243,Z2839,Z2839⟩⟩,⟨⟨Z291,(R (R (R Z4443 u48 48) u96 96) u112 112),Z291,Z291⟩,⟨Z1032,(R (R Z5293 u48 48) u112 112),Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z6746 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z3181 62),Z7483,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4806 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5538,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2257,(R Z6879 u52 52),Z2257,Z2257⟩,⟨Z3501,(R (R Z7658 u52 52) u85 85),Z3501,Z3501⟩⟩,⟨⟨Z585,Z5006,Z585,Z585⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5656 u48 48) u112 112),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2560,Z7061,Z2560,Z2560⟩,⟨Z3708,(R Z7835 u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4096 u48 48) u112 112),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z5228 u48 48) u112 112),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R u98 Z1859 98),(R Z5834 u127 127),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u120 Z2911 120),(R Z7281 u52 52),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4531,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),(R Z5429 u124 124),(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6780,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3333,(R (R Z7524 u18 18) u28 28),Z3333,Z3333⟩⟩,⟨⟨Z481,(R (R Z4885 u48 48) u112 112),Z481,Z481⟩,⟨Z1374,(R Z5564 u124 124),Z1374,Z1374⟩,⟨Z2316,Z6898,Z2316,Z2316⟩,⟨Z3545,(R Z7716 u52 52),Z3545,Z3545⟩⟩,⟨⟨Z620,(R (R Z5029 u48 48) u112 112),Z620,Z620⟩,⟨(R u65 Z1700 65),(R Z5700 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2637 u52 52),(R Z7105 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3753⟩⟩,⟨⟨⟨Z161,Z4223,Z161,Z161⟩,⟨Z909,(R Z5249 u107 107),Z909,Z909⟩,⟨Z1902,(R (R Z5871 u124 124) u127 127),Z1902,Z1902⟩,⟨(R u57 Z2945 57),(R Z7358 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4623 u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R (R Z5466 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z6808 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,(R (R Z7564 u18 18) u52 52),Z3382,Z3382⟩⟩,⟨⟨Z517,(R Z4935 u124 124),Z517,Z517⟩,⟨Z1393,(R Z5598 u96 96),Z1393,Z1393⟩,⟨(R u62 Z2358 62),(R (R Z6947 u18 18) u85 85),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3596,(R Z7755 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z654,(R Z5088 u84 84),Z654,Z654⟩,⟨(R u98 Z1755 98),(R Z5741 u124 124),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2661,Z7153,Z2661,Z2661⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z714 7),(R (R (R Z5141 u48 48) u84 84) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1794,(R Z5777 u124 124),Z1794,Z1794⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),Z7195,(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩⟩,⟨⟨Z247,(R Z4387 u107 107),Z247,Z247⟩,⟨Z958,(R Z5275 u124 124),Z958,Z958⟩,⟨(R u98 Z1963 98),Z6730,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u57 Z3033 57),Z7437,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4691 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5517 u96 96),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2209,Z6852,Z2209,Z2209⟩,⟨Z3447,(R Z7625 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R Z572 u28 28),(R Z4987 u96 96),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1558,(R (R (R Z5633 u48 48) u96 96) u112 112),Z1558,Z1558⟩,⟨(R u57 Z2518 57),(R Z7020 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,Z7818,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4002,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z751 71),(R (R Z5182 u84 84) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1847 98),(R (R Z5813 u107 107) u127 127),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2849 u56 56),(R Z7252 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z295,Z4475,Z295,Z295⟩,⟨Z1049,(R Z5301 u124 124),Z1049,Z1049⟩,⟨(R u71 Z2013 71),Z6751,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3231,(R (R Z7491 u18 18) u28 28),Z3231,Z3231⟩⟩,⟨⟨Z436,Z4845,Z436,Z436⟩,⟨Z1355,Z5543,Z1355,Z1355⟩,⟨Z2283,Z6885,Z2283,Z2283⟩,⟨Z3508,(R (R Z7676 u52 52) u85 85),Z3508,Z3508⟩⟩,⟨⟨Z589,(R Z5011 u127 127),Z589,Z589⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5664,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R (R Z2586 u18 18) u34 34) u52 52) u58 58),(R Z7072 u28 28),(R (R (R (R Z2586 u18 18) u34 34) u52 52) u58 58),(R (R (R (R Z2586 u18 18) u34 34) u52 52) u58 58)⟩,⟨Z3716,(R Z7840 u52 52),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4147 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z811,(R Z5234 u127 127),Z811,Z811⟩,⟨Z1864,(R (R (R Z5841 u48 48) u112 112) u124 124),Z1864,Z1864⟩,⟨(R u128 (R u120 Z2921 120) 128),Z7287,(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4559,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5436 u48 48) u96 96) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2072 120),Z6786,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3351,(R (R (R Z7529 u18 18) u28 28) u52 52),Z3351,Z3351⟩⟩,⟨⟨(R Z489 u90 90),(R Z4910 u84 84),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1378,(R (R Z5568 u48 48) u112 112),Z1378,Z1378⟩,⟨Z2321,Z6912,Z2321,Z2321⟩,⟨Z3563,Z7727,Z3563,Z3563⟩⟩,⟨⟨Z628,(R (R (R Z5040 u48 48) u112 112) u124 124),Z628,Z628⟩,⟨(R u98 Z1739 98),Z5712,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2644,Z7123,Z2644,Z2644⟩,Z3763⟩⟩,⟨⟨⟨Z166,Z4240,Z166,Z166⟩,⟨(R (R Z914 u84 84) u90 90),Z5253,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1914,Z6151,Z1914,Z1914⟩,⟨(R u121 Z2955 121),Z7367,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4644 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1184,(R (R Z5480 u107 107) u127 127),Z1184,Z1184⟩,⟨Z2149,Z6815,Z2149,Z2149⟩,⟨Z3388,(R Z7578 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z525,(R (R Z4959 u48 48) u112 112),Z525,Z525⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z5602 u96 96),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2401,(R Z6955 u18 18),Z2401,Z2401⟩,⟨Z3614,(R (R Z7761 u28 28) u52 52),Z3614,Z3614⟩⟩,⟨⟨Z667,(R Z5104 u84 84),Z667,Z667⟩,⟨(R u98 Z1759 98),(R Z5748 u124 124),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2665,Z7157,Z2665,Z2665⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3841,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z683,(R Z5111 u84 84),Z683,Z683⟩,⟨(R u98 Z1764 98),(R (R Z5759 u107 107) u124 124),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R (R Z2716 u84 84) u124 124),Z7166,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R Z190 u84 84),Z4331,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z921,(R Z5259 u107 107),Z921,Z921⟩,⟨Z1923,Z6714,Z1923,Z1923⟩,⟨(R u121 Z2963 121),(R Z7398 u18 18),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4654 u48 48) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1203,(R (R (R Z5492 u48 48) u112 112) u124 124),Z1203,Z1203⟩,⟨(R (R Z2162 u34 34) u58 58),(R Z6829 u28 28),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3422,(R Z7592 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z546,Z4969,Z546,Z546⟩,⟨(R Z1471 u30 30),(R (R (R Z5610 u48 48) u96 96) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2423 u48 48),(R (R Z6980 u52 52) u85 85),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3627,(R Z7767 u28 28),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z723 7),(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1816 u107 107),(R (R (R Z5789 u48 48) u107 107) u112 112),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2780 62),(R Z7217 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z271,Z4407,Z271,Z271⟩,⟨(R Z968 u84 84),(R (R Z5284 u107 107) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1986 7),Z6737,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7457,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4749 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1274 121),Z5524,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2244,Z6866,Z2244,Z2244⟩,⟨Z3469,(R Z7636 u85 85),Z3469,Z3469⟩⟩,⟨⟨Z578,Z4994,Z578,Z578⟩,⟨Z1566,(R (R Z5642 u96 96) u127 127),Z1566,Z1566⟩,⟨(R u121 Z2541 121),Z7033,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3677,(R Z7825 u52 52),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4063,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z779,(R (R Z5215 u48 48) u112 112),Z779,Z779⟩,⟨Z1852,(R (R (R Z5821 u48 48) u112 112) u124 124),Z1852,Z1852⟩,⟨(R u120 Z2855 120),Z7262,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4506 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1097 u18 18) u30 30),(R Z5309 u127 127),(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨(R u71 Z2022 71),Z6759,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3317,(R (R Z7506 u18 18) u85 85),Z3317,Z3317⟩⟩,⟨⟨(R u26 Z459 26),(R Z4866 u124 124),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1364 u28 28),(R (R (R Z5552 u48 48) u107 107) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z6890,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3521,(R (R Z7685 u52 52) u85 85),Z3521,Z3521⟩⟩,⟨⟨Z594,(R Z5019 u124 124),Z594,Z594⟩,⟨(R u1 Z1672 1),(R (R Z5680 u48 48) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R (R Z7085 u18 18) u28 28),Z2613,Z2613⟩,⟨Z3729,(R Z7846 u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4164 u48 48) u84 84) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z840 65),(R (R (R Z5240 u48 48) u96 96) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,(R (R (R Z5848 u48 48) u112 112) u124 124),Z1893,Z1893⟩,⟨(R u57 Z2938 57),Z7302,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4587 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),Z5454,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z6792,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,(R (R Z7550 u18 18) u52 52),Z3359,Z3359⟩⟩,⟨⟨Z496,Z4925,Z496,Z496⟩,⟨Z1386,(R Z5580 u127 127),Z1386,Z1386⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6930 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3570,(R Z7737 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z641,(R Z5050 u127 127),Z641,Z641⟩,⟨(R u98 Z1746 98),(R (R Z5725 u48 48) u112 112),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2649,(R Z7133 u28 28),Z2649,Z2649⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1771,(R Z5767 u127 127),Z1771,Z1771⟩,⟨Z2735,Z7171,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4370 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z928,(R Z5266 u124 124),Z928,Z928⟩,⟨Z1934,Z6720,Z1934,Z1934⟩,⟨(R u57 Z3020 57),(R Z7406 u18 18),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4659 u48 48) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 Z1212 120),(R Z5504 u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6839 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3428,(R Z7596 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z551,(R Z4978 u127 127),Z551,Z551⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5624 u96 96) u107 107) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z6996 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3647,Z7783,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z739 71),(R (R Z5170 u84 84) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1825,(R (R (R Z5798 u48 48) u107 107) u112 112),Z1825,Z1825⟩,⟨(R u62 Z2792 62),(R Z7235 u85 85),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z288,(R Z4419 u127 127),Z288,Z288⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5290 u124 124),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z6743,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7477 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4774,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),Z5532,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2251,Z6875,Z2251,Z2251⟩,⟨Z3475,(R (R Z7649 u28 28) u85 85),Z3475,Z3475⟩⟩,⟨⟨Z582,Z5002,Z582,Z582⟩,⟨Z1591,(R (R Z5649 u96 96) u127 127),Z1591,Z1591⟩,⟨(R u121 Z2548 121),Z7048,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3692,(R Z7830 u52 52),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4086 u107 107),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z795,Z5223,Z795,Z795⟩,⟨(R u98 Z1856 98),(R Z5827 u127 127),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z2877 u127 127),Z7274,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4526 u48 48) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R (R Z5424 u48 48) u112 112),Z1114,Z1114⟩,⟨(R Z2052 u48 48),Z6764,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3323,(R Z7517 u18 18),Z3323,Z3323⟩⟩,⟨⟨Z473,(R (R Z4876 u48 48) u112 112),Z473,Z473⟩,⟨Z1370,(R (R Z5559 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2297,Z6895,Z2297,Z2297⟩,⟨Z3528,(R Z7703 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z598,(R Z5025 u107 107),Z598,Z598⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5689 u48 48) u112 112),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2633,(R Z7097 u28 28),Z2633,Z2633⟩,⟨Z3739,(R Z7851 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z157,Z4211,Z157,Z157⟩,⟨(R u65 Z853 65),(R (R Z5246 u96 96) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,(R Z5859 u127 127),Z1898,Z1898⟩,⟨(R u57 Z2942 57),Z7325,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z334,(R (R Z4616 u107 107) u124 124),Z334,Z334⟩,⟨(R u71 Z1161 71),Z5458,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),(R Z6802 u18 18),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3376,(R Z7561 u18 18),Z3376,Z3376⟩⟩,⟨⟨Z512,(R (R Z4930 u48 48) u112 112),Z512,Z512⟩,⟨Z1390,(R Z5587 u96 96),Z1390,Z1390⟩,⟨(R Z2347 u125 125),Z6941,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3589,(R Z7750 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z651,(R Z5063 u84 84),Z651,Z651⟩,⟨(R u98 Z1752 98),(R (R Z5734 u48 48) u112 112),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2657,Z7141,Z2657,Z2657⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z707 7),(R (R Z5136 u84 84) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,(R (R (R Z5772 u48 48) u112 112) u124 124),Z1788,Z1788⟩,⟨Z2745,Z7185,Z2745,Z2745⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4380,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z942,Z5271,Z942,Z942⟩,⟨(R u98 Z1951 98),Z6726,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z3030 57),(R Z7421 u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4668 u48 48) u112 112) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5512 u96 96) u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2202,(R Z6844 u28 28),Z2202,Z2202⟩,⟨Z3443,(R Z7616 u52 52),Z3443,Z3443⟩⟩,⟨⟨Z559,(R (R Z4982 u96 96) u107 107),Z559,Z559⟩,⟨Z1553,(R (R Z5630 u96 96) u124 124),Z1553,Z1553⟩,⟨Z2507,(R Z7007 u52 52),Z2507,Z2507⟩,⟨Z3656,Z7791,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3939 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z746 71),(R (R (R Z5174 u48 48) u84 84) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1842 u34 34) u52 52),(R (R Z5806 u107 107) u127 127),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨Z2842,(R Z7246 u52 52),Z2842,Z2842⟩⟩,⟨⟨Z292,(R (R (R Z4444 u48 48) u96 96) u112 112),Z292,Z292⟩,⟨Z1044,(R (R Z5294 u48 48) u112 112),Z1044,Z1044⟩,⟨(R u71 Z2007 71),Z6747,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z3191 62),(R Z7484 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4821,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R Z5540 u124 124),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨Z2258,(R Z6881 u52 52),Z2258,Z2258⟩,⟨Z3503,(R Z7667 u85 85),Z3503,Z3503⟩⟩,⟨⟨Z586,Z5007,Z586,Z586⟩,⟨(R (R Z1603 u96 96) u127 127),Z5657,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R (R Z2581 u34 34) u52 52) u58 58),Z7063,(R (R (R Z2581 u34 34) u52 52) u58 58),(R (R (R Z2581 u34 34) u52 52) u58 58)⟩,⟨Z3710,Z7837,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,Z4099,Z88,Z88⟩,⟨(R (R Z808 u96 96) u112 112),Z5230,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u98 Z1860 98),(R (R Z5837 u124 124) u127 127),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u128 (R u120 Z2912 120) 128),Z7283,(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4548 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5430 u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u120 Z2059 120),(R Z6781 u85 85),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3337,(R (R Z7525 u18 18) u28 28),Z3337,Z3337⟩⟩,⟨⟨Z484,(R (R (R Z4887 u48 48) u112 112) u124 124),Z484,Z484⟩,⟨Z1375,(R Z5565 u127 127),Z1375,Z1375⟩,⟨Z2318,(R Z6899 u52 52),Z2318,Z2318⟩,⟨Z3547,(R Z7721 u52 52),Z3547,Z3547⟩⟩,⟨⟨Z621,(R (R Z5036 u48 48) u112 112),Z621,Z621⟩,⟨(R u65 Z1701 65),(R Z5703 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,(R (R Z7116 u52 52) u85 85),Z2640,Z2640⟩,Z3754⟩⟩,⟨⟨⟨Z162,(R (R Z4227 u48 48) u112 112),Z162,Z162⟩,⟨(R (R Z911 u84 84) u90 90),Z5250,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1903,Z6015,Z1903,Z1903⟩,⟨(R u57 Z2946 57),(R Z7359 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4624 u48 48) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),Z5467,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6811,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,(R (R Z7566 u18 18) u52 52),Z3384,Z3384⟩⟩,⟨⟨Z518,(R Z4936 u127 127),Z518,Z518⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R Z5599 u96 96) u107 107),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u62 Z2365 62),(R Z6948 u18 18),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3611,(R Z7756 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z657,(R (R Z5089 u84 84) u96 96),Z657,Z657⟩,⟨(R u98 Z1756 98),(R Z5742 u127 127),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2662,Z7154,Z2662,Z2662⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z716 7),(R (R Z5146 u84 84) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1797,(R Z5778 u127 127),Z1797,Z1797⟩,⟨(R (R (R Z2769 u85 85) u118 118) u125 125),Z7197,(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R (R Z2769 u85 85) u118 118) u125 125)⟩⟩,⟨⟨Z267,Z4391,Z267,Z267⟩,⟨Z961,(R Z5276 u127 127),Z961,Z961⟩,⟨(R (R Z1974 u110 110) u118 118),Z6731,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3034 57),(R Z7442 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4716 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z5519 u96 96) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R Z6854 u52 52),Z2210,Z2210⟩,⟨Z3451,Z7627,Z3451,Z3451⟩⟩,⟨⟨Z573,(R (R Z4989 u96 96) u124 124),Z573,Z573⟩,⟨Z1559,(R (R (R Z5634 u48 48) u96 96) u112 112),Z1559,Z1559⟩,⟨(R u57 Z2524 57),(R Z7025 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3666,Z7819,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4014 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z754,(R (R Z5185 u84 84) u124 124),Z754,Z754⟩,⟨(R u98 Z1848 98),(R (R (R Z5816 u107 107) u124 124) u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2850 u56 56),(R Z7253 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z296,(R (R Z4486 u48 48) u112 112),Z296,Z296⟩,⟨Z1076,(R Z5302 u127 127),Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z6752 u85 85),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3232 u64 64),(R Z7494 u18 18),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z440,(R Z4847 u124 124),Z440,Z440⟩,⟨Z1358,(R (R Z5544 u48 48) u112 112),Z1358,Z1358⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),Z6886,(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3512,(R (R Z7680 u52 52) u85 85),Z3512,Z3512⟩⟩,⟨⟨Z590,(R (R Z5014 u48 48) u112 112),Z590,Z590⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5665 u48 48) u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2589 98),Z7075,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3718,(R Z7842 u52 52),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4151 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z823 1),(R Z5235 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1869,(R (R (R Z5842 u48 48) u112 112) u127 127),Z1869,Z1869⟩,⟨(R u128 (R u120 Z2922 120) 128),(R Z7288 u52 52),(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4562 u48 48) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R Z5438 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2075 120),Z6787,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3352,(R (R Z7530 u18 18) u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z490 u90 90),(R Z4911 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1379,(R (R (R Z5570 u48 48) u112 112) u124 124),Z1379,Z1379⟩,⟨Z2332,(R Z6915 u52 52),Z2332,Z2332⟩,⟨Z3564,(R Z7728 u52 52),Z3564,Z3564⟩⟩,⟨⟨Z629,(R (R (R Z5041 u48 48) u112 112) u127 127),Z629,Z629⟩,⟨(R u98 Z1740 98),Z5713,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2645,(R Z7126 u52 52),Z2645,Z2645⟩,Z3775⟩⟩,⟨⟨⟨Z182,Z4314,Z182,Z182⟩,⟨(R Z915 u90 90),Z5254,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1919,(R Z6411 u28 28),Z1919,Z1919⟩,⟨(R u121 Z2956 121),Z7377,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4649 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1187,(R (R Z5481 u48 48) u112 112),Z1187,Z1187⟩,⟨(R (R Z2157 u34 34) u58 58),(R Z6816 u52 52),(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨Z3390,(R Z7586 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z540,Z4960,Z540,Z540⟩,⟨Z1447,(R Z5603 u96 96),Z1447,Z1447⟩,⟨Z2413,(R Z6961 u28 28),Z2413,Z2413⟩,⟨Z3615,(R Z7763 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R Z673 u30 30),(R Z5105 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u98 Z1760 98),(R Z5749 u127 127),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u120 Z2693 120),Z7158,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z689,(R (R Z5113 u84 84) u124 124),Z689,Z689⟩,⟨Z1765,(R (R Z5760 u107 107) u127 127),Z1765,Z1765⟩,⟨Z2719,Z7167,Z2719,Z2719⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4342 u48 48) u112 112),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z922,Z5260,Z922,Z922⟩,⟨Z1924,Z6715,Z1924,Z1924⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7399 u18 18) u85 85),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4655 u48 48) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5493 u48 48) u112 112) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u98 Z2164 98),Z6832,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3424,(R Z7593 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z547,Z4971,Z547,Z547⟩,⟨(R Z1472 u30 30),(R (R Z5615 u96 96) u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2425 u48 48),Z6985,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3642,(R (R Z7768 u28 28) u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z725 7),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1817 u107 107),(R (R Z5795 u107 107) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2781 62),Z7220,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z285,Z4408,Z285,Z285⟩,⟨Z969,(R (R Z5285 u48 48) u112 112),Z969,Z969⟩,⟨(R u7 Z1987 7),(R Z6738 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7458,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4750 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1276 121),(R (R Z5525 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,(R Z6867 u52 52),Z2245,Z2245⟩,⟨Z3470,(R (R Z7641 u52 52) u85 85),Z3470,Z3470⟩⟩,⟨⟨Z579,(R (R Z4995 u48 48) u112 112),Z579,Z579⟩,⟨Z1574,(R (R Z5645 u96 96) u124 124),Z1574,Z1574⟩,⟨(R u121 Z2542 121),(R Z7034 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3689,Z7827,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4068,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z780 u48 48),(R Z5220 u124 124),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1853,(R (R (R Z5822 u48 48) u112 112) u127 127),Z1853,Z1853⟩,⟨(R u120 Z2857 120),(R Z7263 u52 52),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4510 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1098 u18 18) u30 30),(R (R Z5312 u124 124) u127 127),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨(R u71 Z2023 71),Z6760,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,(R (R Z7508 u18 18) u85 85),Z3318,Z3318⟩⟩,⟨⟨Z462,(R Z4867 u127 127),Z462,Z462⟩,⟨(R Z1366 u28 28),(R Z5553 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6891 u28 28),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3522,(R Z7692 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z595,(R Z5020 u127 127),Z595,Z595⟩,⟨(R Z1680 u34 34),(R Z5685 u124 124),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨Z2625,(R Z7088 u18 18),Z2625,Z2625⟩,⟨Z3733,(R Z7848 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,Z4195,Z141,Z141⟩,⟨(R u65 Z845 65),(R Z5242 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,(R (R (R Z5849 u48 48) u112 112) u127 127),Z1894,Z1894⟩,⟨(R u57 Z2939 57),Z7303,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4590 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z5455 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),(R Z6795 u18 18),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,(R Z7553 u18 18),Z3372,Z3372⟩⟩,⟨⟨Z499,Z4926,Z499,Z499⟩,⟨Z1387,(R Z5582 u124 124),Z1387,Z1387⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6932 u18 18),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3572,(R Z7738 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z644,(R Z5052 u124 124),Z644,Z644⟩,⟨(R u98 Z1749 98),Z5728,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2651,(R Z7134 u28 28),Z2651,Z2651⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5125 u84 84) u96 96) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1773,(R (R Z5768 u48 48) u112 112),Z1773,Z1773⟩,⟨Z2740,(R Z7172 u52 52),Z2740,Z2740⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4374,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z932,(R Z5267 u127 127),Z932,Z932⟩,⟨Z1939,(R Z6721 u28 28),Z1939,Z1939⟩,⟨(R u57 Z3021 57),(R Z7407 u18 18),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4665 u48 48) u112 112) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u120 Z1224 120),(R Z5505 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2194,(R Z6841 u28 28),Z2194,Z2194⟩,⟨Z3430,(R Z7603 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z553,(R Z4979 u96 96),Z553,Z553⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z5625 u48 48) u96 96) u112 112),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6997 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3649,(R Z7785 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z740 71),(R (R Z5171 u84 84) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1827,(R (R (R (R Z5800 u48 48) u107 107) u112 112) u124 124),Z1827,Z1827⟩,⟨Z2825,(R (R Z7236 u52 52) u85 85),Z2825,Z2825⟩⟩,⟨⟨Z289,(R Z4422 u96 96),Z289,Z289⟩,⟨Z1024,(R Z5291 u127 127),Z1024,Z1024⟩,⟨(R u7 Z1995 7),Z6744,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7479,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4776,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u90 90),Z5534,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2252,(R Z6876 u52 52),Z2252,Z2252⟩,⟨Z3498,(R (R (R Z7650 u28 28) u52 52) u85 85),Z3498,Z3498⟩⟩,⟨⟨Z583,(R Z5003 u107 107),Z583,Z583⟩,⟨(R Z1600 u96 96),(R (R (R Z5652 u96 96) u124 124) u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2550 121),(R Z7051 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3696,(R Z7832 u52 52),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4091,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z805 u96 96),Z5225,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u98 Z1857 98),(R Z5831 u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u128 (R u120 Z2909 120) 128),(R Z7276 u52 52),(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4527 u48 48) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),Z5426,(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R Z2053 u56 56),Z6772,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3326,(R Z7518 u18 18),Z3326,Z3326⟩⟩,⟨⟨Z477,(R (R Z4883 u48 48) u112 112),Z477,Z477⟩,⟨Z1372,Z5560,Z1372,Z1372⟩,⟨Z2299,Z6896,Z2299,Z2299⟩,⟨Z3531,Z7713,Z3531,Z3531⟩⟩,⟨⟨Z599,(R (R Z5027 u107 107) u124 124),Z599,Z599⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z5691 u48 48) u112 112) u124 124),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2634 u52 52),Z7100,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3741,(R Z7852 u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z158,Z4215,Z158,Z158⟩,⟨(R Z859 u85 85),Z5247,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1899,(R (R Z5862 u124 124) u127 127),Z1899,Z1899⟩,⟨(R u57 Z2943 57),(R (R Z7341 u52 52) u85 85),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4619 u107 107) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R Z5462 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),(R Z6806 u85 85),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,(R (R Z7562 u18 18) u52 52),Z3378,Z3378⟩⟩,⟨⟨Z514,Z4931,Z514,Z514⟩,⟨Z1391,(R (R (R Z5591 u48 48) u96 96) u112 112),Z1391,Z1391⟩,⟨(R u62 Z2354 62),Z6942,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3591,(R (R Z7752 u28 28) u52 52),Z3591,Z3591⟩⟩,⟨⟨Z652,(R (R (R Z5066 u48 48) u84 84) u112 112),Z652,Z652⟩,⟨(R u98 Z1753 98),(R (R (R Z5736 u48 48) u112 112) u124 124),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2658,(R Z7143 u52 52),Z2658,Z2658⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z710 7),(R (R Z5137 u84 84) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1790,(R (R (R Z5773 u48 48) u112 112) u127 127),Z1790,Z1790⟩,⟨Z2757,(R Z7186 u52 52),Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4383,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z943,Z5272,Z943,Z943⟩,⟨Z1954,Z6728,Z1954,Z1954⟩,⟨(R u57 Z3031 57),(R Z7427 u85 85),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z386,(R (R (R Z4670 u48 48) u112 112) u127 127),Z386,Z386⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5514 u48 48) u96 96) u112 112),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2207,(R Z6845 u28 28),Z2207,Z2207⟩,⟨Z3445,(R Z7621 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z561,(R (R (R Z4984 u48 48) u96 96) u112 112),Z561,Z561⟩,⟨Z1554,(R (R Z5631 u96 96) u127 127),Z1554,Z1554⟩,⟨(R u57 Z2509 57),Z7017,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3658,(R Z7792 u52 52),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3947 u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z748 71),(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1845 98),(R (R Z5809 u107 107) u124 124),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2843,(R Z7250 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z293,(R Z4446 u96 96),Z293,Z293⟩,⟨Z1046,(R (R (R Z5296 u48 48) u112 112) u124 124),Z1046,Z1046⟩,⟨(R u71 Z2010 71),Z6749,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7486 u52 52),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4831 u48 48) u96 96) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R Z5541 u127 127),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2262,(R Z6883 u52 52),Z2262,Z2262⟩,⟨Z3505,(R Z7668 u85 85),Z3505,Z3505⟩⟩,⟨⟨Z587,Z5008,Z587,Z587⟩,⟨(R (R Z1604 u96 96) u127 127),Z5659,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R (R Z2582 u18 18) u52 52) u58 58),Z7064,(R (R (R Z2582 u18 18) u52 52) u58 58),(R (R (R Z2582 u18 18) u52 52) u58 58)⟩,⟨Z3713,(R Z7838 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4102,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z809 u96 96) u112 112),Z5231,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1862,(R (R Z5838 u48 48) u112 112),Z1862,Z1862⟩,⟨(R u128 (R u120 Z2913 120) 128),Z7284,(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4551 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R Z5433 u96 96),Z1129,Z1129⟩,⟨(R u120 Z2062 120),Z6782,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3339,(R (R Z7526 u18 18) u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z487 u90 90),(R (R (R Z4888 u48 48) u112 112) u127 127),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1376,(R (R Z5566 u48 48) u112 112),Z1376,Z1376⟩,⟨Z2319,Z6900,Z2319,Z2319⟩,⟨Z3548,Z7723,Z3548,Z3548⟩⟩,⟨⟨Z625,(R (R Z5037 u48 48) u112 112),Z625,Z625⟩,⟨(R u65 Z1703 65),(R (R Z5707 u124 124) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,(R Z7118 u28 28),Z2642,Z2642⟩,Z3756⟩⟩,⟨⟨⟨Z163,Z4231,Z163,Z163⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5251 u48 48) u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1905,Z6031,Z1905,Z1905⟩,⟨(R u57 Z2947 57),(R (R Z7360 u28 28) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4627,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R Z5472 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u107 107),Z6812,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3385,(R (R Z7568 u28 28) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z519,Z4952,Z519,Z519⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z5600 u96 96),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u62 Z2367 62),(R (R Z6949 u18 18) u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3612,(R (R Z7757 u28 28) u52 52),Z3612,Z3612⟩⟩,⟨⟨Z663,(R (R (R Z5095 u48 48) u84 84) u112 112),Z663,Z663⟩,⟨(R u98 Z1757 98),(R Z5745 u124 124),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2663,Z7155,Z2663,Z2663⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z719 7),(R (R (R Z5150 u48 48) u84 84) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1813 u107 107),(R Z5784 u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2770 u85 85) u118 118) u125 125),(R Z7200 u52 52),(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R (R Z2770 u85 85) u118 118) u125 125)⟩⟩,⟨⟨Z268,(R (R Z4394 u48 48) u112 112),Z268,Z268⟩,⟨(R Z964 u84 84),(R Z5277 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,Z6732,Z1977,Z1977⟩,⟨(R u121 Z3059 121),(R Z7448 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4730 u124 124) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1251 57),(R (R Z5520 u96 96) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2212,Z6863,Z2212,Z2212⟩,⟨Z3452,(R Z7628 u52 52),Z3452,Z3452⟩⟩,⟨⟨Z574,(R (R Z4990 u96 96) u127 127),Z574,Z574⟩,⟨Z1560,(R (R (R (R Z5636 u48 48) u96 96) u112 112) u124 124),Z1560,Z1560⟩,⟨(R u57 Z2525 57),(R Z7029 u52 52),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3668,Z7820,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4022 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z758,(R (R Z5188 u84 84) u124 124),Z758,Z758⟩,⟨Z1849,(R (R Z5817 u48 48) u112 112),Z1849,Z1849⟩,⟨Z2851,(R Z7254 u28 28),Z2851,Z2851⟩⟩,⟨⟨Z298,(R (R Z4488 u48 48) u112 112),Z298,Z298⟩,⟨Z1079,(R Z5305 u124 124),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z6753,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3233 u64 64),(R Z7496 u18 18),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4852 u48 48) u112 112),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1361,Z5547,Z1361,Z1361⟩,⟨(R (R Z2290 u107 107) u112 112),(R Z6887 u18 18),(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,⟨Z3515,(R Z7682 u85 85),Z3515,Z3515⟩⟩,⟨⟨Z591,Z5015,Z591,Z591⟩,⟨(R (R Z1631 u28 28) u64 64),Z5668,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u98 Z2596 98),Z7077,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3719,Z7843,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4154 u84 84) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z825 1),(R Z5236 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,(R (R Z5843 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u120 Z2923 120),(R Z7290 u52 52),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4564 u48 48) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R Z5439 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2078 u112 112),Z6788,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3353,(R Z7535 u18 18),Z3353,Z3353⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4912 u84 84) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1381,(R (R (R Z5571 u48 48) u112 112) u127 127),Z1381,Z1381⟩,⟨Z2334,Z6925,Z2334,Z2334⟩,⟨Z3566,(R Z7730 u52 52),Z3566,Z3566⟩⟩,⟨⟨Z631,Z5043,Z631,Z631⟩,⟨(R u98 Z1741 98),(R Z5716 u127 127),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2646,(R Z7128 u28 28),Z2646,Z2646⟩,Z3776⟩⟩,⟨⟨⟨Z185,Z4315,Z185,Z185⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5256 u124 124),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1920,Z6639,Z1920,Z1920⟩,⟨(R u121 Z2957 121),Z7378,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4650 u48 48) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1193,Z5482,Z1193,Z1193⟩,⟨(R Z2159 u58 58),(R (R Z6819 u28 28) u85 85),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3412,(R Z7588 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z541 u107 107),(R Z4965 u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1461,(R Z5604 u96 96),Z1461,Z1461⟩,⟨Z2415,Z6964,Z2415,Z2415⟩,⟨Z3616,(R (R Z7764 u28 28) u52 52),Z3616,Z3616⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5106 u84 84) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u98 Z1761 98),(R (R Z5752 u124 124) u127 127),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2695,(R Z7161 u52 52),Z2695,Z2695⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z700 u110 110),(R (R Z5114 u84 84) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1767,(R (R Z5761 u48 48) u112 112),Z1767,Z1767⟩,⟨Z2722,(R Z7168 u52 52),Z2722,Z2722⟩⟩,⟨⟨(R Z192 u84 84),Z4347,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z924,(R (R Z5261 u48 48) u112 112),Z924,Z924⟩,⟨Z1928,Z6716,Z1928,Z1928⟩,⟨Z3018,(R Z7400 u18 18),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4657 u48 48) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1206 u56 56),(R Z5498 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u98 Z2171 98),Z6834,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3425,(R Z7594 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z548,(R (R Z4972 u48 48) u112 112),Z548,Z548⟩,⟨Z1485,(R (R Z5616 u96 96) u127 127),Z1485,Z1485⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6989,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3644,Z7778,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z733 71),(R (R (R Z5165 u48 48) u84 84) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1818,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1818,Z1818⟩,⟨(R u62 Z2789 62),Z7222,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z286,(R Z4414 u124 124),Z286,Z286⟩,⟨Z976,Z5287,Z976,Z976⟩,⟨(R u7 Z1990 7),Z6741,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7459 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4761 u48 48) u84 84) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5530 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2246,Z6869,Z2246,Z2246⟩,⟨Z3471,(R (R Z7647 u28 28) u85 85),Z3471,Z3471⟩⟩,⟨⟨Z580,(R Z5000 u124 124),Z580,Z580⟩,⟨Z1579,(R (R Z5646 u96 96) u127 127),Z1579,Z1579⟩,⟨(R u121 Z2544 121),(R Z7043 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3690,(R Z7828 u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4079,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z783 u48 48),(R Z5221 u127 127),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1854,Z5823,Z1854,Z1854⟩,⟨(R u120 Z2858 120),Z7272,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4515,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1101 u18 18) u30 30),Z5421,(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨Z2024,Z6761,Z2024,Z2024⟩,⟨Z3319,(R (R Z7512 u18 18) u28 28),Z3319,Z3319⟩⟩,⟨⟨Z467,(R (R (R Z4869 u48 48) u107 107) u112 112),Z467,Z467⟩,⟨Z1368,(R (R Z5557 u107 107) u124 124),Z1368,Z1368⟩,⟨Z2295,Z6892,Z2295,Z2295⟩,⟨Z3524,(R Z7693 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z596,(R (R (R Z5022 u48 48) u107 107) u112 112),Z596,Z596⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5687 u48 48) u112 112),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2629,(R Z7090 u18 18),Z2629,Z2629⟩,⟨Z3735,(R Z7849 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z155,Z4199,Z155,Z155⟩,⟨(R u65 Z847 65),(R Z5243 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,(R (R (R (R Z5852 u48 48) u112 112) u124 124) u127 127),Z1895,Z1895⟩,⟨(R u57 Z2940 57),(R Z7305 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),Z5456,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2097 57),(R (R Z6796 u18 18) u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3373,(R Z7557 u18 18),Z3373,Z3373⟩⟩,⟨⟨Z500,Z4927,Z500,Z500⟩,⟨Z1388,(R Z5583 u127 127),Z1388,Z1388⟩,⟨(R (R Z2345 u110 110) u125 125),Z6935,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3574,(R (R Z7739 u28 28) u52 52),Z3574,Z3574⟩⟩,⟨⟨Z646,(R Z5053 u127 127),Z646,Z646⟩,⟨(R u98 Z1750 98),(R (R Z5732 u48 48) u112 112),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2652,(R (R Z7135 u28 28) u52 52),Z2652,Z2652⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3862,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z704 u94 94) u110 110),(R Z5127 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1779,(R (R Z5769 u48 48) u112 112),Z1779,Z1779⟩,⟨Z2743,Z7179,Z2743,Z2743⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4375,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z938,(R Z5268 u107 107),Z938,Z938⟩,⟨Z1940,Z6724,Z1940,Z1940⟩,⟨(R u57 Z3022 57),(R Z7413 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4666 u48 48) u112 112) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5508 u124 124) u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2196,(R Z6842 u28 28),Z2196,Z2196⟩,⟨Z3439,Z7613,Z3439,Z3439⟩⟩,⟨⟨Z555,(R Z4980 u96 96),Z555,Z555⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),(R Z5626 u96 96),(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R Z6999 u28 28) u52 52),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3651,Z7787,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z742 71),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1836,(R (R (R (R Z5801 u48 48) u107 107) u112 112) u127 127),Z1836,Z1836⟩,⟨Z2836,Z7241,Z2836,Z2836⟩⟩,⟨⟨Z290,(R (R (R Z4442 u48 48) u96 96) u112 112),Z290,Z290⟩,⟨Z1025,(R (R Z5292 u48 48) u112 112),Z1025,Z1025⟩,⟨(R u7 Z1996 7),Z6745,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7481 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4782 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R Z5535 u48 48) u112 112),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2256,Z6878,Z2256,Z2256⟩,⟨Z3500,(R (R Z7651 u28 28) u85 85),Z3500,Z3500⟩⟩,⟨⟨Z584,(R (R Z5005 u48 48) u112 112),Z584,Z584⟩,⟨(R (R Z1601 u96 96) u127 127),Z5653,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 Z2551 121),Z7052,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3707,Z7834,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4094 u48 48) u112 112),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z806 u112 112),Z5227,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u98 Z1858 98),(R Z5833 u124 124),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u120 Z2910 120),Z7278,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4528 u48 48) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),Z5427,(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6779 u18 18),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3328,(R (R Z7522 u18 18) u28 28),Z3328,Z3328⟩⟩,⟨⟨Z479,(R (R Z4884 u48 48) u112 112),Z479,Z479⟩,⟨Z1373,Z5562,Z1373,Z1373⟩,⟨Z2310,Z6897,Z2310,Z2310⟩,⟨Z3534,Z7714,Z3534,Z3534⟩⟩,⟨⟨Z609,(R (R Z5028 u107 107) u127 127),Z609,Z609⟩,⟨(R u65 Z1698 65),(R (R (R Z5692 u48 48) u112 112) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),Z7102,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3750⟩⟩,⟨⟨⟨Z160,Z4221,Z160,Z160⟩,⟨Z897,Z5248,Z897,Z897⟩,⟨Z1900,(R (R Z5868 u124 124) u127 127),Z1900,Z1900⟩,⟨(R u57 Z2944 57),Z7346,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4622 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R Z5463 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z6807,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3380,(R Z7563 u18 18),Z3380,Z3380⟩⟩,⟨⟨Z515,Z4933,Z515,Z515⟩,⟨Z1392,(R (R Z5596 u96 96) u124 124),Z1392,Z1392⟩,⟨(R u62 Z2356 62),(R Z6944 u52 52),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3593,(R Z7754 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z653,(R (R Z5071 u84 84) u124 124),Z653,Z653⟩,⟨(R u98 Z1754 98),(R (R (R Z5737 u48 48) u112 112) u127 127),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2660,Z7152,Z2660,Z2660⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z713 7),(R Z5138 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,Z5775,Z1791,Z1791⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7192 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4384,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z954,Z5273,Z954,Z954⟩,⟨(R u98 Z1957 98),(R Z6729 u52 52),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z3032 57),(R (R Z7432 u52 52) u85 85),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z387,(R (R (R Z4671 u48 48) u112 112) u127 127),Z387,Z387⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5516 u96 96),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2208,(R (R Z6846 u28 28) u52 52),Z2208,Z2208⟩,⟨Z3446,Z7623,Z3446,Z3446⟩⟩,⟨⟨Z564,(R Z4986 u96 96),Z564,Z564⟩,⟨Z1557,(R (R (R Z5632 u48 48) u96 96) u112 112),Z1557,Z1557⟩,⟨(R u57 Z2512 57),Z7018,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3661,(R Z7796 u52 52),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,Z3974,Z35,Z35⟩,⟨(R u71 Z749 71),(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1846 98),(R (R Z5810 u107 107) u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2848 u56 56),(R Z7251 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z294,(R (R Z4462 u96 96) u124 124),Z294,Z294⟩,⟨Z1047,(R (R (R Z5297 u48 48) u112 112) u127 127),Z1047,Z1047⟩,⟨(R u71 Z2012 71),(R Z6750 u18 18),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3228,(R Z7488 u52 52),Z3228,Z3228⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4842 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R Z5542 u107 107),Z1341,Z1341⟩,⟨(R Z2264 u48 48),Z6884,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3506,(R (R Z7671 u52 52) u85 85),Z3506,Z3506⟩⟩,⟨⟨Z588,(R Z5010 u124 124),Z588,Z588⟩,⟨Z1614,(R Z5661 u124 124),Z1614,Z1614⟩,⟨(R (R (R (R Z2584 u18 18) u34 34) u52 52) u58 58),(R Z7066 u52 52),(R (R (R (R Z2584 u18 18) u34 34) u52 52) u58 58),(R (R (R (R Z2584 u18 18) u34 34) u52 52) u58 58)⟩,⟨Z3715,Z7839,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5233 u124 124),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1863,(R (R Z5839 u48 48) u112 112),Z1863,Z1863⟩,⟨(R u120 Z2914 120),(R Z7285 u52 52),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4554 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R (R Z5434 u96 96) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2068 120),(R Z6783 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3341,(R (R Z7527 u18 18) u28 28),Z3341,Z3341⟩⟩,⟨⟨Z488,(R (R Z4903 u124 124) u127 127),Z488,Z488⟩,⟨Z1377,(R (R Z5567 u48 48) u112 112),Z1377,Z1377⟩,⟨Z2320,Z6910,Z2320,Z2320⟩,⟨Z3550,(R Z7725 u52 52),Z3550,Z3550⟩⟩,⟨⟨Z626,(R (R Z5038 u48 48) u112 112),Z626,Z626⟩,⟨(R u65 Z1704 65),(R (R Z5710 u48 48) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,Z7121,Z2643,Z2643⟩,Z3757⟩⟩,⟨⟨⟨Z164,Z4236,Z164,Z164⟩,⟨(R Z913 u84 84),Z5252,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1911,Z6075,Z1911,Z1911⟩,⟨(R (R u57 Z2948 57) u58 58),Z7366,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),Z4628,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R (R (R Z5474 u48 48) u107 107) u112 112),Z1182,Z1182⟩,⟨Z2136,Z6813,Z2136,Z2136⟩,⟨Z3386,(R (R Z7576 u52 52) u85 85),Z3386,Z3386⟩⟩,⟨⟨Z522,(R Z4953 u96 96),Z522,Z522⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z5601 u48 48) u96 96) u112 112),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u62 Z2368 62),(R Z6954 u18 18),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3613,(R Z7759 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z665,(R (R Z5102 u84 84) u96 96),Z665,Z665⟩,⟨(R u98 Z1758 98),(R Z5746 u127 127),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2664,(R Z7156 u52 52),Z2664,Z2664⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z720 7),(R (R Z5155 u84 84) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1814,(R Z5785 u127 127),Z1814,Z1814⟩,⟨(R (R Z2771 u85 85) u125 125),(R Z7210 u18 18),(R (R Z2771 u85 85) u125 125),(R (R Z2771 u85 85) u125 125)⟩⟩,⟨⟨Z269,(R (R Z4395 u48 48) u112 112),Z269,Z269⟩,⟨(R Z966 u84 84),(R (R (R Z5278 u48 48) u107 107) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),Z6733,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z7449 u28 28),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z396 1),Z4743,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1253 57),Z5521,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2213,Z6864,Z2213,Z2213⟩,⟨Z3454,(R Z7630 u52 52),Z3454,Z3454⟩⟩,⟨⟨Z575,Z4991,Z575,Z575⟩,⟨Z1562,(R (R (R (R Z5637 u48 48) u96 96) u112 112) u127 127),Z1562,Z1562⟩,⟨(R u121 Z2535 121),Z7031,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3670,(R Z7821 u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4042 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z761,(R (R (R Z5192 u84 84) u124 124) u127 127),Z761,Z761⟩,⟨Z1850,(R (R Z5818 u48 48) u112 112),Z1850,Z1850⟩,⟨(R u120 Z2852 120),(R (R Z7255 u28 28) u52 52),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4494,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1080,(R Z5306 u127 127),Z1080,Z1080⟩,⟨(R u71 Z2019 71),(R Z6754 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3234 u64 64),(R Z7497 u18 18),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4861 u48 48) u112 112),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R Z1362 u28 28),(R Z5549 u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),Z6888,(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3517,(R (R Z7683 u52 52) u85 85),Z3517,Z3517⟩⟩,⟨⟨Z592,Z5016,Z592,Z592⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5670 u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2602 98),Z7078,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3722,(R Z7844 u52 52),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4159 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z827 1),(R Z5237 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1879,(R (R (R Z5845 u48 48) u112 112) u124 124),Z1879,Z1879⟩,⟨(R u128 (R u120 Z2924 120) 128),(R Z7292 u52 52),(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4567,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R (R Z5441 u96 96) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z6790,Z2083,Z2083⟩,⟨Z3355,(R Z7547 u18 18),Z3355,Z3355⟩⟩,⟨⟨(R Z492 u90 90),(R (R (R Z4914 u48 48) u84 84) u112 112),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1384,Z5572,Z1384,Z1384⟩,⟨Z2336,Z6927,Z2336,Z2336⟩,⟨Z3568,(R Z7732 u52 52),Z3568,Z3568⟩⟩,⟨⟨Z632,(R Z5045 u124 124),Z632,Z632⟩,⟨(R u98 Z1743 98),(R (R (R Z5718 u48 48) u107 107) u112 112),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2647,(R Z7130 u28 28),Z2647,Z2647⟩,Z3778⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4318 u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z917,(R Z5257 u127 127),Z917,Z917⟩,⟨Z1921,Z6675,Z1921,Z1921⟩,⟨(R u121 Z2961 121),(R Z7381 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4651 u48 48) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1194,(R (R Z5488 u48 48) u112 112),Z1194,Z1194⟩,⟨(R (R Z2160 u34 34) u58 58),(R Z6822 u85 85),(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,⟨Z3413,(R Z7590 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z544 u107 107),(R Z4966 u96 96),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1469 u30 30),(R (R Z5606 u96 96) u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2417,(R Z6969 u52 52),Z2417,Z2417⟩,⟨Z3619,(R Z7765 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z679,(R Z5107 u84 84),Z679,Z679⟩,⟨(R u98 Z1762 98),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R u120 Z2698 120),Z7163,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36731 ok36731)
