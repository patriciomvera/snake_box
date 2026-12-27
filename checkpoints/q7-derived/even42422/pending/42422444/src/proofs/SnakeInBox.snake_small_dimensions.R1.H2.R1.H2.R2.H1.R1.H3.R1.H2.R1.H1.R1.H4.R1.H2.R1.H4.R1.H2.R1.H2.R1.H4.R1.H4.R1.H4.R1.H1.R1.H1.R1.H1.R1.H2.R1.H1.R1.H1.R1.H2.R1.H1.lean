import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s16411 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 828750301761896460) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 130304007577765) (lf 122059885166742) (lf 3162439)) (node (node (lf 11879456909) (lf 828759099465662500) (lf 11879456909) (lf 11879456909)) (lf 12684992669) (lf 15772475619) (lf 1277980)) (node (lf 10404224882845128286226) (lf 125907840311429) (lf 1071986469458690218) (lf 1867876)) (node (lf 8264866511433774596240) (lf 130305886871693) (lf 2105581) (lf 134704134553680))) (node (node (node (lf 13221568645) (lf 6125012668180596998164) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 6241869909) (lf 3162463)) (node (node (lf 12013707411) (lf 1044936280029069354) (lf 12013707411) (lf 12013707411)) (lf 1441187619047604256) (lf 9003056068993060733092) (lf 123156845821996)) (node (lf 18143888187405) (lf 1646665) (lf 15906480301) (lf 116561118134336)) (node (lf 125905692565667) (lf 16040730831) (lf 2105569) (lf 7674512142180183867400))) (node (node (node (lf 42334217805837) (lf 6494001592850987663380) (lf 42334217805837) (lf 42334217805837)) (lf 105564995960976) (lf 1843423) (lf 3252619)) (node (node (lf 86321931657349) (lf 8560226106682844512324) (lf 86321931657349) (lf 86321931657349)) (lf 5033746499) (lf 57731273498697) (lf 136350985551916)) (node (lf 10805829783) (lf 114912455598217) (lf 111830139851395718072385586) (lf 116561923440716)) (node (lf 3288653833) (lf 123709085556881) (lf 3162383) (lf 8560081958509419560968))) (node (node (node (lf 1302673) (lf 96767089967126) (lf 1302673) (lf 1302673)) (lf 34638576050203) (lf 123710025113761) (lf 3539325)) (node (lf 1261025489527668744) (lf 46734143692805) (lf 136355080093896) (lf 1671244)) (node (lf 88521357631641) (lf 981897982156300482) (lf 974951) (lf 125358956118106)) (node (lf 129205167022243) (lf 14698569875) (lf 3391789) (lf 127552476479496)))) (node (node (node (node (lf 1335443) (lf 87970325725196) (lf 1335443) (lf 1335443)) (lf 130303739076749) (lf 104576584825608357357961242) (lf 3391821)) (node (node (lf 14026940553) (lf 1044936279626416164) (lf 14026940553) (lf 14026940553)) (lf 4362592303) (lf 8634112179769926238370) (lf 7822338307344378200092)) (node (lf 102814874558611) (lf 8412634141899923931268) (lf 1941613) (lf 1917034)) (node (lf 11208532131) (lf 936861435992506508) (lf 1941693) (lf 5460866824533992112136))) (node (node (node (lf 11074183301) (lf 84672327663636) (lf 11074183301) (lf 11074183301)) (lf 16040452267) (lf 6510321741) (lf 3514795)) (node (node (lf 14161207443) (lf 1044942878038360132) (lf 14161207443) (lf 14161207443)) (lf 106115691389089) (lf 61029808136231) (lf 102266124582956)) (node (lf 86322065875085) (lf 57729796874311) (lf 16040943847) (lf 8265060189303468556360)) (node (lf 125355399856260) (lf 14966972615) (lf 17248821441) (lf 87970057289736))) (node (node (node (lf 95118293082253) (lf 7674593213570546450452) (lf 95118293082253) (lf 95118293082253)) (lf 417827) (lf 14967070927) (lf 3449251)) (node (node (lf 702645114753925252) (lf 127556637229126) (lf 702645114753925252) (lf 702645114753925252)) (lf 14161584323) (lf 7047274569) (lf 123157785346106)) (node (lf 12819095707) (lf 1044945627757707400) (lf 1859795) (lf 123158993305676)) (node (lf 7046832165) (lf 1008921229322158224) (lf 3326223) (lf 12349145096))) (node (node (node (lf 1695903) (lf 7305631313796454940698) (lf 1695903) (lf 1695903)) (lf 105015911276699) (lf 1153045214564843680) (lf 94568200896536)) (node (lf 88520954929289) (lf 125907571876035) (lf 61030211084331) (lf 126458065109076)) (node (lf 123705863954585) (lf 1053962173398212802) (lf 206716307161204) (lf 126459138850916)) (node (lf 1053944579064422562) (lf 12544308434414017740820) (lf 3359031) (lf 7305577262904345001996)))) (node (node (node (node (lf 872488965) (lf 96766418878476) (lf 872488965) (lf 872488965)) (lf 8707709976289488486540) (lf 122610245001371) (lf 3375445)) (node (node (lf 7674638256168252833928) (lf 8560081975002093977638) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953575599) (lf 107598678076773038304280612) (lf 8265096193911231774748)) (node (lf 837756402579759250) (lf 56630151028807) (lf 7315693645) (lf 8043699252721969889338)) (node (lf 11476983971) (lf 1695823) (lf 17248805055) (lf 5903624711100845686792))) (node (node (node (lf 4899151881) (lf 7305631310497920057364) (lf 4899151881) (lf 4899151881)) (lf 1450033) (lf 6241755165) (lf 3506533)) (node (node (lf 46730922074131) (lf 1044949475108126800) (lf 46730922074131) (lf 46730922074131)) (lf 106115288670369) (lf 131407277777063) (lf 8265096202707324796972)) (node (lf 846764701413179532) (lf 44535120437257) (lf 16040911023) (lf 8486529204579442917448)) (node (lf 11678310562) (lf 53331750395977) (lf 3514795) (lf 90169080578056))) (node (node (node (lf 112710479093893) (lf 12349243412) (lf 112710479093893) (lf 112710479093893)) (lf 1396180759832051750) (lf 14967070879) (lf 3187075)) (node (lf 1252017190694215698) (lf 15235342531) (lf 8121032777) (lf 136351925076026)) (node (lf 14966841503) (lf 12175256455500821782594) (lf 991349) (lf 8265123246295321624660)) (node (lf 1400875) (lf 1745107) (lf 3244315) (lf 7674728314962298044424))) (node (node (node (lf 3288473613) (lf 91270202834976) (lf 3288473613) (lf 3288473613)) (lf 855787295844221082) (lf 7181492323) (lf 94568469331996)) (node (lf 101715094446217) (lf 117111747322053) (lf 109412288176133265261609034) (lf 125358956118106)) (node (lf 106113677893777) (lf 42336231399437) (lf 140754200461496) (lf 136355146301546)) (node (lf 24741897609229) (lf 134154714497172) (lf 3391803) (lf 6051225687487578062860)))) (node (node (node (node (lf 4630683653) (lf 1044936278015803404) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 122060489179290) (lf 3490133)) (node (node (lf 1812127763) (lf 108862791794726) (lf 1812127763) (lf 1812127763)) (lf 864796144299262110) (lf 130307766132901) (lf 128653330300956)) (node (lf 1286173) (lf 15503794375) (lf 15906726093) (lf 8412697184591615311930)) (node (lf 15235113123) (lf 5302214727) (lf 17181687998) (lf 6493920521460625080328))) (node (node (node (lf 109960827576452) (lf 6272631656766815633428) (lf 109960827576452) (lf 109960827576452)) (lf 106114751783085) (lf 12913153249393756454942) (lf 3285391)) (node (node (lf 10182728842672787832836) (lf 7674737355146901635140) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 9445602264933595480224) (lf 1044962122311188646) (lf 8412724198492798189612)) (node (lf 2080595991) (lf 110514274869385) (lf 974931) (lf 128656283091016)) (node (lf 126455515504802) (lf 123709085573325) (lf 3211529) (lf 91268592222216))) (node (node (node (lf 918820095555379332) (lf 7674737328758622568468) (lf 918820095555379332) (lf 918820095555379332)) (lf 16644571321) (lf 53332689952801) (lf 3416479)) (node (lf 18143619768341) (lf 46734143692867) (lf 136904835899593) (lf 1638472)) (node (lf 53330676293657) (lf 129206375243971) (lf 2007269) (lf 128657088397396)) (node (lf 129204361732267) (lf 1794259) (lf 3178785) (lf 108860778528776))) (node (node (node (lf 5436088337) (lf 828753601907441700) (lf 5436088337) (lf 5436088337)) (lf 12685107373) (lf 15504023779) (lf 119857237147676)) (node (lf 1269787) (lf 117111478853765) (lf 131407411962059) (lf 125359358771296)) (node (lf 123705863905425) (lf 100344827939109294114897932) (lf 1007675) (lf 134702523580428)) (node (lf 11068532859376786243596) (lf 14899888326) (lf 3440961) (lf 7674539165976971395084))))) (node (node (node (node (node (lf 1204357) (lf 7231844329804901122060) (lf 1204357) (lf 1204357)) (lf 103915728511117) (lf 1794139) (lf 3211591)) (node (node (lf 14026940557) (lf 96768029491236) (lf 14026940557) (lf 14026940557)) (lf 1564735) (lf 15504007331) (lf 136349911810076)) (node (lf 10404368998033204142098) (lf 125908377182341) (lf 1071986469458493610) (lf 136354743648356)) (node (lf 8265006124671624773776) (lf 130306155323533) (lf 2105533) (lf 1507451))) (node (node (node (lf 10000375941) (lf 7231817312605183361044) (lf 10000375941) (lf 10000375941)) (lf 16040468655) (lf 6241869901) (lf 3342687)) (node (node (lf 14161191059) (lf 12349472816) (lf 14161191059) (lf 14161191059)) (lf 175926222913568) (lf 9003074083391570215076) (lf 125355869110316)) (node (lf 10478164982626875818004) (lf 44535120453701) (lf 1067481769849749676) (lf 8265123235300205346880)) (node (lf 125905692565637) (lf 13893198023) (lf 2105537) (lf 81372987424776))) (node (node (node (lf 9887652997286160605188) (lf 7010510426915794632724) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 105564995944592) (lf 15101321375) (lf 3375481)) (node (node (lf 117108525703317) (lf 127556503011396) (lf 117108525703317) (lf 117108525703317)) (lf 5570617411) (lf 7047274597) (lf 112162668904506)) (node (lf 12819112095) (lf 128106595131529) (lf 2007267) (lf 8265123241897275113548)) (node (lf 7046832167) (lf 123709085524113) (lf 3211535) (lf 882806691161735176))) (node (node (node (lf 1433745) (lf 6051252716781923729434) (lf 1433745) (lf 1433745)) (lf 11585104751532957909034) (lf 140752589668560) (lf 3383707)) (node (lf 88520954929301) (lf 55531042086981) (lf 136355080077512) (lf 119860995244116)) (node (lf 106113677910173) (lf 1053955576194228418) (lf 2039929) (lf 128657491050586)) (node (lf 837765199746654370) (lf 51132995625029) (lf 3440941) (lf 6051198665889813790732)))) (node (node (node (node (lf 1597587) (lf 90169349013516) (lf 1597587) (lf 1597587)) (lf 6936768500368374268044) (lf 104576584816600607743361050) (lf 3457357)) (node (node (lf 11879587985) (lf 93469628776486) (lf 11879587985) (lf 11879587985)) (lf 4362592287) (lf 1876069) (lf 8043699236229295472668)) (node (lf 120407060603027) (lf 8412670170696942895236) (lf 7315742821) (lf 136355146301546)) (node (lf 11476967587) (lf 1062963875027697804) (lf 140753864851644) (lf 5682227753418909384712))) (node (node (node (lf 13221666949) (lf 6051252713483388846100) (lf 13221666949) (lf 13221666949)) (lf 12819226791) (lf 6510321693) (lf 3391845)) (node (node (lf 12013756563) (lf 936857586492899398) (lf 12013756563) (lf 12013756563)) (lf 106115691323553) (lf 108203214782563847118798886) (lf 8486421102795223040044)) (node (lf 846764701413228692) (lf 44535120453641) (lf 16040943823) (lf 112163608428616)) (node (lf 125355869642884) (lf 16040714439) (lf 3195139) (lf 6125057697579801018376))) (node (node (node (lf 112710479126669) (lf 91269397528596) (lf 112710479126669) (lf 112710479126669)) (lf 12550824099) (lf 1827035) (lf 3473785)) (node (node (lf 954848893111279762) (lf 127557308317776) (lf 954848893111279762) (lf 954848893111279762)) (lf 15235326147) (lf 66527500738633) (lf 125356808634426)) (node (lf 14966579355) (lf 1044949476249747592) (lf 1859763) (lf 9150593979034708475980)) (node (lf 7046733833) (lf 1008921229187940496) (lf 3227925) (lf 1044936277747367944))) (node (node (node (lf 1695919) (lf 7674566195271317061658) (lf 1695919) (lf 1695919)) (lf 105015911211163) (lf 140752589553824) (lf 116558433779736)) (node (lf 101715631349911) (lf 117111747289283) (lf 59930565173323) (lf 1736788)) (node (lf 88521223381137) (lf 1679437) (lf 206716307144808) (lf 128658162139236)) (node (lf 1417261) (lf 12544308438262509764628) (lf 3408183) (lf 7453151215494289850380)))) (node (node (node (node (lf 2483101701) (lf 882806691430170636) (lf 2483101701) (lf 2483101701)) (lf 8707709974640019669132) (lf 120410684874907) (lf 3391829)) (node (node (lf 1204243) (lf 12349390886) (lf 1204243) (lf 1204243)) (lf 12953575583) (lf 107598678076773038304034852) (lf 116558702215196)) (node (lf 981871590655615122) (lf 1468216364308684866) (lf 7315693613) (lf 8043735281518988918842)) (node (lf 12013854883) (lf 5436465227) (lf 16040845503) (lf 6051198663690790535176))) (node (node (node (lf 9740205143287027277828) (lf 7674566191972782178324) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 4362477615) (lf 1826911) (lf 3457383)) (node (node (lf 46731190509587) (lf 15570763880) (lf 46731190509587) (lf 46731190509587)) (lf 141300197695665) (lf 128108608413863) (lf 116559775957036)) (node (lf 2214846491) (lf 57729259970569) (lf 1076488969238724782) (lf 125357748158536)) (node (lf 126455515504802) (lf 53331750395921) (lf 3547567) (lf 8560027915313891016712))) (node (node (node (lf 112711552835717) (lf 7305793440084505690132) (lf 112711552835717) (lf 112711552835717)) (lf 1396180759832051734) (lf 1827023) (lf 3219847)) (node (lf 10268893331) (lf 14161633475) (lf 136904835916005) (lf 112163071557696)) (node (lf 1318945) (lf 120410416455883) (lf 958565) (lf 119860995244116)) (node (lf 58827831877675) (lf 14698586323) (lf 3277083) (lf 107761266884616))) (node (node (node (lf 5435957261) (lf 96767761055776) (lf 5435957261) (lf 5435957261)) (lf 855787295844155546) (lf 6913024067) (lf 102265050841116)) (node (lf 101715631349897) (lf 125907840344261) (lf 109412288167125515646877738) (lf 128657491050586)) (node (lf 123705863938193) (lf 44535388872717) (lf 136905574121656) (lf 630578722877046792)) (node (lf 26941055082509) (lf 1098995421161226388) (lf 3350935) (lf 6125012663782550487052)))) (node (node (node (node (lf 9463472261) (lf 1071957875780075532) (lf 9463472261) (lf 9463472261)) (lf 4228243499) (lf 120410617757850) (lf 3359067)) (node (node (lf 5570256915) (lf 114360350015526) (lf 5570256915) (lf 5570256915)) (lf 1581121) (lf 128108474179749) (lf 112161729380396)) (node (lf 18143888236565) (lf 15503777987) (lf 15906726061) (lf 8634058113476532584506)) (node (lf 8338730055520019054755) (lf 14027448523) (lf 140753462083774) (lf 7010429355525432049672))) (node (node (node (lf 109961364447364) (lf 6493992585651732906004) (lf 109961364447364) (lf 109961364447364)) (lf 106114751766673) (lf 1576312102422429726) (lf 3482023)) (node (node (lf 86321931657363) (lf 108864805060676) (lf 86321931657363) (lf 86321931657363)) (lf 9445602263833815416992) (lf 1071983720075411622) (lf 123156845821996)) (node (lf 4228112411) (lf 128107132035271) (lf 1007715) (lf 136352864600136)) (node (lf 3288653861) (lf 123709085573321) (lf 3227913) (lf 8560036922513145774088))) (node (node (node (lf 918828891648401540) (lf 7674755343157132083220) (lf 918828891648401540) (lf 918828891648401540)) (lf 136352328261784) (lf 1585320401457348688) (lf 3441021)) (node (lf 13745439023113) (lf 46734412161093) (lf 1117020816129425608) (lf 116561923440716)) (node (lf 53330676293649) (lf 129207314784459) (lf 2007253) (lf 123159932829786)) (node (lf 102815948431523) (lf 1728707) (lf 3244321) (lf 8560181037701221892104))) (node (node (node (lf 5436219409) (lf 91270471270436) (lf 5436219409) (lf 5436219409)) (lf 12685107357) (lf 15772459235) (lf 123155772080156)) (node (lf 50031738724379) (lf 125907571875973) (lf 131407411962027) (lf 1835104)) (node (lf 123708011454617) (lf 114912724082885) (lf 1007725) (lf 936825696562053132)) (node (lf 97318390292645) (lf 14899888278) (lf 3522881) (lf 84671790792716))))) (node (node (node (node (node (lf 1335429) (lf 7305631306099873546252) (lf 1335429) (lf 1335429)) (lf 130304007577741) (lf 52232909840411) (lf 3227975)) (node (node (lf 10805715081) (lf 8560081973902582349860) (lf 10805715081) (lf 10805715081)) (lf 4362592315) (lf 15772442819) (lf 7527172387765978988572)) (node (lf 102815008792731) (lf 8412670172896167502018) (lf 1062978719843958954) (lf 128658296356966)) (node (lf 8265006124671624741008) (lf 130305886822541) (lf 2007277) (lf 134705745166440))) (node (node (node (lf 11074117765) (lf 7305604288900155785236) (lf 11074117765) (lf 11074117765)) (lf 11745452199) (lf 6241869853) (lf 3440993)) (node (node (lf 10403111059) (lf 1044936280431722544) (lf 10403111059) (lf 10403111059)) (lf 106115691421881) (lf 9003074085041038983332) (lf 128654404042796)) (node (lf 10478164982626875817996) (lf 57729259987013) (lf 1957999) (lf 123158187999296)) (node (lf 94569074278532) (lf 14966972619) (lf 17249018081) (lf 82472499068936))) (node (node (node (lf 9887797112474236461060) (lf 7231871355800711905300) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1466419) (lf 15101321423) (lf 3408249)) (node (node (lf 117108257235077) (lf 114362497499206) (lf 117108257235077) (lf 117108257235077)) (lf 13356277955) (lf 66527500755017) (lf 116560715481146)) (node (lf 14966595743) (lf 128107132035209) (lf 2007251) (lf 119860458373196)) (node (lf 7046750217) (lf 1008921229322191048) (lf 3244303) (lf 891813890416492552))) (node (node (node (lf 1695889) (lf 6125039693076896153626) (lf 1695889) (lf 1695889)) (lf 11585104751532957909018) (lf 123709957996704) (lf 85772107743256)) (node (lf 84122774184073) (lf 97926681079912863791333380) (lf 1925227) (lf 123159530176596)) (node (lf 123705863954589) (lf 1053962173398221003) (lf 1693419988264583272) (lf 125359358771296)) (node (lf 1053937981860438178) (lf 12544308438262509879364) (lf 3457325) (lf 6124985642184786214924)))) (node (node (node (node (lf 1597603) (lf 828753600296828940) (lf 1597603) (lf 1597603)) (lf 8707709976289488486564) (lf 122610245066955) (lf 3490125)) (node (node (lf 14027071633) (lf 828759099599880230) (lf 14027071633) (lf 14027071633)) (lf 106115691405471) (lf 59930162520133) (lf 8265060165114212745244)) (node (lf 120409073885339) (lf 8412670172895966150788) (lf 7315742797) (lf 2031736)) (node (lf 12013838499) (lf 1062962225558880396) (lf 17248936159) (lf 5903588682303826657288))) (node (node (node (lf 13221798021) (lf 6125039689778361270292) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 6241820749) (lf 3424613)) (node (node (lf 14161240211) (lf 1044943977549987910) (lf 14161240211) (lf 14161240211)) (lf 106115557171377) (lf 128108608643271) (lf 112161729380396)) (node (lf 846764701413228684) (lf 57729259986953) (lf 16040943791) (lf 116561655005256)) (node (lf 843815) (lf 16040845519) (lf 3252619) (lf 6493992579054663139336))) (node (node (node (lf 112711552868493) (lf 6494019607249497178132) (lf 112711552868493) (lf 112711552868493)) (lf 12550824083) (lf 14967070879) (lf 3506553)) (node (lf 954846693886673028) (lf 13624729795) (lf 8121032805) (lf 128655343566906)) (node (lf 12819095703) (lf 1663051) (lf 1728691) (lf 125358016593996)) (node (lf 7046832137) (lf 1728595) (lf 3227927) (lf 1071957875511640072))) (node (node (node (lf 113261375897744) (lf 87971265249306) (lf 113261375897744) (lf 113261375897744)) (lf 102816351084699) (lf 6913040483) (lf 1245208)) (node (lf 101715094462601) (lf 125907840311491) (lf 59930565173291) (lf 136353669906516)) (node (lf 106113677893785) (lf 44535388921925) (lf 141303956185273) (lf 136354743648356)) (node (lf 26941055131685) (lf 117112149942421) (lf 3522871) (lf 7674512144379207122956)))) (node (node (node (node (lf 4630585349) (lf 891813890684928012) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488437388) (lf 122060489244874) (lf 3424597)) (node (node (lf 1543675923) (lf 1044936279760633894) (lf 1543675923) (lf 1543675923)) (lf 12819325103) (lf 130307766132963) (lf 8265123215508996046876)) (node (lf 981886983952629915) (lf 13490512067) (lf 7315497005) (lf 8265096210403906191418)) (node (lf 15235080355) (lf 5436465223) (lf 17181819102) (lf 6124985639985762959368))) (node (node (node (lf 83572548509828) (lf 87970862596116) (lf 83572548509828) (lf 83572548509828)) (lf 4362477613) (lf 53332690034767) (lf 3539303)) (node (node (lf 46731190542357) (lf 1044957171689521246) (lf 46731190542357) (lf 46731190542357)) (lf 9445602264933595545776) (lf 1071984270166999238) (lf 8265123224305089069100)) (node (lf 2214846487) (lf 57729796874249) (lf 1007735) (lf 9150611991234194735176)) (node (lf 15436406946) (lf 12396576851988690042896) (lf 3383707) (lf 6494001586253917896712))) (node (node (node (lf 112711552966797) (lf 7453367392674450538516) (lf 112711552966797) (lf 112711552966797)) (lf 136902151184537) (lf 1826975) (lf 3375485)) (node (lf 86871620378770) (lf 15235375299) (lf 128108608659657) (lf 125357211287616)) (node (lf 35736342732825) (lf 129206509478091) (lf 958549) (lf 123159530176596)) (node (lf 10994736881380318601250) (lf 14295916739) (lf 3391773) (lf 8560172030501967134728))) (node (node (node (lf 2214731785) (lf 1044936279357980704) (lf 2214731785) (lf 2214731785)) (lf 846779546229620890) (lf 6913024035) (lf 112160655638556)) (node (lf 828750302635278484) (lf 112713432342661) (lf 131407546245323) (lf 1785946)) (node (lf 123708011454621) (lf 100344827939109294114947140) (lf 1007723) (lf 134702523547656)) (node (lf 59926672416781) (lf 134154714382484) (lf 3375425) (lf 7231817308207136849932)))) (node (node (node (node (lf 10000343173) (lf 82473304375316) (lf 10000343173) (lf 10000343173)) (lf 11879702699) (lf 999919527894007962) (lf 3391835)) (node (node (lf 10134659219) (lf 130853024677926) (lf 10134659219) (lf 10134659219)) (lf 175926223028272) (lf 9003074085041039229124) (lf 116559775957036)) (node (lf 18143888236557) (lf 15503843527) (lf 15906676941) (lf 8412724206189379584058)) (node (lf 1351717) (lf 14027448519) (lf 15973728446) (lf 7231790284410349322248))) (node (node (node (lf 109961364504713) (lf 7010501419716539875348) (lf 109961364504713) (lf 109961364504713)) (lf 105564995961004) (lf 15101321435) (lf 3359091)) (node (node (lf 117108257235091) (lf 8560181070686570725444) (lf 117108257235091) (lf 117108257235091)) (lf 1597507) (lf 1908841) (lf 125355869110316)) (node (lf 6375858207) (lf 128106595147913) (lf 1007699) (lf 8043735291414593568844)) (node (lf 2617548809) (lf 123709085556937) (lf 3178765) (lf 828759097586614280))) (node (node (node (lf 918828892453707908) (lf 87970996813846) (lf 918828892453707908) (lf 918828892453707908)) (lf 16644513944) (lf 1585320401457348640) (lf 3473789)) (node (lf 18143619768329) (lf 55530505183301) (lf 136355080093924) (lf 123158993305676)) (node (lf 87046200935750735069642768) (lf 129207314800843) (lf 8121147495) (lf 9150593986731289870426)) (node (lf 129204227498147) (lf 1728659) (lf 3424553) (lf 114358336749576))) (node (node (node (lf 9731940489) (lf 8560036937906308562980) (lf 9731940489) (lf 9731940489)) (lf 12953559213) (lf 15369789635) (lf 125354795368476)) (node (lf 50031738740763) (lf 125908377247941) (lf 131407411765419) (lf 136354475212896)) (node (lf 123708011454609) (lf 130305886871749) (lf 893021) (lf 11141079078)) (node (lf 97318390292621) (lf 14094483606) (lf 3547567) (lf 6051252709085342334988))))) (node (node (node (node (node (lf 1597573) (lf 7674566187574735667212) (lf 1597573) (lf 1597573)) (lf 103915460010125) (lf 104576584825608357357961290) (lf 3195211)) (node (node (lf 11879456905) (lf 12349374500) (lf 11879456905) (lf 11879456905)) (lf 35738356244527) (lf 15772442787) (lf 8265042150715703230492)) (node (lf 120407194837147) (lf 7822338331541218279556) (lf 1071985919098699946) (lf 1884262)) (node (lf 2886000675) (lf 1062963875027697860) (lf 2007229) (lf 127555697860712))) (node (node (node (lf 13221601413) (lf 7674539170375017906196) (lf 13221601413) (lf 13221601413)) (lf 12819226795) (lf 6510321749) (lf 3490145)) (node (node (lf 12013723795) (lf 936856486981271620) (lf 12013723795) (lf 12013723795)) (lf 106115691389105) (lf 1892455) (lf 1409068)) (node (lf 88521223397517) (lf 40136939708425) (lf 61030076833839) (lf 136352327729216)) (node (lf 125355869642914) (lf 16040714443) (lf 17249018049) (lf 5903651732698609958920))) (node (node (node (lf 9887797121270329483268) (lf 7305658332095684329492) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 483379) (lf 15101321375) (lf 3424633)) (node (node (lf 117108525670533) (lf 8560226107782356140102) (lf 117108525670533) (lf 117108525670533)) (lf 13624713411) (lf 8121032807) (lf 119859250413626)) (node (lf 10671579287) (lf 936859236700815496) (lf 2007219) (lf 9150566957436944203852)) (node (lf 3288637449) (lf 1008921229322190992) (lf 3260687) (lf 936849886690279432))) (node (node (node (lf 1433759) (lf 7231844337501482516506) (lf 1433759) (lf 1433759)) (lf 105015911276715) (lf 140752589668512) (lf 8486204919017992585240)) (node (lf 101715094462613) (lf 117111478853827) (lf 61030211084363) (lf 125358553464916)) (node (lf 106113677910169) (lf 1053962173263995074) (lf 1693419988264583272) (lf 128657893703776)) (node (lf 1053944579064430763) (lf 12544308438262509879316) (lf 3522861) (lf 7231790286609372577804)))) (node (node (node (node (lf 106663500726404) (lf 93467883945996) (lf 106663500726404) (lf 106663500726404)) (lf 8707655931444491223180) (lf 122610245066907) (lf 3178833)) (node (node (lf 14027202705) (lf 96768163708966) (lf 14027202705) (lf 14027202705)) (lf 12953575611) (lf 107598678076773038304280644) (lf 112160655638556)) (node (lf 120409073868947) (lf 8412670172896167501956) (lf 7315742765) (lf 109963645616186)) (node (lf 15235063971) (lf 1062963875027648652) (lf 17248936127) (lf 5682263782215928414216))) (node (node (node (lf 7231862348606289805445) (lf 7231844334202947633172) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 6241820701) (lf 3457381)) (node (node (lf 1220629) (lf 1044946176573243466) (lf 1220629) (lf 1220629)) (lf 106115557171361) (lf 131407277777095) (lf 8043735273822407524396)) (node (lf 846763051944411276) (lf 57729796874309) (lf 16040911055) (lf 119860189937736)) (node (lf 6912598055) (lf 1712209) (lf 3449251) (lf 828752500516749320))) (node (node (node (lf 95118293049477) (lf 96766955749396) (lf 95118293049477) (lf 95118293049477)) (lf 102266595197074) (lf 14967070927) (lf 3539321)) (node (lf 954848893111279748) (lf 14161600707) (lf 7047258185) (lf 1523770)) (node (lf 14966579351) (lf 58829979623499) (lf 134155586912434) (lf 128656551526476)) (node (lf 1333122667527847972) (lf 6107603027) (lf 3490073) (lf 7305793433487435923464))) (node (node (node (lf 1140957193) (lf 1044936278955327514) (lf 1140957193) (lf 1140957193)) (lf 855787295844221098) (lf 7181475939) (lf 128653061865496)) (node (lf 101715631349909) (lf 125908377182403) (lf 61030076604459) (lf 123159932829786)) (node (lf 123705863938201) (lf 44535388921869) (lf 140754200461544) (lf 136354877866086)) (node (lf 26941055131661) (lf 134154714497220) (lf 3359035) (lf 81373255860236)))) (node (node (node (node (lf 4630618117) (lf 12349177868) (lf 4630618117) (lf 4630618117)) (lf 3288719403) (lf 122060489244826) (lf 3473749)) (node (node (lf 1812111379) (lf 107763280150566) (lf 1812111379) (lf 1812111379)) (lf 12819325087) (lf 128108474425509) (lf 119857237147676)) (node (lf 981886983952621714) (lf 13893181639) (lf 15906726117) (lf 116560715481146)) (node (lf 12013887651) (lf 6376005711) (lf 17181819070) (lf 6272559592575707807752))) (node (node (node (lf 900803498022609028) (lf 6125057704176870785044) (lf 900803498022609028) (lf 900803498022609028)) (lf 4362477585) (lf 53332690034719) (lf 3391851)) (node (node (lf 46731190509573) (lf 1071984267011932264) (lf 46731190509573) (lf 46731190509573)) (lf 9445602264933595545760) (lf 1071984270166999206) (lf 119858310889516)) (node (lf 6375612447) (lf 128106595147973) (lf 974947) (lf 126457259802696)) (node (lf 15436464295) (lf 114912858317001) (lf 3178761) (lf 828753600028393480))) (node (node (node (lf 774704907479523460) (lf 7674728321559367811092) (lf 774704907479523460) (lf 774704907479523460)) (lf 12886417560) (lf 1843297) (lf 3391869)) (node (lf 1253401) (lf 1613893) (lf 136904835915977) (lf 1572928)) (node (lf 53330676293661) (lf 120410282221763) (lf 2040053) (lf 125358553464916)) (node (lf 102816082665643) (lf 14295916691) (lf 3522845) (lf 7674737322161552801800))) (node (node (node (lf 3288604689) (lf 6494001601647080685604) (lf 3288604689) (lf 3288604689)) (lf 12953559227) (lf 7181459491) (lf 116558702215196)) (node (lf 828746454143238280) (lf 125908377215173) (lf 130307900137643) (lf 136354072559706)) (node (lf 106113677861009) (lf 100344827939107644646129676) (lf 1007707) (lf 747674512212148236)) (node (lf 11068532857727317475340) (lf 14967005383) (lf 3408193) (lf 7305604284502109274124)))) (node (node (node (node (lf 11074084997) (lf 6051225691885624573972) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 6510321755) (lf 3440987)) (node (node (lf 10403094675) (lf 96768432144426) (lf 10403094675) (lf 10403094675)) (lf 175926223028256) (lf 9003074085041039229092) (lf 119858310889516)) (node (lf 15944730714125) (lf 1035941177416278210) (lf 15906676909) (lf 123157785346106)) (node (lf 6778363941) (lf 14966989007) (lf 2105593) (lf 7305577260705321746440))) (node (node (node (lf 1155085) (lf 90169885884436) (lf 1155085) (lf 1155085)) (lf 97318457409680) (lf 15101321435) (lf 3391859)) (node (node (lf 117108525670547) (lf 114362363281476) (lf 117108525670547) (lf 117108525670547)) (lf 4765294659) (lf 66527500755045) (lf 128654404042796)) (node (lf 10805829787) (lf 128107132035269) (lf 811091) (lf 8265096220299510841420)) (node (lf 7046750245) (lf 114912724066449) (lf 3244301) (lf 96766150443016))) (node (node (node (lf 1216014783430770704) (lf 91269531746326) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 136352328261784) (lf 1585320401323032608) (lf 3506557)) (node (lf 18143619751945) (lf 55531042054213) (lf 128108541542600) (lf 126457528238156)) (node (lf 87046201075363972919820304) (lf 129207314768067) (lf 991351) (lf 8634103167064992415834)) (node (lf 129205167038635) (lf 14698569923) (lf 3260715) (lf 8560226073697495678984))) (node (node (node (lf 10805715085) (lf 93469494558756) (lf 10805715085) (lf 10805715085)) (lf 12953559197) (lf 15369789603) (lf 126454307012636)) (node (lf 50031738707987) (lf 117111747289221) (lf 1071986469458690250) (lf 128658162139236)) (node (lf 7084274890716363292816) (lf 112713566560397) (lf 1711434936395595868) (lf 134703329247300)) (node (lf 95119232770189) (lf 14899789974) (lf 3195205) (lf 6125039685380314759180))))))
set_option maxRecDepth 524288 in
private def p16411 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13fa4dec175056d26ee1ad84149373043420b49b788fe003a4dac6190c9a248a4d9c61507cd26c606383f2935f11fc23e800e935b0f9c1f280af05ae04c41c78153075e117a4d5c3d3082926a608689a787b2105a4d2c2790b15264e21089929287250c14f416582e6059403649a381860fc24d0c22f0a65267e141829e933b077c280499b8afe14d44914999889616624cbc61d124504960ab8124932b11bc2794993879e102a4c8c0030349263e48b806c931b009c02c45bd805206a2038c48109fd005e0388371002e16f24c5c223074214ca224c44913130f6420a4987828e029408849858a420e32207c40f11a9260e110823e91e3021c01088f093030f6421e8414808f01cc00b8373008d170628b85c092ff044408a80ad082925f6047823e84c3121c130497b8912153a101c2030b1525e603380d485a3110423142cf85a20b3c2a7439d873a0c7a4bbc3d107dd25d6047824092e7018414c4971829a01b24b7c461030925b6156858a92d716842208598808b00441988373006616ec0224969813a039c064414f829e03524b3c5190a092596493829c806b03b449e80030069250623d849c9223168c2cb466382a20a62330c22102a2255232fc3d10bd9196615f83128caf05344a0465385960c2a2e0c47b0a09082647d81a8840f0824103858a876b17041da45ab92220692081c0d10b56040a328c3ab058a0c7a324c299045e1652107c51b0419082e10785890415190628c858a8147028c2a7463b8a360842319c57f0bf60a7a165c2cb0592153a316c59f11e918362d084410b29086e306865c8277086c09d44f38aea13ca278c57509e1101e2bb840687d315541f443eb8aaa0faa1f3c55507cd102e2bb840a881315dc20442658af209922b5c5510ad50f962aa83e48927154c249448f8aa6123a248c5530921177632485dc8c53192431646098cb2195a2fec6590c11178632c85e08bab19642ea45cb8c82172a2e0c6510b8117ee2fe85fa8bcf17f42f345d78bfa175a313c6290c4d186631486188c1b18a4306462f8c7618ca305c63b0c15188e31d862e8a83198c2a045f38be6188a2ffc6530bfd15fe330857e8cbb197c2bf46578cae15fa32dc65d0afd18f632d857e8a8318f42a0496380fa006c01a449f8ab2127a2b7c5570add0fc62ad83f0893b156424e44a58ab21292250c5590941128e2ac84a287eb156c1fa43ef8ab60fba1f9c55b07e515ce2ab857292c3039c4a548f7811223da4afc5a10b152506117893e8bbf14742c545d3828203ac06a40e38282038c31b4261890a003a0eac521041903a60a080e9128104ee09d8261020207542ef85d292bb084c040824092b7052c4aa4959813e003a4abc31907f9171e00f803880bf171c02f40f3803e03ca4aac08f073e01b22dec5bd008d250606a80031281181e11182408c030eac20045b78c0216da301c6030ca6181a4a9c21f00d92546032806b047d253e00880468c1f019412043b58c1e0ed22e4c5c900bd18fe0308067047d17062e0805e8ba3196431f85408b87018403382408b5717342e840018002017c2e185aa929b062c108494b813a24f22dec5bd00bd07fe01281ff1293062c0d2494792860a8a021c06f008600cc2ddc5bb0b7d18e611a82a28be319642f845df8c72177a4a2c08b0481250e32385f88acf159c30ec57f0c8a196432b45698aa20f3c21085688b6316c430c45ef8cb218722dac5b50bdd191e32486468c2719643094941810a03a401a493f874201b249ec14d01a916ee32085ba927705d415d45bd8b8219442de45c58b8a017a302c6410c0923de00f88f692730e6c03645cd8c82173249bc22b036124d631c85d28c03194430045c38ca6170a2d6c05f0b8a16b42e680d08c6f027406a41e78cb218da0d5c22703cd069e0d38005035524ce0528116868300841a04931810e08fa2f6c55b05e20fba2d9c5b30bd915c62ad8570925f064c0ca854e922f09fc48b492d8aae135c2b7456987ce18642b485b18b621932495c04b071d24a607d8122924324842f745af8c8e16bc2fc829c8beb23ec00745b58b6a17d414f49278bea17a633185e8924b156c1e880c307e1248e2a885688c2b192430a461b8156153a2e7c5b10b9d184630886630c3524863318642923f09c4139824b03c92476004800b0911246e0cc89198452079248bc171009604b248ac54311c5189628c835b070d0f2e32386490c490f161e280650795244e001800b060d24460c6818b04e9243e11381e4921b0a3c13848ef859a23ba485c3a3059a0da2484c0e3013a0322483c7dd06521f62482c27904e9240e2d1890184fa162a47fc4ad0a9d23f62bf862d0c92196a47dc18d031e153a47cc54907f503ce04280f300691886328862091ef0d1401c48f58aae15c2479c067030523c61a1803891df0e8c1b048ed828a05fc0c085a90b150d060448341007123ae2bf829d0cae19642fb48e98a421514473c2810b1523962a288e384fe162a32ac57f0c36198c32a48e18452079a46fc19103c523762a885670922236e322862b8cb218aa2f2c57f0bca18ec32e48d98aee108c1a7840a8813107c20448d787760f0c03648d5815a044a469c4b5045a06c2468c55109a215aa467c5510abe15a2466c3d507ae003a131c579048e0a1413141b9832208940dc41cf835a073a2b2c5510ac9) (ReplayFast.packedGroup 6 0xfbc1ea83d306d12b561cd83c895a7132c36c4ad186d20e6c1c7495987de0fc41638958959f002c1b449b185fe26c2566c27d13b91c0e2a885530e052b2e14289429593167c2cc4ac780d20352562c21d03d12b0e004800b03d201ac1b44ab180ce01a45584ac1935a15aa55fc2f30f110efe1df806c928f155c2d2858a9247251c49149958a16265255ec16100d92aee16b84bd14812ae60b580cc935b191432686130c4e26b255bc5a30b292ad623c84ba9567186431841998332062c24f4ab183d200341b44aaf85e628c2556c147014a044a555c08d07912a7e1478a9e95530b541b44aa781aa100239ac00f049a0f742a747318e621cd2308c3cf132618441f24869939a1912385c07b07691c1638288690e152a9605a856895470c6445b4aa18476085254fc5a30b3127762ab89dc953b0ef423149439286233a54dc3011533068c25146ed8aa215543764a9786020e3a54ac5f104c52a4e10e8240952319142b2412382ae048a547c50b0ead187630e856a94e3261c20046cd8af215d43664a438e02142c3844a35897e29c2434c4c7146920761d7881c857f146c15f47d1865a1f42429c85310d1253e2858a428e6f05bc2334073897e1cda022c5a1129d010e0398044802300440214193832606d2512c14b144928ee28d8a3a921b09dc48649bf8a2e26fa546c59f0add2a2e2d288f48073006c01c440f8296103a48dc4fb12352a262cf859691bf089446f4a878b021652542c10d08312a0e0868a81882e153413a4a7f82ea11a253ec10d14ed29ee269856e843f087c0db4a798012000c0d449fd831206d24fcc47b0a2e127a4d3c9fd0a01241e15489f8916f0f6422583f89143112c4d3486d8b421662277c8af116e13bc450480990121dac288874e90131434285874c8ff71fec404886c903b0cac45c47318e62241a3fbc08704811cd63f08731903a1fda262c735098a1cc253bc3d3082d29d60a580ce9253109449444838a9e0b2c241800e93db05241358227014a0a6408b83d913da0fe2302c0a5127916fe338819f0cf90afe0ef820c808f0afc1ca80470b7e18141894a738a22123a538c55d08da292c2b24a6b88420f3c1f245af8b5e15aa512c411022516b62a28400826b04d42d6496d834a128a3fdc12102361fea2d6c0770b590b462d082d081a304d404a80d0917b273c18348b991720cc419988c6917322e419a88bc8fa30ca43e848c98c9615aa159c2b312d923160e982628b6316c42b548bb8b620f92434c8bb06662322429c327065a230a40ec32b065a232a402c42114491fde462833511911f4619287d08f8311bc28584908f7715241fe47a78f821eea3c8c4e309c211e4251478d8f1a21a408f88048f1b048408d87f681bb037440e478b86b613fa3c4c52100aa0e3a1a8c2c106a117fe2ff87910f1204743c745ff8bfe1e3408f87a68bff048408d878a8b73109c22e42e584f629aa00ac01500660b942ff85b88f3f0cac19888528f3b1e7c191879c94df06ec0de87be94db095c31647c183761f024f2c28113c929ae086812a94d30a3c533c277057129960e081bd1101066e2a4854d0335298e13c827094c309a41274a5f87de033201bc01b00fa00da52ec3ab063d0dfe1bf82c706c127b614789ec94b724bc0d84a5984f6162a16ac3db05aa153a52bc2c70056003a09cc3530891026609c809902360364081403980fa00e252ac15914a7250c2b54a5182fa0f042344a4f811a119a526c281025a04c404f811689f30e9c27c82d506c527ae2d089c7129e038c4f54a4b8c8a18ac2474a4984ee162a523c55d0ac924062d48900803b007401d4a4589be15ba521c2df148311bc2474a3f87b210541878400947b0d6c1c64a3188f228c251dc47b03b2140251cc0bf02610bee140852100aa0842174c2e905f6003a51bc02700b928d60d68894946711e418c84b89463135424e4a2f849e153a4f8c9f108b927ae1e889ea945b05ec1de846a945718641f24a298a3e15642c547e3905604743f14a2788de1242512c3cf07cd288e1e9841a944305b412e4a1f8cb6188c2474a1d8af2182250dc5f10bd528662af82531246285e2d9864e929f110423345bb802200cc2dd894e8ff3048408d87f8936726cc31e49d193a20f9250ac5770c11284e2d388f49013047c4044197832e06642a742c985920f4418684d5060d284604783c6941f050c0364a0d811605140364a0b843a08fa504c18b03c5281e0a1822105560a62502c01f006d1cde2658736898b131425f87329407236c2b24653805a194a3f3c36f06da1f9a4fcc9f904bd28062a889ff8c3a233a4fcc14313f127f6283851906c127e64fc818493f7036c43049f98b4a095c47a49f7875616524fac029019927ce110829893e3189c32e49ef921623bc28c850093db112c08b49eb88820fea4f4c0ab022d279e2d08594861f0e8c1874243829209ac1138298847b090c031823c93cb015409849e38e1a278626687008cc30aec330846a93bf11b424849dd8b4e162a067c09f0221032e06780030195276e26c856e93b30fbc2a4849c93af0f4c1f749d58b4e095447a430f859a0c7a182c305000e0c3a4e9c08300b5274630c865c939f0f4c1f849cd8c2618ac247853f07c9272e1e983f29393043409749c787a20fc24e2c35b1301270e0ef8904938310cc20b49bf88f6)) (q (ReplayFast.packedGroup 6 0x135c299873d044609bc15c854d024e0ff419d833712160e22048c7510b3e155c52c81890122102407585090de61bd438487010db21a9c20f85530c1618f430c86290f220d4e37582df14d503ae2cf855714b209ec0868353133e1534075841b137209cc1c08451052a04b40b5806c8813167c2ab8a590a1206240d286f30dae1c0433686f50aa6056420f860913e217dc3ae43b78aee15d43af419b85be1022076c085026103ae12582670e7d024638487510b3e155c52c8509031215d451180f9021a29b41788a8d097a069c11e8091052a166421980eb0aaa109c252874881d71b9c371869d0aa6107c56d4091951a135c2cf88f504f606dc04883b708a60c5c48c8ab907f2039c07680eb13da0f6c0cd8131068e009c58f4091951a135c082810d0b3e155c52c8533151209a4554896d077e01b41c2834302d6024255dc1ad09552ae62cf8a89156b0eb42cc496d820a0efc4b6806c9447167c3a8827b14da2a3447a81a505e21d2c511854d049609341fe833b062a0cdc485838900a2003a511c27b121e09d413880050012089c14b891916251d2e07380eb02550bc6178874a933f0d4c13d890f04ea09c40028009044e065c14b806d07a62ae21a9c44f06a610624b6c04b07112466229831707fd0efe1db83be8e0b0c5c29944098e0a102246cc2d712ed22ee0868a228f231d2c55d8a8c8ebb10cc4cf85988ea7021401e47518aae167c0c4827b0a46162a3a4c6f115b61a7a39fc91915111976095812d004603320c4c1a50311195626c8a8c8c1715d432e41898c162c5c2cf81888c172c9432a86fb0e120c7437586f50b3e1afc370860b13b61b6239ec22912211c8e1ed854e86cb0e941b247058c3e185453546ed804e04ba36dc41f0ea51ade35b87548d8310a421386da8d6f10b43a44655834a06263868189164a1bb4592831d0de61afc4ff4617875e10cc22d44a188f2128218ecaef0639184659384068c170f3c1a785b185b60ec41f283750b57182c30b44ef8abe26d453544a58caa10261e7840887d30f3c46c4307800a0034183431d863a10a420f873c863b1cfc2118750831306240d2c44b13510626386851d03120bcc4b6830115a20694251849d009609ec2d581050b620a5403683b7070e0d3407c84bd164a154437586f315e215ac32285ef13261adc30441898e1a2cb4252818911420c0413d8b3b162e168c2ac831d05ae0bb459c84ef05060fa218ec18911420c0413d8b3b0a3a0c721f4c56b07d22c44391431d8b56128a0c4c10d06020c7417681a5031113be1e68b1d0a9d06962a48b228313043418e82d7094a0624360875d15ea1bda0c4c10d04f62c5c2d1851d06020c7417684a504b203e43c8849f166a06942d881890b1e12dc3828af1165a18442774791821a0c0418e82ed0212156425e84e115e20b5c241856b079a22ea252cb250dd50c7608683010a3a0c7424e84a508fe069218ec10d0602041413d8b170a3a13843c881a50b6200340c482950b1e2b4455a804b063a01b254bc51d00a22a5a180c51d000e01441808ad0929329ac37a45b192920694125826e87d316c41f44b3b8a9611fc487475d884e10843ae47238c8a193c30985fb07ca109c210829f0e452ce613d827104962c7a308c2d7069a184437a4b37884e0faa59ac199163d2cce58e826e96630234495496d801a001c23e896c965f154430446f38aee15d43794b2d89a21b62595c4c70e0d18762a8861c96532c741384b2788662a7a592c97706060bbc1e88b238e9e2c7a590c3d10a9d2c7e13d8b1d001e04244874b1d849609340074ac792160d945638400963704ac097807f0309266e327899a95a32b441c6491f8b460a3c48f827315cf08a42cb491b8b02165a3b8c26f1236153a3b1c2c706c51d3e2ac874e8d7f2b9c35f46b78ec6143c35b46c18ee2143c3604b1982e20ae257cc0c315f12abe28e8aae962f156428e8a58962b23ec0d2440b81f2102a589cab900d92c46057815302552bd62bb8af48907003c12584828e9f092c23f854e8d7f1d3c28a86be961f167c2ca4b0d87a20fe2585c76b0a261afa584c2fd12ed1d2e06183f4824710ac09147478e8e108c20f874a8e8f1d742148746960f020402b4b0582520fca487c275121e09c2377c6f1083e1be233cc6790cf610943774679883e10ac33c49978aa2265a581c3b108b5159e2a885669603152c1374adb833e2b6a57fc02b061119d633a86dd086219ea33ac429085619d257ec3d315f700b401483f291d708d447546af8d5e107c3584a038a16280c5204a2b8a261822318ca2b0c6123f647e8a4095f305b40984af785be0f9232ec50f0cb92bd61e789d095e70b8c4e64af18842109c3774aef884210b4213874295db142c28786a2936f129424f8301136d27462aa89d095cb09ec0868ae49573012c0968ab9025d2bae18c83f8929f132c4a74ae18aba2b82574c02500b905ee0bd8466950709ec5414ae78a1e143434d437780820dda572c4170d2315142c545e58bca07da344cae515ce1a24214869095cf10ac218873e95cb10b4213842f0d192b8e01280588c67055c31942a18aea15544cb403f8bae17ec0ab8279120a09bc07c8283024a0a8401f823104212b8625f8564946b144451a4adf859a0e8c1b14add84de05240894adb8aea11bc2858ad991fa124256bc37b0736) (ReplayFast.packedGroup 6 0xe9c08783608607147c1818a989677077c13c82bf1673084c56bc08100b10bf617e878915ae261259ac44b0b292c9e2158608940b021450246018c02165231ac6f9033e1a822d9c5b30c69182e550860a964b05d42334b2388da287a3bfc785066e1dfa3afc08b0429110e0b4844308cd03ae28580ea8b0f161c3af806d010204c20bcc17908d512de25b84bb0632138a58fc51b0902140255dc56115752af624085290a0129c62ad88e6883b29c420e4a7585a610341b4441b883629d420a49cd939a2a4255ac1db120912d629484b4836300340d84ab3810a0602506c3ad141922461ad8a84910b11542cc487d8a5212da3d9c1ad15791e9e43e87a70f6521f643e81c1037a221243ec87d038e22420afc45902bd293e2c4812c9447156c2c5401b8036288a512c3d1138e0fbc0158968914b271c01583ee911b00ac06448678a36077c139826f0a9602ac51285048fe7048408d87f2906b2ad42994229845207a2416c561035a2aca410c821111222940dd8894904320840e481bf1119208644081c310f1200e2d18a7d0b31118e52784628feb155421786088fd31fa408f811b10051fa63fa812110cd1f9641087e88ed31da43f248298fde20a408e8834904b208c08e882e904320c408e88248ed3208408e882c8987130c267c4c7099a1da2261c76d09861dba019c4cf0ed9004e0098032963708ac52d4b198012032234bc4230d2d16f647d85bc92ff039c0a7497984fe04b20f1c19703c51d8e0a4826b12fd0b2e1cd876284cb091c1324225801a002c1654191832208940d840a995ce06dc054897882832c6c0a0812a95b7145c56d4b1786b6106a20bc43f082d08b611681b6962710bc4cb4b11874a0d82585c51913b92bd61af841495e30f741fe4aef805a037a4c4c44b13112bb609f808d12712b9e49781b485830e64160831295b711ec2804ac789022672255c07b054506be0d784aa957b091c12848c1864e23023e2c7b709521f12559c247050a0942554c99d03be2c024cec51b1339034606c80d0930b01544c244f18a1613c253fc5a914fd2a6e2908a9a9483142c52042bf84f20afa51ec519147921fe28f887e9457154c5154aa1847608e40364a8b884618f2234c5a108d1262e29885968b37262c2cd4a818b2e08a430c82730156044a506c223141929f6149829100d911a621f846894db055c215845c94cb01245504a4d804200ea429c50111be12ea192c8530fa60c943f04a2787fa0ea41fd4a2380fa016a508c47d05de12724ffc27f02ea04c2224c415083611240a5806c913f0f4c1eb811690ff11fc0d0849e833306640f44811827e045a407c131025a027c4fa480b821602ec09745b18f92221c0de889286eb160c098421b8762109c2d883750a7a086a0f6c1ed113e20440f8888283db202c0f681f3101d202e40581ef10fd117e213845e8e7b042c39e49f1843a088c2804991843a078a42ec147014a03523d4c149022d1e96004899081bf0b1c00740dd81be20d406e87a281bf1ea43d280df10b91ea606c80db0f511f66169836087530ea418f4325864a1f624f6c10b001d041e083841683f314540fc47bd8f7a1ebc532887882a305441ff490786520cd43e247bd920e1ef20d9c22d0365267e0ac896d885225b2360c6c1163525b61d8845e920f071c0dd87b691fb096445948f5919a003c05f83f091b704c40978161022d232602a838a8f7b223453287bc8597093c16540cd80560332051c0a101451fde032806903091d7e0b58abc8d83051409546b78d821ada3a8c54f014e0ff23a4c049025905960b2806d0092293239ec3e1082d0906140847b0a36077c2808241021a2a042c9827284831d7c2ac847b0a36077c2808505074e09041b082c7093a23bc3a482810a5a14a439e804904221fdc50887508f231b841d886d88ea3162c2cf87508ebf156428d875d8502257a120c74908f6146c0ef85050a020a0402a8a9b05f60d64109822303420904045800f021204b23a8c34709c11cf6296806d052e1cf23a4c5590e7f146c481473d820a09ca39bc2230b2d1bbe048896b052e0a54377472b87fa053c1fc44bf897e1c1a37fc4e3116513ce0e884f28de7043420d44f3869a13ca377c5a103121b9e231846b088a0592278c46f09e11306260876e8dc7149430646db82de01120b9c5a5088205cc4b546a5851e25aa311c5a902ea11aa0b9ca8b0e6e119c0b989068bc317840fb427184f60a5c08282708c330a54573826e83130f041dc806c8123062404886ff034a1b6c2a885750122062457686ef13fd0d961b28ac681231bec048841f0aee1b6c2a986190d4a144c4ff461981221b6c2858553083e15dc4ff44918c461242048c0910dea112c53e43b78a161862048c6e303121be437181890d4602440c486e30dce069437f83b70aa2109c28789fe81231b8c0c480910ed91b8e37d86a70dd61b6c21381a50a26154c37989fe8db702443864629956629aa311c623119118662b288db144d182e58c806c8bef0b8c16f872a8123024437d44a580a204c2241c4270dd5066e5768b0a824f109c35740eb8aea23f2048c18904f61d44048891f153e03e40868109020a10cc4ea80d501d6049c0cd4409884e1b6a0cdc7010db21bd40cd86ea824f155c1e8897713622a34175848309bd03ae1478ab9151204342cf827b0ade))) (q (q (ReplayFast.packedGroup 6 0x71c3dc474982e21d223d9c1e104e91bb601586ec8e9f163c4ce473b84ee2d12399ca7d12fd0ca619487df1182231a194c81d06521f6a268c4d905ee15bc2c089d887db15643a78734826b156c05183ed0bb1048614287b3142e04d208fc1210fc5046e08d811f023a20ca08dc7ef0236201a090c7fd0242046c3f84033916600cc26684d10e6500ce019873a881b10341d287d8941f02f41f943e18b42262a1efc3e107be003a506c97500d60d42022c5a10089259642d83a71339250e01281a891f3146c24381dd0a0109a613c81df0c7504460a482690221189624284870179185e31286171375232614788a384ee09ba0b4c16911f1221e464866c83df07bc3f746038b2e28342cc4351811e0f22160c3510c060b023d5c5a3051e1312363c0550a422b42356c5130a221ab2324c9f905e613822edc28504a3094414f426584ca15ba2e6c5770af21b1a132c3d112ee2bcc1328225066e0ea22e3c28512ca20b22dacb21143620b2075c55301d514360a5811484cb0f442b88a2507f5050e13c86cf04fa050c132850d0dae1bec07d8157050a16d4590450d941e1bd2263c64d0b32189c2198a6c84cb0a0434042178a5201c20aec0850b8d04d62ae84c70ac903463ac850d0e81026644388a30376224a04ac471157501de1428247119e250c50c86450c9e036409b809501a217c42fd85cd04c6099414e85db042e046c04c8077026a10d40ae4463874e0d82228c50d0dc105a61d487ba8287050c2c1844102d209e413e864912d5050e140827d0b06050a0bfc0890f55050e220846308ce05fc0a18884808b1664168845100892c962bc861c96430a141324a0f84f209f42c18a0e8cf7109c33d46d58df219f40ab86d4930f0f644c34af787b2106c4e34a0f889622842cc8149141d2bce2b88a2507f92a764c6820a89f313e420a4987889622844c383fa938303e44e049ab87b2112c59a88a11356261c2008a3f0a522b7a4fbc45313ed02f605e80c5001d26062408980950314445794451811a114252ccb4714b1282e04e8a0a8fab109c57b432986521f52532c55b1641219e13c886692df05144b7439984fe2992092c42b02490d461cc835094c316a45924659872a196243ec48110f916962d28a9c94a316845a149418a2e2502499c3d11149051e0a3893286470a54540421b8aaa086a023c323008d266e2a8899a923f02ac530412788ae049a310c277123d17d62d48a508bb300a42fa4439887218842ec4b4f868a0d0c3c4422b845606da4e6c42905c627321c3c45b080e0ebc1a6838690d321a42b54aeb889622dc56f89aa924f249c2b84a598122148452c47058b46166457583f905221c124bfc5a312fd292e2b385650a76292a17cc0c505f20fca43cc40f07f916e60ac85b88cc316a413f866110f12d3617383ee95e710b45794b0d86322c323dbc521134911461d087b6889f135c2b943578a3a0d5c176838c889b0d6c2c085050a0615242c6841488931124036845110051126227852b156d0d76224835d00da041e22681069697067c38049818a5201c4283851b11bd1196053824e8597145459340e387a6271c21e898105960fec07184649693022c0c242cf96820b3a53ac3fd013a1caa4bfca750b31249e1e889c707de00ac184800b058a0fe44bf83fc84a3249c1284b478a3229625a2c28f14ea2a7a0e7c19d039d1ebe28b87ae8ba315e412385d08e5b112c1ec89ba8bef1fb42a48b1685bb17dc39682dd0e812c0e2148b02896312c41164b43888a2b36297859494eb168c15b82b5141a165a531c22b0cc5283e32485989417039c4b0888501a918f609680230255123e31e853b091d16ce3d985b3157526f628d8acc8983027c089437f8a0a084c1d3837e80e701cc26884c10ed91e2e28c878a9367007c01d497d8a36077c13c8212927f0b8c53948dd8a762372494c5390a6a10bc4d94921850204aa482c5350c39239e00580070191232637580b50d0122562c08589056906ce0d9850090f316a413f89bc8bcb145402084310bc9128e28f84a290b7146c0ef85048fdb0d6c4b347eb8106015a3f3c52111911ede1178a0e898b09fc15c4073898a01cc39d47b5810207f450547af88f6128a3d6c08f0f5907960f48a6303c907ee10e81fa8f5b088c49f4659864619620fdc1fb12f905460cb81e8829b05340a847ab868a00f21bdc3a514e90b2e1bd82ca8f4f0a0402481308e370fc44d180ce86e315d41b845bb87a20fea1b9c3f7125d072613c81c886e315dc2bc871a86db1f9c42b430d861a216c1b887ec861b0dcc1b687ea839b001c18f41cb805a0c320e2c06f0b7506fe0df8889112a06f43e541bf839607140df87ae839721e40e587b6839324140a4826e82d305a42334111815604420e1c7a7039207340e187a7039207343d641c98f4e07240e581bf0f69070e0e187aa8fab0cac19187d49173021c01e487782ae24a2414c8cf1242098a3fdc7fb1051218e17b897683e3095c2b941ef83e207bc41d482b8a42239a1bcc04106f118ce21586328fff12f419688b88fc71f8c40f47fd8ffa218c08f882a839b07140e681cb10ed1f9608f87fe8f1b1e343f244b5890212d24dbc51d136d2d06006800b049d2cfe28e849c8c170a04305410f84f2043c59ec1db1665043e007810f16512a6623d800b03be09344ce85c1120a) (ReplayFast.packedGroup 6 0x19a429386a8880b143c35343b788aa10121d2c50b07490b9628a842d05b614e20a9c15305c90e961db846f1406067416b83a48d2710a430e4527850a2952238c50f164d06be2388527035d1a2e349868a8e9309f43a441218aba04820afc5350ec101e603c815e91bb1f5c4db459d84f216723ffc08d12dd1f5e23e8a92870f107c1c3476b884e2b021bfc37f0a01123e2a9848e8b6715842d9403f885600fa3b2c4270acd0c8e033832284370b6c10d435d87b20d723b0c57b11b91c6e44f871a89e7146c59d415f826e057a1d2c73909e62612067c95906c601a406783a48eaf0a841b88417863a1872088c54d0222105a390c52f0e650f8e2a8846f14060f8c2a046b38e421d6435986b50e2d0c6e005831b0ffd198614b829500d91976488845314f915f60ba89ff013e25e2221c661124a0972172c10d05ca197400480a1121d102e16b840a85e3030c49042d18aa2110c58942a193c60a8448382d1165a158c3b284c30ed615d43eb85090afa20240cd84cd05e20a0402a8757119e26b41e78aa30ec11f5e2af89250eca1f5c4d0490785a21b6c15042d193c60b445968907099d278e596886305a3158c4f182a1165a12f45958aaf008a1adc3a082d101221b345004a2d8d9a18224d0c4cd0ead25c635988c50e2d1d9626687648ed713343b543bb921a103c2a742d1955e1d0435f42a185420eec16848d78b5228b2150c9e10542234e4318b2c85432784596897111a61c24228855f05421baa469cb2d0c16197c33a43bb8776195e596886313c10eee59686570776182a32bc7090aea2684353850f14010eee1dd865711a51a4e20f868c8b372a5434943e18b360ae21e1c3bb078629f43ef844707c2235a4d0cb2d097a27843a08b2a92e32abc59548d392d62684306465787860c644b584410c1a195c1ff4741863221fc23c88d314651a4e3a084310d25219601483f48fe70fc45a680bc8fcb01b44b8845507f51da63b487f30fca2192483c31907a229d44e348ab95220f6439e8aa690db002c3ffc3db0e5503de07b820c8faf109c4cb474580fe084234bc52114451a3e3a286970d1d1d1621884250e89044621f81108fa31c2435386d70d6a1b3a1f6c47907a224cc4bb82ef07d90446088886c8dcf052c37347cf8ffe1f443e7832f0fad0cb648387c7065a22aa4f3c0bd138d1d9e2ac851d12bd1c9604887670e4a1aec35a871e8a73279c29c4a95885e10b434749e78a7a0f9235ac1d3105113e62a4843f09f2279a357c2811451049e09386af08421ad2549c2ed167d1b9656d85c10a560d8233bc4510e11182e305867708561b9251fc44b147d19be28f89008cd319bc2878668869f1b84384834f0de906ce0dc81b282bb018c02c40f795c6084207ac0f702ba03d20c1c06500d2060a53bc429132d18f613f8af888030f4420043a594ee0e944ac405b8c7a016c4bc4a9187b2041a4acc3d30835250e13f8130925308c433d43d58286084a17fc8a512b10bae17f83f107de0bac05e42ff87aa233405e82ff07e919ee10689430421182e217867a888702d449441798b42110c46b8178875b0eb430545318a6214bc0364a8b899e12d618c84b4950f09e4554448d879e1232542c35f09fd271602a812c81c727140714a838b5205d42624a73938a1c220bdc43d02f519860ba866114c120d62ad88e28e5310ac2b34687906a165a0bcc17900d91a16342843108561ca2342c68708521a12479c06311e5294645688191162011c454440588a601b21ebc9cf07e20f5c41d42c1880a0b02301c5a30556180a51bc453159920ee41d812e94371ea4442811693ab1ea4262495d822e25e20b2c445088e0a440b24225844a0c223b1c35b0ec5236e140805511b51ce614087388ee32574106414190ba0502385c14b08961b9e2078113049a1dc210cca610dce111c4aa413d872e04f410c870a8e47121439144f7887e13da022c44100891b9e2d086e68f6f1edc5a386ee89eb112c13f89d507b22b241498b0f0e7a26244ee80d509ea2b7c200431394fe1eb418949d98a42240a4e8c05513ca1e244c28aed025d22ee1dc88028a73274429c89968fbf29444014631885a0b8c3ef85370a7218c4539422995022a420f1c3f703c507a60f48229044e165a205c28100aa2614097834d0815214e2408852912309fc58547638a32085a246c5d1091a29aa39cc52100aa084a387c1d11529141e24085290a0d0116022860c8b3b077c580885a874709ec08688bb06be2ca202ec05d146e00943d7426b874609ac58b43a38a320d6c2c98502859b26ec44885490599090e12185750e710b361ad87ed0ec61062121c9d90e1e0f6422588a1116e105416683a3063e14a446382430b3928661ef8af5001d13de5428ae509ee2a0a4e4c27b1391285e130854e93f714a456349e7887e279a397c2950a5a165a387c5770e1e1cba4ecc5770e5d1c3e2258a9f0e1d16562948594939b112c5644467887e1684233470f8af21c3a4a3c51b0b1524ee22583fa918f12042948a870a0120ee40881308117022c5494659811e254a189c5a904fe24ea161c65906260b0c1f2479990821e640de883a9183156c4af483393f6213a1cac0f916410c4e1ca8312903b147c53848078aee2a2a3fec28100aa148410a47f18502147c4a347e38b42165a3efc51113991f6e142829e8fb3)) (q (ReplayFast.packedGroup 6 0x12f44a082a0898316842948b1f0b2a1f8c0ec84c0831306241c545b987b2153a184c549090a0c241f944ff8a0a13fc2968a088ad31b9416385c08a4f0edc300450f95be22aa277c3dd0cd113b63f488250fdd130622382988293053c0a441ab91c206ac2cb44b1868e136a0a4c93d0b31045608a814902961662247c4f3004625f2246c1ef107111de1308a85001d0fb629b83ec887b120429488df118e1404531891a81f32c8407c8262887714644af440988121d6c210875481f3074407c85f6885f154c591427584ea1304137c26f029209d2215c85d02550e3656a838c884b10f450c4423887a0fe2106cb390419102e215874287db154c56c43e18aee15e438c43cb86b2259a1e3c6ad0d7a14543a643bd8416085428d81508067138c01943b58ca21cc21d2c55f0ec90d9e1d4831f065f0cbc1fd432d860a0cb21b2c36500160d9a0fcc04103f1047e08f85fe864f06b4333411d8f1a17fc19387e90fde0e9408e8822875f1e7c42b832710b10db63ce87a0861b0c341b68854874b20bc19388308667120453243318f2606ec3ca432f80d218da195c32b06660cbc19887e086671f7419988ca872f29f41f0411f823e06f43b44395832212c456d433584c21402196c28b0db10cae46188bf066a1f4a194c32914de1ec40e088828653223c3ec887a81b7036c0e0883281b7212c06d885e80eb0ca43dc406f80de01d44004329912e0cc444d42d98f72225c19388988303018c033818085171f3c194419b83360a2c19a832f0f850a2e3e5833111510a2619682888113022401e42898f9622c419588ac849302341e341af844614ca0cdc8b10f8e0ccc453415387a2271c4bb833714e9048e214842308621a52081c42508461a32080c96d07962342071c3bd157d017e02f8708816f1914323862b091d02ce309848c8137039c03dc3d91275017e022805f00f613b40598b090abe15d415084050201017e29384ed00be02cc584807b0dae035c07180910232157c15085650c8617a432280b70a1e026c35440e38122157c15085650c8a17c44b840b389da01ec05980e28203182c2b340e383360a842ba81af0c3a038c340842f0dd502de2af82a10aca19142f8857512e21d9438f88c50d7502ce02f86d700f6249436d857503360a8430e855f0aca19142f88091075e02442af82a10aca19142f8810102060e54450407b82a613b409181430dae0a843b383a50abe159432785fb0c9a189c32286130c860dac2ba85510df61a045368157053e0a8c22f828b051201ec1cb85c9076a17cc21d83cf100a13bc05b80b305b2000423b82490a810e9658486ea82a71b5c27682a102462c240a18153034a157c2b286450be2228407c825396421b3a0a9c2a10ece054c3754155900a29ac057840a82a7148437d81530de9048e09183a50dae0a8402285b881c7157c4bb82d701c6280c37884250cf9048e09183a50542290c2af85650c8a15d42b44123874a13b436b82a100be01142af815512ee048c16b8a030df105562ba8a8f024f182c30e41238286157c2b2864d0c4e19142ea83d107e225dc05782d705d6280c0aa81230cf9026e2f8828516422b2c099809a8207049c20f88c50e25026e2f8855f048e2c841f6825301360f3c08143af8eca0ebc38e88c50d7106be2af82a10aea06bc305819b0acd06be2af85650c8a15444bb82d714061a8c37c81af0cf916e62af85750b72182c2b3850b0d960a1436a8a528b73157c2b2864f0bf625dc16b8a030d961b543ed45698fea1a021d2c55f0542159432281e709da0e943804153879e054a293c6db00bd13b602284ec872b0e5438b41018d62231408044ed8abe149c2ba82a10cea13b2293c05f124a15d42af82a10d6e13b6228856688e3262456f88b687db157c2a8882909da17421f4c06303c90f8e01c88f10429048e53689c102450ebe2af82a10aca19140f386430aea1adc1d286ef075e091c35a83e30d390ebe36284270d910b4634084250de908a6088854e835f15d423841558496076c13a81c90981054e14080550ed50406048871480bf017c38440e1850215644af405f8cda017c150855f0aca19342e7856304be1b5c08083ed110e1b64340803102aa0382080c22900be158c12f88630196221c42840b189361e2202fc66d0dae0b4402f82a10abe159432785fb0aea101430e87d10dd61a9c13d84210c72054c37a405f80be19ac114405f85a21b5c15082290a4e04642af85650c9a189c325862f0c8a17bc37586fb02b216e4565845f08660e5c36783af13521bd42778569086e0b5c05887890dc2267c1d983e90db2040433289350e0e06bc02f47258ffa022c39c466589aa1d02168c6650ac6097c11482a10cd60b443e8466b8ab20a0428f895e87db0fb436c46658dae08a4150855f0aca193c2fd85750df6056431c86a705fa114434986e087db00c439242d190c60fb427088b284531c0411482a10abe159432285750a16241c16886650fea19aa168c9070452142c2ba86eb05a21a02114c7010542157c2b286450c561f040cf89070aca19140f386a704521baa483c2a10abe1594322862b11b229023b0c213158a0852076c03d006e0074076422984520e943704725938e00743e440df8f12037c3f346b38aea1872334c91d0a9d14e633a861c8a4f02442ba855f05421c9435987650a1e) (ReplayFast.packedGroup 6 0x1f42b1852b0a5214b426e822d060e29f40df825d054e070c0b88334860f006c2b180130a5a02d405b807d04fe168c15a863f0f5a08fc0408171056e097431e8623063a004c1e387010abe0fb205ac01b002602dc03e85a30ac60c1c29188e30a8a150c1f082910b26105456f83a706c614cc0068937097202d427143e18b462662183c013016e01f400d85630a5214b41f0808304ba137418382a701050f862b1852d04fe168c15a823f010205c44a182b70136097200dc013016e01f4172801b12220a3c30681b18a4605f405b855f063a0f1c1f0401b85ca004c2b1891105220a3c55b801b04ba06c40dfc0130ac6020a00dc563002602dc03e82e512222adc1478291003606c6240841d096e06c4588401b82da09fc26e822b01060a9c0e1801b01e204c2041c22b09ba06fc498882080b7020c4e9805b00061ea20dfc4dd037d0b962d18b34816f168c2b182a10986133c29484810322165c20685010b0a2c6a03ec07d07d602dc23b86cd08de14e205bc47707ea01f41f5827d0b46146c2af846f0cea15442b28645016e288c17240b78aa219d4322848f0c6219d436e82e3016d11de00983f500fa168c147846b0e1215d433a88090c3901f61f586a500fa1b344f58476891f287436144778b36157c237856680fb158c30683f5002601f44b5446f8a221b8203ec29304fa146c294852b09ba08b453e8aa1038601f410a446b90ce1662221c1d30d910fd61f5801307ea0f1c33a86a7084b067c0af43f580260f1c1f586a7033e27ac2cd815e87db057c2b3819f0aee1a7a1f5c0130e0108a62ad8228878711bc285849086c3216c4b283608767009c24783f4874b1b8437d86310dd5057e0af83ed0acd0e564eb802086ef1b7c17186e886830b8c37041bf845606fa183c16d060e20840e18335803603c44a142b584fe131451082b4860f06440da822d0456001400484c50b020cd216dcb4105a90b2e1e88a0e859313a438440cf95ee273c4eb82c7019d0b0e00180c71075016e0ba827f00b5090e0ba857d12b905f62d1883482f7168c51440b587b2112c3828b348043017437a88070dc1004e370855f004202d4009870908a21c242ba8a770df5004e009805f0ac6110a068c9490dd502d601086650e1211442ba80998abe1b84375842d0acd0086009856313f21ebc04c802105ee138405a8241078613e205ac7af05ee158c00989f9072a08f4492857a804302642af86650dd61594322861300421adc2b187af05ae11ec009855907ca0f3429e80b508ee090427940b580421adc332803980ba1872010c517002615643ae8563002609644fc83950f5e194411e84e112260c1c2bd87bd02de00841a0803908d60b24212837501ca199a04cc0130a2e156413f85a30b15017635385150dc1004e165859b0026199402e875901a21aca02ec0130cee157c165859b0132199405a85a90dc2017436c856505b619143098a6b07d61bd40bd888680bb02d404c85590cde004c38480990596166c05a805d0abe19942b2864b0c5e05f438386e3012905f6250817d05ae0dda02ec05d0d3102d600982cb0cca0e9202ec6650d65004e2af87af13f2090c19b84d506860cfc19082d7072a0b2c33285650c8a184c02e86890e0e1bec34086e10dd606b459b80b510f6226c3dc88990766004c2db82c280bb0b2c2cd86650abe27e412184d5072a145c04c85590e0e06b448086e10d020174353851500821ddc2b342e5943a1b12121c0990ab21cfc121855f0a2e02642ac8901059619942b286450c261b6437086a705ca1baa2bdc25d149a1ef2165c8630595128626a84a085970b2c04c83798a3e156448142cb93d6090e2a886650ad6191416586750bfa090c30e85750e121ebc16b86fb0d021a9c37083b106f10b2e2bd86fb0d021a9c16586e08ccf199c1fe45b18dd6201437a43a58e121bac37d8575074916ae1478a9f0e1624421bbc6e10dea0ddc2d58a6a86ef1afc353834f06ed0f8e0b381770b9d0ba607d86f48133158c02f809905d209643d789f90a2e0bcc0a183e30b610dfe13c81df06fd13ce1838913145d0ba602f87af0132009c4c3805f0f5e27e42798337013211ec2ac856903ba0ba42f9c3dd0ea113ce02f87af0132009c4c3805f0f5e026433e802789e6009c4be447793f219a43d743c387a611ec18185170ab217dc29483c30be6077423b80ab1141090e12186850c3919f64fc856309c213e628b847b09f1026602f89f9047a0e542b18259013119a61a182590b630e542d84667895e23bc4df4665897a27e4150465193f21ebc1a18649847a1ef231bc8430f3606f441e441392ea104c3f3460183ba0dfa2ffc3bf071d141e25687ba8693120429484b682ff258c0bf8388851727dc145432586920c92206c8c7081a141a2fbc52915b50c3e1878a5d0a050c9636c8325073a0cac36c45f3890214a443e88ff0975133e25e887d099d17a647d897a8b9f14b4295806c8a1f2624225850e8b1b18242f5882c89f314a41e1821711de12ea234c19703d110f62d18291131508be396822e883b12042948981096d08be1ec844b166a1664117853313ee0e9c20e43c38a52064458f843c84530f4c27c822882fb0f0c21f846902fa1f7a20cc35b162e10642a4858d0f1514ee32487ae87c315942b386450aee14ec2bc83e10c561c4c49f87108b93)))) (q (q (q (ReplayFast.packedGroup 6 0xdc1454083870a2c1203dc27f018618f40958385113e0fca015c03f00a6158c245802b13b2151c041807b0182148413f85a313b2151c041891511d201544f28979013e021c0a582b8810f1ea43c585931375020e2d1827f051e09c430c8a9f075a165a03dc5a30a42276402a807b0476180c4f28979013e023c53e814a80f70bec05987fc8057158c01f802b02da097424581a704fe05c42d1897f0e660a4451b80828087035405380b48057168c01f805304fe01ec2c5856300860aec12e802b051e0a4c1488087011e29f402581310176026a047c453027227dc0a385ac810f09fc2d182bb122e263c3a583b713ee16b203dc563007e09fc2d1804305760974015828f0526021c0988979141602ec03d8116810f014c28c85850ac600fc13f85a300860aec12e802b051e0a4c148848b00960e141c1838114fa05d4072812a8087122c015828f05260a442d1803f00a609fc2b182a70312162c4728785031e01940258917010e023c3bc84e30f0224ac1c580430262027c06640438eea046406b8587013e010c3bf811708220fe20c7c291047d0626015828f007e014c13f8983122e0a4c0258131013e045c047808712a2146415385a3089626241ec8b3506fa0fe40d784af0632066c36c40e58ac60edc51b89f707f20f6c1ff80e509620c920bac989146e286c4f484ee82cb252c21540b5946e13ba015c5a3007e014c13f82b90056012c11f8223122100ae01f827f00a6158c2d182b70056097405a82b9026225e405d8165012218fc04dc09b022d052e2cc85970296088c4aa811708220e2a0b2c5a30a321904130854713e216642cb863f12b60e2c1ad84fd1192045a060c16d02c6097401980c104722a841df83550fcd0306290805505f61ff40ee81d903520bd42ff40b58182129202dc35b0de500ae029803f091600ac22080b48057146402d8445088e0594031804b078224ac4ff857d031200ac066835911ae0c2a0b2ca7d0b9e244205ac1750b5209fc53f85f50fbe0ee41cb405b94fe17d445d4053807e09fc2b1848b0036014c2d180b500b6156c10383d7018e06a40c7818d14c902d62d1828f0169016e2b586450c56006c0ce83c300b6122c029856308de1c2412186b713be06441a4820480b700fc245805300b60592121c46f0e12124c4ef851b157a0dda0b2c17514c22a0c23387ab02c907a62e78a8682f304341d180c70dda272a07cc9610c0a04aa059c18b03d1014e0d3801a807f049c2af80b30aca193c32286130486017c2a980530d021cb401f82d1142a1bd201fc5fb0a32122c28986d70d4e09e40ef80f9007e1bea07cc5130d4e09e437a85190b42230421d846b04d61bac2a182950db22a944b281790cd9014e059805f04861a042af85650c8a17c436b86cf01f20ba4590404d8a3209e40ef897d00a6013403e8b1d166609bc33085cf06aa140a0e9c1d1157900fe0ab803f0546092c49440b38166049e24584bd0542132c54586d88167090c093855b13b2049c2ad80b309ca074c13b85ab0c41074e2af80b30a160a7409381d30a1615d42b38565140619e432282d707a6079c1f98995069a106a0e9c57503a61ca422186a083a719cc0e98670853b27ac093c0b3008a142c2ba8126845f10fc2fa87df045d02ce14e80b30ab6276412140b3853a1c242d180b304cb0a3c23540b3808a182c12180b304ca0b5c15f85cd0c390afe2d1827d0a420d6c3208a3d0a86013428281d9089102ce2a986eb0d9e157c2b2864501661cb437a429d857e0a74384829b04861cb433c88d904c90afe4f5829d8d4e0114305851308490a6e28986a6806b0d6c42d859d0a9200d2135c3530de9090e245824282bf08640af42438dc2278434084310a2208a40ce815e84530fac114826b0486133400d805f0abe1594322864f0bf60b34172897d057e0204118860705360a72172c4cd0d361ab421242cd8026154410c848e84d7090c00d86d28487090c114c59b0cea08a434742438a22133413282e305ae006c02f80130ac609642af861d0aca1e1c26e826b048627ec260429b85062a1a135c577074a275c37a42658aa2292c29b8535143d090e3238551072a1baa10cc46f0e010816374837710d106fe091868a83630a044e8413784820bf2081c55b0c8102de20f810280fb12141e540798aae099201ac26b0599006e00d81b105ca00d411d80790a5e29f203cc5a3002602dc03e827f003606c41478035140e158c1728079040a0a9c11d85930526173c189830680f30a9c11d8593052609fc08c829b080629f43d687210722137445a8875116204dc22c843900f100d60d882e5051e006c00980b700fa00d4294852f14fa11c412140358026158c17284dd045a20840d882e50b26004c05b807d0036158c14781bf0486200c1d0829307561374178803506960cb201ac03507fd06fe14881bf0a660e9c4c4420594e2081410c812c860f202405b856309ba1e1c20b42f184ba0aa438d82f085cb06c400980b700fa006c172828f048629f42298ab6848709fc0b883990092293c10cc131013e1ea20dfc51b073211220d8c563002602dc03e801b0b4602d615a823b04720edc2cc405b8472086200dc013016e01f41e3801b016a06fc291817d03620a4c14785930eae090c02d8a7e8363168c2b182b50c7e1eb43118091036106fe00d8013016e) (ReplayFast.packedGroup 6 0x18742bb86f507a626e42c8817881c7037c380851f01c61b5c02f855f048215943678645024217c438381d304c5038e2af80d701be1c0437089eb0df610a42a885650c8a09fc2d1817d1452142428b80911459037e01580d70dc227ac37d84290dae24943368159024e15ac3268627133e117436c843312ee2c3416b8a350e0d01de340815700a7011437d405181ae014432288ce80a3014c37a85a10df6037c37583cf0bde160430980d105ae168c2a8857701ca02cc30480e10dae1a9c5158701128212f42b5864d0c4e0e1c2c1876b00a216c403b86cf01c601f456d858f1665038e0ff87ae80a7037c2d186d700be233c029844d0c8a1c3c36740e18e12290c003840481bf168c2d086fb0dae1a040ab805f0066157c565870112461b3c01a80cc81af00cc58487008183055c529856b0506131a011c023013e04a406440bb8a2e17dc0f18852815b254405640b3879e0552058c7010186069c11e86d7019a096444040ad8b4608fc53e8736814b02cc10840878cba2ada037c2c7117a23ba021c33712ed00561b782c08023167c58786630b2d001e00389e50502271404f808704b6015408c836b03d6122c021873905f6068c0d081c9135e037c2e18131057a1f5c17683570cb21eb408b88f7130a27bc25d813713ea017c06b80a5141a0c8426c82590ede041c3e2806f002a004440940a584b6010c17d873902620a0400389c50b86068c4f2809f0342037c32c89af03920bb44c2805506ae1eb44f784bb0fae038c3f884e08087001c4f28281138a027c04380550ab2010c0e482ed06ae261416a826d156227a2021c00713ca0a044e2809f010e096c3fe80a5060226bc25182ed001e076c02140a58ffa08741408007138a279404f808704b61564086841302a1010e2e18116800f010c00380870ab211ec0514087810e11ec54d81c9007e003a043c2ed010d001e3358043048202940a38006814b0a0402a812f0086156423d826b015a186a021c25b00aa0a0428f80e102c2029454b878907160bb4058812f0e4a06840e481090216010c561806b128a0bea058c0e1014a1e2417680bb04d50296070825b016205ac058887f027e038405880550502147c05d812f014a042408587610d8e0bcc07a80e102de096c02a82810a3e03bc09787250392030408581090d8e0bcc5558a0d00d6066417d416b8e4a030602a82810936072440586c6816303840b5816102de035c12d80550232147c0f585590fae0bb423e8357130a128c4858939073623dc06080b106422abc16d81d705f6254c303825900be1dbc08387c500222054254880c820f1f34008881a81c3147c070825b00aa0a042ac87f704c2177c003836903622a5c134887f027e0f7c085873d020e04bc2c88b49030a02841f482fa84d31e2412d849b0e4906c612d87ff0e7a09a2003c25b0fee098428f800b000e0bb41698b31030a019c52f81b084c31f9c04682608163096c26c8aab01621c92135c25b04d30724392404380860d5c4f642618fce261417983c884b715644ec42438b020a04024875f0f4d088e11183f8846b0ed4195422387fe0f742e940b7816e123210fc0051631081e13f85590b46177a102c4e500bd009e28f847b0482077c3d7837f0fda009a0f7c3d112ee0fc4177836714e9079e120846a8393068c0d0800e831b063423241c58a9e23ec0558aee837f153c24b8a78833f0d0c526419b8b4213da01ac559006a11ec0ef8a9b00fa2c744e181c911aa153a0c8c5590bbd063e1fb88fa8313018c4b9417583b2084a098c06b0c1d04b6098812d025d05b60c8821f04150596115822d1511052e0ab845e8117084c0458214828f002c02a835711b5046e08d886b02361fe441340f784fa0aac07b413f90fe003c0d188dc8273152418188cc81ef1d1407b412d827e2d22095c5570b3e20aa091c5550dd5039624186fa819b08d435340c3833e1a9a060c38d078902de3f781ef03e6213205ac3af06d9026e2c085890575023e06386ed07e5021e1ac89848107048c0df80b7081501ee02782c280b723343f94033808a00ca01fc1dd0e7100ce266802b00be00fc2b1848b00f6096c02d803300aa096c043835b147a020c3f34087810e29e402a865f0502203c4fa812f107604145a48268810f015414085190e4a1ce43fe89e5025a07640ee8975013e0e2c52b838e81070cfc459405b8056158c03d825b0916016c32f86fe80f700fc03d85630056096406b848b010601540f5836b09c60c845a78817038a1f22041c02b0ac623f203dc03f124a016e015805f0a32016c1ad82170056158c14d848b034e096426e8787111218d4241861c80b70a6c2048905081200ac2b182590f06265a029c51904f6014c348805a80a7043420c402b899a00aa025c3d10a4d010e56781168057014c015855b13b200fc2d185630096010c30182b4808700fc025817102da058c015855b00a6168c13f810309160a4453e83b713ee010c200404b807e00ac2ad80530b461edc13f804b0572158c31f827f0b460adc0be807b04b9012e01f802b0ab6014c2d187b704fe040c0be856309160a44149807b02ca197c36c8083146e29f44c7856b0096191409881e7017e286c4c48b35069a1494278870881070f4432f817d052601ec148827f147e136c043808314721ea2043c5a304fe04b44c783850706)) (q (ReplayFast.packedGroup 6 0x1d603a8065807a00ec03281cc80eb1b6403a839d11ce212a014c029019d005e31f8016819f1c1c50982550cda169c2b7827f125a134c36c87010062033c493830505ba03b43e940cf94261c0412a827f0b4e155c076882b034e030c3d840c190921fbc4238047108902b60048003123a1cd204ec09d02d2028a014ca1304aa169c2b784a704fe059406084df02a605cc05684f5005102b62d384a7142609542ab882b112229640d381ab015a0ca44b181ed0d4d02b615380ad00c61a1a014c5a70ade129c13f8165018212f437086eb0dea1c042368028818305cc37d8655032206b437086d9078a0ec444d40bb878a226a05cc0db0f7d02ce3cc8331038e070441b40b187a229d204cc87310c20364427409187a617b4067408b876e2b2203dc4d103dd01de2c0808b06e9017628d817480a327f40b64041850201ea01cc19f02fd004e009870c806b1b9c28640338a361802015c47b061100a649f82e30c51009e2948abd13f607640084021800e00d200fcb410e4500662d18a68802f0a3453340138aa20244375801f0dea15dc1e7842100421b3c00986d7008a1bec46786450c9a193c2ea86130bde182431385fb01a216c400b8027005200ac00c8435080e0e4c22d401981fe03f400c85c50b9602e40ac8aca8057056c255845e805300ac00f80910026233c322861301a20b5c2e480210dae1b3c14382330b5d009e00988cf0c8a17c401082530dad005e07d8a6d02ae04944c98435086e0a7c151828703ea005a009c02b0042009c01480130b461564294843d01761652009c029004e0244375801f0dea10842bb802b1656004c01982070071004e2b1853b002500ce01086cf003e1bd434080fb0056009c23d851701221bac27f834d1326187c323856a805309f40bd802a804f0a8438480210d9e0244375801f0dea0f3c2a8802708a2038434080fb0abe159432285ef132613ac2e8402781221bac00f80330de90086010802b00521c2401381a108f6145c2b189fb0e0e06cc0d6889304b20a3c2d181e6804300ac00f8551008209ec467864700a206440104051803e154402880208083007c0158091008217242af82d7136a0342020c56b0c9e17ec02086d70d4e01dc31c40418056007c04880410dd61bd421085770ab216a413b85df00710106340802b00521c2404886eb003e1bd421083cf0aa21bec46786450c8e184c2f78021100a0344028888705ae17243d780c10dae09dc1478611069a26fc2e083e3057207fc0fd83888053081404884e505421bac00f86f508420f3c2bb802b0ab215442b586450c96190c2f7862f0052010407085a3051e184427384eb012a157c383854108f2166412283ba8083007c37a80910dd6139415080338ad619142108577165d00a604884e5054215ac32285ef040a1bac00f86f508420f3c1a78610803f007c3848575006619dc15080910131007e01585170ab2007c2d0895f087e16543838029120209e436b81210d9d00a600f85a1087e16542af80910dd600cc370842d00ba00a436785791656159a014c02b0ab2007c23d819b022216e200fc02b0a2e00cc009819d01221bac370842d0aa202c406b805d0d4e007c2e0821703a2062c383855d00520f7c3798681008217940fb853d0bc6191c30a856501660f92014c6a7006601740158013033a1b840168029004a17244e48a470d02191402085e0803f00ac01980130162035c353805d01221bec23d8517033a1bac370842d069a037c002802d003e00a401285c913921a04020861d1336086c3b985e70db207e451881c103661dda06fc35f005602c423d8559163a16e206bc47b10b606840d18a9906be003a059c2d70b9102c601586cf0af202c42e4809108f61bac01986e1085a004c2ac88a1131216e41af80ab039200e2058c02b08f600cc009855907b222840e2898880671cb4015851d0ab200cc02f8051149100ce015805f040e157c02f87090aea0a84015855901221bac02889d9080a1d9411786fa80571c0401586fb13c202cc36c80330e0e2b84380802b0df6278405986d900661c1c23680910dd61914315893f016102ce04886eb05be15ac322862b0c262a044a780d114e61b82019c31900561bec01986f507b2108a019c70113c215442af80330aca1b8410c8647100d00ae015870101221bac25f8631016300cc370402b8e0200ac05884bd054212d456940b181221bac38086310ad61b84322861301ae02c416b876301a102c606b80910dd61c042b5864d0c4e191430986310dc2109c05887d505be0f3430b80d08163035c04886eb0e0215ac32785fb0c9a189c32285ef0c26158c31886e10dae109c05880b30d02055c536814b14a604f415140b38166015451e86f481af0244375842701ad00ae015870081af1c2452186b28123035c37089eb0df610a40488229033a195c06f815f0e01037e06f88630db1037e06b80df0e1219dc2ba80e281bf11ec4f586fb01ae1b8432b80910452037c2b5864d0c4e2c0c21986810202055c36b81a10272299454f818d07f5038e4f586fb01ae1b8432b869281bf195c06b809104521a0437089eb0df610a402e86a715d2010443186d9078a0ec43bd861c8123037c38088d301ae1b844f586fb0852038c02e8091164a1b3a048c0d70dc227ac37d842901c6017406f87010ab609ec04885170b16) (ReplayFast.packedGroup 6 0x8342848581138e289405785710e0615fc2eb87270dfa1a0c37b88770da100be261802e806f0b9c4f3403585ee0f4417c855b041100c617b83d105f2156c10489250cbe2bac17382f707a20be42ad8031062e0c6419b8339006a00dc03181890476296c0e14037931a1f941108227041500d614b80ad022600d2018c9250cbe2bac17383d105f20ff40698aad006200d60078b1d156900c61e883f90b22114c1fe814d05f2249432f81430ab611a410689c7144a2424018818913e62a72018caa1013500b60168864805f0dc4404876f0e8e10bc3b640298a02118c28240258a36050c538804f05862bf4121805d06b9007628d83d10ab6270c0ef80bd013e008c2ec83d48017030c35e40058112033a001ca1304aa169c2ab8029001615bc26b8025117200dc01e801d007626cc3a9806300c2001400180d50a0e00bc01a82a500620ef42a78267041500d65338a2e8063153c1278267123e07b43fd8670805f0f6446a87fb0d0100965098255004a271c4438a1304aa19b40178031004a1e8a017c5a70ade135c36c4025942609542d3856f019602c42568a1304aa032c2ab80a31266032200bc48106360f444e38333114a087c0518b1d049d002e00b8a1304aa169c2b7815300b2005c2d389db0052284c12a80cb004a011c42e800b12c600d400b85a70ade002c19e8345142609540cf8963008e217401280290196016401c400b94260954023885d004a00bc01480cb00b2005c2d389db0aae02a402b81a701660a9c31f863701aa0024001800b01260f7405389910a9e212c244805109ca061c033813b160e047a033c78f037a207a02bca1304aa011c02c8029019600942d3801713b6050c02b82a7047608e40454065835a1c1a02bc2b900ca24f2023c025142600a412a80cb008e0202028c797037a20e2023c025142600a412a80cb00b2169c00b856f13b6258c0cf8345067a01d401c8035834e1fec01a40398fde07ac02880c1008e06b433f4025942600a412a80cb00b2005c2d3856f0562009419e80f30446051402b40258052005c02c8a130b4e276c12a80cb056200940d38066804b00a40178a13002e169c4ed805904aa032c1588039004a0abc03f89fd035a212a03fc0b3037206d40db805103aa00140ae40398ba603a40324025804a05141fd808507fd009650982b104aa032c2d389db004a088c01c81a700af11045598181036e02ca01cc02507fa284c11182550196169c2b789bd06f6015c4b1819f068a00e418686de80af284c15882550196015c033c1650165015e509822304aa21b42d389db00ce148402b807f01a1019e0e58347073e1184124405794260abc15885a70a420292012c557142609542d3856f13b6032c15882af05520cf419b833b062a019402b81a700ce06a41278025010a17a42a7863b09f62442042ca1305520fdc56440678aae063c5644057862e0c542ab80b3045a06e40da81b7125e0dcc002819500c606041ec80570b4a269c4858051061a02dc3554065801229e40da80b2805f284c0148255019601640178016808f1e342768047023500d62df883e805f284c03382770b4e276c2b782550aae0a3c54f8065139a2a240d3803504e600bc486407590ba21e41ff402f8a9a152c126824b0e560cf419b831501661cd43da802e80cf06e40c9822b114501960a185a7051e11ac4e683230d0d01660148058802f00a400b80599426095405789c7110d005e0b2801680af015c02c814303a9005e2d3856f0052284c12a855700ea005c0678065010a019c06b808d0e560ff4053809c811b00945098255019e169c2b785570a9a0f4404689dd04fa1fac05a86d880cf02145098255019e019405982b10132019c040c0dd0cd9019e0598a13055a169c2b7825501aa019c04084df145208fa04cc0810b4e155c0018ad700ae148410140858b4e15bc26f8a1304aa033c032808501320a9c15882ad0b4e155c06c851f0472084c06d88850171036e0048af1014e17cc42e847b03c903665098255019e019404280990562169c2b785570c7e02e42f98495056502e639580d507b2235406e811f064d026650982b104aa033c43685a70ade155c26f84970be61cac0e483d90c7e035446a8098810b284c12a80cf00ca169c2b785570166021406b80d101b20ffc1fc854d017103665098255019e036406d87a50e56053c207809881b7169c2b784971426095443685570be6072206cc5a71489034650982550aae034411140d78932137a04cc0dd0131034615788ec8173155c2d3856f1426095404e83dd029102760df872a810b033c0598061010a03541ee80a7037d021603080b307fa15341ec83d111aa023404e86d9010a0c9a046c49b0ca5021605a808d0239019645c8037007a00ec4d98061010a000c39580d507b2235403280998ff60c9a032c099037620fa00bc029142609540448065002d022647380cb063e0ea41e8832e802f284c04480170286284c2d3856f002e169c51484de802f09542d38557017203542e98069063e005c16740b980161e9418f89510165022603a8a1301120374158809d817207043d140899426095433640758052284c12a855700ea0224162884b013a2232044ca1304aa033c42540758052284c12a807501120b6436c40cf8162032a044c8b9006e00744d9808910821fbc06081f3106d))) (q (q (ReplayFast.packedGroup 6 0x1e004800b094e115c032804b113a00344478025000e007c05d400788ae00a400380210d02055c4388049008e14ca006c457009e00b41a88019113600843c8400b8012129c26f8040801300ac002c701000a00b424581a7005203340058882800b000c02280e50082001400b84bd01d6003c384400580060104002802f0916006c37582e30dc200243848a43000615d402286fb01ca010425e855300521a04383865b0c6618bc14180950a4a00fa004c0450df6122c01480650d021c1c2b08157002a08c4004800d0d9d005602084bd0052171c15186cf0bf2008c00a401b809a0d0401e40058006001400d86ea800b000c245804109be12f4022801d01ca001201ec0030dd500ee03580690076010a012c0cd0051006602781ae80172d2c0054017807a0092009c019002e004a00ec01300320072008c0190022004a027c0190261013609580128097059400940498032060a023c01911e5010e55c801280832a34009403f9512004a01ec56d002500ee00c8298806b134c009402f89ae004a016c019047900ae32a80128053006436b40258c5a004a00ac013003209e42cf81df0a361cbc3b8400f828600b2002c0eb0e11000e00989c7004a02c400a800f00060f444528257007615cc01584df096600143244025818a0f4400a800f000618b40028a8d004a039c078823d09be0ff42598328802b00541e880290ae215bc073804307f900a64bb802f001e069c001823d07a200d4227857300520d0c3de4035805e003c00a81a7000608f41e8856d01ce03c44ab80290385005600180b1006a25da007c00f002a01ea007c01514f6134c23c831b0b02003c4e34015807a29ec2698581002a271a01ec97705de0f444d189c7114a134451389690c5900e618886d8806f132436c403385c21b62018c031063d0026290827903be002433d4025804a2c52018c025059d00b60128946805700942de4029804a2b9a013c0251349006e16f86d88013121c00481e10496006c3f68adc804b155c00940238bba073a00fc7910df5007628d80268037092c3d940198006004a00bc47b133a28ec0084015942202f423f800f893a04d424f400d848e176a002c02f0286156c4f580150a36006400f8005124a05f4006801710ba003c096802500aa07f40158abd147e00a2007c017000a249400a851b0ab6006400f83d1018e02fc011800f0bb207741ea40178286001400a851b02fa156c00c801f07a2023c4508017017e003c2ec803f0061005e49289eb003900360a18005124a27ac00a851b02fa156c00c801f07a2005c00d808f1142003400780bf003b050436085ba8037005428d8005124a156c00c801f02860f4400e801b07e5007606380bf004600e4007401b802e050c00280150ab6006400f802f004a00ac1128a650156093c0e481dd041d005e002855b07a21ff400389b10411001600a8005066624cc017855b0032007c240852911f2003c28d80710142005c007855b00360b2a002c143002a156c00c801f07a2261c0028977138e007405e4005805e0f4400283f0803b23ec243803280370bac03785f28033005428d80190b4605f41324019802a077c4fd851b005e050c1e8855b0032040c396804d00fa23ec57d8b33061e0bac47a8591005a100200cc01503be146c0a1801b14e200644e182730a961d3a00cc01500360694006802f13d60f1400c89fb048201cc26d892504be07ac082801d0a96247c1b0885b03d20b1c477804914a1007600d8109002a069400681430a3629c41e8855b0e46285c00e804f15f601da016c1df155a270c139824d052e035200dc55b07a200541d988fb0036228417f8988803700540ef802f02860f441f883ef04ea15a457f854b058e216a00ac0150033167c0a18697005e28a44934015805e050c386805f0b461a5c00c801508962a7c4d5401587a2050c386805f0b461a5c00c802d06ca08a415089eb005e156c00d851f034600ec12e873b12fe04542348293052203dc1e282bb04762b5c55080870e420edc1d584e1116a22b445888af0512206400a886e805b011c01e401b8e1a017c0a185a30d2e0064114855b07a223ec0d4870d0286017c2d18697003200b4114401982861c3402f85a30d2e006c386805f0b46050c40e8697124a143c0be802f04020064492805f02e2058c50289eb078a1b6402f80870a62136c11a40198b4624940a184c5057603e42ad89d906f2168c01783d100321314020822507e602fc01b874914fa01ac02540478286168c54f844b08aa114c1918aa1076e05dc00c403d8286156c2d18697120600bc1e8855b0a3e229411283ee8073253410a403790222752017c01312ee00bc1e88003138e29d401ac33703e100be0178976801b0034018c51b090e00c2017c9c70ab6050c01789470a360b9c1e882f9124a197c31289e703ba23e4014858f021e261a018c1dd005100be4e381430cbe24941e882f9006a00c4017805b0ab600dc0778a2512ae065c1068581057208e434340378cbe24941e882f9006a00c4017805b0ab6065c0a1820d0b02225415b8239047624240b3891900d900be01882e707a20be40a18037167a0f4401c8957124a024432f89eb006e00d417b82d705f2050c2ad8197041a160403c8229005d00e649280910cbe27ac041803706e200d411482f707a20be40a1855b032e) (ReplayFast.packedGroup 2 0x263848509004e1012003c0030016129c02580650efa0004292803f0246115c072802900221b3c113858d15b60b2444540018006002401b845701ca00a425380070dd60194367804b0076158414285c7048e16d441685b3006208cc11b8251026617ac29f847308ea226430983e507ce00e401980970001)) (q (ReplayFast.packedGroup 1 0x14c00085250016129c014804b00ca001c0018013019a00b44474003800601043be8525007e0a0c091801708ae039401480090c6623ac34086af0d4d) (ReplayFast.packedGroup 0 0x10082001401a87068003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16411 : (runProg 6 (evenMask 217) (s16411,get4 s16411 0) p16411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h44 h56 h64 h84 h90 h91 h107 h108 h110 h120 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5324 u26 26) u56 56) u90 90) u91 91) u120 120)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s16411 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6936 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1115,(R (R u107 Z2241 107) u123 123),Z3642⟩,⟨⟨(R u71 Z363 71),(R Z7512 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u126 Z1546 126),(R u121 Z2544 121),(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R Z620 u5 5),Z1757,(R Z2767 u125 125),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z806,Z1960,(R u126 Z3201 126),(R Z6550 u28 28)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7055,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1163 71),(R u62 Z2354 62),Z3750⟩,⟨⟨(R u65 Z421 65),(R Z7650 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1630 u30 30) u64 64),Z2610,(R (R Z5201 u26 26) u90 90)⟩,⟨Z663,Z1818,(R u126 Z2818 126),(R (R Z5614 u56 56) u120 120)⟩,⟨Z897,(R u71 Z2013 71),(R u127 (R u126 Z3293 126) 127),Z6743⟩⟩,⟨⟨⟨Z267,Z7096,Z267,Z267⟩,(R (R Z1233 u84 84) u120 120),(R u127 (R u107 Z2433 107) 127),Z3854⟩,⟨⟨Z477,Z7810,Z477,Z477⟩,(R u1 Z1672 1),Z2669,(R (R Z5310 u56 56) u120 120)⟩,⟨(R u71 Z736 71),Z1857,(R u57 Z2948 57),(R (R Z5714 u56 56) u120 120)⟩,⟨(R u20 Z976 20),Z2071,Z3382,Z6837⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z7244 u44 44) u108 108),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1461,Z2489,Z3879⟩,⟨(R (R Z572 u28 28) u44 44),Z1727,(R (R Z2717 u84 84) u120 120),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z785,(R Z1919 u69 69),(R u57 (R u27 Z3033 27) 57),(R (R Z5825 u56 56) u120 120)⟩,⟨Z1067,(R u121 Z2128 121),Z3528,(R (R Z6879 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6942 u44 44) u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1121,Z2318,Z3672⟩,⟨⟨(R u71 Z367 71),(R Z7529 u28 28),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u27 Z1558 27),Z2556,Z5002⟩,⟨Z631,Z1761,Z2772,(R (R (R (R Z5412 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u65 Z840 65),(R Z1972 u110 110),(R u126 Z3208 126),Z6713⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7064 u44 44) u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1171 71),(R u62 Z2362 62),Z3763⟩,⟨⟨(R u65 Z428 65),(R Z7746 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1638,Z2632,(R (R Z5232 u56 56) u120 120)⟩,⟨Z683,Z1824,(R u127 Z2862 127),Z5656⟩,⟨(R (R Z914 u84 84) u90 90),(R u71 Z2021 71),(R u126 Z3306 126),(R (R Z6789 u44 44) u108 108)⟩⟩,⟨⟨⟨Z287,Z7102,Z287,Z287⟩,(R u57 (R u27 Z1250 27) 57),(R u107 Z2438 107),Z3861⟩,⟨⟨(R Z487 u90 90),(R (R Z7828 u44 44) u108 108),(R Z487 u90 90),(R Z487 u90 90)⟩,(R u65 Z1694 65),(R u20 Z2676 20),(R (R Z5333 u26 26) u90 90)⟩,⟨(R u71 Z745 71),(R Z1868 u108 108),(R u121 Z2961 121),(R (R Z5735 u56 56) u120 120)⟩,⟨(R u20 Z983 20),(R Z2081 u120 120),Z3390,(R (R (R Z6844 u28 28) u44 44) u108 108)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7300,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1485,(R Z2504 u110 110),(R (R Z4781 u56 56) u120 120)⟩,⟨Z577,Z1741,Z2723,(R (R Z5377 u26 26) u90 90)⟩,⟨Z791,(R Z1923 u69 69),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z5854 u56 56) u120 120)⟩,⟨(R Z1075 u69 69),(R Z2160 u44 44),Z3572,Z6894⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6988 u44 44) u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1126,Z2336,Z3707⟩,⟨⟨Z386,Z7586,Z386,Z386⟩,(R u127 Z1588 127),Z2582,Z5014⟩,⟨(R Z646 u69 69),Z1771,(R u62 Z2789 62),Z5534⟩,⟨(R u65 Z849 65),Z1977,(R u127 Z3247 127),Z6733⟩⟩,⟨⟨⟨(R u20 Z161 20),Z7075,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1182,(R u62 Z2368 62),Z3782⟩,⟨⟨Z444,(R Z7761 u28 28),Z444,Z444⟩,Z1649,Z2646,Z5270⟩,⟨(R Z704 u110 110),Z1831,(R u127 Z2869 127),Z5693⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2041,Z3337,(R (R Z6802 u44 44) u108 108)⟩⟩,⟨⟨⟨Z291,(R (R (R Z7133 u28 28) u44 44) u108 108),Z291,Z291⟩,(R (R u27 Z1363 27) u28 28),(R u127 Z2443 127),Z3866⟩,⟨(R (R Z515 u3 3) u43 43),(R u65 Z1701 65),(R u20 Z2686 20),(R (R Z5338 u26 26) u90 90)⟩,⟨(R u71 Z751 71),(R Z1893 u5 5),(R u62 (R u57 Z2966 57) 62),Z5761⟩,⟨Z1023,(R u121 (R u107 Z2112 107) 121),Z3445,Z6858⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z7419 u44 44) u108 108),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1496 u125 125),(R u57 Z2518 57),(R (R Z4921 u26 26) u90 90)⟩,⟨Z586,Z1749,Z2740,(R (R Z5391 u26 26) u90 90)⟩,⟨Z798,Z1931,(R (R Z3120 u108 108) u123 123),(R (R Z5869 u56 56) u120 120)⟩,⟨Z1082,(R (R Z2185 u108 108) u110 110),Z3591,Z6918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z6999 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1137 7),(R (R Z2345 u110 110) u125 125),Z3713⟩,⟨⟨(R u1 Z398 1),(R (R Z7614 u44 44) u108 108),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1600 u91 91),Z2599,(R (R Z5051 u56 56) u120 120)⟩,⟨Z652,(R u107 Z1799 107),(R u126 Z2806 126),Z5560⟩,⟨(R u65 Z856 65),(R u7 Z1990 7),(R u127 (R (R Z3260 u123 123) u125 125) 127),Z6737⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z7083,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,Z1210,(R Z2425 u63 63),Z3823⟩,⟨⟨(R Z461 u26 26),Z7798,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1656,(R Z2663 u123 123),Z5292⟩,⟨(R u7 Z716 7),Z1848,(R u57 Z2940 57),(R (R Z5702 u56 56) u120 120)⟩,⟨(R (R Z969 u67 67) u91 91),Z2058,Z3352,(R (R Z6814 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7153,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),Z2463,Z3875⟩,⟨Z547,Z1714,Z2706,(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z777,Z1903,(R u126 (R u121 Z2996 121) 126),(R (R Z5783 u56 56) u120 120)⟩,⟨Z1053,(R u121 (R u107 Z2121 107) 121),Z3469,(R (R Z6865 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7491 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u126 Z1535 126),(R u121 Z2535 121),(R (R Z4944 u26 26) u90 90)⟩,⟨Z599,Z1753,Z2757,(R (R Z5397 u26 26) u90 90)⟩,⟨Z802,Z1950,(R u62 (R u57 Z3131 57) 62),(R Z6062 u28 28)⟩,⟨(R Z1102 u30 30),(R (R (R u107 Z2236 107) u108 108) u123 123),Z3616,Z6927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6938,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1116,Z2295,Z3644⟩,⟨⟨(R u71 Z364 71),(R (R Z7518 u44 44) u108 108),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1553,(R u121 Z2548 121),(R (R Z4950 u26 26) u90 90)⟩,⟨(R Z621 u5 5),Z1758,(R Z2769 u125 125),(R (R Z5406 u26 26) u90 90)⟩,⟨Z808,Z1966,(R u126 Z3203 126),(R (R (R Z6555 u28 28) u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7060,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1165 71),(R u62 Z2356 62),Z3757⟩,⟨⟨(R u65 Z422 65),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2611,(R (R Z5202 u26 26) u90 90)⟩,⟨(R Z675 u30 30),Z1819,(R Z2821 u120 120),Z5625⟩,⟨Z909,(R u71 Z2016 71),(R u127 (R u126 Z3294 126) 127),(R (R Z6744 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z7098,(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R Z1234 u84 84) u120 120),(R u107 Z2434 107),Z3858⟩,⟨⟨Z479,(R (R Z7813 u44 44) u108 108),Z479,Z479⟩,(R u1 Z1674 1),(R u20 Z2670 20),(R (R Z5329 u26 26) u90 90)⟩,⟨(R u71 Z739 71),Z1860,(R u121 Z2951 121),Z5725⟩,⟨(R u20 Z977 20),Z2074,Z3384,(R Z6840 u28 28)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7293,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1469 u30 30),(R (R Z2501 u108 108) u110 110),Z3881⟩,⟨Z573,Z1729,(R (R Z2718 u84 84) u120 120),(R (R Z5374 u26 26) u90 90)⟩,⟨Z787,(R Z1920 u69 69),Z3071,(R (R Z5832 u56 56) u120 120)⟩,⟨(R Z1070 u69 69),Z2141,Z3530,Z6887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6955 u44 44) u108 108),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1123,Z2320,Z3675⟩,⟨⟨(R u71 Z368 71),(R (R Z7574 u44 44) u108 108),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u27 Z1559 27),Z2560,Z5004⟩,⟨Z632,Z1762,(R u62 Z2777 62),(R (R Z5413 u26 26) u90 90)⟩,⟨(R u65 Z843 65),(R Z1974 u110 110),(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6715⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7068,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1172 71),(R u62 Z2364 62),Z3776⟩,⟨⟨(R u65 Z430 65),(R Z7749 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1640,Z2635,Z5263⟩,⟨(R Z701 u110 110),Z1825,(R u127 Z2865 127),(R (R Z5660 u56 56) u120 120)⟩,⟨(R (R Z916 u84 84) u90 90),(R u71 Z2022 71),Z3319,Z6793⟩⟩,⟨⟨⟨Z288,(R (R Z7103 u44 44) u108 108),Z288,Z288⟩,(R u121 Z1279 121),(R u127 (R u107 Z2439 107) 127),Z3862⟩,⟨⟨(R Z489 u90 90),(R (R Z7844 u44 44) u108 108),(R Z489 u90 90),(R Z489 u90 90)⟩,(R u65 Z1695 65),Z2680,(R (R Z5334 u26 26) u90 90)⟩,⟨(R u71 Z746 71),(R Z1869 u108 108),(R u121 Z2962 121),Z5736⟩,⟨(R u20 Z986 20),(R Z2082 u120 120),Z3415,(R Z6846 u28 28)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z7302,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1487,(R (R Z2506 u108 108) u110 110),(R (R Z4789 u26 26) u90 90)⟩,⟨Z578,Z1743,Z2725,(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z795,Z1924,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z5857 u56 56) u120 120)⟩,⟨Z1076,(R Z2162 u44 44),Z3574,Z6895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6993 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1127,Z2339,Z3708⟩,⟨⟨Z387,(R (R (R Z7593 u28 28) u44 44) u108 108),Z387,Z387⟩,(R u127 Z1589 127),Z2586,(R (R Z5018 u56 56) u120 120)⟩,⟨(R Z647 u69 69),(R (R Z1787 u3 3) u43 43),(R u62 Z2790 62),Z5543⟩,⟨(R u65 Z851 65),(R u7 Z1981 7),(R u127 Z3257 127),Z6734⟩⟩,⟨⟨⟨(R Z163 u3 3),Z7077,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u20 Z1187 20),Z2401,Z3789⟩,⟨⟨Z447,(R (R (R Z7764 u28 28) u44 44) u108 108),Z447,Z447⟩,Z1650,Z2649,(R (R Z5274 u56 56) u120 120)⟩,⟨(R u7 Z707 7),Z1834,(R Z2874 u120 120),(R (R Z5695 u56 56) u120 120)⟩,⟨(R (R Z966 u67 67) u84 84),Z2045,Z3339,Z6804⟩⟩,⟨⟨⟨Z292,Z7145,Z292,Z292⟩,(R (R u27 Z1364 27) u28 28),(R u127 (R u107 Z2444 107) 127),Z3868⟩,⟨(R u107 Z523 107),(R u65 Z1703 65),Z2694,(R (R Z5341 u26 26) u90 90)⟩,⟨Z758,Z1899,(R u62 (R u57 Z2970 57) 62),(R (R Z5765 u56 56) u120 120)⟩,⟨Z1032,(R u121 Z2115 121),Z3446,(R (R Z6859 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z7440 u44 44) u108 108),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1497 u125 125),(R u57 Z2521 57),(R (R Z4938 u26 26) u90 90)⟩,⟨Z589,Z1750,Z2744,(R (R Z5393 u26 26) u90 90)⟩,⟨Z799,Z1937,(R (R Z3121 u108 108) u123 123),Z5955⟩,⟨Z1088,(R Z2187 u110 110),Z3613,Z6919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7000 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1143 7),(R (R Z2346 u110 110) u125 125),Z3733⟩,⟨⟨(R u1 Z405 1),(R (R Z7623 u44 44) u108 108),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1606,Z2602,(R (R Z5197 u26 26) u90 90)⟩,⟨Z653,(R u107 Z1805 107),(R u126 Z2807 126),Z5562⟩,⟨Z859,(R u71 Z2007 71),(R u127 (R Z3261 u125 125) 127),Z6739⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z7084,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,Z1222,(R (R Z2427 u43 43) u63 63),Z3830⟩,⟨⟨Z467,(R (R Z7799 u44 44) u108 108),Z467,Z467⟩,Z1658,(R Z2665 u123 123),(R (R Z5295 u56 56) u120 120)⟩,⟨(R u7 Z719 7),Z1850,(R u57 Z2942 57),(R (R Z5705 u56 56) u120 120)⟩,⟨(R u20 Z971 20),Z2061,Z3353,Z6816⟩⟩,⟨⟨⟨(R Z296 u69 69),Z7158,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1443 u90 90) u91 91),(R (R Z2475 u44 44) u64 64),Z3876⟩,⟨Z548,Z1723,(R Z2713 u120 120),(R (R Z5363 u26 26) u90 90)⟩,⟨Z778,Z1905,(R u126 (R u121 Z2997 121) 126),(R (R Z5820 u56 56) u120 120)⟩,⟨Z1054,(R u121 (R u107 Z2123 107) 121),Z3471,Z6867⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z7497 u44 44) u108 108),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u126 Z1536 126),(R u121 Z2538 121),(R (R Z4945 u26 26) u90 90)⟩,⟨Z609,Z1754,Z2758,(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z803,Z1951,(R u62 Z3181 62),Z6083⟩,⟨Z1103,(R (R (R u107 Z2238 107) u108 108) u123 123),Z3619,(R (R Z6928 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6939,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1118,Z2310,Z3645⟩,⟨⟨(R u71 Z365 71),Z7520,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u27 Z1554 27),(R u121 Z2550 121),Z4991⟩,⟨Z628,Z1759,(R Z2770 u125 125),(R (R Z5408 u26 26) u90 90)⟩,⟨Z809,Z1969,(R u126 Z3204 126),(R Z6562 u28 28)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7061,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1167 71),(R u62 Z2358 62),Z3760⟩,⟨⟨(R u65 Z424 65),(R Z7695 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1633,Z2612,(R (R Z5204 u26 26) u90 90)⟩,⟨(R Z676 u30 30),Z1821,Z2825,(R (R Z5635 u56 56) u120 120)⟩,⟨(R (R Z911 u84 84) u90 90),(R u71 Z2018 71),(R u126 Z3302 126),(R (R Z6760 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z7099,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1235,(R u127 Z2435 127),Z3859⟩,⟨⟨Z481,(R (R Z7823 u44 44) u108 108),Z481,Z481⟩,(R u65 Z1689 65),Z2674,(R (R Z5330 u26 26) u90 90)⟩,⟨(R u71 Z740 71),Z1863,(R u121 Z2952 121),(R (R Z5729 u56 56) u120 120)⟩,⟨(R u20 Z980 20),(R Z2077 u120 120),Z3385,(R Z6841 u28 28)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7294,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1470 u30 30),(R (R Z2502 u108 108) u110 110),(R (R Z4735 u26 26) u90 90)⟩,⟨Z574,Z1735,Z2719,(R (R Z5375 u26 26) u90 90)⟩,⟨Z788,(R Z1921 u69 69),(R (R Z3092 u44 44) u64 64),(R (R Z5840 u56 56) u120 120)⟩,⟨(R Z1072 u69 69),(R Z2157 u44 44),Z3531,Z6888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6961 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1124,Z2332,Z3677⟩,⟨⟨(R u71 Z369 71),(R Z7578 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1582,Z2566,Z5005⟩,⟨Z635,Z1763,(R u62 Z2780 62),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u65 Z845 65),(R Z1975 u110 110),(R u127 Z3245 127),Z6716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7069,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1174 71),(R u62 Z2365 62),Z3778⟩,⟨⟨(R u65 Z431 65),(R Z7752 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1643,Z2642,(R (R Z5265 u56 56) u120 120)⟩,⟨(R Z702 u110 110),Z1828,(R u127 Z2866 127),(R (R Z5669 u56 56) u120 120)⟩,⟨(R u27 (R u20 Z926 20) 27),(R u71 Z2023 71),Z3322,Z6795⟩⟩,⟨⟨⟨Z289,Z7107,Z289,Z289⟩,(R u121 Z1280 121),(R u107 Z2440 107),Z3863⟩,⟨(R Z490 u90 90),(R u65 Z1698 65),(R u20 Z2681 20),(R (R Z5336 u26 26) u90 90)⟩,⟨(R u71 Z748 71),Z1871,(R u121 Z2963 121),(R (R Z5740 u56 56) u120 120)⟩,⟨(R u20 Z989 20),Z2083,Z3425,(R Z6847 u28 28)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z7303 u44 44) u108 108),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1490,(R u57 Z2509 57),(R (R (R (R Z4796 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z580,Z1744,Z2726,(R (R Z5380 u26 26) u90 90)⟩,⟨Z796,Z1925,Z3115,(R (R Z5860 u56 56) u120 120)⟩,⟨Z1077,Z2171,Z3579,Z6896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6994 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1128,(R (R Z2342 u110 110) u125 125),Z3710⟩,⟨⟨(R u1 Z389 1),(R Z7595 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u127 Z1594 127),Z2587,Z5029⟩,⟨(R Z649 u69 69),(R u107 Z1793 107),(R u62 Z2792 62),Z5544⟩,⟨(R u65 Z853 65),(R u7 Z1984 7),(R u127 (R (R Z3258 u123 123) u125 125) 127),Z6735⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z7078 u44 44) u108 108),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,(R u20 Z1193 20),Z2403,Z3792⟩,⟨⟨Z453,(R Z7766 u28 28),Z453,Z453⟩,Z1654,(R Z2660 u123 123),Z5285⟩,⟨(R u7 Z710 7),Z1837,(R u57 Z2938 57),Z5696⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z2053 u56 56),Z3341,Z6807⟩⟩,⟨⟨⟨Z293,Z7146,Z293,Z293⟩,Z1439,(R u127 (R u107 Z2446 107) 127),Z3873⟩,⟨(R (R Z540 u67 67) u91 91),(R u65 Z1704 65),Z2695,(R (R Z5346 u26 26) u90 90)⟩,⟨Z770,Z1900,(R u62 (R u57 Z2971 57) 62),(R (R Z5771 u56 56) u120 120)⟩,⟨(R Z1049 u5 5),(R u121 Z2117 121),Z3452,Z6861⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z7451 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1498 u125 125),(R u57 Z2522 57),(R (R Z4941 u26 26) u90 90)⟩,⟨(R Z595 u108 108),Z1751,Z2748,(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z800,Z1945,(R u62 (R u57 Z3129 57) 62),(R Z5990 u28 28)⟩,⟨Z1092,(R (R Z2188 u108 108) u110 110),Z3614,Z6924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z7049 u44 44) u108 108),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1158 71),(R Z2347 u125 125),Z3735⟩,⟨⟨(R u65 Z415 65),(R (R Z7629 u44 44) u108 108),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2607,(R (R Z5198 u26 26) u90 90)⟩,⟨Z654,(R u107 Z1808 107),(R u126 Z2815 126),Z5566⟩,⟨Z864,(R u71 Z2010 71),(R u127 (R (R Z3263 u123 123) u125 125) 127),Z6740⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z7086,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,(R (R Z1230 u84 84) u120 120),(R u107 Z2428 107),Z3833⟩,⟨⟨Z470,Z7801,Z470,Z470⟩,Z1659,Z2666,(R (R Z5300 u56 56) u120 120)⟩,⟨(R u7 Z725 7),Z1854,(R u57 Z2943 57),Z5709⟩,⟨(R u20 Z973 20),Z2067,Z3372,(R Z6829 u28 28)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z7198 u44 44) u108 108),(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z2477 u44 44) u64 64),Z3877⟩,⟨Z551,Z1724,(R (R Z2714 u84 84) u120 120),(R (R Z5366 u26 26) u90 90)⟩,⟨Z780,Z1911,(R u57 Z3020 57),Z5821⟩,⟨Z1056,(R u121 (R u107 Z2125 107) 121),Z3510,(R (R Z6874 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z7499,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u126 Z1541 126),(R u121 Z2541 121),(R (R Z4946 u26 26) u90 90)⟩,⟨Z615,Z1755,Z2761,(R (R Z5401 u26 26) u90 90)⟩,⟨Z804,Z1956,(R u62 Z3191 62),(R (R Z6435 u44 44) u108 108)⟩,⟨Z1105,(R (R (R u107 Z2239 107) u108 108) u123 123),Z3620,Z6932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6941,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1119,Z2316,Z3663⟩,⟨⟨(R u71 Z366 71),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1555,(R u121 Z2551 121),Z4995⟩,⟨Z629,Z1760,(R Z2771 u125 125),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u1 Z823 1),(R Z1971 u110 110),(R u126 Z3206 126),(R Z6563 u28 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7063,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1169 71),(R u62 Z2360 62),Z3762⟩,⟨⟨(R u65 Z427 65),(R Z7743 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1637,Z2613,(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z680,Z1822,Z2838,(R (R Z5650 u56 56) u120 120)⟩,⟨(R (R Z912 u84 84) u90 90),(R u71 Z2019 71),(R u126 Z3303 126),Z6764⟩⟩,⟨⟨⟨(R Z270 u5 5),Z7100,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 (R u27 Z1248 27) 57),(R u127 Z2437 127),Z3860⟩,⟨⟨Z484,Z7825,Z484,Z484⟩,(R u65 Z1692 65),(R u20 Z2675 20),(R (R Z5332 u26 26) u90 90)⟩,⟨(R u71 Z742 71),(R Z1866 u108 108),(R u121 Z2953 121),Z5730⟩,⟨(R u20 Z982 20),(R Z2080 u120 120),Z3386,(R Z6843 u28 28)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z7299,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1484,(R (R Z2503 u108 108) u110 110),Z4746⟩,⟨Z575,Z1740,Z2722,(R (R Z5376 u26 26) u90 90)⟩,⟨Z790,(R Z1922 u69 69),(R (R Z3093 u28 28) u64 64),(R (R Z5847 u56 56) u120 120)⟩,⟨(R Z1073 u69 69),(R Z2159 u44 44),Z3534,Z6893⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z6978 u44 44) u108 108),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1125,Z2334,Z3689⟩,⟨⟨(R u71 Z370 71),(R (R Z7584 u44 44) u108 108),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u127 Z1583 127),Z2581,(R (R Z5009 u56 56) u120 120)⟩,⟨Z644,Z1764,(R u62 Z2781 62),(R (R Z5529 u56 56) u120 120)⟩,⟨(R u65 Z847 65),(R Z1976 u110 110),(R u127 Z3246 127),Z6732⟩⟩,⟨⟨⟨Z87,Z7074,Z87,Z87⟩,(R u71 Z1175 71),(R u62 Z2367 62),Z3780⟩,⟨⟨Z440,(R Z7757 u28 28),Z440,Z440⟩,Z1644,Z2645,Z5269⟩,⟨(R Z703 u110 110),Z1830,(R u127 Z2868 127),(R (R Z5684 u56 56) u120 120)⟩,⟨(R u27 Z935 27),Z2030,Z3333,(R Z6796 u28 28)⟩⟩,⟨⟨⟨Z290,(R (R Z7124 u44 44) u108 108),Z290,Z290⟩,(R (R Z1282 u90 90) u91 91),(R u127 Z2441 127),Z3864⟩,⟨(R Z492 u90 90),(R u65 Z1700 65),(R u20 Z2682 20),(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u71 Z749 71),Z1879,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z5747 u56 56) u120 120)⟩,⟨(R (R u20 Z992 20) u28 28),(R u57 Z2089 57),Z3437,Z6856⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z7360 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1495 u125 125),(R u57 Z2512 57),(R (R Z4898 u56 56) u120 120)⟩,⟨Z584,Z1746,Z2735,(R (R Z5390 u26 26) u90 90)⟩,⟨Z797,Z1928,(R (R Z3118 u108 108) u123 123),(R (R Z5866 u56 56) u120 120)⟩,⟨Z1079,(R (R Z2183 u108 108) u110 110),Z3589,(R (R Z6897 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1132 7),(R (R Z2344 u110 110) u125 125),Z3712⟩,⟨⟨(R u1 Z392 1),(R (R Z7608 u44 44) u108 108),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u127 Z1595 127),Z2590,(R (R Z5033 u56 56) u120 120)⟩,⟨(R Z651 u69 69),(R u107 Z1796 107),(R u126 Z2803 126),(R (R Z5548 u56 56) u120 120)⟩,⟨(R u65 Z854 65),(R u7 Z1986 7),(R u127 (R (R Z3259 u123 123) u125 125) 127),Z6736⟩⟩,⟨⟨⟨(R Z189 u67 67),Z7082,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u20 Z1199 20),Z2405,Z3803⟩,⟨⟨Z458,(R Z7768 u28 28),Z458,Z458⟩,Z1655,(R Z2661 u123 123),(R (R Z5289 u56 56) u120 120)⟩,⟨(R u7 Z714 7),Z1847,(R u57 Z2939 57),(R (R Z5699 u56 56) u120 120)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z2057,Z3351,(R Z6808 u28 28)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z7147,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R Z1441 u84 84) u90 90) u91 91),Z2454,Z3874⟩,⟨Z546,Z1712,Z2700,(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z774,Z1902,(R u126 (R u121 Z2992 121) 126),(R (R Z5776 u56 56) u120 120)⟩,⟨Z1051,(R u121 Z2119 121),Z3458,Z6864⟩⟩,⟨⟨⟨(R u7 Z342 7),Z7490,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u126 Z1530 126),(R u57 Z2525 57),(R (R Z4942 u26 26) u90 90)⟩,⟨(R Z596 u108 108),Z1752,Z2755,(R (R Z5395 u26 26) u90 90)⟩,⟨Z801,Z1949,(R u62 (R u57 Z3130 57) 62),Z6051⟩,⟨(R Z1101 u30 30),(R u107 Z2226 107),Z3615,Z6925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7054,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1161 71),(R u62 Z2351 62),Z3737⟩,⟨⟨(R u65 Z418 65),(R (R Z7639 u44 44) u108 108),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2608,(R (R Z5200 u26 26) u90 90)⟩,⟨Z657,(R Z1814 u67 67),(R u126 Z2816 126),(R (R Z5569 u56 56) u120 120)⟩,⟨(R u20 Z877 20),(R u71 Z2012 71),(R u127 (R u126 Z3291 126) 127),Z6741⟩⟩,⟨⟨⟨Z247,(R (R Z7091 u44 44) u108 108),Z247,Z247⟩,(R (R Z1231 u84 84) u120 120),(R u127 Z2430 127),Z3835⟩,⟨⟨Z473,(R (R Z7808 u44 44) u108 108),Z473,Z473⟩,(R u1 Z1663 1),Z2668,(R (R Z5307 u56 56) u120 120)⟩,⟨(R u71 Z733 71),Z1856,(R u57 Z2945 57),Z5710⟩,⟨(R u20 Z974 20),Z2069,Z3375,(R (R Z6835 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z7223 u44 44) u108 108),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R Z1445 u84 84) u91 91),(R (R Z2480 u44 44) u64 64),Z3878⟩,⟨Z557,Z1726,(R (R Z2715 u84 84) u120 120),(R (R Z5368 u26 26) u90 90)⟩,⟨Z782,Z1914,(R u57 (R u27 Z3022 27) 57),Z5824⟩,⟨Z1058,(R u121 Z2126 121),Z3522,Z6876⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z7508 u44 44) u108 108),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u126 Z1542 126),(R u121 Z2542 121),(R (R Z4947 u26 26) u90 90)⟩,⟨Z618,Z1756,(R Z2766 u125 125),(R (R Z5404 u26 26) u90 90)⟩,⟨Z805,Z1957,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6538 u28 28)⟩,⟨Z1108,(R (R (R u107 Z2240 107) u108 108) u123 123),Z3633,Z6933⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16411 ok16411)
