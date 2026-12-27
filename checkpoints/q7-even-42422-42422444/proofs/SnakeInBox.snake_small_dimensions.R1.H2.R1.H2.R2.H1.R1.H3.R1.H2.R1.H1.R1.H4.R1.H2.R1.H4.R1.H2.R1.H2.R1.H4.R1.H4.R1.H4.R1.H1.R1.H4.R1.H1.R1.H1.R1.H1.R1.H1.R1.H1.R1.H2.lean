import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s20900 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9150666023434607001652) (lf 1138821) (lf 1138821)) (node (lf 66524816023607) (lf 138000521674800) (lf 66524816023607) (lf 66524816023607)) (lf 1603336999258325028) (lf 102263910383674)) (node (node (lf 963870386017198226) (lf 1035930175990972474) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 55531042086981) (lf 1130534360165761072) (lf 55531042086981) (lf 55531042086981)) (lf 811059) (lf 6715425574329711493144)) (node (node (lf 11611185315) (lf 1080990361923141696) (lf 11611185315) (lf 11611185315)) (node (lf 121509793849485) (lf 82472767488012) (lf 121509793849485) (lf 121509793849485)) (lf 69826438225983) (lf 981870486714056732)) (node (node (lf 11879702695) (lf 1008923972731666518) (lf 11879702695) (lf 11879702695)) (node (lf 52232909840411) (lf 792723704437407780) (lf 52232909840411) (lf 52232909840411)) (lf 3457381) (lf 963864886713696300))) (node (node (node (lf 13221798021) (lf 1080963973643763766) (lf 13221798021) (lf 13221798021)) (node (lf 1116994424628740248) (lf 137999044706330) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 1108012517094375590) (lf 918844284475113544)) (node (node (lf 828750302635278472) (lf 1117002666804314176) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8412670172896167502018) (lf 138003609075806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9224480056518695862450) (lf 837753102030815256)) (node (node (lf 15503646887) (lf 963880279876485192) (lf 15503646887) (lf 15503646887)) (node (lf 5839167571) (lf 1071933684510261260) (lf 5839167571) (lf 5839167571)) (lf 3490077) (lf 9150593952646429409308)) (node (node (lf 11879686289) (lf 1035951068054077536) (lf 11879686289) (lf 11879686289)) (node (lf 15101305051) (lf 891820489365291044) (lf 15101305051) (lf 15101305051)) (lf 3424627) (lf 7822239241346715402292))) (node (node (node (lf 112711552966797) (lf 8412724203990356328502) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107357) (lf 1130514568150859812) (lf 12685107357) (lf 12685107357)) (lf 16175177957) (lf 1117012563684425818)) (node (node (lf 1279039888305635348) (lf 1035944469373550656) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1035945575462789314) (lf 13288669204) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16712130775) (lf 918817895323631640)) (node (node (lf 101166882275464) (lf 963882478899740748) (lf 101166882275464) (lf 101166882275464)) (node (lf 1098999269653364932) (lf 765688908372852748) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3391803) (lf 819749694476828716)) (node (node (lf 12550824099) (lf 16845553800) (lf 12550824099) (lf 12550824099)) (node (lf 123710025195727) (lf 909835987789103146) (lf 123710025195727) (lf 123710025195727)) (lf 123155503644696) (lf 1026919677798383668))) (node (node (node (lf 10805715081) (lf 102261695447098) (lf 10805715081) (lf 10805715081)) (node (lf 35738356228145) (lf 1130500274902138922) (lf 35738356228145) (lf 35738356228145)) (lf 131957436039342) (lf 131950724497520)) (node (node (lf 123705863938201) (lf 119853881704512) (lf 123705863938201) (lf 123705863938201)) (node (lf 113813212455107) (lf 104462732296254) (lf 113813212455107) (lf 113813212455107)) (lf 16712106168) (lf 774704902110019612)) (node (node (lf 26941055082509) (lf 963886876946251860) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106603593) (lf 855771894291628052) (lf 48934106603593) (lf 48934106603593)) (lf 3473749) (lf 1026915279751872556)) (node (node (lf 11437512784544570728498) (lf 137998104690700) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 15101296800) (lf 108864805208132) (lf 15101296800) (lf 15101296800)) (lf 1116991672963498036) (lf 7896161325630509187124)))) (node (node (node (node (lf 1204363) (lf 8043618185729653817398) (lf 1204363) (lf 1204363)) (node (lf 66524279119897) (lf 138002266505290) (lf 66524279119897) (lf 66524279119897)) (lf 1099004218327990436) (lf 102263910547514)) (node (node (lf 31338296188949) (lf 1116994970223198266) (lf 31338296188949) (lf 31338296188949)) (node (lf 125907840311491) (lf 1130525564609478712) (lf 125907840311491) (lf 125907840311491)) (lf 2007251) (lf 7527082313574408159256)) (node (node (lf 11611185285) (lf 136347495776320) (lf 11611185285) (lf 11611185285)) (node (lf 1062970472097464460) (lf 91268860510220) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1040449) (lf 85769021030428)) (node (node (lf 12819226795) (lf 1080981566769725526) (lf 12819226795) (lf 12819226795)) (node (lf 122610379350171) (lf 828759098526203952) (lf 122610379350171) (lf 122610379350171)) (lf 3457383) (lf 9150593961442522431532))) (node (node (node (lf 13490069641) (lf 8043699250522946633782) (lf 13490069641) (lf 13490069641)) (node (lf 1414164371814629402) (lf 1130534358689366042) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 66527500755045) (lf 1008918476045942860)) (node (node (lf 102814874558611) (lf 981896874993221696) (lf 102814874558611) (lf 102814874558611)) (node (lf 8412670172895966150788) (lf 1130534361910591562) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2007221) (lf 963853888912883736)) (node (node (lf 12416508069) (lf 1008916276150272072) (lf 12416508069) (lf 12416508069)) (node (lf 14698586323) (lf 6272586616372495335436) (lf 14698586323) (lf 14698586323)) (lf 3522861) (lf 9150620974244193681436)) (node (node (lf 1080961229026328720) (lf 1035953267077333092) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101305045) (lf 909817290588504100) (lf 15101305045) (lf 15101305045)) (lf 3408249) (lf 819754096684089396))) (node (node (node (lf 7527046286980976582794) (lf 1026920779055136822) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 851282596235411612) (lf 134701181108260) (lf 851282596235411612) (lf 851282596235411612)) (lf 15906676909) (lf 1117015862219309152)) (node (node (lf 88521223397517) (lf 116556688949312) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933703852101) (lf 104463672082494) (lf 48933703852101) (lf 48933703852101)) (lf 16577650871) (lf 963853891597418520)) (node (node (lf 163831125213227) (lf 1008918473831350348) (lf 163831125213227) (lf 163831125213227)) (node (lf 1761367) (lf 7231979437793722482700) (lf 1761367) (lf 1761367)) (lf 3547567) (lf 819749698637578284)) (node (node (lf 1387139475112869924) (lf 16845684872) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 123160269340878) (lf 101162049732664) (lf 123160269340878) (lf 123160269340878)) (lf 954848892238331932) (lf 1116991671687970868))) (node (node (node (lf 12013723795) (lf 9150485882748046737466) (lf 12013723795) (lf 12013723795)) (node (lf 13624713411) (lf 1130514568553513002) (lf 13624713411) (lf 13624713411)) (lf 62129856716849) (lf 6641530511643681980440)) (node (node (lf 123156108116112) (lf 1026943867054456896) (lf 123156108116112) (lf 123156108116112)) (node (lf 927853687049044106) (lf 107761267048516) (lf 927853687049044106) (lf 927853687049044106)) (lf 2056413) (lf 810733699129049116)) (node (node (lf 97318390292645) (lf 1008922873220038740) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426882121) (lf 108862657298452) (lf 66526426882121) (lf 66526426882121)) (lf 3408215) (lf 1116987273641459756)) (node (node (lf 135801968320663) (lf 1130493675819008012) (lf 135801968320663) (lf 135801968320663)) (node (lf 7181492323) (lf 13288407120) (lf 7181492323) (lf 7181492323)) (lf 1035927979182309430) (lf 9150548929844295155764)))) (node (node (node (node (lf 1597587) (lf 918834384642506806) (lf 1597587) (lf 1597587)) (node (lf 136901614297269) (lf 1130491477735243802) (lf 136901614297269) (lf 136901614297269)) (lf 13208400242012188368994) (lf 15301640256)) (node (node (lf 1261056277933662228) (lf 954873077803057216) (lf 1261056277933662228) (lf 1261056277933662228)) (node (lf 112713432342661) (lf 138001998397502) (lf 112713432342661) (lf 112713432342661)) (lf 2023635) (lf 819738699360550936)) (node (node (lf 15369281669) (lf 136347898544192) (lf 15369281669) (lf 15369281669)) (node (lf 14966972619) (lf 855760899175251980) (lf 14966972619) (lf 14966972619)) (lf 925793) (lf 9150485866255372320796)) (node (node (lf 16040583343) (lf 9150612001129799385178) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066907) (lf 7010483408616565243930) (lf 122610245066907) (lf 122610245066907)) (lf 3391851) (lf 9150620983040286703660))) (node (node (node (lf 1269899) (lf 7896161326730020814902) (lf 1269899) (lf 1269899)) (node (lf 105015911276699) (lf 138001998151712) (lf 105015911276699) (lf 105015911276699)) (lf 66527500738633) (lf 1080976070084001868)) (node (node (lf 837755303000948874) (lf 112157300195392) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 118211393167559) (lf 134705073340504) (lf 118211393167559) (lf 118211393167559)) (lf 8121147447) (lf 1035911484024553496)) (node (node (lf 12416508041) (lf 1035937873914544200) (lf 12416508041) (lf 12416508041)) (node (lf 14430134467) (lf 7231844329804901122060) (lf 14430134467) (lf 14430134467)) (lf 3424565) (lf 1116978477951549468)) (node (node (lf 3959873587) (lf 1117018060370149476) (lf 3959873587) (lf 3959873587)) (node (lf 14832803997) (lf 7010591503803715354666) (lf 14832803997) (lf 14832803997)) (lf 3539321) (lf 9150422829054728552500))) (node (node (node (lf 1695889) (lf 9150666024534118629430) (lf 1695889) (lf 1695889)) (node (lf 69823350956087) (lf 138001461329982) (lf 69823350956087) (lf 69823350956087)) (lf 62129856929895) (lf 126453166194790)) (node (node (lf 990879889489084556) (lf 1035945568885194816) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 110514274869385) (lf 13288915080) (lf 110514274869385) (lf 110514274869385)) (lf 8121032793) (lf 1026904286380720152)) (node (node (lf 783720904639398026) (lf 1026932872340865100) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 122609976631495) (lf 8781532961585907662860) (lf 122609976631495) (lf 122609976631495)) (lf 3440973) (lf 837764095804915756)) (node (node (lf 103915996995749) (lf 138001461084222) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332689952801) (lf 882809985938522174) (lf 53332689952801) (lf 53332689952801)) (lf 837764098019508268) (lf 8412616116499787612212))) (node (node (node (lf 46731190542357) (lf 954865384040333370) (lf 46731190542357) (lf 46731190542357)) (node (lf 14161600707) (lf 138000118644778) (lf 14161600707) (lf 14161600707)) (lf 16175186156) (lf 702645113209454616)) (node (node (lf 12013838499) (lf 1117015860944044096) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 13288669272) (lf 1679437) (lf 1679437)) (lf 2007229) (lf 6863008536317934354460)) (node (node (lf 97318390243469) (lf 1035944470984310868) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769429) (lf 101162049536020) (lf 66526963769429) (lf 66526963769429)) (lf 3391835) (lf 8043699245025388494892)) (node (node (lf 9076626847213796245654) (lf 1130507969470382092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15504007363) (lf 102263910039610) (lf 8412724202890844700724)))) (node (node (node (node (lf 11074084997) (lf 1008906378532094006) (lf 11074084997) (lf 11074084997)) (node (lf 12416622745) (lf 1130500273828397082) (lf 12416622745) (lf 12416622745)) (lf 135805189808295) (lf 9329000512)) (node (node (lf 828750302635278472) (lf 1026930672914726976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 125908377247941) (lf 1130525565012131902) (lf 125908377247941) (lf 125908377247941)) (lf 2056371) (lf 9150404799263056248856)) (node (node (lf 12282290339) (lf 9150503904843137646664) (lf 12282290339) (lf 12282290339)) (node (lf 16040845519) (lf 76971182817292) (lf 16040845519) (lf 16040845519)) (lf 3383707) (lf 9150539909450900865052)) (node (node (lf 1369155863667154988) (lf 1117012562812010586) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 9224371956933029675162) (lf 7010528450110397169700) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3539307) (lf 1080958477025542188))) (node (node (node (lf 42334217805837) (lf 9150548930943806783542) (lf 42334217805837) (lf 42334217805837)) (node (lf 9224218816401005428890) (lf 1130534359092019232) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1630363545429098570) (lf 1008926172627337306)) (node (node (lf 18143888236565) (lf 963886874261880896) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023044291) (lf 909804099670196236) (lf 127008023044291) (lf 127008023044291)) (lf 7986798679) (lf 83571339952152)) (node (node (lf 12416589961) (lf 8486457149184428113996) (lf 12416589961) (lf 12416589961)) (node (lf 1531272257522516036) (lf 8191093036038052151308) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3359031) (lf 8264952087519248678956)) (node (node (lf 12148170899) (lf 1117019159881777254) (lf 12148170899) (lf 12148170899)) (node (lf 69825498701915) (lf 855777393594843178) (lf 69825498701915) (lf 69825498701915)) (lf 16644137080) (lf 954862082686713908))) (node (node (node (lf 113261375783050) (lf 954865381221597242) (lf 113261375783050) (lf 113261375783050)) (node (lf 12819316918) (lf 16845684816) (lf 12819316918) (lf 12819316918)) (lf 132507192058063) (lf 131950724382826)) (node (node (lf 990895282853224588) (lf 117656200593472) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 13490503816) (lf 101164197412920) (lf 13490503816) (lf 13490503816)) (lf 13872496543862660726840) (lf 83571340296216)) (node (node (lf 1417261) (lf 1035940072937799756) (lf 1417261) (lf 1417261)) (node (lf 1108007568553951382) (lf 76972793987084) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244369) (lf 954857684640202796)) (node (node (lf 1098981675319574692) (lf 16845439064) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101313244) (lf 108864402686014) (lf 15101313244) (lf 15101313244)) (lf 1116987274916986924) (lf 8265060178308352278580))) (node (node (node (lf 118209782161559) (lf 981886981804605498) (lf 118209782161559) (lf 118209782161559)) (node (lf 1613893) (lf 1130514568956166192) (lf 1613893) (lf 1613893)) (lf 16175169712) (lf 7822194189957278826520)) (node (node (lf 15235113123) (lf 1080989262411497536) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 111059801866314) (lf 44535388872717) (lf 44535388872717)) (lf 1126034063100707004) (lf 819740902544556060)) (node (node (lf 8707709976289488486540) (lf 1080980467258097748) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426865689) (lf 107757508788244) (lf 66526426865689) (lf 66526426865689)) (lf 3514795) (lf 8412670155297269645356)) (node (node (lf 35737953558581) (lf 16443031572) (lf 35737953558581) (lf 35737953558581)) (lf 57731139264581) (lf 123157785346106) (lf 1026919679543509044))))) (node (node (node (node (node (lf 1204357) (lf 1080962875072053300) (lf 1204357) (lf 1204357)) (node (lf 66524279136281) (lf 138001058545720) (lf 66524279136281) (lf 66524279136281)) (lf 1603338648727093284) (lf 131953878499386)) (node (node (lf 117659959230615) (lf 8855473085556978401338) (lf 117659959230615) (lf 117659959230615)) (node (lf 1459221259950293061) (lf 1130507972423172152) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 679987) (lf 6862999526919656341528)) (node (node (lf 12148056227) (lf 1117019159478976576) (lf 12148056227) (lf 12148056227)) (node (lf 1062970472097464516) (lf 693631310173995020) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1040505) (lf 1008892084880932892)) (node (node (lf 12819243183) (lf 1026938371241181270) (lf 12819243183) (lf 12819243183)) (node (lf 1558297154224275530) (lf 792727002972291114) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3506533) (lf 8855419034664868462636))) (node (node (node (lf 10268778629) (lf 1116992771199598646) (lf 10268778629) (lf 10268778629)) (node (lf 1531963) (lf 137999044771866) (lf 1531963) (lf 1531963)) (lf 1108016365720617126) (lf 123158724870216)) (node (node (lf 101165808427144) (lf 109959619084352) (lf 101165808427144) (lf 101165808427144)) (node (lf 7822338331541218279556) (lf 138004682817646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2040053) (lf 900803493190172696)) (node (node (lf 127005875364007) (lf 9150566955237920948296) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107603027) (lf 738672811656380428) (lf 6107603027) (lf 6107603027)) (lf 3522845) (lf 1008892086894460956)) (node (node (lf 16174686381) (lf 123153758896224) (lf 16174686381) (lf 16174686381)) (node (lf 14832853205) (lf 882795692287361060) (lf 14832853205) (lf 14832853205)) (lf 3506547) (lf 8264961099116549947444))) (node (node (node (lf 6346382602072256233604) (lf 9150593966940080570422) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12685058221) (lf 134701180977188) (lf 12685058221) (lf 12685058221)) (lf 16175177933) (lf 14630764634)) (node (node (lf 1279039888305635340) (lf 116555346772032) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1035945575865450695) (lf 9127657492) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16712130743) (lf 9150539907251877609496)) (node (node (lf 101166882259080) (lf 9150566957436944203852) (lf 101166882259080) (lf 101166882259080)) (node (lf 134155184283858) (lf 7010555458514021908492) (lf 134155184283858) (lf 134155184283858)) (lf 3440955) (lf 7896026213243641315372)) (node (node (lf 12550824083) (lf 137999045165082) (lf 12550824083) (lf 12550824083)) (node (lf 123710025162959) (lf 855780692129726512) (lf 123710025162959) (lf 123710025162959)) (lf 1116976279800709144) (lf 1035926877187342388))) (node (node (node (lf 11879456905) (lf 1080966172667019322) (lf 11879456905) (lf 11879456905)) (node (lf 35738356162593) (lf 1130504672948715562) (lf 35738356162593) (lf 35738356162593)) (lf 131407076245678) (lf 16644030584)) (node (node (lf 123705863938193) (lf 1080983764853276736) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410416455883) (lf 108864805601348) (lf 120410416455883) (lf 120410416455883)) (lf 2056411) (lf 7822194192156302082076)) (node (node (lf 1351106279510458404) (lf 9150566961834990714964) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 66526426882133) (lf 882793492458504212) (lf 66526426882133) (lf 66526426882133)) (lf 3490133) (lf 1035922479140831276)) (node (node (lf 1396180759429439538) (lf 137998776762380) (lf 1396180759429439538) (lf 1396180759429439538)) (node (lf 1859683) (lf 108864805339204) (lf 1859683) (lf 1859683)) (lf 98965375664180) (lf 8412670159695316156468)))) (node (node (node (node (lf 1335435) (lf 837769593363054646) (lf 1335435) (lf 1335435)) (node (lf 66524816023577) (lf 16845553744) (lf 66524816023577) (lf 66524816023577)) (lf 9003074083391570215076) (lf 109960491499584)) (node (node (lf 48932092846101) (lf 102263037968442) (lf 48932092846101) (lf 48932092846101)) (node (lf 125908377182403) (lf 134702523285560) (lf 125908377182403) (lf 125908377182403)) (lf 2007219) (lf 9150395792063801491480)) (node (node (lf 15369347237) (lf 8456585280) (lf 15369347237) (lf 15369347237)) (node (lf 8707854107422429315212) (lf 765688905285664780) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 991345) (lf 1080949679992602652)) (node (node (lf 16040452267) (lf 1117010363788755030) (lf 16040452267) (lf 16040452267)) (node (lf 121510733439179) (lf 104463671689278) (lf 121510733439179) (lf 121510733439179)) (lf 3539303) (lf 1008900882987483180))) (node (node (node (lf 13490135177) (lf 8265060179407863906358) (lf 13490135177) (lf 13490135177)) (node (lf 1414162721943142426) (lf 137999850668064) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 57731273498697) (lf 1026932874555457612)) (node (node (lf 120407060603027) (lf 1008918473160097856) (lf 120407060603027) (lf 120407060603027)) (node (lf 8412670172896167501956) (lf 138003608223824) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 8523817079) (lf 981868287690801176)) (node (node (lf 11208532105) (lf 9150611991234194735176) (lf 11208532105) (lf 11208532105)) (node (lf 14295916739) (lf 7010456379322219577356) (lf 14295916739) (lf 14295916739)) (lf 3211569) (lf 1035913684658733084)) (node (node (lf 1466419) (lf 1117018059967381604) (lf 1466419) (lf 1466419)) (node (lf 15101305037) (lf 104464745562174) (lf 15101305037) (lf 15101305037)) (lf 3449251) (lf 837768491032854580))) (node (node (node (lf 7527046286980775231620) (lf 1035927978309894198) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564735) (lf 138000119152682) (lf 1564735) (lf 1564735)) (lf 15906480301) (lf 125353654567012)) (node (node (lf 103914654638235) (lf 981902372551442496) (lf 103914654638235) (lf 103914654638235)) (node (lf 57729796874309) (lf 13288784008) (lf 57729796874309) (lf 57729796874309)) (lf 2039929) (lf 8855419023669752184856)) (node (node (lf 102816082665643) (lf 9150593979034708475980) (lf 102816082665643) (lf 102816082665643)) (node (lf 12618104422856315822162) (lf 855760900920426508) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3227973) (lf 837764092986343468)) (node (node (lf 1387139475112869908) (lf 138000118906922) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610177982670) (lf 101162049798200) (lf 122610177982670) (lf 122610177982670)) (lf 1026906486276390940) (lf 98964502741044))) (node (node (node (lf 14161207443) (lf 8043699252721969889338) (lf 14161207443) (lf 14161207443)) (node (lf 14161584323) (lf 138000118448170) (lf 14161584323) (lf 14161584323)) (lf 7584161841) (lf 6715317487938654404632)) (node (node (lf 123156108083344) (lf 1035951066443415616) (lf 123156108083344) (lf 123156108083344)) (node (lf 981897982156300426) (lf 107761267179588) (lf 981897982156300426) (lf 981897982156300426)) (lf 2056381) (lf 7527082315773431414812)) (node (node (lf 103915728511147) (lf 8486529211176512684116) (lf 103915728511147) (lf 103915728511147)) (node (lf 48934106505241) (lf 90165322481684) (lf 48934106505241) (lf 48934106505241)) (lf 3424599) (lf 94566456229932)) (node (node (lf 7010591510958326464662) (lf 137999850504204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504023779) (lf 13288407128) (lf 15504023779) (lf 15504023779)) (lf 1116992772475125814) (lf 8486484157588052852788)))) (node (node (node (node (lf 1597603) (lf 954863182198341686) (lf 1597603) (lf 1597603)) (node (lf 12416639129) (lf 1130493676758532122) (lf 12416639129) (lf 12416639129)) (lf 1612353544764842082) (lf 125353654517824)) (node (node (lf 88520954929289) (lf 963880277192015936) (lf 88520954929289) (lf 88520954929289)) (node (lf 125908377215173) (lf 1130514569895690302) (lf 125908377215173) (lf 125908377215173)) (lf 2023603) (lf 7822239225953552613400)) (node (node (lf 125906229502117) (lf 8265060189303468556360) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040714443) (lf 882782497342128140) (lf 16040714443) (lf 16040714443)) (lf 925761) (lf 900805695837372444)) (node (node (lf 1450033) (lf 1117012562409242714) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 7231844337501482516506) (lf 122610245001371) (lf 122610245001371)) (lf 3441003) (lf 1080958476085968940))) (node (node (node (lf 1400971) (lf 9150539923744552026166) (lf 1400971) (lf 1400971)) (node (lf 9224227824150620029098) (lf 1130514567882424352) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 13282196226605860044872) (lf 1117004867103031372)) (node (node (lf 981870491076804746) (lf 1080976068271767616) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 127007486189767) (lf 1130534363252768862) (lf 127007486189767) (lf 127007486189767)) (lf 8523800679) (lf 83569997774872)) (node (node (lf 12416589989) (lf 1117002666804592712) (lf 12416589989) (lf 12416589989)) (node (lf 14430134419) (lf 7010501415318493364236) (lf 14430134419) (lf 14430134419)) (lf 3473717) (lf 810742495222071340)) (node (node (lf 12282405043) (lf 1117019159479009382) (lf 12282405043) (lf 12282405043)) (node (lf 14832738461) (lf 828755795830571050) (lf 14832738461) (lf 14832738461)) (lf 3219847) (lf 837768495193604148))) (node (node (node (lf 1433739) (lf 1080963974583681078) (lf 1433739) (lf 1433739)) (node (lf 69823216705591) (lf 16845947046) (lf 69823216705591) (lf 69823216705591)) (lf 69826572574827) (lf 1080990363735162982)) (node (node (lf 990895282853224602) (lf 117654858416192) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 13490503876) (lf 108863060770858) (lf 13490503876) (lf 13490503876)) (lf 8121032761) (lf 9150620972045170425880)) (node (node (lf 837765199746654346) (lf 9150611993433217990732) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 122609976533143) (lf 108861047242764) (lf 122609976533143) (lf 122609976533143)) (lf 3457357) (lf 837764097147093036)) (node (node (lf 9002857885867424759972) (lf 16845947016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288977) (lf 882809986475393086) (lf 6510288977) (lf 6510288977)) (lf 94567328645164) (lf 9150485879449511854132))) (node (node (node (lf 46732801155093) (lf 8043744288718243676218) (lf 46732801155093) (lf 46732801155093)) (node (lf 15235342531) (lf 1130534359763107882) (lf 15235342531) (lf 15235342531)) (lf 132507124990128) (lf 6641602569237720039448)) (node (node (lf 15235063971) (lf 123153758814272) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 122059079352414) (lf 44535388921925) (lf 44535388921925)) (lf 1941725) (lf 819740898383806492)) (node (node (lf 6936768500368374268044) (lf 1117009263874359380) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53332287332377) (lf 882809985133166612) (lf 53332287332377) (lf 53332287332377)) (lf 3440987) (lf 8265060173910305767468)) (node (node (lf 9076653869361651826838) (lf 1130525561656688652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15504007331) (lf 112162668904506) (lf 8486511179185817124916)))) (node (node (node (node (lf 13221568645) (lf 1026920777310011446) (lf 13221568645) (lf 13221568645)) (node (lf 16711622837) (lf 1130504671874973722) (lf 16711622837) (lf 16711622837)) (lf 1108016365720846534) (lf 131950724382784)) (node (node (lf 87971199107208) (lf 1035937872303685696) (lf 87971199107208) (lf 87971199107208)) (node (lf 117111747289221) (lf 138001460822078) (lf 117111747289221) (lf 117111747289221)) (lf 1859795) (lf 819738703521300504)) (node (node (lf 15503515811) (lf 9150539933640156676168) (lf 15503515811) (lf 15503515811)) (node (lf 1513262256791060552) (lf 76971719688204) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 3408153) (lf 954848891365916700)) (node (node (lf 11879702701) (lf 1026943867457142880) (lf 11879702701) (lf 11879702701)) (node (lf 9224371956933029609626) (lf 7010555471708161441828) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3482023) (lf 1116987274044571692))) (node (node (node (lf 112710479126669) (lf 963870384271835190) (lf 112710479126669) (lf 112710479126669)) (node (lf 9224227823600260169882) (lf 1130496975964553252) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1630363545429098538) (lf 1026940571136852058)) (node (node (lf 18143888236557) (lf 981901273039798336) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023109831) (lf 76974941405196) (lf 127008023109831) (lf 127008023109831)) (lf 7986798647) (lf 9150485864056349065240)) (node (node (lf 828759099600830600) (lf 9150539935839179931724) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1531272257522515988) (lf 7010528436916257636364) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3408183) (lf 9150395803058917769260)) (node (node (lf 12550856883) (lf 131949851967594) (lf 12550856883) (lf 12550856883)) (node (lf 69825498701911) (lf 8781505956480817807402) (lf 69825498701911) (lf 69825498701911)) (lf 702645114081869848) (lf 963869282075672628))) (node (node (node (lf 9731940489) (lf 981886979388473402) (lf 9731940489) (lf 9731940489)) (node (lf 12819316910) (lf 138003608813662) (lf 12819316910) (lf 12819316910)) (lf 132507192058031) (lf 136348770959466)) (node (node (lf 1318945) (lf 1008926169741606976) (lf 1318945) (lf 1318945)) (node (lf 13490487432) (lf 882809989696618558) (lf 13490487432) (lf 13490487432)) (lf 16712122612) (lf 1080947481909264408)) (node (node (lf 26941055131685) (lf 1117004865827848268) (lf 26941055131685) (lf 26941055131685)) (node (lf 1108003719927611542) (lf 855768595756695572) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3375445) (lf 963864884029161516)) (node (node (lf 1098981675520925860) (lf 138003608567902) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 123709958095008) (lf 909831584239665214) (lf 123709958095008) (lf 123709958095008)) (lf 94567329153068) (lf 8412634130898297126964))) (node (node (node (lf 118209782145171) (lf 1008908579568877626) (lf 118209782145171) (lf 118209782145171)) (node (lf 46734412161093) (lf 138000521101360) (lf 46734412161093) (lf 46734412161093)) (lf 974931) (lf 7895981166252251250712)) (node (node (lf 8338730055520019054755) (lf 1117018059967332416) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495239061920104516) (lf 9127526480) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 8523735135) (lf 918820090991345692)) (node (node (lf 8707709974640019669132) (lf 1117009264277127252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526963769417) (lf 999906875724562452) (lf 66526963769417) (lf 66526963769417)) (lf 3375461) (lf 9150539918246993887276)) (node (node (lf 31339772813337) (lf 138000118136852) (lf 31339772813337) (lf 31339772813337)) (lf 57731139018789) (lf 1008908580441292858) (lf 9150620987438333214772))))) (node (node (node (node (node (lf 1335429) (lf 1116991672091082804) (lf 1335429) (lf 1335429)) (node (lf 35737953542169) (lf 138001461198910) (lf 35737953542169) (lf 35737953542169)) (lf 1099008066820260036) (lf 1080966174479351866)) (node (node (lf 117659959222418) (lf 1035930177333149754) (lf 117659959222418) (lf 117659959222418)) (node (lf 117111478853827) (lf 1130514569493037112) (lf 117111478853827) (lf 117111478853827)) (lf 1666396739890462770) (lf 810731500105793560)) (node (node (lf 15369281699) (lf 126452293746752) (lf 15369281699) (lf 15369281699)) (node (lf 990904631520952460) (lf 720652908340871180) (lf 990904631520952460) (lf 990904631520952460)) (lf 1040497) (lf 1026906483658850332)) (node (node (lf 16040468655) (lf 1035945570495938646) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224275482) (lf 855777397755592746) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3539301) (lf 9150566939844758159404))) (node (node (node (lf 13490004101) (lf 100064014368822) (lf 13490004101) (lf 13490004101)) (node (lf 34638576050203) (lf 1130525562596212762) (lf 34638576050203) (lf 34638576050203)) (lf 9076870067985174806694) (lf 1117002668079775816)) (node (node (lf 1269787) (lf 954875276826345536) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 138002265931850) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2007269) (lf 918817891968090136)) (node (node (lf 1035927981531652258) (lf 8855446071655795523656) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6107619411) (lf 765694409420652556) (lf 6107619411) (lf 6107619411)) (lf 3195179) (lf 9150611967044938924060)) (node (node (lf 132503030833297) (lf 1080987064327864416) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832853197) (lf 8191237164420267802660) (lf 14832853197) (lf 14832853197)) (lf 3252619) (lf 8855256909476329340980))) (node (node (node (lf 7526974222789667537028) (lf 1008906380545622070) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12685058205) (lf 1103503965503078436) (lf 12685058205) (lf 12685058205)) (lf 16175177901) (lf 1035951068926492768)) (node (node (lf 1279038238836817932) (lf 1080980466318344256) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1035945575865442498) (lf 87970997665824) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16577781975) (lf 954846692342661144)) (node (node (lf 1400875) (lf 981896877409255500) (lf 1400875) (lf 1400875)) (node (lf 1098999269653364932) (lf 7010591487311040937996) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3473723) (lf 819749697295401004)) (node (node (lf 31339638579237) (lf 137999447818272) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610245099727) (lf 891817192172535864) (lf 122610245099727) (lf 122610245099727)) (lf 810733704162213916) (lf 98963160563764))) (node (node (node (lf 11879587985) (lf 1116994970222854202) (lf 11879587985) (lf 11879587985)) (node (lf 4362543137) (lf 1130507971483648042) (lf 4362543137) (lf 4362543137)) (lf 62129856913489) (lf 136348771008632)) (node (node (lf 123705863905425) (lf 1117012562409111616) (lf 123705863905425) (lf 123705863905425)) (node (lf 120410282221763) (lf 909834885995774020) (lf 120410282221763) (lf 120410282221763)) (lf 2056379) (lf 774704906270769180)) (node (node (lf 1351104630041640972) (lf 981901275455766612) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48934106603545) (lf 1071944679626637332) (lf 48934106603545) (lf 48934106603545)) (lf 3539285) (lf 94565114052652)) (node (node (lf 105015777091735) (lf 1130488178260787212) (lf 105015777091735) (lf 105015777091735)) (node (lf 6913040483) (lf 107759119564868) (lf 6913040483) (lf 6913040483)) (lf 837769595577647158) (lf 9150539922645040398388)))) (node (node (node (node (lf 1597579) (lf 9150422830154240180278) (lf 1597579) (lf 1597579)) (node (lf 12416639157) (lf 138003608682590) (lf 12416639157) (lf 12416639157)) (lf 1099008066820014244) (lf 116557561364544)) (node (node (lf 48932092911641) (lf 1080966173606936634) (lf 48932092911641) (lf 48932092911641)) (node (lf 117111747322053) (lf 1130534360702631992) (lf 117111747322053) (lf 117111747322053)) (lf 2056439) (lf 810731504266543128)) (node (node (lf 12148056197) (lf 1117024657037197376) (lf 12148056197) (lf 12148056197)) (node (lf 1062970472097415308) (lf 792710503452540940) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 991329) (lf 1116978477548437532)) (node (node (lf 12819226791) (lf 1008926170412744794) (lf 12819226791) (lf 12819226791)) (node (lf 121510733373595) (lf 13288783960) (lf 121510733373595) (lf 121510733373595)) (lf 3228009) (lf 9150611975841031946284))) (node (node (node (lf 900803498022609028) (lf 9150503894947532996662) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 105016045559963) (lf 1130496975696117792) (lf 105016045559963) (lf 105016045559963)) (lf 66527500755017) (lf 1035940073810214988)) (node (node (lf 120409073885339) (lf 1026932871938015296) (lf 120409073885339) (lf 120409073885339)) (node (lf 118210990497987) (lf 16845176912) (lf 118210990497987) (lf 118210990497987)) (lf 8121147495) (lf 1008889885857677336)) (node (node (lf 12416589991) (lf 1026930674659786824) (lf 12416589991) (lf 12416589991)) (node (lf 14295916691) (lf 7231817308207136849932) (lf 14295916691) (lf 14295916691)) (lf 3375413) (lf 85770363551772)) (node (node (lf 3691421747) (lf 125352782151780) (lf 3691421747) (lf 3691421747)) (node (lf 15101304989) (lf 111063963320394) (lf 15101304989) (lf 15101304989)) (lf 3473785) (lf 8043618184630142189620))) (node (node (node (lf 1187979) (lf 1116992771199942710) (lf 1187979) (lf 1187979)) (node (lf 35738356244535) (lf 138000521805872) (lf 35738356244535) (lf 35738356244535)) (lf 1080994217999302828) (lf 1117018061242564708)) (node (node (lf 103914654638221) (lf 1008923970718318656) (lf 103914654638221) (lf 103914654638221)) (node (lf 57730333745221) (lf 10067443800) (lf 57730333745221) (lf 57730333745221)) (lf 8121147481) (lf 9150566928849641881624)) (node (node (lf 102815948431523) (lf 1008918475173527628) (lf 102815948431523) (lf 102815948431523)) (node (lf 12618104422856315822162) (lf 7453367388276404027404) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3375437) (lf 7527109346167288709164)) (node (node (lf 1387137825643986964) (lf 138000521560112) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690018385) (lf 1071957873766760504) (lf 53332690018385) (lf 53332690018385)) (lf 1035913685531148316) (lf 7527172400960118521908))) (node (node (node (lf 14161240211) (lf 8412670162993851039802) (lf 14161240211) (lf 14161240211)) (node (lf 15235326147) (lf 138000118513706) (lf 15235326147) (lf 15235326147)) (lf 62129454063665) (lf 702645109048705048)) (node (node (lf 11208532131) (lf 123152416636992) (lf 11208532131) (lf 11208532131)) (node (lf 981896882577490058) (lf 111063963074634) (lf 981896882577490058) (lf 981896882577490058)) (lf 2007277) (lf 9150395794262824747036)) (node (node (lf 97318390292621) (lf 9150611997831264501844) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882073) (lf 999889283538255892) (lf 66526426882073) (lf 66526426882073)) (lf 3490135) (lf 9150485875051465343020)) (node (node (lf 9076653869361651925158) (lf 1130496974353940492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789635) (lf 111056580640842) (lf 15369789635) (lf 15369789635)) (lf 100064887291958) (lf 9150566944242804670516)))) (node (node (node (node (lf 873787397950750852) (lf 963870381587300406) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 16711622839) (lf 137999850618906) (lf 16711622839) (lf 16711622839)) (lf 127008828350631) (lf 126453166161984)) (node (node (lf 101715631349911) (lf 981894675969933376) (lf 101715631349911) (lf 101715631349911)) (node (lf 117111478853765) (lf 138001460625470) (lf 117111478853765) (lf 117111478853765)) (lf 2056419) (lf 7896026202248525037592)) (node (node (lf 125905692565637) (lf 8486421118188385828936) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972615) (lf 108861046554636) (lf 14966972615) (lf 14966972615)) (lf 794689) (lf 9150503880653881835548)) (node (node (lf 62126769446957) (lf 119855224012890) (lf 62126769446957) (lf 62126769446957)) (node (lf 120410684874907) (lf 7010591495007622332442) (lf 120410684874907) (lf 120410684874907)) (lf 3457387) (lf 1116987273641803820))) (node (node (node (lf 1663115) (lf 954863185017077814) (lf 1663115) (lf 1663115)) (node (lf 9224227824150620029082) (lf 134700912541728) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13282196226605860028488) (lf 1117009265149542484)) (node (node (lf 981886983818403978) (lf 1117004865827602496) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 127008023060679) (lf 76974940913676) (lf 127008023060679) (lf 127008023060679)) (lf 8523800663) (lf 1080947480969347096)) (node (node (lf 11879620745) (lf 1080973870188331080) (lf 11879620745) (lf 11879620745)) (node (lf 14698569923) (lf 7231862344203410636812) (lf 14698569923) (lf 14698569923)) (lf 3506485) (lf 7822230229749414133804)) (node (node (lf 12550840499) (lf 126452293779558) (lf 12550840499) (lf 12550840499)) (node (lf 1826911) (lf 828755796904312874) (lf 1826911) (lf 1826911)) (lf 3416479) (lf 900818886352961588))) (node (node (node (lf 1695883) (lf 1116992771602710582) (lf 1695883) (lf 1695883)) (node (lf 105015911309487) (lf 138002266636362) (lf 105015911309487) (lf 105015911309487)) (lf 69826572574823) (lf 1117019160754192486)) (node (node (lf 8117414157133615939724) (lf 1080981565829988416) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 110514207752328) (lf 855785093397463096) (lf 110514207752328) (lf 110514207752328)) (lf 8120901689) (lf 1035911485635477528)) (node (node (lf 837764100167843978) (lf 1026932873683042380) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1108007568553951430) (lf 909804096448970764) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3490125) (lf 900814488306450476)) (node (node (lf 1098981675520925874) (lf 138002266390602) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332287299617) (lf 882809987549134910) (lf 53332287299617) (lf 53332287299617)) (lf 1035922481624170540) (lf 900818889976905780))) (node (node (node (lf 46732801187861) (lf 8265123232001670463546) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161633475) (lf 1130504673351368752) (lf 14161633475) (lf 14161633475)) (lf 132507124990128) (lf 6715389545532692463640)) (node (node (lf 11476983971) (lf 1035953265466703936) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 13288669288) (lf 44535388921869) (lf 44535388921869)) (lf 1941693) (lf 7822239228152575868956)) (node (node (lf 8707709976289488486564) (lf 116556689129556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426865737) (lf 108864805044244) (lf 66526426865737) (lf 66526426865737)) (lf 3473755) (lf 918828890439909420)) (node (node (lf 9076653868811560468630) (lf 137999044263956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1035953273856082082) (lf 119859250413626) (lf 9150593965840568942644)))) (node (node (node (node (lf 11074117765) (lf 1035927976698970166) (lf 11074117765) (lf 11074117765)) (node (lf 136901614280857) (lf 1130507970409906202) (lf 136901614280857) (lf 136901614280857)) (lf 1108016365720846502) (lf 136348770959424)) (node (node (lf 101165808427158) (lf 109958276907072) (lf 101165808427158) (lf 101165808427158)) (node (lf 125907840311429) (lf 1130534361105285182) (lf 125907840311429) (lf 125907840311429)) (lf 1859763) (lf 837753097870065688)) (node (node (lf 12282355879) (lf 954873080621727816) (lf 12282355879) (lf 12282355879)) (node (lf 1513271053890756680) (lf 999876089398591500) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 3375389) (lf 9150566931048665137180)) (node (node (lf 132503030849709) (lf 9150612004428334268512) (lf 132503030849709) (lf 132503030849709)) (node (lf 9224362949183415074970) (lf 828752498369429540) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3359091) (lf 819754092523339828))) (node (node (node (lf 112711552868493) (lf 8855419040162426601526) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685107381) (lf 1130504672546062372) (lf 12685107381) (lf 12685107381)) (lf 1630361895557480490) (lf 1035947770391609434)) (node (node (lf 15944730714125) (lf 1008922871206674496) (lf 15944730714125) (lf 15944730714125)) (node (lf 963883583378350274) (lf 10067443732) (lf 963883583378350274) (lf 963883583378350274)) (lf 7986667575) (lf 900803496814116888)) (node (node (lf 101166882275492) (lf 954875279644983372) (lf 101166882275492) (lf 101166882275492)) (node (lf 1531270608053633044) (lf 891806194103304204) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3424567) (lf 810742499382820908)) (node (node (lf 12282388643) (lf 136347898544234) (lf 12282388643) (lf 12282388643)) (node (lf 69825364451415) (lf 7453367404769078444074) (lf 69825364451415) (lf 69825364451415)) (lf 810731505138958360) (lf 981883680853590068))) (node (node (node (lf 10805715085) (lf 1008908577555349562) (lf 10805715085) (lf 10805715085)) (node (lf 12819284142) (lf 16443031656) (lf 12819284142) (lf 12819284142)) (lf 131957436235982) (lf 9329164394)) (node (node (lf 35736342732825) (lf 1026940568519524416) (lf 35736342732825) (lf 35736342732825)) (node (lf 1663051) (lf 108864402948158) (lf 1663051) (lf 1663051)) (lf 136905708437688) (lf 1116976278928293912)) (node (node (lf 26941055131661) (lf 112158642618444) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108007568553853078) (lf 882790193923571732) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3391829) (lf 981879282807078956)) (node (node (lf 1499191) (lf 138004682309742) (lf 1499191) (lf 1499191)) (node (lf 123709958095008) (lf 104459510874174) (lf 123709958095008) (lf 123709958095008)) (lf 837768496066019380) (lf 9150503893848021368884))) (node (node (node (lf 100065759912082) (lf 1026922976736215098) (lf 100065759912082) (lf 100065759912082)) (node (lf 55530505183301) (lf 1130525564072607792) (lf 55530505183301) (lf 55530505183301)) (lf 974899) (lf 9150359763266782461976)) (node (node (lf 1351717) (lf 125352782102592) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104460) (lf 9127657552) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 8523735103) (lf 954848888547180572)) (node (node (lf 8707709976289488437388) (lf 8855419057754612645974) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426767385) (lf 111056043720724) (lf 66526426767385) (lf 66526426767385)) (lf 3391845) (lf 954857687458938924)) (node (node (lf 66524279136309) (lf 16845684886) (lf 66524279136309) (lf 66524279136309)) (lf 1603338648727339076) (lf 1035930178205564986) (lf 1035926878798266420))))) (node (node (node (node (node (lf 1597573) (lf 7822257256844736544822) (lf 1597573) (lf 1597573)) (node (lf 66524816023605) (lf 16845947030) (lf 66524816023605) (lf 66524816023605)) (lf 1099008066820260004) (lf 1116994971498381370)) (node (node (lf 1253401) (lf 1080966172667363386) (lf 1253401) (lf 1253401)) (node (lf 125907571876035) (lf 138001057972280) (lf 125907571876035) (lf 125907571876035)) (lf 2056437) (lf 7379508360984463310872)) (node (node (lf 12148121765) (lf 131948912394304) (lf 12148121765) (lf 12148121765)) (node (lf 1062962225558880396) (lf 738667307118788620) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1040481) (lf 1035913683047809052)) (node (node (lf 11745452199) (lf 117656200757334) (lf 11745452199) (lf 11745452199)) (node (lf 1558295504352788506) (lf 909820593284137002) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359079) (lf 981879285223211052))) (node (node (node (lf 10268844169) (lf 900819989488533558) (lf 10268844169) (lf 10268844169)) (node (lf 1414164371814629418) (lf 137999044902938) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 62129454243941) (lf 981896878281670732)) (node (node (lf 50031738724379) (lf 963882476215304256) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670170696942895236) (lf 1130525565817438282) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2007253) (lf 954846689523925016)) (node (node (lf 11879637157) (lf 9150593976835685220424) (lf 11879637157) (lf 11879637157)) (node (lf 14430150867) (lf 792716007184924684) (lf 14430150867) (lf 14430150867)) (lf 3457325) (lf 1026906485403975708)) (node (node (lf 16174686353) (lf 1117015861346893920) (lf 16174686353) (lf 16174686353)) (node (lf 14832853149) (lf 8781532974780047196196) (lf 14832853149) (lf 14832853149)) (lf 3375481) (lf 9150404814656219037748))) (node (node (node (lf 7527046280383705464964) (lf 9150611981338590085174) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12684992669) (lf 1130525563267301412) (lf 12684992669) (lf 12684992669)) (lf 15906676941) (lf 1080987065200279648)) (node (node (lf 1279039888305586188) (lf 1117009263874179136) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1646665) (lf 101165137199160) (lf 1646665) (lf 1646665)) (lf 16577781943) (lf 9150548914451132366872)) (node (node (lf 58827831877675) (lf 8412724216084984234060) (lf 58827831877675) (lf 58827831877675)) (node (lf 134155184283844) (lf 828739304229896204) (lf 134155184283844) (lf 134155184283844)) (lf 3506491) (lf 9150404810258172526636)) (node (node (lf 31339638464533) (lf 137999716253732) (lf 31339638464533) (lf 31339638464533)) (node (lf 123160269373646) (lf 909828286778523704) (lf 123160269373646) (lf 123160269373646)) (lf 837755301926486044) (lf 1080962874132135988))) (node (node (node (lf 10403111059) (lf 102263037624378) (lf 10403111059) (lf 10403111059)) (node (lf 13356277955) (lf 138001998233642) (lf 13356277955) (lf 13356277955)) (lf 62129856913457) (lf 6346382606463792283672)) (node (node (lf 88521156264080) (lf 119855223881792) (lf 88521156264080) (lf 88521156264080)) (node (lf 8043708269824413548682) (lf 107761266982980) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056429) (lf 6715425576528734748700)) (node (node (lf 1351106279510409228) (lf 9150593983432754987092) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 53332287348761) (lf 855774093314916372) (lf 53332287348761) (lf 53332287348761)) (lf 3359063) (lf 1080958476085624876)) (node (node (lf 105015642742935) (lf 1130491476795719692) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181475939) (lf 13288276048) (lf 7181475939) (lf 7181475939)) (lf 100064886784054) (lf 954862085505450036)))) (node (node (node (node (lf 1335443) (lf 900819985864589366) (lf 1335443) (lf 1335443)) (node (lf 101717107974297) (lf 138004682424430) (lf 101717107974297) (lf 101717107974297)) (lf 1892455) (lf 117657073008704)) (node (node (lf 10330573028833030774804) (lf 1116994970625966138) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 125907840344261) (lf 1130511271360757822) (lf 125907840344261) (lf 125907840344261)) (lf 2023651) (lf 6863008534118911098904)) (node (node (lf 15369412773) (lf 131949851967552) (lf 15369412773) (lf 15369412773)) (node (lf 13893198023) (lf 828739301008375820) (lf 13893198023) (lf 13893198023)) (lf 991297) (lf 85770363207708)) (node (node (lf 16040452263) (lf 1008926171754922074) (lf 16040452263) (lf 16040452263)) (node (lf 122610245066955) (lf 130851950936168) (lf 122610245066955) (lf 122610245066955)) (lf 3359083) (lf 1026915281496997932))) (node (node (node (lf 1155211) (lf 918834387998048310) (lf 1155211) (lf 1155211)) (node (lf 103916399648923) (lf 1130507970812559392) (lf 103916399648923) (lf 103916399648923)) (lf 66528037642341) (lf 131955086458956)) (node (node (lf 120409073868947) (lf 1035940071326974016) (lf 120409073868947) (lf 120409073868947)) (node (lf 127007083520195) (lf 138004682096720) (lf 127007083520195) (lf 127007083520195)) (lf 8121147479) (lf 1026904284635594776)) (node (node (lf 11879637129) (lf 9150620998433449492552) (lf 11879637129) (lf 11879637129)) (node (lf 14698602707) (lf 7010483400919983849484) (lf 14698602707) (lf 14698602707)) (lf 3391797) (lf 1080949680932519964)) (node (node (lf 3959857203) (lf 1080989263351119972) (lf 3959857203) (lf 3959857203)) (node (lf 14832804045) (lf 7010555475006696325162) (lf 14832804045) (lf 14832804045)) (lf 3506553) (lf 837768493851426868))) (node (node (node (lf 1433745) (lf 100064014712886) (lf 1433745) (lf 1433745)) (node (lf 69823350956091) (lf 138001058676792) (lf 69823350956091) (lf 69823350956091)) (lf 1957999) (lf 125353654730852)) (node (node (lf 846764701413228684) (lf 1026938369496236096) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 57730333810761) (lf 108861987029018) (lf 57730333810761) (lf 57730333810761)) (lf 8121147449) (lf 981868290106933272)) (node (node (lf 6862972516324592599178) (lf 8486529206778466173004) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1540295949653041234) (lf 882782498684698636) (lf 1540295949653041234) (lf 1540295949653041234)) (lf 3391821) (lf 8043618180232095678508)) (node (node (lf 1387139475112755220) (lf 138001058431032) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 6510338129) (lf 891820491110121534) (lf 6510338129) (lf 6510338129)) (lf 1116978478823964700) (lf 7822320306140008218676))) (node (node (node (lf 29139004497941) (lf 9150539925943575281722) (lf 29139004497941) (lf 29139004497941)) (node (lf 13624729795) (lf 1130525563669954602) (lf 13624729795) (lf 13624729795)) (lf 132507192107185) (lf 9150287705672744402968)) (node (node (lf 11476967587) (lf 1080987063388209216) (lf 11476967587) (lf 11476967587)) (node (lf 981897982089117834) (lf 13288669264) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007261) (lf 810733703289798684)) (node (node (lf 103915460059277) (lf 1026937271729553492) (lf 103915460059277) (lf 103915460059277)) (node (lf 53332287332425) (lf 855785088431357972) (lf 53332287332425) (lf 53332287332425)) (lf 3359067) (lf 900814491930394668)) (node (node (lf 9076653869361651925142) (lf 1130500272888872972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789603) (lf 8781650089261079969866) (lf 15369789603) (lf 15369789603)) (lf 12482773050) (lf 981883683269722164)))) (node (node (node (node (lf 9463472261) (lf 981884780365217846) (lf 9463472261) (lf 9463472261)) (node (lf 136901614297241) (lf 1130496975293464602) (lf 136901614297241) (lf 136901614297241)) (lf 131407143297191) (lf 868416)) (node (node (lf 101715631349897) (lf 1008916274136809536) (lf 101715631349897) (lf 101715631349897)) (node (lf 125907571875973) (lf 138001460691006) (lf 125907571875973) (lf 125907571875973)) (lf 2056403) (lf 8855256894083166552088)) (node (node (lf 8412526040113556504708) (lf 8855355999663247949896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040714439) (lf 909804095509004300) (lf 16040714439) (lf 16040714439)) (lf 3514795) (lf 918820094346887196)) (node (node (lf 167130062790700) (lf 1080983765792981082) (lf 167130062790700) (lf 167130062790700)) (node (lf 9224371956933029675210) (lf 909835986715361306) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3506539) (lf 94566456573996))) (node (node (node (lf 1155085) (lf 8486466144289054965814) (lf 1155085) (lf 1155085)) (node (lf 9224227824150619963546) (lf 1103503965234642976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 61030076604459) (lf 1117010364661170262)) (node (node (lf 981886983751221386) (lf 112158642372672) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 127007486173379) (lf 882782501905924108) (lf 127007486173379) (lf 127007486173379)) (lf 8523800631) (lf 1116976278525181976)) (node (node (lf 12416491657) (lf 1117002667207360584) (lf 12416491657) (lf 12416491657)) (node (lf 14698569875) (lf 891802895568371724) (lf 14698569875) (lf 14698569875)) (lf 3522869) (lf 8043591158634331406380)) (node (node (lf 12148170915) (lf 1080990362862747750) (lf 12148170915) (lf 12148170915)) (node (lf 53332690034775) (lf 7231979454286396899370) (lf 53332690034775) (lf 53332690034775)) (lf 3383707) (lf 918833285130879028))) (node (node (node (lf 1695919) (lf 918836583665762362) (lf 1695919) (lf 1695919)) (node (lf 105015844192430) (lf 16443031632) (lf 105015844192430) (lf 105015844192430)) (lf 69826438324327) (lf 126453166358630)) (node (node (lf 990895282651873420) (lf 1117010363385823296) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 110514207752328) (lf 101164197281848) (lf 110514207752328) (lf 110514207752328)) (lf 66527500640313) (lf 1116976278525526040)) (node (node (lf 837765199679471754) (lf 9150621000632472748108) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 999917328870719638) (lf 909804097522712588) (lf 999917328870719638) (lf 999917328870719638)) (lf 3539277) (lf 918828887084367916)) (node (node (lf 1098979476296319140) (lf 16845439056) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510223393) (lf 108864402489406) (lf 6510223393) (lf 6510223393)) (lf 94567328989228) (lf 7822338320538517733428))) (node (node (node (lf 100615582834835) (lf 9150566947541339553850) (lf 100615582834835) (lf 100615582834835)) (node (lf 15235375299) (lf 1130507971886301232) (lf 15235375299) (lf 15235375299)) (lf 16175186096) (lf 774702703086764056)) (node (node (lf 12013887651) (lf 125351439925312) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 130855172374638) (lf 42336231399437) (lf 42336231399437)) (lf 1810621) (lf 9150404801462079504412)) (node (node (lf 8707655931444491223180) (lf 9150666041026793046100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972287513) (lf 909834881834975252) (lf 48933972287513) (lf 48933972287513)) (lf 3490139) (lf 7896161321232462676012)) (node (node (lf 1515577) (lf 137999446966292) (lf 1515577) (lf 1515577)) (lf 1876069) (lf 981886982677020730) (lf 1008905281033994292)))) (node (node (node (node (lf 13221601413) (lf 100062672191542) (lf 13221601413) (lf 13221601413)) (node (lf 16711622809) (lf 1130514567479771162) (lf 16711622809) (lf 16711622809)) (lf 1071983720075411622) (lf 9329164352)) (node (node (lf 101165338640520) (lf 1080973869248479296) (lf 101165338640520) (lf 101165338640520)) (node (lf 125908377182341) (lf 16845946960) (lf 125908377182341) (lf 125908377182341)) (lf 1728691) (lf 9150422813661565763608)) (node (node (lf 15503581351) (lf 9150548940839411433544) (lf 15503581351) (lf 15503581351)) (node (lf 1728595) (lf 76972793430028) (lf 1728595) (lf 1728595)) (lf 3440925) (lf 981870489130188828)) (node (node (lf 16174686383) (lf 1026943868799320160) (lf 16174686383) (lf 16174686383)) (node (lf 9224371956382669815962) (lf 7231979450987862016036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391859) (lf 7527091336166825705524))) (node (node (node (lf 112710479093893) (lf 981884782781349942) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685107373) (lf 1130507971080994852) (lf 12685107373) (lf 12685107373)) (lf 13355938164155175485482) (lf 1080983766665396314)) (node (node (lf 18143888187405) (lf 1026937269984591936) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177416278210) (lf 107761266884628) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 16712130791) (lf 9150503878454858579992)) (node (node (lf 101166211170440) (lf 8265105227498765598796) (lf 101166211170440) (lf 101166211170440)) (node (lf 1531272257522401300) (lf 7453250294686092181516) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3359035) (lf 6863008545114027376684)) (node (node (lf 12282388627) (lf 1117024657439916144) (lf 12282388627) (lf 12282388627)) (node (lf 123710025195735) (lf 8781532978078582079530) (lf 123710025195735) (lf 123710025195735)) (lf 954846693215076376) (lf 1008905279020466228))) (node (node (node (lf 11879456909) (lf 1035930175722225722) (lf 11879456909) (lf 11879456909)) (node (lf 105015844192430) (lf 138004682555502) (lf 105015844192430) (lf 105015844192430)) (lf 131957436235950) (lf 16107159664)) (node (node (lf 53330676293661) (lf 1035947767908483136) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979623499) (lf 104462732099646) (lf 58829979623499) (lf 58829979623499)) (lf 136905708437688) (lf 6641602571436743295004)) (node (node (lf 24741897609229) (lf 1117004866230616140) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348821) (lf 1071941381091704852) (lf 53332287348821) (lf 53332287348821)) (lf 3424597) (lf 1008900880973955116)) (node (node (lf 11437512784544570728498) (lf 134699569807372) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 15101313184) (lf 108864805142596) (lf 15101313184) (lf 15101313184)) (lf 954862086377865268) (lf 918833288486420532))) (node (node (node (lf 117657945956498) (lf 9150611983537613340730) (lf 117657945956498) (lf 117657945956498)) (node (lf 55531042054213) (lf 138000521297968) (lf 55531042054213) (lf 55531042054213)) (lf 811091) (lf 774702707247513624)) (node (node (lf 55528894341157) (lf 126450951569472) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495237412451287052) (lf 9127657560) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 8523604031) (lf 963856087936139292)) (node (node (lf 11879702699) (lf 981902374967394390) (lf 11879702699) (lf 11879702699)) (node (lf 1794139) (lf 765702106673135652) (lf 1794139) (lf 1794139)) (lf 3424613) (lf 9150548925446248644652)) (node (node (lf 35737953558553) (lf 138000119021610) (lf 35737953558553) (lf 35737953558553)) (lf 1603338648727339044) (lf 12483117114) (lf 98964503085108))))))
set_option maxRecDepth 524288 in
private def p20900 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x140c38949b5830a11c23a2c0330e89268e11281488e8b13943a245418b6a15024c3c503130d2226282890a8ea300bc02f817118d51d1607a818702ad145e28b85628ae316d42b845d78a2a268a2aec5b50ab910be0d781ca8337288c0cd825f0e8a02dc50280b7085e1ebc2eb84eb0932123427381f503de0474630812902ea1d42217c5d709d6126424684e70ea221f40fa81ef023a3184217487d89ca22223a2c25f09ca28743a2887d1113315c63f8c0a90fb097c50e87450f5f13943d747458e8a047450a480b88d2221a3a8c4e50ea11d1612f819b1446285450e85d709ca31843a2812110161d4644487509017286450e84eb090e123427381750252042c50d84dd144e098447b8c8711fd1d1650c8a1d09d6139c272874502ea04a450d82610f5f315c430474589ca1d143a845d789d6139c019802f02f2175a217c12902e9066e511825f0f5e121c24c8495091a139c4058a1d18fa068c62b819b049e26ec21781ed024e04845138407136a109c4d6442f890e12542738133042a289c20389bd085e26b20cdc7af1016287463e8c570336068c24c848d18da04840f6887d144d31b622f8c6d145131f64058a1d0f5e22263cb824f0ec9202e3d78499091a02dc405812d03ea315c44447458f2e094c3a24c579906213c127881e9113202c54d887d0a121e5c0d188818a2626ea43ec495090e04cc2738407025a12343b288f70346066c4838427111223fa405c0b7093212340f787af1016207c48582531409202e24c848d03de1ebc502824f049a213a3d7c499091a139460587510346066c443886118ae1ebc05b887d03de202c1288a0490fb13944438c0b090e126424a848d09ce04b409981f5080e202c43e82511536109c4408889883a108418b84608f5f302c243849509ce139450e825110161ebc0998215144e101c444842f10f91ebe50e87af1435288e5118c7c98ff094440547af981613ac2438499091a1394128880b03da049c0e984dd0f5e081c4444c7d9816139428488609447097c5114c79835e0722511cc771906288c1258499091a31f41278c7f18f202dc6404c7d9446092c63e80b718f131fe40f821518dd31e60ac84e5142e00cc0aa80f51429288e63f8c83190a093c5118c791385288e50d8487091a1374513890909ae288a643c42912113216243849509ce213c6438a13191208346424c8989d6121c24c849509ce074c6424c87849612642468c8703da286c0938a1904c2242a643c4e702662864485819508f226ea642c7ff01fe101c4d64c7f98fe320e129824d121531fe05b824b18fa093c05b8499091a31fc640c1ef103d31fe05b8c7d103e0854281890898fb1264246884f03de08544858c7b8a1e26f263cc139026e28640ad8a1298ef287405b8a0484bf315c0c8818304bd31d650b8437143d302660489c298e7139c18c8c7188f211824fbc42108c527d602d8a7093cf279c4fa89e1017227924fac0bf017627d24f3c9f7142202f44f34c638a1e1daa4f4cc6313d227b2631c16102ba28ea12fcc6304be27f229fc5b70a7d31be4848503121531b647f8c6508aa242a4f4c15b13d1097e63184e504be318c6368a5518c6138c6118a5298db02dc6318a1518a631b4631843709c631bc52d8c6714a531562428c550af531be1c084fb132931b66318a4a98d70074021425f806606240a9815704be04046354c67862a319a538c02f002e010a442c4e5110a114c4404a6d94e229b426b8a6298d7079409e4c6986220f2a633c4e306a60f2a05bc031016d2ab62348467155916ce6118aa08a5716cc2954c65921e241c22b890098c7063462b4c6189ca03d40ab4c5f8312096a62ec4e518b7060c12d40b5806202d262cc4e504b1315e272825a98ab16dc2ce4c5180663142629ca0f09ca09640f38a5e983300d460c45918b6a164205bc4e509c602da628c18902a5313e01880b780ce02da551caa318462aa2626c04f04b5312e01880b698930c541e54c47862a0f622d7c4e50322096a1a0c4a7051a0ebc1a045178a2e16ba622c07903e1030605380c08a5f16d42974c4189523102621c4b9069531060d981d4987f128c1938342843b090410e45398b6e14e210ec4a3036a08740ea4c3d894e0c9c1d883429877129c0da81d48b430c8c19d45778b42121228fc51f0abf16ac2af456f8946137228cc5190ade0e0a2a3c5770af2151a61cc55b186f16dc2b74c358946136a2b3c5b70acd14c62d585309867003c00883f481ab0ecc01d80e301a930c607c818b02a130be25e8367069930b60c3815098570d84614c3210671309e00180110545309611a8c21006603bc0c4815086bb09bc1ae4c23806a0c3c13782ee95eb2bc457a8aee8473139411f82389843139411c4af5859e2bd260fc23d036a074a60ec055002903c607880f30941306e18782bc98330c441774c1789b612fc26082c4982b11c423c818506320162609c3ab06113046247849b06b1137e25f84de981f0eac1864c0d8ed608fc43344e189461382605c4e511150d7601a830f05cd0d5e1ae849106ad30264ea838113b5301e254810f0819301622584970912300e1d9824709f130061d984f8829f03d40a74bff8b5215f62da857c97fb0eac27c4bfb85be0e1a5fcc06d01652fde195832d00292fd60d8824d044d2fce07a818702492fc61db83250705) (ReplayFast.packedGroup 6 0x27344ea84e713ba11d437941c7812e1d1430184eb090e126424689cb14c204c409584dd14c628ec0e9826113f6071c53687c88be7004c15444e989c6139442d8877040e1eb2234c0970e8a1d342348a9314ca13a42f7ca9d086e2a743a28a6514ee274427584e7025611cc54d8a3f02ea119c0ad879289d328bc27484e3152a31b418c83dd15320e041e885b3931e142446d44698e9a025c3a284e709ca11a453c8a3314d2098c112886710c217bc6438639155111a604b874d09d616cc3a284e7025605d431080970e8a1d342fc8469044a13a427184e709ca0c242fa85ff05be17ca234c4e708ea29845398a2d14d6098c23484fd121d17e604b874d18da0c643a284170bf116ce3a289cd0b66321c313474d812e197c301c0970c061d3404b812f0ee1202615a835a8ee31d144ee888b13951d3604b8417025e274a32fc12f13a1180e09789d48bf313a41ee84e514ce2a8454f8a31044a0f442fc4417862e105a04bca15012e29420cdc18b08c5025e0cd809714be2934273847509ca1d3452c84690c06093c32f474d892a123420e8aad18c917de27282250bed1bce27289cb13ae089421b880a8de3056c3a7463988a611d443146298a0e1c3a313c4e513ba272c4e28437044a31c204bc19b012e139c2758033031613940a9815701de05f44e4805b191a016204bc09714a917be27184e510b6219c2748aa707720f6c42e45b389c613944e589cd138a30241128a26812f066c27584e309ce13944e48a4b149a08942d9809706320f1c314862702ea04dc52782610bdd18a65268a4b14b213ac27484e709ca05e418489eb05ea05743a640979496089404b8a5a8b67292c112819b149a13a427184e51456098c42d83810b66296a313c017005e01842748495091a139c538804701c20c0c01682d108f2108422e40978c4e005c017806109d613a424684e7092e0e0431c8097026e00b40ba804706060b441aa83d910e5189e27584e909c6139c27281790612189c11286f10c5229ec555815d07021d3a378c4eb09ce05e427184e513de27cc1c0874f13d204dc31cc499091a320a314c4e309ca0bd43a6886b02ba0e0453e462789d6139c0bc84e3093212342728a6113da29bc535838105ea1dc4435894513d2094c09b81ed1051188602d84eb09d2034c53845b3863232020cdca1514a2066c019817f137612642468a5318d6272431081f50b662952310c19b006613940bf815714a631ac00789bb09d613a424c848d027207b403e809301ae279c64584e50df21bc412786f28b67139c274830909c613945068a0b13c60bd4435894504a620a20cdca5114aa292c2d98a29093212340cd81f5044a139452f85f7886e288a2d9ca15030a1264246819b03ea13a427184e7149616cc18b84630bee31ac1e5802f056a0c243138a93152a2a6c4f88a9705ea0b3c310462789ca08942f2860904a217c22fbc18509d2138c27389c900c6016401783090bee2a4c5488a950c4e27c22fbc4e309ca089450685f68b67126424681f514a232245068808833713a44e4806314a6319c31c8a4b033628a45298c670b662a4c5488a9d086e2a6451784e909c60f7454a83d1131916ce6338a29044a18a444588750b6518a66338aa3156613a43144879833e0162314c3dd0c522aba43ac50110f518a627184e5044a21e443a83d11471066e52581850336019431489f708c60164633800113b2276c4e149d980ca024c4ec82b50059276e27184e5181231f44e846298336123424b8319062e18a44f289c28c530c5c18c819b091a125c508862913ca276a508c48d092e27944ea4629833618a452549e586aa27660498499091a020c09c81ec8c530c6403284e90c5218e60498c608c530e0427184e518fe27420cdc18509d2139c31c819b143e270c5108a1100c632344fb805918ce00bc4f283dd144a0c2416f83d10c5118e65258c8d13ee319c52d84e918ce0f740c284e50c723024548838100c608945528a3318ae016231cc4e918ce0f740c284e313b208944e88a95145e018c1e8863900b127660c284e309ca17dc43a805900c627641e689d6991b0c5c5294c8b83ba202452a838114b5322618c89f6990f0c6463649ff93fe283a642ca7914c210dc54049ff886e27fa4f2c4e909c6139c018802f006a27941848627143d320e0f68808944f098c42d45b389c616ca404c809144d21e627184e5044a140443c4c8187c20f1a313c2f50c4d21ce27184e510f221d41dd887298ff089427f887885d700d41754c7d844a17da63ac06500b106960d2805898db139c636488589c60bbe01a82ee91071394442888293ef125424689f6882f063c20b4c7184c62182636c18f18e127de0c289f698d713a42718315078e016403283e098a7139c272846908ea223422b8886937705fc4dd4a9d98a62a7243dcaa509d213941ee8a3307a221ea630c3d901d5315e1e885fa98171394019818b02ae004c271831305dd222e11284e511152836506838114112a8e559838109c62a8a548c4e315222a646118381152528a60cd8c751451222e21b84fd1115265628489948b6716cc553459f8b6a167c242480989c61394404824d04a221e2513c4e309ca205c473825310b5105e20b84629013138c272883f049e2022511c87d10c128160c284628a9716942a549bb805e13940b681528e27)) (q (ReplayFast.packedGroup 6 0xb7c21e4a53867628e60e58a338a6e15922e3c329073902562e38a3b1466002403e808500a6095c51c8095043e173a51cca39148318742848664812b025452045c79476171c004807d010a294c10f8a3894a717ac126861c94a316542a24a4f8b020ff2520c02f006228fe5208a3f16c202f45974a4d84a6187a520ca411721292e2b1833a948f00d4018832f073928ce51d8a32947b014c12b4a3b8a1e140c30f4a33801201f40428a330a4a038451c861d0a2a1922519c02f0062033a2fdc1f90c39171e004807d1466171c0178031019e03842f885150bf528ce5198a3d1476181a520cb5b017e2caa51fc0b901762c4251ec50f0be128ee004821f00f928ce00480851466181c51cc4c10add28ce2f885e5040217c42f2805304ae00bc018860904a22e545a280bd16dd03e600f804681ef03dc07c84a09463128407c8c20945f0c5c1614a2d803200b2515c27f17c928a6281850f1209289e51189bf937e1414284890c937f26fc2898910944b25ec28488c69447142c281850f121d28861d683d8943f0ab400a498d865e263250ec3e70801286e50b80590062308250cc2f505e62c4a50bc033031201620cbc021002905260cb84dd02912856033808494270c541614a118366283e12281d4941b130c108856e9417017c0234a0987ca0ffa1afc32106be0cea503c5870af5280e1d683da94030ea427c49ff87520d124fec4c30add27ee197839893ef126c20249f386520d024f8c18904b927be1e082e893db086c27049eb839a120420042ab888211e2150c2a1000e0aaa4f4c2690545279e61a89e5891e101a4f1c537039127761d183290685276e0da8c2093b315742be83fd08fe0ce24ebc3290689273e14c8344939b043c0eb49cb8abe0ce24e4c49b080e1014010826b0545271e1938342938b06cc0eb49c38532102a0f7c4c900f207ba4e0c55f0a8526ee1d3898c932b00ac16d498d815a0e62470c3ef07da00520d2c19d0349222e11f84f8910f038c02c488380ea031228ec53f0a3908ae0d7822a90fb03bc0a8487b87ce10f243bc323070d21d61d2839c90e70bac1778269181d21ae1d680d890c3005c02240d180ce034242ec06701610c2e225830a81e31284078801507da045a414c32f07420efc1cb480b814601f2219c2cf09ae10ca3d7c4f508e109ce139827109411eb61d583028f2707cc1514785888611c23b8c5770e9f15cc1c1474d982a0f623a2c06501cd1cde0d981d28e3f0c54162470187ca1002379c02105451bc60d782268cbf013c12e463984ce0a8a313c013054916de25184f88b6b099c16245ab81e2045a2d2c31704ce0afa0bbc59d0a5905ce0bb84f502e5033606680428b47064412e459b801e01a40ea81168adb15b4242426d84ce0a9a0f9c26d04d612820f5c1eb092607ca2c6c4a3182d15fe2728c2489b7128c26d45778b5615da2b5c5ab0ad514f62d5853c8af316ac2bf454f8b6a153a2a4c5a50b1914de2a485368a53152429445238a92148a2b6c5790ad9158e2bc85628aab15e42aa45218af214822cac59b0b2916262cd85888aa7166c2a945818b3616022cec5b70b39163e2db858e8b0f16dc2c344858b4612122cec59d0909188643e87ae8c2f0ec461f4603847a30ea2ffc033186117e60198c2c89bf128c26f42e7806a0b9a025c02f0095011e0178046880f129420341d78952075a0ecc4a903b10ba601a82e885db00d417641578066055a0a8c03302a1054e0198152829f00cc0a741558066055211ac4e504690d0e25383428733138c1cc439b89c60e6a1cec4e307390e5e2718396808b00bc0224043805e010a024c02f009110162528404881b12942064409894a1022205c4a508150d1e2538346868b129c1a241d5895207520edc4a903b5074e25481d28477139411d423789ca08da119c4e5046517de0188bf8816700c405940b1806202c21cfc4e3073d17d616e84168bdf12fc61a452b8952307a293c26f1835149604a807c89d3166c29340d1812601f2067c0d109ee033a26dc4c109b5139e223828f06051376295852488d30f1c1e4832f0739105e62e8096838f265447040b78e02142438f4097812e02dc5048097014a31dc04b80b7038e13742348a031402098420b41c7812e139c09881c6882f1d1430b8a07082e27fa273c0b71381137604b80b708d204bc4e0448780220aa2234c097038f02dc4fe409789d6139c04b8745038e28744e18a171452063c2348a19026204ac6398a1b142605d4512826102b613fc3b54469838e025c09789c2838f025c3a284eb090e138c24c848d09ce071c4e88a9314ca197c53b8131025613745418a3f02ea074c0ad846907022a6464385ee88d31cdc3c282070eb9071e23480970e8a13ac2438499091a139c30181c7044a17d4098812b09ba05d40e985f909d211e464385ff0c4207bc2fb8a0e8c43139c23c8487091a137424a84e50126319c20d862104c221943d582090d3918865468a8718a6220a2ffc4e514fe32145408a7b08ca221a2fcc4e514f22a142ff8a4089d31264275848703a6089427184e50bf218841c0874f09d2056c51e462189ca2a2452385ff84c2056c3a545f994fa29d41c084e88beb071c1128603012e1d1427184e5139a17d42fc85ff0252273c130885a8bff273427584e309ce13944e381750de117e66438c088beb) (q (ReplayFast.packedGroup 6 0x91c08a84f902d7128c513411582d60e9408a416b806a0b94171816b0082091c05589a502ae00540bf816e936f26dc2848515133d26de47e850711d126be284850f111d269607781a502f905ae1d280ad022b30141cc403d874a00f41cc8489022a05ac4b4c9691192141446249698a12144c4bc4889911223be284851512d1222645e85071191109645c850912c1102e4ba8509118505663f385090f71045601e8c8901ea0e941cc833709361244244831f13f60b8c17284e3028a00d416e8889190605ac51a88ef022a0054077840b04f20a3c15e842502b213e44d285090a0a227c43188d5138224041b081af09fe2cba4d2c9a5136e144c4518905135e30324dbc88d126a26dc4d7c1af18560fa425c8a6e934b23642898988887f0fa422b843e91df05140ac84f911de144c284888d131226bc0d7841d07ce26dc21e84b9100523be477850510c6235447c81af096a0f9c487c5770b2610f2477c8fd181a23641f381af087a10742c98905097215da288c5110a2614544d245118a22141c28288ee8a23243c28888f2991b236428388cc99070e540b5c3a509c613e40b5847893f327e43fb85090f7d2706431889f0de2270461548ed84fe30aa444c03d074a0e641d284e3091213e40b584791103222428488809113222448345d791da14242eb48ed990623b2645c1f70add32261d28c8787321224271888a990b07e45324c838a0e242a4dfc53714c9045614e8115081500f601e83a507b1200e2bb8592872b0e5428285130f950e5640185090f8d0686281850b100505b60d085050a16201201ec03d02da0e5439089bf0a162692390c1a318e10e5627183a5072a0b8c64184a309f205ac39084bf033611ca641c9a50a0a144c47949a5934a14244774c7f970e0cfa558c51514af2324074c503118d00f60b680e9007928de28188fc93f3145428387ca8e43128c27c80f702d6055c1e8c18b08e503d607a818702ad06864018503100103a60278157001e02c201ec2e3007a0e940b684e301d205ac1718c71146d03a601a84f901d205fc02c40e982fa03bc0ab818714ae03a41e8416d807a0e9417182e5006a08fc057814d156205b400a416f821205f20b6c30d004206840be403d874a0b8c0b7803d02da00d427184f9094631fc390896792ce140c4b4472189461c8402c818713f11c8603a87211903140c3914c7f8fea31f628187f69563052c02c416d82da11e451bca3515610f461e883cd07aa28da558c5070a22145423a890e946b062c23043d1946a0f445584c778f92298628187ca8bbf29842ef4c1b895e306a549c4a7152531ce0708a0298e3110c23c4c61874e318261dc3a3187531b62138a08931b0e9c4c64c25836a3092089c2430225053e0c3814e98cb11142218c4918ca0144024804718ba001c1764c65888a110c62482eb05d23174003804a98933124632804698d709a41a24c67827211da632c005000e054402b82e898c302b41cd4c5d89ea13cc62bc0ad0732127c6104c5389e60f62624c04f00a2054400982e898870c640c58058987f03fc0b24c3b815a3022618c1bb03d9296e0398a5a985b124461a4c25847a08ca066c05d01992d8624e842081bf093406f8b60979b2f1c5e6843717691a0e10582070d05307e1408a1c98370d8c190834e982f0ea41a14687897212bc25a89b88117022c55e406580ca0f7a1c8c3910f6a08243514391840e082c343435186a23122036c06d0721218602d886098130ca41cc4c0187e600524eac0e1110e0f0c03f45f981ea17e2141c2cb07f60a0a22fc3ad048e2752076c0ed0249117622e805708bd2fe600f804297cb0ebc1a24b9b86460ce25cac49b06892e460a38bf4970f159429b81ce95f303fc0e78a6b0805275622284f88beb17d44ea4abb95f20bdc55d45178a2e13625b7c3eb080d2a9e24d848f06b5108e2548aa6883f108c247841e96b70ebc4e349cf864e0ebc4e74b4381fe100a597c3e90ad92cae220840495670f941fe4aaf8986085c2b74aad93c62822555c21f09c12aa629781ca954f09146004aa580e610bc29a856314b52a8e1f584208adb12e42b68c4281f7126c24f80fa954308fc11a4a9f802e016c01646698cde19b41038668953b0144027846285cf09a417343918722312a54dc24118012a66198827709412a5e189827705d12a562ca85748b630b7421c43f98a5a14dc2ce85b107f2136228fc0390a3d2a4e1938a9189921282546c32b05492a2626182150add2a1e13f8a5387ce0ff223ec4c906b111ee23d847d14a52a161078a10950709f421883fc95030fac2024a7f8aaa160a4f4c407080a00844f44a7d89920d5214bc3b907050a1e14382970029147e063851f0679121e001848694f7007c0254a7987ce0ffc4f1c9e30b09044e01780330892044c0bd434d8ab6159c1a64a7780e2296a4e5c279139517261d585c894eb0a04539c48514e3158c19c4a6f8ac61212525ca4b0a69172622185c894db0ffc535c5810a6529a6085817294cf06b403781ca94cb06b40e54809898a2022531c3a9138d29860af815b1685177e599815d1735172601a802f0611171e1f383fe8b8b0b7c1c145bf806a00c41d185c68b7b17142e485bd00ea16fa2e4c07100de177a2e2c5bb0b8a01cc2e44a5f897a078252dc32106ca0cea52cc14705be2e1a52ac3e7028e) (ReplayFast.packedGroup 6 0x12c08b8b3687af132c0744169847e0e2c0b483d709f71cb4284870887af32c4022823f071605a41eb86e105ba1bec3b985090e0a0f9c07f82810296307c174857b0026001c134858f022e2e9427d84388ee71bec64f8727029603fc14082e90026001c134811717411bee38b85090df51b8637285090dc1155e0fe854d93c6307a1ebc6ef0a121ba21c5c3a70482315a0b4ccb1008a05a417d807505ba0bf41c5838d00720f5c28485d711ee0e84140855087af26b414085510742175a1c6c7970a121d921c5c045129232e44a8895d07420f5a17ec4cb18dd0bee3ff85090f8905a6658816884971e6c283878883972dbc20f812708ed05a62a68075047e327c02282dd196e0bec17e85070aae13dc1d0838b071a08dc610824b0356124c0dd8773007205a44ce8841096e322c0e5852d0a72077a3b9c50712961fc4415877307ce12dc296859d06422cbc49f4557808a153417e82fb05ba32dc03a88830a1222b41ebc0ff008a139454b814b0b6e0ba4009800704ea045c1cc8b6d045a13fc5b342fd85f60b74022823f0a9a32dc03a8c9f0aae13dc1d0838b071a30840d584930376255401c8169133e2da40e585330a6a154c29082fd07ae031a5b4c1f7196925564af8955129a321c29a856306be2cbc4a0455785f60b74022854d00ea155c441c03902d21e3e1ec89b68aaf327c4aa80ff02960ba40098007022e2da217dc2dd008a08fc2a68cb700ea32e42ab84f707420e3461081ab09260bec28487618a0e1d7a17dc79b0f1e1e2c1408c8b039614cc29a85530ac60bea2abc0450a9a0b7465b8cb900ea155c28487610502142402284e50ed2052c2db82e904ea09a41cc8b7b045a13fc5b94557808a32e403a8c9f0f1e0a040a582e904d22dd22a8c07505fe15442ab855f0a460cf4441831f014a0e6265cc7750a121d5a65bc50f0a06318c45b803911fa05a607f828102d1318e2818c62996b15bc4d8454d8a9a32c664a814b05d11cce1f48457087115362a683a113f1153602284e505ba32742db8cb107ce32d4140873300720bfc2a6858f0872113c3d747338e7a14243994cb58fbe14243db4cb18f8214243fc4ca780720bfa624cc49048202b406b44898732122427c49758a0625d24a4c9490a0e25724bcc53703991dce6438507105625e43b94c878eea20bc4bcc0ff035a07324a3c31300b11fc64a3850712a91ce639e85070e711f663ef85070fb10f463fc85070fe108fe022814b05d2004c1e8815082970c4c2384045847e13944bc8c870296329c2db838d046e30840dd804504b9329e0748979029631bc6438ca6990314346404ca7847e30e464e8ca7094a32c4659c075195332a4336c50f0cd932c66598a97196a142465888fa996b32c44d84cb38a1e140c45b88fd19630a046588c1f1957160c2c285370ac632ac0e64cb181fa06760d18174808b013c02b819d05d205e40038044995f068c0858174995b115c3e14cab89060cf25f9c563067d165e25788d882d3307c53f82fe8297052c07484a3194e22220a5c979190e08fc2728cab094616dc653838b071a05a42eb814505ba27e44db887b0b26165c2af855507a6052c39185090e05052e2f7807505ba05144db887b0b2615e4298814d07ea052c5f98a35103222ac5328c1f03ee03f40d1813c946b142464288448297052c0dd8a3487eb09dc1fa43d38a2a141c38788b700ea0a0417dc33f07a60bea655cc3907420f62654c7310a121c3254bc8b50a12257a0b4c47902d2101c54b847096cb050c430817c96bf2d7c5b280bb1641329e1d0888a994b0cdc0578398937f01d44df4ca3834611e264fc26f061e0ba2649c2d300360b62643c3a7015a321a180c31308c500f601e823f060208fc64943018602327a4bcc23f09ca0e944bc4bf191ce2fc446c4c9f834605e264dc19108e9222e272888a887f0ef41c1403d807a10fc1d982470082327c64d8c4b01ad327e1d98247192713944bcc4f9094622361ec8c3890ef21dc284850311c921de473850f133110fe4bc896912f210fc0a282dd072a2234289850511ce1c3c43b8866911b2234284886311c621dc385488d8e5e265c43b888c92f3324c21fc43f193d25de4bc85050a0625da4bcc9790a1625ea64fc23f09ca22241d585b701d32ac428480e895632324287897a92cf2ac44b3443f847e051464f843f18f70eac1ec4c6f98de142463d443f8bae10fc61ccc3919431434287850311e530e661c85090a2a269a61cc9110a0e23c221fc2dd09b610fc2848515131e260419185ef13420fa425c843d0b2615dc0d68a89108910fe6468321187223cc46d83bd070615d42ca85ef087e23aa61cc5070e1e239c03a8c38993f13944fc83ab0b6e327664e8a618a1e298264ec8050a121f2263ecc9d0a1a31f264ec7f50a2a1f2264dc00f0022055c02b82ee90ef029c43b85470455324e649847099330cf464bc5630b05324e189818b1925325613b826908090f460bf83d09927055c00982ee9923126c2478354991f0a3c5404c8984f21012641c5a90a5e15740e58483067530e65f88c3906bd30161f58aa0965f13041aa4aa1897e106a51ac4a309ca128455084c304b9270629881ce8ce301d40398670852f0c8c14b49a58666128219cc32310ee30e419c466d8a061c3a0b7c07500e619b208ac31308e900f627183a5007a)))) (q (q (ReplayFast.packedGroup 6 0x2d4459c43b980fe07aa0e1c3b908ae0b7c5f741c18382070c00a4b69806200bc06b4b67896212bc40a4b51840e07e410286989673208c0fd86b6966f07f410482070d21210e42181f911e105460bf81508bff08cc2ff84a0966709a41744b2f87620d1a556c4c702420fac20e4aa1863e0d1254dc1fd040e206253fc421083a275e18b82bc935b111c647495d894a111c49f443f864a10fa0fac4c30376090411982350bf202a40fa488b935a0a044ae42ed93ea0b5a0a5c4451115007600e89d702960bac18982ed14e313cc23842ed93ae00740a58a7105d9052e22183af02960bbc538c27518d5275e4ee801c842f0e8c4eb41f583ea30c410b807e949703fc27d4189984208d40c48150947330dc5f84a3587520f62510c2cf059a2f7a27dc57909f61002502cbff09b1278e1f78105080d27662208a8091d722dc01c876a8fd703c450e44fb84f20d1208ac3a3065200841a2403d8882325200ec03d09f623ac08a801d09ca110c3f58888807b13ec221803c9383110423844fb803a0bac08a84fb029526d62208c9505d923ae08a80e891d3097411948ad835a29d23f9c73914a51f66190827f150e1ce653885828df70c8c314c0750a3d0f46102867c852f143428788e8822b045427983d9052d0f3e4a48a96852f175c00e811508860bb413b82eb0626308c61c8aa1088a015c0098151000e110408b826918ca0b741e782970a12141c4db88eb0ebe22ac22b80ff05022e9a14bc2970af6141c1e887390fb21bec1408c1f177e057c5a843cf88860bb461184450026001c220811704d227e44db8443088a270407f83cf129a0a045d043cf8a2a22dc1408ba5079e2e8a08ac01d09ca22b425181150fe60eac44587ea822b22b425181150fe618a449fc4e515350a5e61b858f052d249e49b8507124d22b608a8c39144232a2446c9b10a1223ea441c28113b11e3e01582d8822b04543c7801d09ca31bc2eb87eb82961fac1754841817a0bfa3c7c01d0f1e32540a582ee8f1f1fcc08a884100ea007427282dd115a1424283888307561e3c4464883936e30e43af80ff127e073444181ad09862062456c7f3022a210400e84e505ba26d40a582ef0026001c08b87eb11591e3e3c783dc915b01d44db89c101fe2db45b583cf11e62a2445649c18ed614543c549b598f630e24cfc039018d045600e803d05d6068c08a499d82a208ca3c7c3ab029616dc177878f10e5266e02e80429083007427287f3007a21024a8c0710d19210664e89f90fd7052c3f547f3803a1fc60a582ea8603092c18047eb85de21cc1d583dd0b6e1e3e00380cc852f1ccc3f582970fe505a62878759117e230440980ff085206b40fe8aac803b00740b484fa8ec307dc270470389d216540b384390326113c23b44fb98a622221e9c96f0a1222fa1c6c14510f505a600e8443088a0b743b083d309f6110c27982fb071a1c0c0b4895d0e4714244584703888226b42838c5313350e36222838c87a7007422284430ec20b743f8884112a21e3c07f8281183e252c2c185550ac60f4c284850718a61c0a1e9c44318a60f4c391495594720cfa3c7c01d088213cc3c74951803a254428385090886314c45549518886314c4a68515116d252e03a8cab1439252628788b6925301cc43ccbf30b05210600e88410a12141c2228c530ebd2106222876b088a13cc28a89488fe3007462989f88ec313cc6248c5c890b04cc23c438b835a12ec2ce435f834e11e20acc42b0ff5007600e8159074a0f64444429d835a0722078ca6b039d00760ac83a5003a03c43b0424b936a11e2117ca0508f103c612083a505c602b41c58399093e08d43848a16803b05641d283d9003901160dd84c703e1007601a84e5008a05641d28ca50496007425282e505ba27e461c85d709f201d4078835f0a0e121419784c113f615bc11781f709420fbc1f5801511d60a74399840d0b2603f44e044858a0e225c61c8c8d15120c8425a836110320cec0d6855b0aca167429b87f086bf03c461c89f900ea136c4798c39191a2a24190835f104a15942b181ad097a14dc24287f1839a0f8c07e840681e330e44fc84db0a121454494807513022a241908361149628d200ec28f080a1274252828f061a1014206849b091e0074078424b82b20e9412584890ec30f64314c7610c521c0a3b0c5090a2a1c8a244c4e5048202b424447098076035a125c159074a092c1ec85d6849701140ac8709074a0b743f8884110f2252c12580ff07b201d416e893f039a06b441285071031092e1ec84e50446092c2db87611819252e1ec88ad8a2a0f9c03a88ad146925261ec878a927f0f9c456c5330b2a10e422784709107322c0e7487995122232420c3a50f1d20ae51c8a5a8fe301d416e850f0a0623f41f3876b01fe11c422784390b2614c42bc81cf09a60ffa3c4c1a710f11dce65687ca8e130e941ec89f88df71fdc22b87f28dc306b40fc81c88aa306b40fc80ff039108fe14080ff07ca06b40fc89e3080108b617f8a7f080105a614080390aa1056611f838b02d2056438d85090df90566658816902b208b437044ff803a012a116c509047e0e2c02284e501d222243ac814b114a22fc1d082e9007203fc2db8013000e09d4025811707322ce411684ff16651b860b48045047e05641c5893d0efa25bc01c80ff193e052c1748013000e) (ReplayFast.packedGroup 6 0x87436c456b850224fa10ec48b0fee06ec0da8575144a32742b58877091203fc10e870385022a5a2b5c79512b6264c4268909050215aa36cc03b181a289a2bac49f007e0eb412080ad13760e741e087828ad715445198b9a838f24d4284889e807700ec26d8c6f0db200ec0e384db007e15d4120856b10ee0ce428488b48db300ec26d80e88aeb0efc4c641c78076136c0e384898ed20f16284879a838f0f14513803f08861fdc27284230912327407f81c68abf24dc11ac5091141087610e8b9a838f08d401f403b8076071c2af456b93320ce44af455f848203a4205887718de0ce454b444d81c20f82205c241015a06240028241007e0eb40568b74838f00fc52180a5015a11344f681c7081615d42b58323077a0e142b9855f17360a0439145758646222c3cb87ff173603fc2b0855b0aca160461b853708020e1424083b5039a31cc03986d88ad71424469444d948602b401f8241075a13942db844d13da1c0c2b58425067229144a0456b87ce290c0528241064a15d41de873906720e142b98509151220442b587b68e732a241928509114a1ee22bac32507ce290c05680a5048215d419c88b70eea1f7c5188a89105d1c0e381893d12fd1c0e1f387390e062a2419084b50a1222a440b88ad0f791ce64a2878712ca1fbc140832101fe1ce2522c509114d24f628488ca8e07142445d457587ce1df449e8c6105be2fec2b985750af2287413c827d123a1c0c17c82d318462fb2521c03f03eb09041d68c48807707d41208b51007e0eb42728a43144e110c3fb842301aa122401d8877193a14243b488d7077a29140648c1507b9291607f8b510afe305452240d58886035401f4a43807e13943cd8a270886108c40280ff01aa285e244803f0fee08d61d68c01046912262218c13003a0c444394235848215fc52140d5875a09040568489046a308406a83c1142d0b8e12080ad197a08d412a82e293970eb41f041f583ea00fc6478c3509860c8c1bf83ad04820f641f083b513e20f2c05280c906220e1418289cb0ae5323e2728241007e0eb4662896898c303f407f87e70436074a4cbc051079507d62728241007e0eb46628c6103ea0954171899698c300fc12083ad09ca32f4662899798c21424289899698c3239c618c50511c50b8e1208b51007e02b406a805905c60f046304c0181920f8249fc27f1231229645288c3102622e45fd83e7127d28c625e8a310aa12a561d8834294372a545fd474f8e9e0722384c3f118010fe6221828d06050fce25883f882370fcc08d8420878b32f412080ad065e26341d3823503120e741e2825500260ba43848a1a985f02b44f84bf19222081436e4a478206043400a4a39898e04841f882af0841283e15a82d2807f00fc61c49b7850221e460f494d8502307c64b8b9a87f306b40fe859d14e60fe42d381c907f6136249fc56b0ae523ce0d38476908b086450748198afa0edc2e347f7888624fa367c2dd10f5185e519833c8baf323c50e44fb8d9e08460d681fb105505de64b8c1e807f30c44db84db09f62114108803f0bae25342d982df151216cc0bb86170a120c94466474f94d6287230bc3e713f216cc0bb8509119a20641de874e82ef05dc47944fb836a0904656421d992e2872108c5070a2a08741d887f7007e239c45b85d705be08444e385070a2a1dac3e580ff0bae0f9c6468bf10ae613ec54488248423239c30b82108fef08741d8824109ca1fda10ec5150a0e21144448a47043a239c45b87cb0bae1dac14082df07ce03fc20084db147215ea28cc5190af5087652388450a2a141c12081b5043a332239cc739183d291e01f8845848213941d987f7998a144201fc03f19811e2e2608cc68e9f15ac3a74177931e1e2c1f3884513021fdc07f81ad064a12f40bb86e0946306b40bb483d806a016201fc98d015a0f141d384e508d226341e2824109460cbc05684c114620e9c523803f0f070ba4365c00716e900fe1d380ad04820b9401f81c089f715ac18f84fa8aef1e0c41e8c950d9515ae0d684bd0aed0ede07e81d8842308740da8241116e236448586b905be0c941db8bf103aa15cc108856b185e2092664c8b711ce242c35c88c906e60ce2663c21b0add331622185b699870f9c21d4cc1874e02b41208cc1093e3126624818894631394518818899830e9c05689bb16d72dac1ce4cbf8a52161201fc03f01ad32f60568cbb848227c265bc0ff14f132d6297851a99632a5421c4cad84360752652c33d192e294a504c42b141132560fd838d81fe0a7219cc2df05022e6c19c8561014a16541c68c20991f30dc2bd4c8788f231ae09a82d698cb0a045cd8403992e100a62ec2810fe530c66188c3898af0d641ad8315078d31260028b7498631444615c44113ce121624284e0929b22ac284894c981b124c61a4bff89720c8453945ff89ca17fa175c31105d50cc619884a097e72dd400f80d697df124c2b749f1984227c411a482b80e620aa5efc2df0e652efe18882e8974f09ec6154b7b898a2dea5d2c2b505b12e8e2208b6e974311042064b7b856a10825bac0d301ae01740234b7386462fea3dfc11108191e8e10388128d771efc10087a286f722f41bd889087230e443e986bb040a22825b6cb390d021a14100868a96d70c441e44a9b8fca1ee410087a090872a6c4214b518062002c0c44b39966e)) (q (ReplayFast.packedGroup 6 0x1d9a56bc8870c6e18941b585c28ecf1d9c4438bcd0c2a10b430549d595ae0fbe0cf81a7082e0ec44a68441081a101c14f80f907de04944ea8c1318712756110802d027d22862df897c882f110423c8c0d0882105c2028495094a276461c87a3075a22840cf80e30f5e27541ec4c0d8882105c2068ad7826604d456b49d58786118a450c441082e103409981351872028e07080a2882f110420b847881c72284071493d86460cf2450c5030a12228407444179872253449e841709d622a644f819f034e0eb422084a51396096c4548407093a123c3c980010e9922a66138111024e04cc15181eb001a099c03f89d5115127a606780311819105e1d68441094a13e424a89e9082d24f60d38c39075a110449e8111054600343a6468f849e1a3a49ec1a701f2067c61c8c27129a11042528b6f080e125424e848f07de1e8c3c98125003604fc11080e1019e24f404d4c0d875a01641e083dc927b03841d68c0d127932562208b6f07d6048464781110c71323e2638420929b1294220894c98e70ca41968c4a98c3127424787c49893125427c4a45948a244261dc3ef17e130960dd89448663132419847f78d0e1fda609c0e107b6033c0368342914322841b088d682c7051c0b14c0d877e2ed406583da86730ce41b1837511252ed61df89fa973b2e745a3815f17693006281850f0d712fee27282410f452fc622084068bbf177c5d78b3b02c22e625b6c03516d92fb62718bec8e7f0944127873e97db27b45484881849a1ea2055c0ab110105fe0bf815295230cbc548439b88d20e6a01ec03d05d12ea654e847281df03bc0aa4b9b836a07525b6c26900292216442809696a301fc0f84a758322118a15fc315057d2896512879a948b223c126885491a70e9c19b80ab11a6290e5df839c91a70e9c469839905d202ac60e494d89ca09044a64993898e27b4250480d901a264a405c867028e242a04cc80b013128ce0f8806b094128964de8147111d269626489a4942f101c24e81d2942b101c24e81d893df06dc0dc801493db06f40df801493771e8c23985af8b5e025a4c9c86504a6208a3e2c25b03d91dce40f8457103915de3b987c481ab15dc06a498d89920ccc0df84a092fb0ec45fb8342929b13e41d68c38928b132462248f180f207aa454ca7d09920dee24f81ec86e30dec1b88bf110090dee35c891104121f2a1b8c20711510dbe1b888a1118e0dbc478437186f60dd41b888968d430934350485990b2094c409480d84a2093c406493f837e07b2185c3b3061524f662580ce91a70e9c1cb479f84a21e7a44ec25b03d5220619b83988fef12b44c247ab8f3a094c3d547a3875a13e23ccc24103a91d9e35988d306d62272071c76701c60ddc1b086c88ecf2584362836b1239035606a88c68aef15dc1b1857706f21aa2071c92106ca1af2064c03f075a090406481bb16a21d9c22183e107b2038c60a477791460da446c476781921b6e5448a268cf719ec28985090db519ee35a85050d7115fe18a82d88aef22e41b686a685c715dc60940d591ae0d9435b40c9807e0eb412082e308861fdc1f083d9091603544f880c9061215de43982e11831114e3d184cb03fa2a6a228c45106c60de433d44518eee0db433c433991220da445c42e3944e0b8c19c85090a0a1d9a19cc7990a261daa171c2e3109a00fa171c4db0afe22044b4803f04820eb461a83e107b2124c25f80e1076a32ec17180a501920f2c02b831104ba0c141198279028a0e5407f8a1d0af6161461b858f0a5214dc661816308a215dc19c838488a3065422984511209227e07089ca8137285404d478b8d921424354457f8afe1e2c513467d855a0b622bfc1b5007e0eb412089f103b202b42bf80570baf0f2c1ec457f84ba21f461243c58ef61dfc1b2867c807700ec01f83ad11160f122bac07d06b50f161e284cb0aea00ec2538241113e1fdc3d3893f0a06143c63788770ed622dc4a280ff05be2ea42bf893d014a129c01f87f7116e0eb446c8325068e2fec13c85d6928b0bac00e493f878a132c2ba8c9c927b298c01f48ad87ce2a0a454c7cb04161a32452c4cb16da082c101879c8fff05143ff43c5807600fc1d683c51117127c1a143c58076129c01f889f0fee1e9c27283ad048213e42ba888b18de32741f383c5182e0d1c521831f04f20294200857b186e21dc1c283b518a5227e4458a268f4f00fc1208329015a062400987a6911700fc01d884d985a305a41ec5d717f51e9e1d68c3b13de0e721e2c7a701fe0f123ffc2dd08791e9e3e480ff0ed11e5e13382c08eeb2ce43ba479587ce10e23c3c31310791dd65b687c903fe1e9a2bac03b007e09040da81d916a20434081855797ee305a205c5a909b10ce6191832112f900ee01d84cb18de0ce40dd81b5091606ac01d83e70f2a143c51187f7081615d42ab83230f0e1d0440880ff1299155e3ae8817115203fc2ab45758f7a1e743db8323096229d2205c48b0fee15d219cc03b099631bc01d850f00760ce4281876a86731dd401d87950f2e102c01f84cb0482327419c80ff142d1e5e28784a90fee09043cb83398996140c43b8339116d1e5e12080ad0afe074c1068cba8f2b0f5c01d440b81aa102a3c3c3e707e51e0e0d68cb68eeb288c01d4739948e074a391c50f0a161d9a36cc3230642232a10ec50b0a1e231201dc03b181a) (q (ReplayFast.packedGroup 6 0x15402980330ade187c25f82530c6e1852075c02f006629a2004c3bb0c62002452040df80a60972067c49316c10026270800919be319a042cb0707f62c4a004c055006a00c461a84910982002431283c907420e72004c009186a13040428053001612fc09280310066124c12e823b092200d4017839f09c204e409b821f043605cc0678c7b01be2eb431580eb05be18ec213863e81d7192c213865881bf00d4019863d0bfa18b43288a590ba9033e000804d005a00d42488031073e00cc029849304ba08ec25f845d005e070c0758341019e16f42e585fd0bd2191430a80df0b99172e2e5864f084e19822e5c5cb0a12186a2e5c02f0062033c213845516be172a0e1c45d038518c65448a40838719240e1862b8c56109c31841c3806a193433086470cb2070c31f464d884e141432746498ca6141432b463788c6115c5dd45fb8bd617ec2f0462580aa136c1e5446984a207e456a4437806600c411e89da878f014c12d43bb88d218dc32d803315a600d4576843715ee193402a8053077611842e482d90c660f1c312827d15c518de25f86370add11a632a846919c218de004821f042a01f456544698c9a10ac16c8624878f0034000863305520b7c2df86408777199432689d300aa00d40068001006219241dd8469078e0e942df8633055218d41408ae2877700c4567803515e632bc1dd86410c6e0cbc1cf4ce18ade014c00584c315a3049456846558caa138432b8053042a185412e85e904a22b7266fc05500a617bc2314ca389ea328a5cac1a3088a11e22dbc4450b6d270e1d78299172a270a43ac011066a02c443a4cdd8486041c0ba4a7194e20f6266dc50b11a933661408a5299af140c3ea4cbf82ce32fc2004cd581c232a2669c06114591a061df83d88cd71a0434980750cd5334618b8058999f13b423c4ccd8a062362665c4810391332636e85090d6d3156281891c953731541fe44ef89de332402c445388a62a6c41981f9118d326e0cf8c9a929b084c4a64cc987860f62663c4a31871331638c80730dd9330601482d892fb084c4be47c98e1a01d43e44b938a12262a549c19f023a05024d2c4ef09da1d321c7c85f08e10bbe0d68a7884eb09d41c782ee91ff129c0f88a33152601fa313c0050c4d1ab628786ac8893042c224840682ff05fc00a485f8632269202dc76311fe051c42f4017802e016a28cc32307ce0a041fe82df0a312d8e12981b1044d171619285c496bb111c2064b3187620d1239bc20d0e6d0dee28186b8831712441bd411b898a046c1f8801482af062c0ab4b2d824204f205fc3af068d02f613e83fc817302fc05e80b9166102fe59680bf172502ee5ae80bb16c532f632685d901fe178265dc00d054932be579838115d90b9e18882e6957b01ac0424229836208a2044c089157905260ad8148995b019c03f40eb80c203aa63ac30f04de0b12630c269177d307627a8478955301cc5544c1380ea2992606c079014117ce01085f3022d302601081168a8f086c0878bef03a613d42a349cd843227325e6c9ef03a9114611e81d887e30fc415c842084ef126c1cc839d04ee2efa1e2c4510789279627b83428a8f27942b743858a8e0e125e0c033030e01625dac3a318112e6e24e848f03e12db60d7859c968b06ac2ce4a8188820a4c540430b80820c2a59cc3ab07c10fe61d783f89387111c4e143a787422ed2055c3a701550c1e11e8b9a860b0c1c279830495af2fec01f4a1582ba2d124f4c1a3020e050a4eac3a907c1272e121810703a5272620289e3050d10be03a842e936b090c27c49a5830a31d240fc50f103d08be117847092fb00ac4a6c079013d007e220801f11a709140878a14803f110400f83b3187217243a6c479034e1d32454c031006a0e72450c07b06b60afc1ac47a9898e048403d81f082ff27b44d2417d8f5220940fe87ca819701dc0f8403d833e116c23b401f8882278c252803d048e042c0d18caf081a101c0be8033092a1274247801f12fa1e4a01ec44113c6032c20b88a102fe30e422089e30196105c1f784a517f6234c3ba8371007a22a44a683eb0ecd2536252844117f6278c0aa82c10a0614244728769121222d443282df028e2f02469c3b1182600bc4be48a9987a032a2e1c3710a06170c30e82050bc11d9e263812114fd17d642a891103f2201202dc05b008d0fbe1f6828b0809032e0bf80cb13b232544698c388197110461c894d0ece17d423c8441094a138c3d18bfb075a27244f1819f11520fbc0658c2716da0e72454c1a7033e011c4f445f5888211e425284410ece0a8c61c8bfb136a17d4275894d033e22a41f749bb8a060dc22fac9bb0f4604d42fa494d987205fc469c89f0ee91aee42186ba8547103420383ed05451dd63ba8b39114900f601e89b511a630723d4c201040e1ea2229c45315351d9e220817f03ee278c25281110f7e006c203813f028612540c0812518722fec454417f82fe0aaa20bc441053e1efa0bfc417076211040bf89d916de0fac14581271872298c53f8491068505fe220894d033e05fc61c8767082d1f1648283e912151d9e60b84910936127c203812702661f121f7c40d080a049c0998c6082ff105c1d8844102fe2e54202417f93aa105c14583ef026630e40d38111008e0ec44a68c13020a05fc0cf8a63182e277419689b5183a118c4e58ad70a1e) (ReplayFast.packedGroup 6 0x3dc07a81570839186e058839c86970c941de834a8c3312c4255883a85cb0b9443a403b87ee00ea30ac4430f590fc626283f08beb132c2fa460987520d1a302c1bf146518060da87988b37000c2cd45fd89c62a422fac4ab0fed179659b88a484e3099c13883448397110422c82b3039517765788ae305922bba273c3ab09cd14061f2842906c614022e0c2991656126c59845018a0230a22acc2db0b6a0b622a5c1b114bd152628088ec8a8f2af41a1451f992a276228ec4a714011406527856089bb09e44ec44d785020c84038851e88db11b43e3880104021e92236c46d1042081c428446d83f207f4486417d82fa17d21c7c8c900ea1c3a126c38f08f105860b085dd164903c60788c6c8183029c06e824d01821474114446797de074a21cc2df143610e2232c1b10b3d114607f857d0a5e332c1ff406b80d61072224c06f00e61bf221dc28f16b910d623e8a7d00f6287a219cae705ea2b920b0c0370bba2dfc0b08b82857b09cc15e4415809e039a1eac7d1079b1f3414087ce873f0174024438180ea31fa1a9c28119490c761e183de863708641d4830f86860b4624f832b065a1122119c43b14a2089a0cdc19b14ea08ca047c06f03f6023c65a8a64857309cc160413b898a048462288f100f2309424f8499091612741ac835b189a0c5415c80591326060c011801902750b1635d88430fe90a1e2218bfc84c70c9c1958766845727244f188e1050e1efa112c28107f9083e0d9820f03dd07a612380d283cf0ad4090841e8033006404f418f8366083c4a2418d8486041c39b4187806a063c4a3406980d22b1a0adc4a9136902fe14680be829308644f4408d848a0762045c14716c501fe052822a80d7127424781ec80d3022c56640678a8e179412882530d3901860da8450801f2ad458c8b0100c22c240988b0f00ce01a40078b1480d3019c0158b15163e2c6c167806102b60f7c311400f960a003c03f835316360f7c04685c080cf018458283d51635003e580800f00ce2c340c08b0880cf2ad40338b03001e2c240c68b11030e2c2c1128b1100c22c14131814902562c1a007cb09162a019c581800f03ce2c44034806b13c2277c0f484a100f6004420a808518ea0b145908b17062a2c741cf83810a02190a007c06b00d2003c4f089df024a2c5420a841909410a0e014805883e704bc20f415b963e056c137826716260c142de8b19059601845828b1b07aa244c18d85590a960a0c5838135161a11b448b819981260f820adc315057a0d4c58040d1800e00b2049c4f308f1021618b82c480c32c545848061025e2c32030c061163e00245848b0105a22c8404981f3010a2c44233815b026203441308b0e82b72c7c590846703262c4c1878477060a16f431740d1961204ac583808516222c7c004806100b22f0408e8b0b01a2056c581819909ba268a168c18f19a107ce00d8061005a0b4458a408582622c3c58f8b1500c200240c6805916320c5c5908465062a2c7409784771636135c16783cd063a15642a4843508660fdc207812b010a099c168801b054e0b045318924832f07cc0cb4275862209d2012c02505b517362e685fd0412081445a45fd8f6e082c3ee45ed8a1a1ab22f4c445034633722f3c5e70e821d2c129876a8bcf1cfc3a4824d0ea517962a386a10d7103b607681428a8f151c34d45e3901a29122eec5dd02be056c59345dd964605745c045db8f92231a2eac5310d89174e2e985d50dc601cc36f45d580de01c439a45d38cf2199c03a867282e70c940b945d187660c0a2e6c6bf0d12081c35245cb94322de22dec5bd16fa0bdc58c45bd85f20bcc58b45b980420aa22c6c19502f50e2613482a6816b0e2405a45478d1e1a42298c67112a21bba26fc83510e20934464446b8faa14243da44698a121a8a224ca4703ad0226563808915890eee1658be68737113c4e043418242050219dc24507622da212bc20f138908ee02a805308c508e61908363067508de0a38035005e00cc0188039167e2ca416f80a70c01087e0878ba283870a4c4fb89fe832b00040058194801328ec00441958346045a0b9c2df19620e0a094c4e300aa00d4018839a8013002402a800d0b1a2902089c44b180503ae10d84de81bf0c941c540098c62002402a805301d6044c06f8135025e2e8c0b940df87d6112406f812882e7118420f412980a601340d48ba30266043c09485eb0bc218742348664822700240758173006600c40ca8113089204e424e848f0472070a0cac033026a04e40ca8547086e17ac32d85d90c0e025451e81470c3a09345c2419580a601340d48441080e12742478195038715bc02982570bd618742f0860703f209345e2419580a600cc018825d047503ae06f85b9001203ac094817380a6002c568412980aa014c602812908821182094c3eb097e10845b781290add03ae5208173032a14242f681c301d6176a0e1c24d0cba00bc019814717ea2cec5d7854302c214c45cc86e1021e178a0cac0eb02e6087c2e881c3088218140ca821f0bca025401780330a8e17740fc8b89026e2e045c1815f164d070e10f85e50a8e17740fc81c30c1209445e24173843e05cc2f8421f806600c411d82370926127427a856f026e101a0b9c6190bce03ac2e9814702e6110430d8a4d006611ac5d741738c32174c0a38173038704dc4f341738c32))))) (q (q (q (ReplayFast.packedGroup 6 0x32740fe81ad182601d429a85630472079c13c84d112a9079e3e881e713ea0b5c15a87f78a1e33323fac07b074b143c186c5031049079e2218305061a0e940f343f9851a0fe44f981e68c9706c432544af895e12c441b4751877e28d214cc441053231c460787511741196613d86588fa31bbc3e8842d1451031605280c48fa31bbc3e88a228bd31a242f48c0b012d1f463e8844108e2116415d47e38402080c3574381993a0e046544099843212a442282450932026239bc1fd0e6d1f4621887c88e6f08043e047098e121072298c2f907bd036600b80d8881b00a416d440987d62a8c1338a7e868b069c155433386661f42144c3e3191101ee03d8a22820b0444082801483cf308c16941bf8812103424d834480f72e540f3844119420a24125847108f200243fa81bf00f6043c3268737045e13dc07cc31905f20f7203dc1e7088232841448479034e11c4004822b0022092c3fa807b010a1fdc14780f9037e070c25284d30a622fec287850311921f2c46c86b9154a219a298c5030a1e1f8c29888c88fef31ac5d0407b88820ccc03d847d078608ba0dfc1bf0b691fd60d381cb00b11e8e12287a28fc7003c3e6c50f11d619b2144c28903ce3284220847105761bce1d4851f86320f6215dc441001211e40d3824b00b10a260f3863f1942079c265801f0f9a131c4ec83eb0242147c1448a7f1746110423c875113b2008426483eb0576129400486f317da21cc32747dd8fce081c4644123898e116c091841c8fb7021423847d189922282379c44116561bcc20347cf977e00723e6c5030a1e1f3215fc3ed057d1f36482842d114516c63c284430b62193a372c4e50dc9079e0f387c98a1e28da3dfca7b002e0b6a3d9c4e50d0516d63c789950b6a0c5418b8a7083cf143c21481e70a062412180c78508860c0432745b1889e16c23d6cc3313191e661d084f888370c5c3c742bb88b20aec20d476783ca07c239cc4590835095612a80588e1f0b7c45341e5836607940ea429b875e0d0c1d78bf705360d1a049c09307b10a0e00482138886082663d824d1671079e1098a230412048415a81e70f32116c0048cc100b1082610482138a1e140c3b342099446132c39c8c9d144604843cc8ca10426132c28782090f5a0352104c50f050607dc5118ca1172a04843cc821304121eb428188c90d72236447e876b0e1e0e3c07f8b870d0108262878a2319422e540908799042600f4004888713aa140c46486b911b223f4104803b10cd1ec61d6888707c11eb651a87a593ba0f2a141ca2302421e6401e800905061e241a043b9927e0ee23ccc4590566107a109c03d0012084c015878f06820acc0d380588e73048426381b3041a1ce43a581ec8ecf228c21888fc822b0ca408a4753804604fa3a5c03d04b504ee109813a841306bc104882a8b5731d416b41bf80f2084c0158c0d01ca06fc08e81eb184a316c0a041bf801201640c1c2b10f1d01ae2638183030a01aa065c1bf0195045625384e3022a16aa39cc52b021a063411e84a90376139400484c7024207c42cd87390e1209cc647473f8ff2081c47e47278a061c9a39ac31500b1095e0868256868b13cc1a246fd8dde157a04cc1b901310d661df835881330384435845f050e005c04c46ef8a061bba0cec445048e0672377c50f1145056e1d5815a887b0eb407080d3189e027207bc0f702a90bde1f385430a8a15e42748595080230fc17b843c8c97051c48744338676192c60b42f980a2039a179c43315760bcc17c8ab8811b0ec40468b2f182e008454646ad848e1ab2131c49b04c51bb61d8844c80bf017c024408f81ba023a341c4a90d051b9622f803a8897296c1028b8682b7112c0ad46e381fe252a36fc32109720f9453946bf836229ca205c88308151aee493850f0a1a225a066c6490d76010a02ec3ab088631ec1f082e300ba033432486bb800e3062356c44b008205ea2b5c91b0ad624aa350c443181d10ce2198ab6811b222c046469586f201c405a454984fe0f942a44693893e305a347c279042d1a2e1228b31093e0752344c44502b51a0e11e82868d0301c411c43d587aa1f8c13d87da8cf3140c372467398b2025a338c43704b50d6e264835b154e125c0bfc49f02fd1866257861886631ae446488b711fa242c3878071136d05fe198817e89430c9445d433789c6128419ac337066907a607083ad03d10cd619a80148cd3140c2ed46678a122622330c3a10d01053e0a78c5103d919760198c428cb3245449c827f129d0afe15f8c108caf006c1544359865e0d6232ac6550cae1a641b186948caf0d941bc88388cab1a4c418836d1065194e121810703b51946279844c8c9f0eac184c4790612017c324464d841a2842325c49f06560cb4523808c816b0a0443c822480db01b405a83428c930c245fc830288730c9405384388c8f13dc27a874c817b10ac1f280bc8c8b2aac3534643800232ea31fc1a3055518ee651863a8c7b13dc623463b89b6289a2eac5310baa1c6c03787e68c5b1a0c31682050d3d0afe15f8aa6870b029c1918385045104260808109002918de07383e08c630c9c4ff462f89b621da316c6830f6118ae3158cc500e201bc3f2462b8d8619bc03a868a8c4b136c61c462391021eca30fc6690c3e1bb410586e88c3f19a410482050e19055e1df8c7a81eb12742498499093e) (ReplayFast.packedGroup 6 0x2d620a9c4cb144e016c22088d30441016e51187c900b60aa40c080c50a1e054a0ecc3310c6d054e258820107ce136420585a90b2232842d8820a80b71f240c082a904420a4c01d81e50962031426c840b0b5215f42a0859114a609e428781d90886174416e879510f6054c22b805a83b3076445b420b8a0622da0c0c3d70a1e0604100c20306f506060c08a37018a12c426c85a90afa294c13c8631194106fe24981e7055a27ba0c0c181103e06044c3820b018a07941fc8181040213642d38567037e306c4ba42018402080c359420b830206fc40f82fb0bca031425881ad09b216a428786828303143c105412583020492105c3a50a162d9c0df830b03ee1794105820303ca1a9c2f686b10d520c845ca83e90cee0d3c3f1810f069614ac13c86bf0d390d3e1f483210a020a0413c86a50f66185434e82dd0c950c2e28188d9018a2d9c26c81bf09960c2c074434b8882301a185c5a70ace306a16dc4a90f4506fe2658c6f037e0e94149c5030a1e080c35c41fb87d20a4a0dfc1fb018a121c26581bf144e11041f782c117d50a4e1cd841083f70e94062848707f213642d4857d05b60d3c0fd86ef0f92294c13c80c5090e0fe426c85ad0b1216a42c8857d0a16143c456829312020d2c245429387ce104a0fdc0c507f213642d4857d0a1e07ec13c8a530c2107ee06283f909b20d3c1d485a90a5e143c14983e7061615dc3e1870703f61ac2149c8f505261f02185c0c507f213641a783a90b5214bc28783e7061615dc3e1838d0ec515de2d685890b8215dc208430b818a15f42e380fd07ce164418586c8869f169c2b385a90afa143428784cb0d760a5c4668a53115a09e4455834f063e2f9216dc3f909b216a42be8ca105b609e452987c885b727fc19582d30e3e28d2149c3e90b8106fe14982db037e04dc5e5414d97ee053407d45c18b4e2a841c5448b915e1ecc30a805b0d9d0d2e22281a3094e0ea40a582590bd211d214cc5c105310afe1f582be81332a1404c406b830201aa19dc4b5069503d624580f485070cec14141fb83f6299a351cc7306851a0e4618aa90d650c2e35687ff0615186628187cc890f0794110c4cb044217940628bca886716a41fd85a686fb0df41bc83750d450df6353837d11210fee1f38321168a20620f2c1e505532e545114053809a014c0d441e583ca132c0878ba3144d07961548a230366131c106812103da07c40f2874a855310cc5118ca107f60aa410486ef018a0a8426580e90f920dd451542a980560b6c3c782af090e0aa4104c4430b920822243c2190002043432381da8867288c65084330c32139434187171942288c30c84e50d0610cc06284870e5a1bba30cc4331446328439c87170f0a113c30c84cb0a1e140c07487c918de0e9446c815310ce0c841f38cc30362200a38bc0c509961c5c281850f01d21f2463788d9116e0c8462e4739890e1ce43c285c90eaf31c422c87888e731bbc062872d8996143c28180e90f920e9435c88b706ea12c4101840a890f0ad416982d9090e00a422185c9182a31ea364c503018a1b2430c84cb0dde143c3e48c6f116e1ae41f3872d15051b2628186ef06fa0da436444339942298c21941d983b21d5a219c4330d2d1cb61018a048d6b16c445b4697875227544ee83d905f20f2a105c20b0402080c35a420b9042082c34b467180a619c20f2c23d03c9128625088b88e4f08645e64239919e08e445f467d8056265433e82a882e305c4505432d81020cb460b465784320c1a28fc23d10c50fce1b1832107e5121e2438ba5098a0ad428f86568e2f132c37cc50f01a9031626580c5144d1a2e1498ba08d030a541a3467988be30e228fc26b0ae9134616c82db055e0aa2062cb95018903b60768140895f04d416d43f9895a12ba062c0c509a20fe42208ca1075a134e238851f045d13463e880c519420fe42208471045e0c5c3c78a9d0632039c1ef43f9818a140c28787c908522412198ca9d11e50bb663a82ec83e70cbc4fd839710ba327c1ab40c58fa2031400481f319410a0e122868b03aa0a5414289ee82a7202c3b5411b82a6043408d41f3807a1ec422c82b308ee07cc16c41e7893e06e42ba4153848a076a08dc245179903160f3821f099632a42878ca103ce1f44265815309ca0c1c341821907f6046c06a85030d7223ac45b88fd047a06d4464833100e20a0407e833f036e15940c485230189054e26887d1194200f40a981e700f6134c281886711fa20943b5890b03620f9c0a3867905060fe43df88eb16810a0e35c807b104a12c44648bb302362364340832114dd046e00482b5174a283c64982830262121c08d467984322eca2a6ca151761076642b808b116106de0db81d88087001c02141e794c21f440f38ba301fa276413c8a8109961fd40fe84d107030e0407441e783ce132c61c83fb93ba28d460b8a6307960d44248849b0e71006600c811683cf0f5c53083fb03ce19e403d86f90e4e06b40fe85030e2e1534396467987f61c9c07f86788df3140c37c43fb901a07f40f383fb09a201d4287850318fe23f414088b687f701d40fe8c130a6a158c11c87d109a206b40fe850312aa09e41fd8a0f130520360f3880d00f6134403a85031092213c4db882e901b01ec281874901fe21220f3c7d107f2079a400c75901fe22fa0f3c4cb01d2132c65487f50996)) (q (ReplayFast.packedGroup 6 0xc41718a2703b6043412c809502f200740ec85e309e62b24125c13508f106fe2cd8080812b075404a859b037e0202100c0290113039c4ea407d834611145b2403185c600c414b824b00c60664034c4e1144d01362898509126900c6183825900d20134073803080d30754249856f03aa076c08689ef0372124c24f810f01120bbc150826d05ca00742ba807d0bc601a4100407d837201f2177c2390df90b9e271879881130b8c033c69303a900c604a802f006202240338a3f0b750b8e2708c38858b262c4af89b112f6135c39842b580b20acc16c42018cde080436686990d860e1434f42ad8362051c22b823285332dac1cc4297945a076a149c0110665098657a86390473098411c82cd059e2b9a144c5bd0b962dda130c23915d60b2457e424b99a6076a11ccae915f60b2c57f422191c22fc2101c9d708e1080636386cd077a1b72097c12f019d07f62208a1683f725cc13d895a83e706cc263876683cf21b40a38778834b09fc43c8a8682f7051c3bd4179856a13140f381d482eb09fc20188ec82c7132403c835882af1d141f0414998f631a430a40d393fe28d41a882d2819b0ca411082690739007600e83a480bb09840b1401d85fa143c00e4033806600bc0bd405b8886033200ec17500b6034c00e814902f232840d28a2300870eac25484431672055c63d805d04b2039427c83c305c6010c44241a5803a32840a487b3144505e600e81f300b505d602d81fb0293288c00e80d300b603140ba81a5139e05e41a7820109960dbc0a484b1099613642d4852f06d905e602d801d034a132c0bc41a582ea007422180d300b603140d281fd019b0eac59c815718f6039406682e2834b05d400e805b018a06040fe41758c7e05d20bcc34f003d05d6069863b003a110c02d80c5099605e46508b3918f603941e181a508ea19740ba80fd0a061f2464e817d05dd07ce265818118710076511850f01a6328402d801d013207cc53180c507360a4a0f9c3a1077e07cc1d083a710520efc0578c9f07b60d5c2928306803b288c28780d319420c3400e82030962031426582390496140c074817d0f9621dc3e68ca9116e06b4609832305be14cc29685530b3a0bfc26e87c4849703146508203047228ec0e142398996140c0be82ac8407143c1014179888a00cc01781788407132c51380c500b6034c65082390c7e132c1258a270996140c14482030527140c26580e911fa19b445b887719b20a0419182df0af6160c1a98c370aaa21045b9424b8996140c144850b172a1f1c23688c504961c2c4df858482f316340bc401d874220a41df801d03e50a2607083ad07b603a447e88b7076a0efc28c88768497231447c8cd9116508e665080d3099618c45138a350ea2111417383a9094e18ec28e814b04b2025a0fec4cb0a1a0a5c63e875f058a1e0a0a4c50d0589034e2878148813703841d6824510d6026c06941fb8432194a04dc017013506060708b388293288c0a4805b0736132c281817d0301070e22089e3082e155a0c0c14919420c3402d80c50c7e060425884cb03860ce426c85a90b5a14bc2c4823903fa16442ae8441049607ec1448ba7090206b42d887b683f707ec460424b91221ed40d68288847327645d1827901fa0e020e1c4410b6a0d1412581cb147601620c0c149088232840e1841713c6155c307860b06d2052420b80c5061a328431f8299009606020fec1fd1171054e220815283fb0d2c3dd414982921f220d5c0430609052628181490356236426a805b018a0c8419f87f305261bba0d5c23907ad05263e4823903fa12c406283e70a16052446288d506620c842d485a708ca147c1fd414980b60c3465081fd0472052428184b1018a0f5c0d585a909b20d8c46c41ab8a060f9c2be8591044a1ad20a4c50b096203141218149118a23542198330829312c406281ab0b5213640a483388357080c185824307ce03142be859f0b8e06ac1db430b8db2128211cc1fd194212c402d80c507520d0c1a3831f04f208e418581b107de184c18d430b83ee180c2f8831a84731f2425883a9068e140c13c80c50996294c2bd8581186e16b426c877713ba02fc1d48343063e28d41da887704721c3c1c1423990ee171445b41fd80b6031426583f9047207f439b84530f760cfc19083630fe61ed4149c279132908e61fc830d05261f0438288bf081601d429a856304710a4e06283f909960c2c1498c9d07ce06b453c83f310010c2e28584cb193a0f9c18583f3172a2352205c7c10e0a304c45f43f999420ea425880c50996305c1a3831f04f20fe41f787c887f306b464e43ef87ce2a6a1cdc9cd021e12745f84149805605221bdc0510ab10db64b38c81182631f21a7c28f13290d2e60986fe867f0da43ec42898aba0c8461482890b3d0cc626c836319b50c3602d889f19410c2e5ca88c484430ca45218bb480b7143c1bd82210a1e0dec287805b06da140c6508a6311b10ab628184cb193a1f243c1876a85271eec3ad8783119d088602d837907ad082e5ca8a2682df05bc22486a68407138c1d08688840311042e481538c9e31c43c2824b034e251a02dc50f061a0bf4511850f02a6088402d810f174209e40f2863f0402031410185030cda0c044758a7b16b1080e25884cb12ce32042f680710406145c19f42018c7e043c20b89c3009603140c0c5030f9a) (q (ReplayFast.packedGroup 6 0x46e12d820e820f132c281850f10ee31bc16f88b6807f0c9401f407780ee227207bcc65116d0376009803d138903064f28c40815323641b188c8811b1ae41bc88c8811716ac181403f814e0e1a01ec20d002700fc006821b0026041c01e810f003a178c5f883e30882278c10f8ba104b20554469811b060229ec04585090f361cc4512895f00722cea045c01d0bc61da44818909104624441568864807f2e54083403d801a004c01e821b02ad00f60838b95007e00f4083811b00260964006821b03ee022c44789b110aa1e6c06080a90886289404689bd12be150c2a2853d0b2a152c43d8a5513160b7441489988183003410d885504321b74009888f03ee1cc4512808d137a150c2a2853d0b2a152c43d898b05ba03044148876818303040538071045203a42a18a630a7a152c4c540a985b6274409c84788117142401e403f8a1e00f60838b95001a086c00e8823002621940d88911096e07dc04585430a7a077a009c0f7007a00fc0da823d0336015c00980dd036d0266287837c80c310ac2af403f801a041c030813308ed00f600684e5020e086c254811f0cf2047c0838437095200fc56b803d08b611642378887033100f608381b5047a026421b841f015223cc159803d00b102a608381b5047a026420f811f007e0eb4006821b043e007410c80a907e209c4071803b1119047e0838b95020e06d411e812b08b6047c474412b820e003410c88f3023611c4092c4f30c6d047e43e80608237003410d8c38820f003410d8a2681ef041c03040f58502326411240a980c206d411e8437148e02a44f8408b803a242441187690116219206ec87d11d1026608f85f911d10096148802480d31b74398879b12220374162404386320f2a009c05702f62672006c01309ea01a408d800d0056010c0878ba30249010e00984f7001a046c015809900d20b8c32380010b9200c61868338801b046c034839b002608f4034811b05c6138437e84f509ee0914121814901ea27d4011802701ee0a840ab8259001a010c04f8bd900622f3a07bcc0f0712192207ac06909c200340218013047a055c12c84f515ba027e517847080870034009823d048a090c034811b02920b8c27081570dfa096402182a1013e27d400e806706160cc45ea409f85420bba006c013047a0914121806902920b8c27081570dfa096427a801d001a27d407a809f01de1a8403380f681eb004c11e824504b201a408d814905c61384121815702ba00344fa84f503ae03d40958c710c9e149c097412b803a1bf412c8067054203de17e8b48801b004c11e825900d2046c0a482e309c2055c0ae84eb09ea12a409581d115ba080c0b8800d056e03da095c013047a01a40a482e309c20914121815709ea075c1af813f01ea04ac3c281870c9d04ae00e86fd04b2019c150812b1692057c14b879a82e31064139820282bb090c11e801d0dfa0914021806705422f4c5ea82cf17a1055e00e85e2824b278c0924149823601a40a484e11872172418d414980d2052400984f7068e190c1874149821e2fc424e81d682570d7c024403180ce00c421686588237004c034824509ee13d4171815708f1027e087810d05420a9c134864e8133271c2a3809e811b00743cd801d137a223c4888b9110a9013e0e385050a26228a023c87f028e1e32009c0130c02004c17184a900d209640b8804708860a1c2e482e7012e046c1348148808f076c087810705c6004c034809902e206fc1d680ef021a096400e804f09c20a0c2f1808d008e07545ba81b918963324564813507b20e4c0ae80d50caa0f140ff854d1711023600982e3075a01a400e804f09c2178c0ed810f020e02640b881bf04b207545b4811b055e033c0958ac8809f0b8c009806903b6043c083809902e203bc2708259003a178c046804e82e30b8c034820905c6076c00981d5021a041c1d6849f092606e40e98c4b16e9013e15086fd01c60762023c171008e005c027415f976e2e7c0af8b4883a70eb44548829077e046c137835482f7015c12e417987ca104450383fe81db25cc0bd886e809f013c076415d84b205e45e18b4b02ba2ee20d4c185035105e612c85e717b62f745a582f51971028601380e50141056e14b8b4e8283240c28489b8806310b4218896a802700c432b801281ef1e240a040958a0608d203ec095144201f45f1409597d60eec5f0407d85922fa2009c013020e119c00989cb093230e40ad8013020e01f45134067812a05e44b6401380d21384009810f03f9004e03482e304b200c40fd84a90026172414384430e4e138c04b801d05c221cc2f189f513a1004e01881fb05c6019c034801306721bf4150804b04b2007418585e3012a2d2407b80ef05f903de04a8a8f0952074c24f849301ee0bf219cc67d0b690cce3e4888c866310c421580951692255c3c880390e51004e01882e300ce07ec009830d80561342009c2e300ce0c2c15080130df90c2e00e888c802700742f1803103f6012c171806704b202545ea8b4900121c9c009815505fb2edc172ca25052f32a42848769007222d2136c4df10b2093c128880683f704340ed41258286049409f41e78a1222620eccbd3177207ec04a81e702f309ec13f8952812b09f413f893a80630c1c270820b03b6043c01882e3144e076c12c8095037e00742f18ac9005204d40738198812b) (ReplayFast.packedGroup 6 0x61a079c50111b1036603d812e80c706843918063192e2d0a051c00d19420ea415483f703ee0634051803f01b21a042ab80f314460f842da80e50246047a06cc3a9017a0d1a051c3a901c20364051418d9942191c5114109898e04840658a390212053a0c3c4cb0ac216042e38c6e82ff04844788c25078e04ea0b9c7fd040e2412097c4cb0a06143c09786ee816b132c281850f016a22da0b8c05909de0f0c1588435192205fa0b6c5ab0ba105760c98c7082b70a3405740bd8c4e302201fc03f017a1f2209fc3bd02e502f60ad8ca10a06057400e813f02da133c53181f70996289c05e814f0b6902f6287807b0dde02f41318c16817b24141f280bd0af6161c209413f8a1e05b4281815d03ee007403d84cb09aa05c4090813f0dde003407480e3034a31ba0b8c00d003a01ec26580b581d224141f280e3016905b6281815d099600341b8415f85020cf20aec15d02b5009e013805882bb003400e815f00f6132c281815d094e29842878a27187219b41d4814b0ed605b45a185830aaa2774653887705be31ba0b6c4cb04f209f406986ee82bb007403d85030a1e0aa40ae415f8a1e0074530807b0a06219c48581af196e0aa43b540d3842e034c61c415d8f961dac46480e305022be20adc5031291055e4d7886682ab0034530415180720b7c5ab414f824204fe015813e825303fc01c8b34823f00ac15a411b80e6112a066c3a30199041e07f82f681f329ac5a140af842e034a04cc05f00922a7423b40638a16143c10e8c2911a9012e5d18b2d02422ab409f8063035100fe01f8ba3144500fe2658c390996289c01f83ad0882134a01fca231942026400683a9007e110431f824901f100fe006803f01322e8405783a9094a052c14587cf00961354083861916a902be2df80ae807f132c51384cb187200fc04c868b14c60552057c29f023e088201fc4cb1872140c08d8099018a02bc2fa84d90b5215c426589dd020e143c43b866d11b200fc43340af8a062e844a48099075212940a580c5023617d426c85a90a9e09e405781070c320bfa057c099053e0ea42df80af0441047e1d180af815e033208dc0990996298c61c410d8a06143c05440998996289c31f809881c70e3c3e54099801a046c26589bb0132046c26586f9018a00340714099823600340628099021a043e26589ba821b023408640998236003426589bb0882003461d811b018a026415587bf02a2043c09c82d9056208ba04cc09901c7132c64e80e901c619b208dc11b0996289c2208471083608ba08dc4cb144e2e84511801d094a2fc424a849d091e0fb407787930582006c57a86ee821f2e742e98b70821b140c265850b02da25dc071872e82070c9c264807918ad03e62528c49080d03be03c82be81d702945f940e380ea11ec64184d881bb01d430b8c12818324ec01c877a80970e7c1f040478bee062201ec03905be08b2009c0070e3d0036025800d01d6003400984c7036600f409081ed03e613d4060400d80262a24006864d002500365138013031a00341808c38801b00f4006864d008d02c62bf855880ef2a2461c406993fa289a025c03d060d011e01e8307007a053c034804b008d01a6544800c80af16d45134047808e053c01e800d036612a462089c509ee040c0868a2701f2047c02b812903e201a419b4057807a003462089c5029e011c513811f01f213dc248805700ee07aa02bc491007a00340a78047188213dc12d805701620044174839701ba0f22058c49109ee02c414c80dd81f2289a060c25b032211c4513407790ba0a62034c85d04ed011e01e800d151200f40a78047009712a400681b30bfa0cbc2718c41138a13dc081810f0f5a0fd430d4047823600f4006818d029e01a406080dd00ce095c0258c41138a13d427b80fd0206289c077811f008e038c1ce861b10ba01dc64d81ea81c70cd4338818a808f0b7463a804702be15ec2c78141031e31ba06ec1b3139901a6060803d001a063408d80dd00d2019c15080e3138a13fc0ad404792a61c943c6804700722cf2060c14f0b7e00f4060800c829f00f40068a890362046c01e800d02e213240c681b3095231044e284eb0206043c27f814f02ba22343d68157032e2a640cc8186836300f4006812b02e1066638180e8831f1ccc512887a80c301840a04171807a0034506803d001a06344e2810f188213d408d8a2702e2063c07c8c38831f03bc27f82a100ce1fc40c3406780ce15aa0c3cc6f10ee2a5c16f8b4d05ca2ef20b8c03d001a046c0c6815d0181011e02389aa82bb196c2e786070bb218cc11b8640817708040ae40b9817202ec007415f880228741f289b282bb0dec044411b82360634009411b8236037608780dc8237079401e83070235055e2548c41138a13ac3d68a4681830b44060411b9446046c2218ca108e20c041178423062616ba0a4c1a71751046e009803d023604ac0a4409784be025a0aac5030a1e1dda0a4c013007a046c50884cb02921a5c61c41498236132c61c8a3b063504ae19380c08237004c326811a811b140c287808c8237004c095807b0236132c65487c90a06143c07487c5116e1a5435c411b831e047408d412b80261934009807b099604ac37787c90a06143c097c0e918de0cfc46c412b9446004c650803d188203e627a84f701f1047e0938c1c81f311c42da80f9045d)))) (q (q (ReplayFast.packedGroup 6 0x1ac03c805b007e0064077844100290096007807703ee008c012802b0b6a0d0454981a70569009603b8023001e000c0128441017a227c04f8153013201ec28187cd16a5009600180050f91008e5118002801f043c001c1f701ee009400180cb0095000e01280f700ee01a4220814913c6003c23c84710456067c3c38003012e05c2007c0f700d211044f1802500ee2a2400f8a630602003c0778293002b01e4252894d004600541ad82670809009607b81f700d2110401280bd01b208aa012c0f700d2110403b80fb1512129404a85b5045611e41a2847100c2015c01280110d0e0c8404280e117f6022c07985cd004e3054501402786e2217c0558027008e0fa41de80b481e7110421d828f190d0386079800e812b03dc03480fb00ee2a2400f8153193a03b400f80e90132122404a8265152e32a42ed80e0812b12242af8321152e32a413d8628801f173404a81f70c3e18ac00740fb81ee01dc0e1806983ee01a207bc00515122232079c9ad01e5003e01c800f13ea017c27f814281e7139c223828f05da303a070c039001d036600884a5098e072c4d6812107d60ba404b86048197044409083f113da1ea408240bd898e27640908408817703a463780bb152d004e4948ab2800b00340028013008b01142e1409d84fe1f5a009c013008b130c6454013808a004c0068005013a009461c8371144e009c330804706462e5404a8c9d0a1203fc35b80730176084c2e640bb82ee057a050c78918e100a6014837a808b004c0068005008a289c04e8c39172a0254012806100ae0dc401384b907ca0c8464e850901fe1adc06a8a5b00e6156c4db8b6d0b9a022c0648300808b004c0068005144e02740128061064230e40fb8371096a011402383bd193a142435b80d5069a296a022c121098e138c1d083b90142116422d825b04aa06ec02281a716a232b46388ccf04ee1812050c3a1098e1e1420e8b9b195a09da04ecc3914c602740dd8013001a00140308c390752129c1b884b50142015c1f28a270296025401384570176011c09f85cd193a056c07f80bd072102ee006837108ae0ea4253814b096a327407f80bd0722056c3d380ba817b10ac0bc40a1800a06ec27281f7098e048447f849b182d027661c800500260274006806100ae0f940458371004e115c0508047077a0c9409f85cd193a14240ad81af0d6e0e441b5856c814300340138a2706e2115c1f2808b07520ca40508147198632745258592813b07dc002809d144d02d616f8771035e3272050cb950129027609084c70e960ee204ac76907a21cea045c62d10c901863f486c7040a235a02bc6d3120608143fd40478fda1b3410288e4804f0bec36b82051211009636188c7040a1f92002c00500262abc520400580ee2abc00283f703ee009c0128056804f022c0308027037601dc5578005001a004c0fb809500f201ac0b181ef0142095418e83c301c20d5c23e863d008d0256074809d012a05643e9409581d2027404a876d08561e4204ecc9d013a025607f8094813b1db43bf85490f210186030808b972a02d2030c077155e0014006801307ee02d4079806701d2227c64e848918de1b8c654402783ee0fdc0028077004e0094557805792fa015a012c00d0212053c4ca80250be5009e0138aaf0026018405a808b155e001400983f70e42019c045809d0c7601dc0b181f7000a03dc557800d193a21dc6378323194a01d421e8ca8813b004c557855f0026001401380f7155e003413f8141193a03b404a83e5038a0d845ff4027811607dc05a8445034611cc1a0845908b6009a045caaf001a32740fb8013000a01dc05a80d9155e0fdc07b814109120f9407f809500f2058c045887700ce0c8c20085830ac60cf403a8cd5013902560a080ed019602f404a408b801a022c02d40f7955e03a206ccaaf001a05fc0798c9d07ee019c06c8c6f01da122407f8a1d0b06158c476855e81e71d5c3c240ed9726235a06cc8c712f61dec43780ed12e6093c0d783e704661bc422781070f0a24ea065c937131626e405ec42b02e9028e3b780ff0fa9018e4af828112f5001605181f7016a1bb405e829b000a01ac08f8063182d02f60fb80a3016a032c1d48a63017a11140d189dd0bae1bcc23a40cb805628d44ea80e515261cd43c740bd81462abc253801303ee298c05e81190242032c2488497093e2fdc15c802315ea157a065cc17014502f61fb800d0752305c1a3832b017a1d4c15240b5955e289a031c1010232053403140a3955e30e2031c11901f6317c0c5401394760034087800d09aa07dc1548013194201ec1fb806302c6028c0bf84cb144e016c05a40a38a1e140c2658c9d01d21dac43b818101fe03da045c06b00f20284070831d181a008c08b8059023a23c46128c5b027901ae0de81191289018e5ad8c3d02561324531803f022a040a009c00d09aa048c05182a900f63284035808b0dde00ac2da801304f2018a045c08b194201ac287850304fe03cc0b9408b8a06048c3ee406b8146048c0fb802501b1004e1d5808b05aa194463a8b3907b20c14009899a804b00ac1a0806b098e048406582090f1e009415984610e1104be25585968247028c15484cb19421bb4513811f88860ebc59c8c7b01ca192418887a48147003405182a909aa01ec2878503099603a464e876b116e23641408c2901fe) (q (ReplayFast.packedGroup 6 0x17bc37e4035808e00d404240478dfa17bc49880358dfa00d4615804e806b003401a846b009a141428481c7011a0f9437e8a891556136c407806b00c2011c14e82110a6614b402b858101be10043478894811b013428281c70a1211ac01a80ff172a1d52026c46b006a228c026808d172a028a046c03507ca1bf45448aab09b6209c03580470dc20844299852d123a160406f84010d1e02aa042c509113501e64b4805791122e540078057118e01e4033864480f3003c45f8759001a1ee407f8057118e021446083e50c1a2a2440984db155606b41c684bb117214cc29680df0b0214e445d81e1004628241d0826d04f222443a68c3509ea124c617807880af003445f8085118210a426587590f72015c22881690b5200fa042c5ef14ad01e62068636807f143c03d8003099630e401f8a63025e021426c403f80f6000c281850f0996289c61c800f11fa232406884d9011a02a41ba807902c61bbc05e889f064600fc51483e5001a132c61c8a27113e143c464800f11fa28ec07180f5116e060c050403f801e20241048a0f04d616e401f40d18a1e000c28188c9099628ec25684cd025e24140068c9d01a204ec35c40d180e611ea04ec3cd04fa0272065c5050155031e05580c58a0e16ca060c0ff14da1b82059c0ff023502ae47380ab016a266442680b312c902f605a8a89133102d62658876816721dc00687ef09b62a24555897f09f620fa055c515131d027e33480e280e301c40204011865a00445c6409b94c61892040c06f152a020204cc0f90719019633580650dea01cc373409795ea1e5c11c4095801e289a049c9850a122342042c0850fed022e07289d4810b0da40868ca1018a132c28186ef02b6143c6378a2701a622dc0078a3504f21f241da8a530af630dc2e289dd10ed02064ee871c803711e423884e10bde04e4058801a80ff2e5433f85090ced01de28485d480d711a435e405f800605f202ac01b14e1012e542809a806b079c496401f82de1ba2007c01f0742003c1f0402f8d4e1424362401f80ee110400f847105560c640c2846317460fac0938b7b005d007e00f8441005f00d402a83ca803f0aac01784db003e18fc1e182eb0f12017c03f4035932e3052017cb39001f01ac007844100ee093423c802f006a00242e4800d026604d4040801d0bd6187431985e103f2012c5e4408180062b6203bc44100ed01fe51d80090bb2173c32d863302a2190203bc01b08e101ae22089c119be093400d400f801a27040078ba30882270411d824c80d3110c1844067810e0182032c07100de1e82030c761004b003401240418d0a1424346402b8766091c020802b0d59017647788bc80b7218422f801680b30dfc1e5402b81ae00860a2807e80370034007c00f018a31ec1ec83ad001e13cc01f824b0042006c561402187b213cc01883ad18f6003c01f824b146a00ac0108260805731ec1ec84f3075a003c01f824b0471006e51a83d90062003c66b8c55075a01d4389400f801e006c1ec84f30909006e00780fd00620f641d68a3518f6006c1fb8067193a00ac38a893b1296256a015cc9d146a31ec018801b07ee019c00780fd07b20eb402e802b00b2057c23f8cab0801016602c85850a6e073c0e68003035a20ca02cca1d12e500ae2b085650b0214dc4f5401b993a28d400780fd00620f641d083ad18f6006c02d802b01d201d438a827b0e2100ae00780fd07b20eb451a8c7b07be036c02c8c7b146a0f641d0803100b6018413c89d9001e0eb41ef8065125e00ac2cc8c7b123224cc5ef893680cb31ec51a83d9074200c402d806104f2276400783ad07be113c13d8957005615942c585a1059a256c4af83e909661042030c963128609ec491405b87b20e8402d88e50a12266202dca35001e0f641d68c7b07be016c02eccb301d1016e07e83ad01b600ac2b2893d00b31c6402b81cf0a6a1484063810b0181015e0018452805703f406d85230a6e073c0e68003035a042c015401b80ce1c944c8896d064601d419e85650a6e073c0e68003035a211a007c03107b20e841d684f709e628d463d844f0036279c5d082a3080e2dbc61d863f0b4a309c007401b87b20eb41ef809300ca006c55580e680370f641d68c7b07be024c0d1839f006228d415083a100ae0c5c1ae805b0f11003e00d83e3093a324457a800f123e24643888923126610e4434405780fa2e843e9892b12321c443b68067025100c663d83d9074201741ef83ad04f2015c0728031007e13cc51a80db172a11e4555819f0f1e0c5c02c85cf0c66178431a86410df6176202ec99500ad016e2e786330bc218d403a828880af0f641d684f307be11e40d380e680630f641d683df012601940738aab00ae00840498065030a28d463d8135006204cc3c7831700b20aec56c8003003a17ea02bc4af012500461638005058200440408acc80a3003464e404b978e0bd45a340479242142444940458a121a6a015c6f70e8e267c41640278fb60b5a012c0030ee9008e07f8700803303fc0d78147143a1d3c2bd85850a7e14a402e8226802b284c29882c2801f02cc0c4400585860b0402880d0800700140018aaf14762902002c00d008a000e00680030db618fc00a80051512140c00740158db6000c31f8a89000a23ec284800f8e7e26c2001c00f004a01dc00181f702fe008c4be8293113e) (ReplayFast.packedGroup 6 0x2e54026402b8a2a00ca00ccc39005600340198c9d135e00cc012833301ae1424072820b018a0064637402b84160044012802b01ad00ce1058c3900660044065800f004a03bc19980c7001a31dc07f81af019200de199800f00d600ea019c025019230e4015c00f066601ac0128c6f007a03c2012cc39144e1c84006800f004a00ac1d78a27088631ec045864904ea305a012c0df18de0094019802b066600fc0578c7700de00da01fc50918de0094019802b066602d40628103006f00dc513402b80a203342848011001e02fc04d805b017a032c61c808d007e019c01580330ad203dc19d8052807f30e40468011019606bc05e800f0136016c05f8333018e1bb407f8033039203dc2968567067600fc031827917c9018e06580c701fe018a033c3b10d4607a2031c1af00750136062833301fe0202010c321096a1672007ca2700c602840068c9d187203a42848075001e017c2ad8565066614fc29b8021135e082c00880df020a019a010cc39001e0ccc02680d9154a10bc63c8033195203f407f80df033a00840f440638142003403c80bd18ee018c065804d01b230e419084b5001e0ccc03a855b16da02561f38c6e80eb30e402680d900ea30a404a8ca880c701e4105806300b60c84063800d18ee028461c800f0666004407f809f1956038419e40a1814201e461c800f06660a0410480c8814330e4074800f06662e5400680a10066327406f804d01660362050c279001e2654083409586ca038a03ac0750215020600680b480c7289c026c0bb021230e2025c095187100ee3a78c6e8023004461c402380e6008a008c03b0152004201dc00d01520ccc05a808d021a03fc1e783ad009a0904637803b1562018c3f58073089a00ca01dc3ad18de1bb403580330fd61d3c04084830c1203ac41e4011875a0134120803b015a012c24f801101ea1b2c5df404b815a07d201dc0d700760ccc05d80d8807731bc16f8333009a00ec0868349087e15cc2bc850901e63274050804b143a01ac06a40f3866603fc60f8a1d00d603a200ec03f003a03d44ff80f3166502a602680a8821b037c026c04d1871042e190833c8213003c199410780ae0cca049c09300ae1b7a082c0b500ea02aa081c0b500de02aa080cc9f0ce5020601f8080807b0f9c06f80a101ae00f465440f1807e03c41a140fb801a1f0a011c06714d6008a01ac2cb006903e61bb803481ef0dac01a40118732004207ac39d002103ce1e08010815b02b400840f187460042077c6ed004903b642485091035039613e803480fb0b4c03e8034812f025c01a403781fe1fac03382790a661a84274803702ba059a070c4010aca12044bc40bb9872003451386610022038464e80e50412298c07483230175039653180e900e601d4019889f1951038e44f803281c3289c5ca80df014303fc028404385e20b7c0508010805714bc2a0802a8007000c021408180060202031c00300c5037e00184888177000c05d40d9800603b206bc003152d03460018664819b000c33140cb80062192064c0031169031e0018768818b000c3cd40bd8006244205bc003134d02d60018804815f000c38640ab80061cc2054c00301922574446407b885600d2001cca11446003c001403f86520042001c7c914462e54001401d976a0042001c00302aa03fc6314003801a007401f85a90a5e15f403d800309960ffc24081c91939028e00687f88143033410b404d875a0134513409386c200d2046c89f0049019e07f81ce80131774004405b80b6019c3548aab0119016e46c808d00b623545448815001a1eec04984430146233c28388cd00361c8401a875b01fe0e34299858114120212049cc8d114e028402d88d501262e543ad4093811a17bc05188cf011a024c1f28a89102a0e34299852d0b020e2c011831f04f20a0405440538022138c02940a993fe01e2051c08d1856016c46a402b98f203f401540a1801a1eea046cccd11ad016e28288d88003000402d408980021b92043c0010579014e0008112809f00042ff404d8002052a023c4bd03c5010e40281af111d0046055804f10ee00446158c308023013c46e80cb11c621dc5558001009a013c40b800d0f7a06b40558043006a014c35580670c5e232c008836b00f2141c55488db0a761b94023885a8023013402786ab1196010c01a836b10ee03142f78010809b2a2443b404390ee136c43b8043009a02aa021c04f00a6031c021889f0d55010e43b84e1010e21dc06385ef011202ac10a8083011a010c629801a8087010c058408d809e237c4718455084e11745c74089809e2372021c04318cd02162f7809280d709e413e80af0069014e0278053016a2aac472405380a6013c355405784fe00d2029c0ab10ee013c02988dd009b30ac0264053816e003402787bd00de014c3ae80c710ee17bc46f8067010e03fc07881cf11c614d426d856300aa232c53b8997011201e2029c0ab172a0132027c50901550136282850911c500060b58001199d00ce6008cc88017142403c400985ae00d2000c4f109da015c00480010066049c52e400180d6015c00480530952015c000800b094a045c027804c80d7015c004812d14b9018636885090d5d015e66389a502d5014e0018a8a809f00740d184a5094612a40048195197a2922026c4f109da00cc0294047896a094c0f04035806a))) (q (ReplayFast.packedGroup 6 0x2074108809c8003000c00481ad0016000403d8005012601741f2804d00f201940608012800b001402e8032800b002c000800900060014005800100f6000c00480570132001c026400580e603e40d68004800301740058009009a000c015800f0002016c008850912c20dcc4c08b9504121e0411f89408003003c00583e5000600240d6804d003a00041b28321002a00842848016802b013400e80030d722e54518867e80030174026800f00b21234207802b005200dc00e80650d8a00645ca804700360824018877d08de020c058865d010a00040b0400f80ba002c004801d0006003c017804d00220f940d6801d002a1ae40108017972a14b40488676802b00441f284bb0a120c840d6801d146229cc33f82810e421b02008c02b003a1e2a007c0090006003c02e804d0056002c0018009035a00dc03c850912c200f400880950a7614bc2a88013972a1df2008c05d04da0224444400b80ba002404f801d000600ac005806107a6003e03981ad011e146c040400b80c20174035850912de0d944c14009806e027c07680370012017400588348013103c004827900ae0a0400b8012801301345ca800f00b2014c01b801d0006002401b801d0cea0d943a1400f809a00dc00e840f0006003c0088721002e09e400480150e91005e0268c71034e021c2218721005605b416b802718ea06aa008c037003a000c00b80090502004200bc04d002a00dc5ca8748802b01342848037172a1d02009c037002320bc2848810801f0134001801d006e015c004807b0026001a004c023008a1a42003c01d00fd001602b8096800727e402e8017009a000c02082a1007600ac00e800500a2005403e400580ba0134001801700820094150801d007600e40158037000e149c002801f001e27d455f400580ba005c026800300820a8401d8039006e00144fa80490cbe01b2002c05d0056005c0038527006e0104080804d00060094150801d00760014036865f04b201bc07382f301721baa002c01d005600fc002400780ba0134001801700820094150803b006e00740048087153e004423c84f300860f742d1804f153a00b40038bbf001e00d45ea400f80ba005c026800300820a8400e803b006e003c031801f0511013e02e804d002e000c02082a10012004401b80870b4630740458039019e1084038849b009e019a021c03f05f21054231404180ba007401d80390056013400b800f075631c403480870a4e01dc560403b809a082400e8041002e00ac02f804d0006003c01d80890a12028a01dc05d009a000c00b802505420074020802b00be00dc033825917a500e65ca804c802f27e4026802b006e003c01d803f00b22e54023801b0412124c02a85a3063213d423780b10cba066c042801700ce177c284873c801f00e405080370f3a1f2c25b809f0f8201d41f2807b001e0ff45038410807327e43e5809f0f8200740208037007e00ac026806b0072011c04485a30106010c5c540a180ba27e404f87c100f20a043db82090099027e001804c80eb00fc07d404d803a013201ec05d007a1c6a026c67b001a01741ca804d00e625a2035c05d00f20d9402d405f80ba03e407b87e0809b013402f40638f3e1f7a012c05d0049017e0068394809b00dc02f806b009a018a035c50900bd019602e800a80bf013402f80371049017e0268513006e214a026c1ad009a017403c808d0139013602e8969190a14d42b18a5b0056144c333400f8a12003a023c47118a60044026400f801e103c01b8772801f0034007845705f5003e284806507ca06b4259800f00ea14ec2cf831f00d601e4190809c801f019404f83e5035a077422b84550966113c3108907008e01e400787af00be1d92023c02b00b60c842cf853b008d027e03281ad09660244296853909fa01d2032c4570a12019447b409d8056016a032c50908aa115c001890680bb003c02e834280470194011409980ca0262023c065008d026e03280dc812f01944aa409580ca297a048c0650719023e0328aa8811b0194415401198ce0042045c1310021021e09c8010810b04dc008408180ca024203ac06503c101c65d58035979e00d45eb406f82f608c4043406d95b62b7c01a8ae080cb07dc008401f8baa0194128816f003e01c403c406b801e0d0a033c0430c461f2a031c5051041000e61580028037006c001405f8b6e000a02ecc2d0005016661a800280a713040014051897e000a026c00309b602c2025c00309b60212021c5090f5500fe2f78002807b01e447789690006002c00687e7006e20d4019834900f22aac01c86c501ee023a01dc0030bde00a201cc0030bde006c0148124806f2a240014033884a00ae26d8002804b02741ea401986ce0d9402e400f8752144400184e1013613cc23c80190272003a00cc00309e611e427081390031007655580028033000c61a84bf013613cc23882d9062e1562008c4e10005003e0018c35097e025a001c04b0066142400180ab066600941e780d10032003c5138c3901a627540358295050a036c008801d02ae082c0e080c5009a00e42008cbf0b0616140c985210a52030c0b28479014a051427a8c20803b006461c800f146a0ea40698003015600941e7809b044601b46378c61003a010c02c80a7062a2e5a008c0950665000e01283cf002200ac05b800d00be02d40018a27006e) (q (ReplayFast.packedGroup 1 0xdc025820910960c844ac81ad0502023404d86d5113e1caa004c00d0a2a0012000c00d0001001e02e8970800b017403c8001000600fc00e80370d62) (ReplayFast.packedGroup 0 0x1a001401f80010a12027c0048007135226840068003009a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20900 : (runProg 6 (evenMask 217) (s20900,get4 s20900 0) p20900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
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
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h23 h64 h74 h79 h84 h96 h104 h108 h116 h117 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u39 := (R u7 (R u3 Z313 3) 7)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s20900 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5415,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1401,(R Z6192 u11 11),Z1401,Z1401⟩,(R (R Z2585 u54 54) u58 58),(R Z4408 u117 117)⟩,⟨⟨(R Z543 u67 67),(R Z5577 u117 117),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1729,Z6532,Z1729,Z1729⟩,(R u57 Z2946 57),Z4784⟩,⟨⟨(R u84 Z891 84),(R Z5644 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1959,(R (R Z6884 u11 11) u74 74),Z1959,Z1959⟩,Z3231,(R Z4983 u96 96)⟩,⟨⟨(R u71 Z1161 71),(R Z5801 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2310,(R Z7204 u11 11),Z2310,Z2310⟩,Z3780,(R Z5284 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5440 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1443 u96 96),(R Z6276 u104 104),(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R Z2663 u116 116),Z4472⟩,⟨⟨(R Z597 u108 108),(R Z5596 u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1759,(R Z6644 u35 35),Z1759,Z1759⟩,(R u121 Z2964 121),(R Z4825 u127 127)⟩,⟨⟨(R u84 Z952 84),(R Z5679 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u57 Z2086 57),(R Z6900 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3456,Z5040⟩,⟨⟨(R u84 Z1220 84),(R Z5846 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u126 Z2377 126),(R Z7539 u35 35),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3837,Z5317⟩⟩,⟨⟨⟨Z293,Z5488,Z293,Z293⟩,⟨(R u126 Z1536 126),Z6380,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u126 Z2809 126),Z4644⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5612 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1815 u67 67),(R (R (R Z6741 u4 4) u35 35) u74 74),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u121 Z3047 121),(R Z4858 u127 127)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5724 u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z2183 u108 108),(R Z6978 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3591,(R Z5209 u96 96)⟩,⟨⟨(R u121 Z1279 121),(R (R Z5964 u4 4) u11 11),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2429,(R Z7667 u35 35),Z2429,Z2429⟩,(R u3 Z4021 3),(R Z5346 u96 96)⟩⟩,⟨⟨⟨(R u71 Z365 71),(R (R Z5517 u96 96) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1611,Z6452,Z1611,Z1611⟩,(R (R Z2875 u117 117) u127 127),(R Z4728 u127 127)⟩,⟨⟨Z797,(R (R Z5628 u96 96) u117 117),Z797,Z797⟩,⟨Z1898,(R (R Z6854 u4 4) u116 116),Z1898,Z1898⟩,(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z4924 u96 96)⟩,⟨⟨Z1088,(R Z5760 u127 127),Z1088,Z1088⟩,⟨Z2244,(R Z7073 u74 74),Z2244,Z2244⟩,Z3712,(R Z5241 u96 96)⟩,⟨⟨(R Z1364 u11 11),(R Z6032 u74 74),(R Z1364 u11 11),(R Z1364 u11 11)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R Z7799 u35 35) u108 108),(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,Z4308,Z5373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5423,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1410,(R Z6212 u11 11),Z1410,Z1410⟩,(R Z2610 u116 116),(R Z4420 u127 127)⟩,⟨⟨Z558,(R Z5582 u117 117),Z558,Z558⟩,⟨Z1744,Z6560,Z1744,Z1744⟩,(R u121 Z2952 121),Z4788⟩,⟨⟨(R u84 Z902 84),(R (R Z5648 u96 96) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1974 u104 104),(R (R Z6888 u19 19) u74 74),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u64 (R u62 Z3268 62) 64),(R (R Z4987 u96 96) u117 117)⟩,⟨⟨(R u71 Z1169 71),(R Z5815 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2325,(R Z7238 u11 11),Z2325,Z2325⟩,Z3789,Z5296⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5456,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6292,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2668,Z4528⟩,⟨⟨Z631,(R Z5600 u96 96),Z631,Z631⟩,⟨Z1763,Z6672,Z1763,Z1763⟩,(R u126 (R u121 Z2998 121) 126),(R Z4829 u96 96)⟩,⟨⟨(R u84 Z998 84),(R Z5692 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u121 Z2115 121),Z6920,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3534,Z5049⟩,⟨⟨(R Z1232 u96 96),(R Z5856 u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u126 Z2386 126),(R Z7553 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3859,(R Z5326 u127 127)⟩⟩,⟨⟨⟨Z297,(R Z5498 u127 127),Z297,Z297⟩,⟨(R Z1547 u96 96),(R Z6394 u116 116),(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R u126 Z2816 126),Z4668⟩,⟨⟨Z680,(R (R Z5616 u96 96) u127 127),Z680,Z680⟩,⟨Z1829,(R (R Z6755 u4 4) u11 11),Z1829,Z1829⟩,(R u121 Z3060 121),(R Z4875 u127 127)⟩,⟨⟨(R (R (R Z1044 u5 5) u17 17) u23 23),(R Z5734 u117 117),(R (R (R Z1044 u5 5) u17 17) u23 23),(R (R (R Z1044 u5 5) u17 17) u23 23)⟩,⟨Z2189,Z7001,Z2189,Z2189⟩,Z3620,(R Z5221 u127 127)⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R (R Z5980 u4 4) u19 19),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z7761 u104 104) u116 116),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z4084,(R Z5350 u96 96)⟩⟩,⟨⟨⟨(R u65 Z427 65),Z5530,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1692 65),Z6472,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2888,Z4735⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5632 u96 96),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R Z1920 u117 117),(R (R Z6859 u4 4) u108 108),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 Z3198 126),(R Z4939 u96 96)⟩,⟨⟨Z1103,(R Z5773 u127 127),Z1103,Z1103⟩,⟨Z2250,(R (R Z7088 u35 35) u74 74),Z2250,Z2250⟩,Z3718,(R Z5245 u96 96)⟩,⟨⟨Z1387,Z6048,Z1387,Z1387⟩,⟨(R u57 Z2518 57),(R (R (R Z7825 u35 35) u104 104) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4352,Z5388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5432 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1424,Z6236,Z1424,Z1424⟩,(R Z2634 u35 35),(R (R u3 Z4445 3) u96 96)⟩,⟨⟨(R (R Z570 u4 4) u11 11),(R Z5588 u96 96),(R (R Z570 u4 4) u11 11),(R (R Z570 u4 4) u11 11)⟩,⟨Z1751,(R Z6576 u35 35),Z1751,Z1751⟩,(R u121 Z2956 121),(R Z4800 u96 96)⟩,⟨⟨(R u84 Z906 84),(R (R Z5652 u96 96) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2018 71),(R Z6892 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u64 (R u62 Z3278 62) 64),Z5000⟩,⟨⟨(R u71 Z1175 71),Z5826,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2334,Z7298,Z2334,Z2334⟩,Z3803,Z5305⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5464,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1485,(R Z6324 u35 35),Z1485,Z1485⟩,Z2680,Z4544⟩,⟨⟨(R Z646 u79 79),(R (R Z5604 u96 96) u117 117),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1796,(R Z6690 u108 108),Z1796,Z1796⟩,(R u57 Z3022 57),(R Z4833 u96 96)⟩,⟨⟨(R u84 Z1004 84),(R Z5701 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u121 Z2123 121),Z6938,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3566,(R Z5056 u127 127)⟩,⟨⟨(R u57 Z1248 57),(R Z5862 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2393 126),Z7643,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3864,Z5338⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5506,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1560,(R Z6416 u19 19),Z1560,Z1560⟩,Z2826,(R Z4696 u117 117)⟩,⟨⟨(R Z700 u74 74),(R Z5620 u96 96),(R Z700 u74 74),(R Z700 u74 74)⟩,⟨Z1848,(R (R (R Z6811 u4 4) u19 19) u35 35),Z1848,Z1848⟩,(R u64 Z3088 64),(R Z4893 u127 127)⟩,⟨⟨(R Z1072 u117 117),(R Z5739 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2226,Z7015,Z2226,Z2226⟩,Z3674,(R Z5231 u117 117)⟩,⟨⟨Z1319,(R Z5996 u4 4),Z1319,Z1319⟩,⟨Z2463,(R Z7771 u104 104),Z2463,Z2463⟩,Z4200,Z5357⟩⟩,⟨⟨⟨Z453,(R Z5550 u127 127),Z453,Z453⟩,⟨(R u65 Z1700 65),(R Z6488 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z4750 u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5636 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R (R (R Z6865 u4 4) u35 35) u108 108),Z1924,Z1924⟩,(R u126 Z3206 126),Z4952⟩,⟨⟨Z1114,(R Z5782 u127 127),Z1114,Z1114⟩,⟨Z2254,(R (R Z7135 u74 74) u116 116),Z2254,Z2254⟩,Z3735,Z5260⟩,⟨⟨Z1391,Z6068,Z1391,Z1391⟩,(R u121 Z2547 121),(R Z4372 u96 96),Z5397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z5436 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1434 84),Z6252,(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2659,(R (R Z4456 u96 96) u117 117)⟩,⟨⟨(R Z593 u74 74),(R Z5592 u96 96),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1755,Z6592,Z1755,Z1755⟩,(R u121 Z2960 121),Z4811⟩,⟨⟨(R u84 Z945 84),Z5661,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2023 71),(R (R Z6896 u74 74) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3341,Z5019⟩,⟨⟨(R (R Z1204 u20 20) u23 23),(R Z5837 u127 127),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨Z2344,Z7503,Z2344,Z2344⟩,Z3809,(R Z5311 u127 127)⟩⟩,⟨⟨⟨Z267,Z5479,Z267,Z267⟩,⟨Z1498,Z6348,Z1498,Z1498⟩,(R (R Z2740 u54 54) u61 61),Z4624⟩,⟨⟨Z653,(R Z5608 u96 96),Z653,Z653⟩,⟨Z1805,(R Z6725 u4 4),Z1805,Z1805⟩,(R u57 Z3032 57),(R (R Z4837 u96 96) u127 127)⟩,⟨⟨(R u84 Z1013 84),Z5712,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6956,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3572,Z5201⟩,⟨⟨(R u121 Z1271 121),(R Z5868 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2404,(R Z7656 u108 108),Z2404,Z2404⟩,(R u3 Z3966 3),(R Z5342 u96 96)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z5511 u96 96),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R Z6432 u19 19) u104 104),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,Z2857,(R Z4712 u117 117)⟩,⟨⟨(R Z704 u74 74),(R (R Z5624 u96 96) u127 127),(R Z704 u74 74),(R Z704 u74 74)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z6846 u4 4) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R Z3095 u58 58),(R (R Z4900 u117 117) u127 127)⟩,⟨⟨Z1076,(R Z5746 u127 127),Z1076,Z1076⟩,⟨(R Z2238 u108 108),(R (R Z7032 u108 108) u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3691,(R Z5237 u96 96)⟩,⟨⟨(R Z1339 u74 74),(R (R Z6016 u4 4) u108 108),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R Z7780 u35 35) u116 116),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z4248,Z5366⟩⟩,⟨⟨⟨Z529,(R Z5565 u127 127),Z529,Z529⟩,⟨Z1712,Z6512,Z1712,Z1712⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),Z4774⟩,⟨⟨(R u65 Z856 65),(R Z5640 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,(R (R Z6869 u4 4) u104 104),Z1937,Z1937⟩,(R (R u126 Z3210 126) u128 128),(R Z4965 u127 127)⟩,⟨⟨Z1126,(R Z5787 u127 127),Z1126,Z1126⟩,⟨Z2258,(R (R Z7147 u74 74) u104 104),Z2258,Z2258⟩,Z3763,Z5271⟩,⟨⟨Z1395,(R (R Z6118 u19 19) u74 74),Z1395,Z1395⟩,Z2563,(R u3 Z4393 3),(R Z5407 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5416 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1404,(R Z6196 u11 11),Z1404,Z1404⟩,(R (R Z2586 u54 54) u58 58),(R u3 Z4409 3)⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5578,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R (R Z1735 u2 2) u33 33),Z6536,(R (R Z1735 u2 2) u33 33),(R (R Z1735 u2 2) u33 33)⟩,(R u57 Z2947 57),Z4785⟩,⟨⟨(R u84 Z892 84),(R Z5645 u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1971 u104 104),(R Z6885 u74 74),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u64 (R u62 Z3265 62) 64),(R Z4984 u96 96)⟩,⟨⟨(R u71 Z1163 71),(R Z5806 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7227 u11 11),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3782,Z5289⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5441 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1447,(R Z6280 u108 108),Z1447,Z1447⟩,(R Z2664 u116 116),(R u3 Z4485 3)⟩,⟨⟨(R (R Z598 u74 74) u108 108),(R (R Z5597 u96 96) u127 127),(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1760,(R Z6652 u35 35),Z1760,Z1760⟩,(R u126 (R u121 Z2992 121) 126),(R Z4826 u96 96)⟩,⟨⟨Z961,Z5685,Z961,Z961⟩,⟨(R u57 Z2089 57),(R Z6903 u11 11),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3458,(R Z5041 u127 127)⟩,⟨⟨(R u84 Z1221 84),(R (R Z5849 u117 117) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u126 Z2380 126),(R Z7541 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3840,Z5320⟩⟩,⟨⟨⟨Z294,Z5492,Z294,Z294⟩,⟨(R u126 Z1544 126),(R Z6386 u108 108),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u126 Z2812 126),(R (R u3 Z4645 3) u127 127)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5613 u96 96) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1816 u67 67),(R (R (R Z6746 u4 4) u74 74) u116 116),(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u121 Z3048 121),Z4866⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5730,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z2185 u74 74) u108 108),Z6983,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,Z3593,Z5213⟩,⟨⟨(R u121 Z1280 121),(R Z5968 u4 4),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2432,(R Z7701 u108 108),Z2432,Z2432⟩,Z4044,(R Z5347 u96 96)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z5518 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1614,Z6456,Z1614,Z1614⟩,(R (R Z2877 u117 117) u127 127),(R (R u3 Z4729 3) u127 127)⟩,⟨⟨Z799,(R Z5629 u96 96),Z799,Z799⟩,⟨Z1899,(R (R Z6856 u4 4) u35 35),Z1899,Z1899⟩,(R u126 (R u121 Z3156 121) 126),Z4927⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5766,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2245,(R Z7074 u74 74),Z2245,Z2245⟩,Z3713,(R Z5242 u96 96)⟩,⟨⟨(R (R Z1365 u11 11) u19 19),(R Z6036 u11 11),(R (R Z1365 u11 11) u19 19),(R (R Z1365 u11 11) u19 19)⟩,⟨Z2507,(R (R Z7801 u35 35) u116 116),Z2507,Z2507⟩,(R Z4312 u127 127),Z5376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5427 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1413,(R (R Z6216 u11 11) u104 104),Z1413,Z1413⟩,Z2611,(R Z4424 u96 96)⟩,⟨⟨Z562,(R (R Z5583 u117 117) u127 127),Z562,Z562⟩,⟨Z1746,(R Z6562 u116 116),Z1746,Z1746⟩,(R u121 Z2953 121),Z4797⟩,⟨⟨(R u84 Z903 84),(R (R (R Z5649 u96 96) u117 117) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1975,(R Z6889 u74 74),Z1975,Z1975⟩,(R u64 (R u62 Z3275 62) 64),(R Z4988 u96 96)⟩,⟨⟨(R u71 Z1171 71),(R Z5816 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2326,(R (R Z7261 u11 11) u108 108),Z2326,Z2326⟩,Z3792,(R Z5297 u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5457,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6300 u19 19),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2669,Z4532⟩,⟨⟨Z632,(R Z5601 u96 96),Z632,Z632⟩,⟨Z1764,(R Z6680 u104 104),Z1764,Z1764⟩,(R u57 Z3019 57),(R Z4830 u96 96)⟩,⟨⟨(R u84 Z999 84),Z5696,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2117 121),Z6923,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3546,(R Z5050 u127 127)⟩,⟨⟨Z1235,(R Z5858 u117 117),Z1235,Z1235⟩,⟨(R u126 Z2388 126),(R (R Z7603 u19 19) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3861,(R Z5327 u96 96)⟩⟩,⟨⟨⟨Z298,(R Z5502 u127 127),Z298,Z298⟩,⟨Z1553,(R Z6404 u19 19),Z1553,Z1553⟩,(R u126 Z2818 126),(R Z4680 u117 117)⟩,⟨⟨Z681,(R Z5617 u96 96),Z681,Z681⟩,⟨Z1830,(R (R (R Z6757 u4 4) u11 11) u35 35),Z1830,Z1830⟩,Z3071,Z4880⟩,⟨⟨Z1051,Z5736,Z1051,Z1051⟩,⟨(R Z2210 u35 35),(R Z7005 u108 108),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3635,(R Z5222 u96 96)⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R Z5984 u4 4),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z7764 u108 108) u116 116),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z4100,(R (R Z5351 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z428 65),Z5534,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1694 65),(R Z6476 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u64 Z2896 64),Z4736⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5633 u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1921 u117 117),(R (R Z6861 u4 4) u116 116),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u126 Z3199 126),Z4941⟩,⟨⟨Z1104,Z5774,Z1104,Z1104⟩,⟨Z2251,(R (R Z7090 u74 74) u104 104),Z2251,Z2251⟩,Z3719,(R (R Z5246 u96 96) u127 127)⟩,⟨⟨Z1388,(R Z6052 u19 19),Z1388,Z1388⟩,⟨(R u121 Z2535 121),(R (R (R Z7828 u35 35) u108 108) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4364,Z5392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5433 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1428 84),Z6240,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R Z2637 u19 19) u35 35),(R Z4448 u96 96)⟩,⟨⟨Z577,(R Z5589 u96 96),Z577,Z577⟩,⟨Z1752,Z6580,Z1752,Z1752⟩,(R u121 Z2957 121),Z4803⟩,⟨⟨Z908,Z5656,Z908,Z908⟩,⟨(R u71 Z2019 71),(R Z6893 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u64 (R u62 Z3279 62) 64),(R Z5001 u127 127)⟩,⟨⟨Z1182,(R Z5833 u117 117),Z1182,Z1182⟩,⟨Z2336,Z7299,Z2336,Z2336⟩,Z3805,(R Z5307 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5471,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1495,Z6328,Z1495,Z1495⟩,(R Z2691 u20 20),Z4548⟩,⟨⟨(R Z647 u79 79),(R Z5605 u96 96),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1797,Z6708,Z1797,Z1797⟩,(R u57 Z3029 57),(R (R Z4834 u96 96) u117 117)⟩,⟨⟨(R u84 Z1007 84),(R Z5703 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 Z2125 121),Z6950,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3568,(R Z5195 u96 96)⟩,⟨⟨(R u121 Z1265 121),(R Z5864 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2394 126),(R Z7648 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3868,(R Z5339 u127 127)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5507 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1566,(R (R Z6424 u19 19) u35 35),Z1566,Z1566⟩,Z2827,Z4700⟩,⟨⟨(R Z701 u74 74),(R (R Z5621 u96 96) u117 117),(R Z701 u74 74),(R Z701 u74 74)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R Z6822 u4 4) u35 35),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R u64 Z3089 64),Z4896⟩,⟨⟨(R Z1073 u117 117),Z5741,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2233,(R (R Z7020 u35 35) u116 116),Z2233,Z2233⟩,Z3675,(R Z5234 u127 127)⟩,⟨⟨Z1336,(R (R Z6004 u4 4) u35 35),Z1336,Z1336⟩,⟨(R u64 Z2471 64),(R Z7772 u108 108),(R u64 Z2471 64),(R u64 Z2471 64)⟩,(R Z4204 u96 96),Z5361⟩⟩,⟨⟨⟨Z456,Z5551,Z456,Z456⟩,⟨(R u65 Z1701 65),Z6492,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2926 u116 116) u128 128),Z4768⟩,⟨⟨(R u65 Z847 65),(R (R Z5637 u96 96) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,(R (R Z6866 u4 4) u35 35),Z1925,Z1925⟩,(R u126 Z3207 126),(R Z4953 u96 96)⟩,⟨⟨Z1123,(R Z5784 u117 117),Z1123,Z1123⟩,⟨Z2255,(R Z7137 u74 74),Z2255,Z2255⟩,Z3737,Z5261⟩,⟨⟨Z1392,Z6092,Z1392,Z1392⟩,(R u121 Z2548 121),(R u3 Z4377 3),Z5398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z5437 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1435 84),Z6256,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2660 u116 116),(R Z4460 u96 96)⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R Z5593 u96 96),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1756,(R Z6596 u116 116),Z1756,Z1756⟩,(R u121 Z2961 121),(R Z4812 u127 127)⟩,⟨⟨(R u84 Z947 84),Z5670,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z6897 u74 74) u108 108),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z3433,(R Z5020 u127 127)⟩,⟨⟨(R u84 Z1209 84),(R Z5839 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2345,Z7513,Z2345,Z2345⟩,Z3830,(R Z5312 u127 127)⟩⟩,⟨⟨⟨Z288,(R Z5480 u127 127),Z288,Z288⟩,⟨Z1499,Z6356,Z1499,Z1499⟩,(R (R Z2741 u54 54) u61 61),Z4628⟩,⟨⟨Z654,(R Z5609 u96 96),Z654,Z654⟩,⟨Z1808,(R (R Z6726 u4 4) u104 104),Z1808,Z1808⟩,(R u57 Z3033 57),Z4847⟩,⟨⟨(R u84 Z1017 84),Z5715,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6973,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3574,Z5206⟩,⟨⟨(R u121 Z1274 121),(R (R Z5870 u117 117) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2407,Z7659,Z2407,Z2407⟩,Z3976,(R Z5343 u96 96)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z5513 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z6440 u19 19),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,Z2858,(R Z4716 u117 117)⟩,⟨⟨Z758,(R Z5625 u96 96),Z758,Z758⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z6848 u4 4),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z4902 u127 127)⟩,⟨⟨Z1077,(R Z5748 u117 117),Z1077,Z1077⟩,⟨(R Z2239 u108 108),(R Z7059 u74 74),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3707,(R Z5238 u96 96)⟩,⟨⟨(R Z1340 u74 74),(R Z6020 u4 4),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z7783 u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,(R Z4252 u127 127),Z5367⟩⟩,⟨⟨⟨Z535,(R Z5571 u127 127),Z535,Z535⟩,⟨Z1723,(R Z6516 u104 104),Z1723,Z1723⟩,(R u57 Z2940 57),Z4775⟩,⟨⟨Z859,(R Z5641 u96 96),Z859,Z859⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z6874 u4 4) u104 104) u108 108),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u64 Z3219 64),(R Z4980 u96 96)⟩,⟨⟨Z1127,(R Z5788 u127 127),Z1127,Z1127⟩,⟨Z2259,(R Z7149 u74 74),Z2259,Z2259⟩,Z3775,Z5275⟩,⟨⟨Z1397,(R Z6124 u74 74),Z1397,Z1397⟩,Z2576,Z4396,Z5410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5417 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1406,(R Z6200 u11 11),Z1406,Z1406⟩,(R Z2607 u116 116),Z4412⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5580 u127 127),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1740,Z6548,Z1740,Z1740⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4786 u96 96)⟩,⟨⟨(R u84 Z894 84),(R (R Z5646 u96 96) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1972 u104 104),(R Z6886 u74 74),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u64 (R u62 Z3266 62) 64),(R Z4985 u96 96)⟩,⟨⟨(R u71 Z1165 71),(R Z5810 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7229 u11 11),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3783,Z5290⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5442 u96 96) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1461,Z6284,Z1461,Z1461⟩,Z2665,Z4508⟩,⟨⟨Z599,(R Z5598 u96 96),Z599,Z599⟩,⟨Z1761,(R Z6656 u104 104),Z1761,Z1761⟩,(R u126 (R u121 Z2996 121) 126),(R Z4827 u96 96)⟩,⟨⟨(R Z969 u67 67),Z5690,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u57 Z2095 57),(R Z6905 u11 11),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3519,Z5045⟩,⟨⟨Z1224,(R Z5851 u127 127),Z1224,Z1224⟩,⟨(R u126 Z2382 126),Z7543,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3854,Z5324⟩⟩,⟨⟨⟨Z295,(R Z5493 u127 127),Z295,Z295⟩,⟨(R u126 Z1545 126),Z6390,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u126 Z2813 126),Z4656⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5614 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1817 u67 67),(R (R Z6749 u4 4) u11 11),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u121 Z3058 121),(R Z4867 u127 127)⟩,⟨⟨Z1023,(R Z5731 u127 127),Z1023,Z1023⟩,⟨(R Z2187 u74 74),Z6992,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3594,(R Z5218 u117 117)⟩,⟨⟨Z1290,(R Z5972 u4 4),Z1290,Z1290⟩,⟨Z2438,(R Z7734 u35 35),Z2438,Z2438⟩,Z4060,(R (R Z5348 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z5519 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u64 Z1625 64),Z6460,(R u64 Z1625 64),(R u64 Z1625 64)⟩,Z2884,(R Z4732 u127 127)⟩,⟨⟨Z802,(R Z5630 u96 96),Z802,Z802⟩,⟨Z1902,(R Z6857 u4 4),Z1902,Z1902⟩,(R u126 (R u121 Z3157 121) 126),(R Z4936 u127 127)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5767 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2246,(R Z7081 u74 74),Z2246,Z2246⟩,Z3715,(R (R Z5243 u96 96) u117 117)⟩,⟨⟨Z1373,Z6040,Z1373,Z1373⟩,⟨(R u57 Z2509 57),(R (R Z7813 u108 108) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4316,Z5380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5429,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1422 84),(R Z6224 u11 11),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2612 u116 116),(R Z4432 u96 96)⟩,⟨⟨Z565,(R Z5585 u127 127),Z565,Z565⟩,⟨Z1749,Z6568,Z1749,Z1749⟩,(R u121 Z2954 121),(R Z4798 u127 127)⟩,⟨⟨(R u84 Z904 84),(R Z5650 u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1976 u104 104),(R Z6890 u74 74),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u64 (R u62 Z3276 62) 64),(R Z4989 u96 96)⟩,⟨⟨(R u71 Z1172 71),(R Z5819 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2330,(R (R (R Z7274 u11 11) u35 35) u108 108),Z2330,Z2330⟩,Z3795,Z5301⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5462,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1476,Z6304,Z1476,Z1476⟩,Z2674,Z4536⟩,⟨⟨Z635,(R Z5602 u96 96),Z635,Z635⟩,⟨Z1793,(R (R Z6684 u104 104) u116 116),Z1793,Z1793⟩,(R u57 Z3020 57),(R Z4831 u96 96)⟩,⟨⟨(R u84 Z1001 84),(R Z5697 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u121 Z2119 121),Z6924,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3563,(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R u57 Z1239 57),(R (R Z5859 u117 117) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2390 126),(R (R Z7612 u19 19) u35 35),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3862,Z5332⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5504 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1554,(R Z6408 u19 19),Z1554,Z1554⟩,(R Z2821 u117 117),Z4688⟩,⟨⟨Z692,(R Z5618 u96 96),Z692,Z692⟩,⟨Z1832,(R (R (R Z6760 u4 4) u11 11) u108 108),Z1832,Z1832⟩,(R u64 Z3077 64),Z4881⟩,⟨⟨Z1054,(R Z5737 u127 127),Z1054,Z1054⟩,⟨(R Z2212 u11 11),Z7010,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3671,Z5224⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R Z5988 u4 4),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2459,(R Z7768 u116 116),Z2459,Z2459⟩,Z4104,Z5352⟩⟩,⟨⟨⟨(R u65 Z431 65),Z5545,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1695 65),(R Z6480 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2897,(R Z4738 u96 96)⟩,⟨⟨(R u65 Z840 65),(R (R Z5634 u96 96) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1922 u117 117),(R (R Z6863 u4 4) u35 35),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u126 Z3204 126),Z4950⟩,⟨⟨Z1105,Z5777,Z1105,Z1105⟩,⟨Z2252,(R Z7092 u74 74),Z2252,Z2252⟩,Z3722,Z5256⟩,⟨⟨Z1389,Z6056,Z1389,Z1389⟩,⟨(R u121 Z2541 121),(R (R Z7833 u104 104) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4368 u127 127),Z5395⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5434 u96 96),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z1429 84),(R Z6244 u19 19),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2655,(R Z4452 u96 96)⟩,⟨⟨Z578,(R Z5590 u96 96),Z578,Z578⟩,⟨Z1753,(R Z6584 u104 104),Z1753,Z1753⟩,(R u121 Z2958 121),Z4804⟩,⟨⟨Z909,Z5658,Z909,Z909⟩,⟨(R u71 Z2021 71),(R (R Z6894 u35 35) u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u64 (R u62 Z3280 62) 64),Z5010⟩,⟨⟨Z1197,(R (R Z5834 u117 117) u127 127),Z1197,Z1197⟩,⟨Z2339,Z7353,Z2339,Z2339⟩,Z3806,(R Z5308 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5472 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1496,(R Z6334 u108 108),Z1496,Z1496⟩,(R Z2692 u20 20),Z4584⟩,⟨⟨(R Z649 u79 79),(R Z5606 u96 96),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1799,(R (R Z6713 u4 4) u74 74),Z1799,Z1799⟩,(R u57 Z3030 57),(R Z4835 u96 96)⟩,⟨⟨(R u84 Z1008 84),(R Z5706 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2126 121),Z6951,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3569,Z5198⟩,⟨⟨(R u121 Z1268 121),(R (R Z5865 u117 117) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2401,(R Z7650 u116 116),Z2401,Z2401⟩,Z3875,(R Z5340 u96 96)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5508 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1590,(R Z6428 u19 19),Z1590,Z1590⟩,Z2830,Z4704⟩,⟨⟨Z702,(R Z5622 u96 96),Z702,Z702⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6839 u4 4),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u64 Z3090 64),(R Z4897 u127 127)⟩,⟨⟨(R Z1074 u117 117),(R Z5742 u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2236 u108 108),(R Z7023 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3677,(R Z5235 u96 96)⟩,⟨⟨(R Z1337 u74 74),(R Z6008 u4 4),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2472,(R Z7774 u116 116),Z2472,Z2472⟩,Z4236,(R Z5362 u127 127)⟩⟩,⟨⟨⟨Z459,Z5559,Z459,Z459⟩,⟨(R u65 Z1703 65),Z6496,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2928 u104 104) u128 128),Z4769⟩,⟨⟨(R u65 Z849 65),(R Z5638 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,(R (R (R Z6867 u4 4) u35 35) u116 116),Z1928,Z1928⟩,(R u126 Z3208 126),Z4956⟩,⟨⟨Z1124,(R (R Z5785 u117 117) u127 127),Z1124,Z1124⟩,⟨Z2256,(R (R Z7145 u35 35) u74 74),Z2256,Z2256⟩,Z3738,(R Z5267 u127 127)⟩,⟨⟨Z1393,(R Z6108 u74 74),Z1393,Z1393⟩,(R Z2556 u117 117),(R u3 Z4389 3),Z5401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z5438 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1436,Z6260,Z1436,Z1436⟩,(R Z2661 u116 116),(R Z4464 u96 96)⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R (R Z5594 u96 96) u117 117),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨Z1757,Z6600,Z1757,Z1757⟩,(R u121 Z2962 121),(R Z4813 u96 96)⟩,⟨⟨(R u84 Z948 84),(R Z5671 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6898 u74 74),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z3451,Z5034⟩,⟨⟨Z1212,Z5841,Z1212,Z1212⟩,⟨Z2346,(R Z7529 u116 116),Z2346,Z2346⟩,Z3833,(R Z5314 u96 96)⟩⟩,⟨⟨⟨Z289,Z5485,Z289,Z289⟩,⟨(R u126 Z1533 126),Z6364,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R (R Z2744 u54 54) u61 61),Z4632⟩,⟨⟨Z657,(R Z5610 u96 96),Z657,Z657⟩,⟨(R Z1813 u67 67),(R (R (R Z6731 u4 4) u11 11) u74 74),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u57 Z3034 57),(R Z4848 u127 127)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5716 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6975 u35 35),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3575,(R Z5207 u127 127)⟩,⟨⟨(R u121 Z1276 121),(R (R Z5871 u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2413,Z7661,Z2413,Z2413⟩,Z3988,(R Z5344 u96 96)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z5514 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z6442 u19 19) u116 116),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,(R (R Z2872 u117 117) u127 127),(R (R Z4720 u117 117) u127 127)⟩,⟨⟨Z770,(R Z5626 u96 96),Z770,Z770⟩,⟨Z1871,(R (R Z6849 u4 4) u35 35),Z1871,Z1871⟩,(R (R Z3119 u116 116) u128 128),(R Z4903 u127 127)⟩,⟨⟨Z1079,(R (R Z5749 u117 117) u127 127),Z1079,Z1079⟩,⟨(R Z2240 u108 108),(R Z7060 u74 74),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3708,(R Z5239 u96 96)⟩,⟨⟨Z1341,(R Z6028 u4 4),Z1341,Z1341⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z7787 u104 104) u108 108),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z4260,Z5371⟩⟩,⟨⟨⟨(R (R Z540 u67 67) u79 79),(R Z5573 u117 117),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1724,Z6524,Z1724,Z1724⟩,(R u57 Z2941 57),Z4782⟩,⟨⟨Z864,(R (R Z5642 u96 96) u127 127),Z864,Z864⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z6876 u4 4) u104 104) u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u64 Z3220 64),(R Z4981 u96 96)⟩,⟨⟨Z1128,Z5793,Z1128,Z1128⟩,⟨Z2262,(R (R Z7158 u74 74) u104 104),Z2262,Z2262⟩,Z3776,(R Z5276 u127 127)⟩,⟨⟨Z1398,(R (R Z6184 u11 11) u19 19),Z1398,Z1398⟩,(R (R Z2581 u54 54) u58 58),Z4404,(R Z5411 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5421,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1407,(R (R Z6208 u11 11) u35 35),Z1407,Z1407⟩,(R Z2608 u116 116),Z4416⟩,⟨⟨Z546,(R Z5581 u117 117),Z546,Z546⟩,⟨Z1741,(R Z6552 u104 104),Z1741,Z1741⟩,(R u121 Z2950 121),Z4787⟩,⟨⟨(R u84 Z901 84),(R (R Z5647 u96 96) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1973 u104 104),(R Z6887 u74 74),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u64 (R u62 Z3267 62) 64),(R Z4986 u96 96)⟩,⟨⟨(R u71 Z1167 71),(R (R Z5813 u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7232 u11 11),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3784,(R Z5291 u127 127)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5453 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6288 u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2667,Z4524⟩,⟨⟨Z609,(R Z5599 u96 96),Z609,Z609⟩,⟨Z1762,Z6664,Z1762,Z1762⟩,(R u126 (R u121 Z2997 121) 126),(R Z4828 u96 96)⟩,⟨⟨(R u84 Z997 84),Z5691,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u121 Z2112 121),(R Z6906 u11 11),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3531,(R Z5046 u127 127)⟩,⟨⟨(R u84 Z1227 84),(R Z5852 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u126 Z2384 126),Z7545,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3858,Z5325⟩⟩,⟨⟨⟨Z296,Z5497,Z296,Z296⟩,⟨(R u126 Z1546 126),Z6392,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 Z2815 126),Z4664⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5615 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1818,(R (R Z6754 u4 4) u11 11),Z1818,Z1818⟩,(R u121 Z3059 121),Z4874⟩,⟨⟨Z1032,Z5732,Z1032,Z1032⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z6999 u116 116),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,Z3595,Z5220⟩,⟨⟨Z1302,(R Z5976 u4 4),Z1302,Z1302⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z7757 u116 116),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z4068,(R Z5349 u96 96)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R (R Z5520 u96 96) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1689 65),(R Z6468 u35 35),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2885,Z4734⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R Z5631 u96 96) u127 127),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1919,(R (R Z6858 u4 4) u104 104),Z1919,Z1919⟩,(R u126 Z3197 126),Z4937⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5772,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2249,(R Z7086 u74 74),Z2249,Z2249⟩,Z3716,(R Z5244 u96 96)⟩,⟨⟨Z1384,Z6044,Z1384,Z1384⟩,⟨(R u57 Z2512 57),(R (R (R Z7823 u35 35) u104 104) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4320 u96 96),(R Z5381 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5431 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1423,(R Z6232 u11 11),Z1423,Z1423⟩,Z2613,(R Z4436 u96 96)⟩,⟨⟨(R Z569 u11 11),(R Z5586 u127 127),(R Z569 u11 11),(R Z569 u11 11)⟩,⟨Z1750,Z6572,Z1750,Z1750⟩,(R u121 Z2955 121),Z4799⟩,⟨⟨(R u84 Z905 84),(R (R Z5651 u96 96) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2016 71),(R Z6891 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u64 (R u62 Z3277 62) 64),(R (R Z4990 u96 96) u127 127)⟩,⟨⟨(R u71 Z1174 71),(R Z5822 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2332,(R (R Z7292 u11 11) u116 116),Z2332,Z2332⟩,Z3801,(R Z5302 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5463 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1479,Z6316,Z1479,Z1479⟩,Z2677,(R u3 Z4541 3)⟩,⟨⟨Z644,(R Z5603 u96 96),Z644,Z644⟩,⟨Z1794,(R Z6688 u104 104),Z1794,Z1794⟩,(R u57 Z3021 57),(R Z4832 u96 96)⟩,⟨⟨(R u84 Z1002 84),Z5700,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2121 121),Z6937,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3564,(R Z5055 u127 127)⟩,⟨⟨(R u57 Z1242 57),(R Z5861 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2391 126),Z7634,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3863,(R Z5336 u117 117)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5505 u117 117) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1557,(R Z6412 u19 19),Z1557,Z1557⟩,Z2825,(R Z4692 u127 127)⟩,⟨⟨(R Z699 u74 74),(R Z5619 u96 96),(R Z699 u74 74),(R Z699 u74 74)⟩,⟨Z1835,(R (R Z6772 u4 4) u35 35),Z1835,Z1835⟩,(R u64 Z3078 64),(R Z4882 u127 127)⟩,⟨⟨Z1070,Z5738,Z1070,Z1070⟩,⟨(R (R Z2213 u11 11) u35 35),(R Z7012 u108 108),(R (R Z2213 u11 11) u35 35),(R (R Z2213 u11 11) u35 35)⟩,Z3672,Z5227⟩,⟨⟨(R (R Z1314 u30 30) u58 58),(R Z5992 u4 4),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u64 Z2462 64),(R Z7769 u35 35),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z4116,Z5353⟩⟩,⟨⟨⟨Z452,Z5549,Z452,Z452⟩,⟨(R u65 Z1698 65),Z6484,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2908,Z4749⟩,⟨⟨(R u65 Z843 65),(R Z5635 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1923 u117 117),(R (R (R Z6864 u4 4) u35 35) u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 Z3205 126),(R Z4951 u127 127)⟩,⟨⟨Z1110,(R Z5778 u127 127),Z1110,Z1110⟩,⟨Z2253,(R Z7128 u74 74),Z2253,Z2253⟩,Z3733,(R Z5257 u127 127)⟩,⟨⟨Z1390,Z6060,Z1390,Z1390⟩,⟨(R u121 Z2542 121),Z7841,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R u3 Z4369 3) u96 96),(R Z5396 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5435 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1430,Z6248,Z1430,Z1430⟩,Z2658,(R (R (R u3 Z4453 3) u96 96) u117 117)⟩,⟨⟨Z589,(R Z5591 u96 96),Z589,Z589⟩,⟨Z1754,(R Z6588 u108 108),Z1754,Z1754⟩,(R u121 Z2959 121),Z4810⟩,⟨⟨Z915,Z5660,Z915,Z915⟩,⟨(R u71 Z2022 71),(R Z6895 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3337,(R Z5011 u127 127)⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5836 u127 127),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2342,(R Z7377 u35 35),Z2342,Z2342⟩,Z3808,(R (R Z5309 u117 117) u127 127)⟩⟩,⟨⟨⟨Z247,Z5476,Z247,Z247⟩,⟨Z1497,Z6338,Z1497,Z1497⟩,Z2735,Z4616⟩,⟨⟨(R Z651 u79 79),(R (R Z5607 u96 96) u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1803,(R Z6723 u4 4),Z1803,Z1803⟩,(R u57 Z3031 57),(R Z4836 u96 96)⟩,⟨⟨(R u84 Z1010 84),(R Z5707 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2128 121),(R Z6952 u35 35),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3570,Z5200⟩,⟨⟨(R u121 Z1270 121),(R Z5867 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2402,Z7652,Z2402,Z2402⟩,Z3881,(R Z5341 u96 96)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5510 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z6430 u19 19) u104 104),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,Z2836,(R Z4708 u127 127)⟩,⟨⟨(R Z703 u74 74),(R Z5623 u96 96),(R Z703 u74 74),(R Z703 u74 74)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6844 u4 4) u108 108),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z3091,(R Z4899 u117 117)⟩,⟨⟨(R Z1075 u117 117),Z5745,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2237 u108 108),(R Z7025 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3679,(R Z5236 u96 96)⟩,⟨⟨(R Z1338 u74 74),(R (R Z6012 u4 4) u104 104),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u64 Z2474 64),(R (R Z7777 u35 35) u104 104),(R u64 Z2474 64),(R u64 Z2474 64)⟩,(R Z4240 u117 117),Z5363⟩⟩,⟨⟨⟨Z522,Z5564,Z522,Z522⟩,⟨(R u65 Z1704 65),Z6500,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z4771 u96 96)⟩,⟨⟨(R u65 Z854 65),(R (R Z5639 u96 96) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R (R Z6868 u4 4) u35 35),Z1931,Z1931⟩,(R u126 Z3209 126),Z4964⟩,⟨⟨Z1125,Z5786,Z1125,Z1125⟩,⟨Z2257,(R Z7146 u74 74),Z2257,Z2257⟩,Z3739,Z5268⟩,⟨⟨Z1394,(R Z6112 u74 74),Z1394,Z1394⟩,Z2560,Z4392,(R Z5402 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z5439 u96 96) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1440 84),Z6272,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R Z2662 u116 116),(R (R Z4468 u96 96) u127 127)⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R Z5595 u96 96),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1758,(R (R Z6636 u35 35) u104 104),Z1758,Z1758⟩,(R u121 Z2963 121),Z4824⟩,⟨⟨(R u84 Z950 84),Z5678,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2083,(R (R Z6899 u74 74) u116 116),Z2083,Z2083⟩,Z3454,(R Z5035 u127 127)⟩,⟨⟨(R u84 Z1215 84),(R Z5842 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2347,Z7531,Z2347,Z2347⟩,Z3835,Z5316⟩⟩,⟨⟨⟨Z291,(R Z5487 u127 127),Z291,Z291⟩,⟨(R u126 Z1535 126),Z6368,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2745 u61 61),Z4640⟩,⟨⟨Z663,(R Z5611 u96 96),Z663,Z663⟩,⟨(R Z1814 u67 67),(R (R Z6740 u4 4) u74 74),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u121 Z3046 121),Z4857⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5718,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6976,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3589,Z5208⟩,⟨⟨(R u121 Z1277 121),(R Z5872 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2428,Z7666,Z2428,Z2428⟩,Z4012,(R Z5345 u96 96)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5516 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z6448 u19 19),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R (R Z2873 u117 117) u127 127),(R (R u3 Z4725 3) u127 127)⟩,⟨⟨Z774,(R Z5627 u96 96),Z774,Z774⟩,⟨Z1879,(R (R Z6851 u4 4) u104 104),Z1879,Z1879⟩,(R (R Z3121 u108 108) u116 116),Z4921⟩,⟨⟨Z1082,(R Z5752 u127 127),Z1082,Z1082⟩,⟨Z2243,(R Z7067 u74 74),Z2243,Z2243⟩,Z3710,(R Z5240 u96 96)⟩,⟨⟨(R Z1363 u19 19),(R Z6030 u74 74),(R Z1363 u19 19),(R Z1363 u19 19)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R Z7798 u35 35) u104 104),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z4276,(R Z5372 u127 127)⟩⟩,⟨⟨⟨(R (R Z541 u67 67) u79 79),Z5575,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1726,(R Z6528 u116 116),Z1726,Z1726⟩,(R u57 Z2945 57),(R Z4783 u127 127)⟩,⟨⟨Z882,(R (R Z5643 u96 96) u117 117),Z882,Z882⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z6879 u4 4) u108 108) u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u64 Z3221 64),(R Z4982 u96 96)⟩,⟨⟨(R u71 Z1158 71),(R Z5795 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2295,(R Z7203 u11 11),Z2295,Z2295⟩,Z3778,Z5283⟩,⟨⟨Z1400,(R Z6188 u11 11),Z1400,Z1400⟩,(R (R Z2582 u54 54) u58 58),(R (R u3 Z4405 3) u117 117),(R (R Z5414 u117 117) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20900 ok20900)
