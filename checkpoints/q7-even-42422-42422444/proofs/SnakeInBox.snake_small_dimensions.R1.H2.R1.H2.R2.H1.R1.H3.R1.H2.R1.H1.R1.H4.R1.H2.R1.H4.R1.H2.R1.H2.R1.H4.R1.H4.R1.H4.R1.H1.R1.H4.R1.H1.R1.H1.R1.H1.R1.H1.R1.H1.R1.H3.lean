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
private def s18600 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9150485866255372320796) (lf 1106053) (lf 1106053)) (node (lf 1098981675520925874) (lf 16845979788) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 190221820584018) (lf 3162439)) (node (node (lf 1237015) (lf 9150503893848021368884) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 87970325725204) (lf 12685107381) (lf 12685107381)) (lf 1099008066820260036) (lf 3408249)) (node (node (lf 990895282651873420) (lf 1117002666804314176) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 56630687899719) (lf 101160975794196) (lf 56630687899719) (lf 56630687899719)) (lf 974931) (lf 123157516910646)) (node (node (lf 102815948431523) (lf 9150539935839179931724) (lf 102815948431523) (lf 102815948431523)) (lf 14966972619) (lf 69826438225983) (lf 702645109048705048))) (node (node (node (lf 13221798021) (lf 918828887084367916) (lf 13221798021) (lf 13221798021)) (node (lf 135802102669463) (lf 138002266587168) (lf 135802102669463) (lf 135802102669463)) (lf 14832853149) (lf 3424597)) (node (node (lf 13745439023113) (lf 9150666023434607001652) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819316918) (lf 11409768588) (lf 12819316918) (lf 12819316918)) (lf 1108016365720846502) (lf 900803497418096664)) (node (node (lf 15235063971) (lf 1080980466318344256) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 108863060918342) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1859795) (lf 123154362794048)) (node (node (lf 130304007577741) (lf 963886876946251860) (lf 130304007577741) (lf 130304007577741)) (lf 14430134467) (lf 3227913) (lf 7896026202248525037592))) (node (node (node (lf 112710479126669) (lf 8855419034664868462636) (lf 112710479126669) (lf 112710479126669)) (node (lf 66524816023607) (lf 138002266832958) (lf 66524816023607) (lf 66524816023607)) (lf 123160269373646) (lf 3514795)) (node (node (lf 48932092846089) (lf 9150485880549023481910) (lf 48932092846089) (lf 48932092846089)) (node (lf 13624729795) (lf 108863060803654) (lf 13624729795) (lf 13624729795)) (lf 24294285410) (lf 10469851164)) (node (node (lf 15369412773) (lf 1035951066443415616) (lf 15369412773) (lf 15369412773)) (node (lf 48933166948361) (lf 111062486958128) (lf 48933166948361) (lf 48933166948361)) (lf 7986798647) (lf 125358016593996)) (node (node (lf 167130062790700) (lf 1026938371241181270) (lf 167130062790700) (lf 167130062790700)) (lf 103367511432038939215151126) (lf 3162407) (lf 9150485864056349065240))) (node (node (node (lf 9731940489) (lf 9150422829054728552500) (lf 9731940489) (lf 9731940489)) (node (lf 16711622837) (lf 7010591485112017682440) (lf 16711622837) (lf 16711622837)) (lf 6913040483) (lf 3391851)) (node (node (lf 119859250954395) (lf 100064014712886) (lf 119859250954395) (lf 119859250954395)) (node (lf 125907840344261) (lf 13557137488) (lf 125907840344261) (lf 125907840344261)) (lf 132507192058031) (lf 11543756844)) (node (node (lf 11879637157) (lf 8456585280) (lf 11879637157) (lf 11879637157)) (node (lf 981897982156300482) (lf 891820483728162884) (lf 981897982156300482) (lf 981897982156300482)) (lf 136905708437688) (lf 131956025983066)) (node (node (lf 12550840499) (lf 9150666047623862812768) (lf 12550840499) (lf 12550840499)) (lf 53332287348809) (lf 3424565) (lf 810733699129049116)))) (node (node (node (node (lf 1204359) (lf 8412670146501176623132) (lf 1204359) (lf 1204359)) (node (lf 1499191) (lf 1130512368188047382) (lf 1499191) (lf 1499191)) (lf 121510733439179) (lf 3342663)) (node (node (lf 1252047979033067543) (lf 954862085505450036) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685058205) (lf 96766418878484) (lf 12685058205) (lf 12685058205)) (lf 1099008066820014244) (lf 3539321)) (node (node (lf 53330676293657) (lf 1008918473160097856) (lf 53330676293657) (lf 53330676293657)) (node (lf 179227241136199) (lf 720658409657204758) (lf 179227241136199) (lf 179227241136199)) (lf 679987) (lf 116560715481146)) (node (node (lf 102266125508770) (lf 981896877409255500) (lf 102266125508770) (lf 102266125508770)) (lf 16040845519) (lf 1040449) (lf 9150359763266782461976))) (node (node (node (lf 1630343) (lf 1008900880973955116) (lf 1630343) (lf 1630343)) (node (lf 135802505322663) (lf 1130512369261789222) (lf 135802505322663) (lf 135802505322663)) (lf 14832804045) (lf 3359063)) (node (node (lf 31338296188951) (lf 900819985864589366) (lf 31338296188951) (lf 31338296188951)) (node (lf 35738356228145) (lf 111061412970528) (lf 35738356228145) (lf 35738356228145)) (lf 9076870067985174806694) (lf 1008889888475185176)) (node (node (lf 15235113123) (lf 1008923970718318656) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 111062084223008) (lf 57729259987013) (lf 57729259987013)) (lf 2040053) (lf 868416)) (node (node (lf 11879702699) (lf 1008922873220038740) (lf 11879702699) (lf 11879702699)) (lf 1531272257522516036) (lf 3162391) (lf 9150422813661565763608))) (node (node (node (lf 774704907479523460) (lf 1026915281496997932) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 66524279119897) (lf 93467884716040) (lf 66524279119897) (lf 66524279119897)) (lf 6510338129) (lf 3457381)) (node (node (lf 828750302635278472) (lf 9150539923744552026166) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 15235375299) (lf 122057200336990) (lf 15235375299) (lf 15235375299)) (lf 16175177901) (lf 100067101294636)) (node (node (lf 1368103) (lf 123153758814272) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 111063829135428) (lf 57729796874249) (lf 57729796874249)) (lf 16712130743) (lf 117661971955796)) (node (node (lf 132503030849709) (lf 1008926171754922074) (lf 132503030849709) (lf 132503030849709)) (lf 122609976533143) (lf 3326247) (lf 9150539907251877609496))) (node (node (node (lf 11879456905) (lf 963869282075672628) (lf 11879456905) (lf 11879456905)) (node (lf 1531963) (lf 882780299661443080) (lf 1531963) (lf 1531963)) (lf 15369789635) (lf 3539307)) (node (node (lf 156132798865428) (lf 102261695447098) (lf 156132798865428) (lf 156132798865428)) (node (lf 125907571875973) (lf 130855440842862) (lf 125907571875973) (lf 125907571875973)) (lf 1974385) (lf 109963242962996)) (node (node (lf 12416508041) (lf 9150503904843137646664) (lf 12416508041) (lf 12416508041)) (node (lf 119860593516738) (lf 107759119499332) (lf 119860593516738) (lf 119860593516738)) (lf 2056379) (lf 131956428636256)) (node (node (lf 12282388643) (lf 125352782151780) (lf 12282388643) (lf 12282388643)) (lf 66526426882073) (lf 3359031) (lf 819740898383806492)))) (node (node (node (node (lf 1597587) (lf 9150611967044938924060) (lf 1597587) (lf 1597587)) (node (lf 34638307581975) (lf 138000521707568) (lf 34638307581975) (lf 34638307581975)) (lf 120410684874907) (lf 3490125)) (node (node (lf 118209782145171) (lf 8412724202890844700724) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356244535) (lf 108861046964244) (lf 35738356244535) (lf 35738356244535)) (lf 57731273252903) (lf 15033491552)) (node (node (lf 123705863938201) (lf 1117004865827602496) (lf 123705863938201) (lf 123705863938201)) (node (lf 127007486189767) (lf 855766398478565398) (lf 127007486189767) (lf 127007486189767)) (lf 2007219) (lf 131953878499386)) (node (node (lf 20133052461) (lf 1008918475173527628) (lf 20133052461) (lf 20133052461)) (lf 5839167571) (lf 925793) (lf 7379508360984463310872))) (node (node (node (lf 17717329929) (lf 94566456229932) (lf 17717329929) (lf 17717329929)) (node (lf 9076626847213796245654) (lf 138001998233670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332690034775) (lf 3391835)) (node (node (lf 48932092846103) (lf 981884780365217846) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362592289) (lf 891802895568650276) (lf 4362592289) (lf 4362592289)) (lf 62129454227529) (lf 10201579544)) (node (node (lf 11611185315) (lf 1117010363385823296) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 999892586771234852) (lf 44535120453641) (lf 44535120453641)) (lf 8523817079) (lf 1032256)) (node (node (lf 11745452199) (lf 116556689129556) (lf 11745452199) (lf 11745452199)) (lf 1098999269653364932) (lf 3375389) (lf 963853888912883736))) (node (node (node (lf 918828892453707908) (lf 1080958477025542188) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11511308769138242387992) (lf 74772696432648) (lf 11511308769138242387992) (lf 11511308769138242387992)) (lf 53332287299617) (lf 3408231)) (node (node (lf 828750302635278472) (lf 8855419040162426601526) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 55531042054213) (lf 101164465848376) (lf 55531042054213) (lf 55531042054213)) (lf 1080994217999302828) (lf 112161729380396)) (node (node (lf 161635054829607) (lf 1117018059967332416) (lf 161635054829607) (lf 161635054829607)) (node (lf 13490503876) (lf 122059348066398) (lf 13490503876) (lf 13490503876)) (lf 2039929) (lf 14227947604)) (node (node (lf 132503030833297) (lf 1080983765792981082) (lf 132503030833297) (lf 132503030833297)) (lf 1108007568553951382) (lf 3506477) (lf 8855419023669752184856))) (node (node (node (lf 12013723795) (lf 1035926877187342388) (lf 12013723795) (lf 12013723795)) (node (lf 21072666674) (lf 8191246156226359771144) (lf 21072666674) (lf 21072666674)) (lf 1035953273856082082) (lf 3285391)) (node (node (lf 88521223397517) (lf 9150539925943575281722) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182341) (lf 82469277843476) (lf 125908377182341) (lf 125908377182341)) (lf 7584161873) (lf 119858847760436)) (node (node (lf 12416589961) (lf 963880279876485192) (lf 12416589961) (lf 12416589961)) (node (lf 22280773700) (lf 999907975236354118) (lf 22280773700) (lf 22280773700)) (lf 2007277) (lf 15301853284)) (node (node (lf 1482805) (lf 131949851967594) (lf 1482805) (lf 1482805)) (lf 66526426865737) (lf 3359035) (lf 918820090991345692)))) (node (node (node (node (lf 11074084997) (lf 1116978477951549468) (lf 11074084997) (lf 11074084997)) (node (lf 101717107957911) (lf 16845979802) (lf 101717107957911) (lf 101717107957911)) (lf 9224362949183415074970) (lf 3293521)) (node (node (lf 963870386017198214) (lf 1026919679543509044) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1432179870104240182) (lf 122055186694164) (lf 1432179870104240182) (lf 1432179870104240182)) (lf 127008828350631) (lf 819738704125280280)) (node (node (lf 123156108083344) (lf 1008922871206674496) (lf 123156108083344) (lf 123156108083344)) (node (lf 7896134315035445444742) (lf 93469227040800) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2023603) (lf 14227767360)) (node (node (lf 130304007577771) (lf 9150621000632472748108) (lf 130304007577771) (lf 130304007577771)) (lf 14698586323) (lf 3318163) (lf 810731504266543128))) (node (node (node (lf 10268844169) (lf 9150539918246993887276) (lf 10268844169) (lf 10268844169)) (node (lf 35737953558581) (lf 138004682588270) (lf 35737953558581) (lf 35737953558581)) (lf 123710025195735) (lf 3539291)) (node (node (lf 48932092846101) (lf 100062672191542) (lf 48932092846101) (lf 48932092846101)) (node (lf 13356277955) (lf 111061815623718) (lf 13356277955) (lf 13356277955)) (lf 13282196226605860044872) (lf 10469507100)) (node (node (lf 12148121765) (lf 1080983764853276736) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852101) (lf 882795693897973796) (lf 48933703852101) (lf 48933703852101)) (lf 8523800679) (lf 123158724870216)) (node (node (lf 16040452263) (lf 8855419057754612645974) (lf 16040452263) (lf 16040452263)) (lf 1761367) (lf 3522845) (lf 83569997774872))) (node (node (node (lf 1433735) (lf 8264961099116549947444) (lf 1433735) (lf 1433735)) (node (lf 12416639129) (lf 8191029983444245594120) (lf 12416639129) (lf 12416639129)) (lf 123709958095008) (lf 3228009)) (node (node (lf 120409073885339) (lf 9150611981338590085174) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111747289283) (lf 111063828889668) (lf 117111747289283) (lf 117111747289283)) (lf 69826572574823) (lf 123156845821996)) (node (node (lf 15503581351) (lf 1117019159478976576) (lf 15503581351) (lf 15503581351)) (node (lf 13490487432) (lf 999900278654959672) (lf 13490487432) (lf 13490487432)) (lf 8120901689) (lf 123159664394326)) (node (node (lf 3691421747) (lf 9150612004428334268512) (lf 3691421747) (lf 3691421747)) (lf 53332287348821) (lf 3309873) (lf 83571340296216))) (node (node (node (lf 29139004497941) (lf 98964502741044) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029098) (lf 999873890375893000) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1603338648727339076) (lf 3424627)) (node (node (lf 846764701413228684) (lf 954873077803057216) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8412670170696942895236) (lf 90165322481684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 132507124990128) (lf 12080627764)) (node (node (lf 101166211170440) (lf 9150611991234194735176) (lf 101166211170440) (lf 101166211170440)) (lf 1062962225558880396) (lf 1810621) (lf 16107159664)) (node (node (lf 1387139475112869908) (lf 138002266390536) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 53332287234073) (lf 3522875) (lf 85769021030428))))) (node (node (node (node (node (lf 1204357) (lf 900805695837372444) (lf 1204357) (lf 1204357)) (node (lf 1098979476296319140) (lf 138001997414420) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 23220437083) (lf 3227975)) (node (node (lf 47832447000599) (lf 918833288486420532) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107373) (lf 90169349013524) (lf 12685107373) (lf 12685107373)) (lf 1099008066820260004) (lf 3449251)) (node (node (lf 990895282853224588) (lf 109959619084352) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 179226167279687) (lf 882809985133166612) (lf 179226167279687) (lf 179226167279687)) (lf 974899) (lf 125356540198966)) (node (node (lf 837765199746654370) (lf 8265105227498765598796) (lf 837765199746654370) (lf 837765199746654370)) (lf 16040714443) (lf 1040505) (lf 8412417942723020161048))) (node (node (node (lf 1122439) (lf 954857684640202796) (lf 1122439) (lf 1122439)) (node (lf 105015642841255) (lf 134701180977188) (lf 105015642841255) (lf 105015642841255)) (lf 15101305045) (lf 3473749)) (node (node (lf 31337759301653) (lf 1080962875072053300) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819316910) (lf 108861987061830) (lf 12819316910) (lf 12819316910)) (lf 1071983720075411622) (lf 954846692946640920)) (node (node (lf 11476983971) (lf 1117009263874179136) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 13557383322) (lf 1646665) (lf 1646665)) (lf 1859763) (lf 15033172032)) (node (node (lf 8707709976289488486564) (lf 9150566961834990714964) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14430134419) (lf 3260681) (lf 8855256894083166552088))) (node (node (node (lf 112711552868493) (lf 981879285223211052) (lf 112711552868493) (lf 112711552868493)) (node (lf 66524279136281) (lf 138001997692998) (lf 66524279136281) (lf 66524279136281)) (lf 123160269340878) (lf 3375461)) (node (node (lf 101715631349911) (lf 8265060179407863906358) (lf 101715631349911) (lf 101715631349911)) (node (lf 14161600707) (lf 13557383308) (lf 14161600707) (lf 14161600707)) (lf 199018987479138) (lf 131951865233436)) (node (node (lf 15369281669) (lf 123152416636992) (lf 15369281669) (lf 15369281669)) (node (lf 57729259970569) (lf 855785095679164472) (lf 57729259970569) (lf 57729259970569)) (lf 7986667575) (lf 13691076684)) (node (node (lf 167133284016172) (lf 1035945570495938646) (lf 167133284016172) (lf 167133284016172)) (lf 103367511405016791359471638) (lf 3227943) (lf 900803496814116888))) (node (node (node (lf 10805715085) (lf 900818886352961588) (lf 10805715085) (lf 10805715085)) (node (lf 136901614280857) (lf 828737104132898824) (lf 136901614280857) (lf 136901614280857)) (lf 7181475939) (lf 3441003)) (node (node (lf 119859250946194) (lf 9150666024534118629430) (lf 119859250946194) (lf 119859250946194)) (node (lf 112713432342661) (lf 13557137496) (lf 112713432342661) (lf 112713432342661)) (lf 1080995317645164718) (lf 100067638165556)) (node (node (lf 11208532105) (lf 1117024657037197376) (lf 11208532105) (lf 11208532105)) (node (lf 113263389532354) (lf 891820484265033796) (lf 113263389532354) (lf 113263389532354)) (lf 136905708437688) (lf 14630764634)) (node (node (lf 12148170915) (lf 1080987064327864416) (lf 12148170915) (lf 12148170915)) (lf 53332287348761) (lf 3473717) (lf 8412526031313100505116)))) (node (node (node (node (lf 1335431) (lf 9150539909450900865052) (lf 1335431) (lf 1335431)) (node (lf 34638441930791) (lf 138002266505238) (lf 34638441930791) (lf 34638441930791)) (lf 121510733373595) (lf 3490121)) (node (node (lf 152837888065559) (lf 9150548929844295155764) (lf 152837888065559) (lf 152837888065559)) (node (lf 12684992669) (lf 101164465455124) (lf 12684992669) (lf 12684992669)) (lf 1892455) (lf 3187075)) (node (node (lf 1297071879269613592) (lf 1026932871938015296) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 118210990497987) (lf 7010591492808599076886) (lf 118210990497987) (lf 118210990497987)) (lf 1666396739890462770) (lf 123157785346106)) (node (node (lf 102266259726498) (lf 8412724216084984234060) (lf 102266259726498) (lf 102266259726498)) (lf 1513271053890756680) (lf 991345) (lf 6715425574329711493144))) (node (node (node (lf 1122313) (lf 1026915279751872556) (lf 1122313) (lf 1122313)) (node (lf 7010591510958326464662) (lf 138002266636326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832803997) (lf 3408215)) (node (node (lf 48930482233367) (lf 918834384642506806) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356228129) (lf 93469495361572) (lf 35738356228129) (lf 35738356228129)) (lf 66527500755045) (lf 123155503644696)) (node (node (lf 8338730055520019054755) (lf 1026938369496236096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 999887084515426336) (lf 40136939708425) (lf 40136939708425)) (lf 2007269) (lf 16107044928)) (node (node (lf 11879702695) (lf 9150611997831264501844) (lf 11879702695) (lf 11879702695)) (lf 1531272257522515988) (lf 3227927) (lf 900803493190172696))) (node (node (node (lf 918820095555379332) (lf 9150620983040286703660) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 66524816023577) (lf 111060070760456) (lf 66524816023577) (lf 66524816023577)) (lf 53332689952801) (lf 3506533)) (node (node (lf 87971199107208) (lf 8486466144289054965814) (lf 87971199107208) (lf 87971199107208)) (node (lf 1613893) (lf 11409653864) (lf 1613893) (lf 1613893)) (lf 15906676941) (lf 102266124582956)) (node (node (lf 19730448423) (lf 1035953265466703936) (lf 19730448423) (lf 19730448423)) (node (lf 57730333745161) (lf 1071964474863108164) (lf 57730333745161) (lf 57730333745161)) (lf 16577781975) (lf 1008922873824018516)) (node (node (lf 16174686383) (lf 9150612001129799385178) (lf 16174686383) (lf 16174686383)) (lf 135804116066455) (lf 3375405) (lf 954846692342661144))) (node (node (node (lf 11879587985) (lf 981883680853590068) (lf 11879587985) (lf 11879587985)) (node (lf 172627486793778) (lf 882780300735184904) (lf 172627486793778) (lf 172627486793778)) (lf 15369789603) (lf 3162479)) (node (node (lf 19059179549) (lf 1080966172667019322) (lf 19059179549) (lf 19059179549)) (node (lf 125908377247941) (lf 122055186694224) (lf 125908377247941) (lf 125908377247941)) (lf 62129856913489) (lf 112162266251316)) (node (node (lf 12416589989) (lf 9150539933640156676168) (lf 12416589989) (lf 12416589989)) (node (lf 1679437) (lf 107759119564868) (lf 1679437) (lf 1679437)) (lf 2056429) (lf 15033417824)) (node (node (lf 12282388627) (lf 1117018060370149476) (lf 12282388627) (lf 12282388627)) (lf 53332287332425) (lf 3424567) (lf 9150404801462079504412)))) (node (node (node (node (lf 1597603) (lf 1026906485403975708) (lf 1597603) (lf 1597603)) (node (lf 93696104730989123407855654) (lf 138001461231678) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 9224371956933029675210) (lf 3539277)) (node (node (lf 819738705199775878) (lf 8486511179185817124916) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 69823350956091) (lf 13557137428) (lf 69823350956091) (lf 69823350956091)) (lf 61029808136231) (lf 1106046)) (node (node (lf 123705863938193) (lf 112158642372672) (lf 123705863938193) (lf 123705863938193)) (node (lf 127008023060679) (lf 999881586957221910) (lf 127008023060679) (lf 127008023060679)) (lf 2056439) (lf 12483280954)) (node (node (lf 20133027876) (lf 1026932872340865100) (lf 20133027876) (lf 20133027876)) (lf 6107603027) (lf 925761) (lf 7527082313574408159256))) (node (node (node (lf 145140366901257) (lf 9150485875051465343020) (lf 145140366901257) (lf 145140366901257)) (node (lf 9076653869361651826838) (lf 16845979818) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 69825498701911) (lf 3440987)) (node (node (lf 18143619751945) (lf 1008906378532094006) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737953509409) (lf 111061681405988) (lf 35737953509409) (lf 35737953509409)) (lf 66527500738633) (lf 94568469331996)) (node (node (lf 12148056227) (lf 117656200593472) (lf 12148056227) (lf 12148056227)) (node (lf 57730333745223) (lf 7305793448880598712356) (lf 57730333745223) (lf 57730333745223)) (lf 8121147495) (lf 954873081225707592)) (node (node (lf 12819226795) (lf 9150666041026793046100) (lf 12819226795) (lf 12819226795)) (lf 134155184283858) (lf 3440925) (lf 1008889885857677336))) (node (node (node (lf 1187975) (lf 1116987274044571692) (lf 1187975) (lf 1187975)) (node (lf 12416639157) (lf 6789077433839769534472) (lf 12416639157) (lf 12416639157)) (lf 6510223393) (lf 3457383)) (node (node (lf 101165808427144) (lf 8412724203990356328502) (lf 101165808427144) (lf 101165808427144)) (node (lf 55531042086981) (lf 882809989965054014) (lf 55531042086981) (lf 55531042086981)) (lf 1957999) (lf 116559775957036)) (node (node (lf 12282290339) (lf 125352782102592) (lf 12282290339) (lf 12282290339)) (node (lf 110514207752328) (lf 13557383272) (lf 110514207752328) (lf 110514207752328)) (lf 8121147449) (lf 131955623329876)) (node (node (lf 16174686353) (lf 1117012562812010586) (lf 16174686353) (lf 16174686353)) (lf 1108003719927611542) (lf 3522861) (lf 9150566928849641881624))) (node (node (node (lf 14161207443) (lf 98963160563764) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559963) (lf 891787499989942280) (lf 105016045559963) (lf 105016045559963)) (lf 1876069) (lf 3482023)) (node (node (lf 103914654638235) (lf 1008908579568877626) (lf 103914654638235) (lf 103914654638235)) (node (lf 8412670172896167502018) (lf 87966836064276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129454063665) (lf 125356405981236)) (node (node (lf 828759099600830600) (lf 9150566955237920948296) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 121509793849485) (lf 108858631192646) (lf 121509793849485) (lf 121509793849485)) (lf 2007261) (lf 131956831289446)) (node (node (lf 31339638579237) (lf 136347898544234) (lf 31339638579237) (lf 31339638579237)) (lf 48933972287513) (lf 3440955) (lf 963856087936139292)))) (node (node (node (node (lf 13221568645) (lf 9150395803058917769260) (lf 13221568645) (lf 13221568645)) (node (lf 105015777091735) (lf 138003608715358) (lf 105015777091735) (lf 105015777091735)) (lf 15101305051) (lf 3342673)) (node (node (lf 963870385950048390) (lf 9150620987438333214772) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11732696719620923932726) (lf 9396092948) (lf 11732696719620923932726) (lf 11732696719620923932726)) (lf 131407143297191) (lf 100065759117336)) (node (node (lf 11208532131) (lf 1026937269984591936) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 93469495476260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2056419) (lf 117656804573248)) (node (node (lf 95119232770189) (lf 1117004865827848268) (lf 95119232770189) (lf 95119232770189)) (lf 14295916739) (lf 3514795) (lf 819738699360550936))) (node (node (node (lf 13490069641) (lf 954857687458938924) (lf 13490069641) (lf 13490069641)) (node (lf 31339772813337) (lf 138002266718256) (lf 31339772813337) (lf 31339772813337)) (lf 123710025195727) (lf 3162463)) (node (node (lf 31338296188937) (lf 1080963973643763766) (lf 31338296188937) (lf 31338296188937)) (node (lf 13624713411) (lf 101166479409208) (lf 13624713411) (lf 13624713411)) (lf 13282196226605860028488) (lf 116558702215196)) (node (node (lf 11611185285) (lf 1117012562409111616) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874309) (lf 8781532974780047196196) (lf 57729796874309) (lf 57729796874309)) (lf 8523800663) (lf 125357748158536)) (node (node (lf 16040583343) (lf 981902374967394390) (lf 16040583343) (lf 16040583343)) (lf 52232775721031) (lf 3244321) (lf 1080947480969347096))) (node (node (node (lf 1695879) (lf 8855256909476329340980) (lf 1695879) (lf 1695879)) (node (lf 16711622839) (lf 93468824240136) (lf 16711622839) (lf 16711622839)) (lf 15101313184) (lf 3309929)) (node (node (lf 120409073868947) (lf 1026920779055136822) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840311491) (lf 107761535483972) (lf 125907840311491) (lf 125907840311491)) (lf 69826438324327) (lf 11543593004)) (node (node (lf 15503646887) (lf 126452293746752) (lf 15503646887) (lf 15503646887)) (node (lf 113813212455107) (lf 101162049798200) (lf 113813212455107) (lf 113813212455107)) (lf 66527500640313) (lf 14362165334)) (node (node (lf 3959857203) (lf 1026943868799320160) (lf 3959857203) (lf 3959857203)) (lf 48934106603593) (lf 3326257) (lf 1116976278928293912))) (node (node (node (lf 46731190542357) (lf 9150485879449511854132) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029082) (lf 74773770731528) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1603338648727339044) (lf 3506547)) (node (node (lf 990879889489084556) (lf 963880277192015936) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670172895966150788) (lf 90165859352596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507124990128) (lf 12214337590)) (node (node (lf 101166882275464) (lf 9150620998433449492552) (lf 101166882275464) (lf 101166882275464)) (lf 1062970472097464460) (lf 1126034063100707004) (lf 136348502573176)) (node (node (lf 1387137825643986964) (lf 16442818580) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 66526426767385) (lf 3162431) (lf 1080949679992602652))))) (node (node (node (node (node (lf 1335429) (lf 9150503880653881835548) (lf 1335429) (lf 1335429)) (node (lf 1098981675319574692) (lf 16845979668) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 23220412498) (lf 3260743)) (node (node (lf 152835740336151) (lf 8412670159695316156468) (lf 152835740336151) (lf 152835740336151)) (node (lf 12685107357) (lf 91268860657684) (lf 12685107357) (lf 12685107357)) (lf 1099004218327990436) (lf 3473785)) (node (node (lf 1318945) (lf 963882476215304256) (lf 1318945) (lf 1318945)) (node (lf 179227241021511) (lf 891820483057057812) (lf 179227241021511) (lf 179227241021511)) (lf 811091) (lf 131953610063926)) (node (node (lf 95669055742114) (lf 963882478899740748) (lf 95669055742114) (lf 95669055742114)) (lf 14966972615) (lf 1040497) (lf 9150287705672744402968))) (node (node (node (lf 1237127) (lf 963864884029161516) (lf 1237127) (lf 1237127)) (node (lf 100617327796375) (lf 1103503965503078436) (lf 100617327796375) (lf 100617327796375)) (lf 15101305037) (lf 3490133)) (node (node (lf 48929945346069) (lf 1116991672091082804) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819284142) (lf 13557252236) (lf 12819284142) (lf 12819284142)) (lf 1108012517094375590) (lf 116558433779736)) (node (node (lf 12013854883) (lf 116556688949312) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 11409768528) (lf 44535120453701) (lf 44535120453701)) (lf 1728691) (lf 15301640256)) (node (node (lf 8707709976289488486540) (lf 981901275455766612) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14698569923) (lf 3293449) (lf 9150404799263056248856))) (node (node (node (lf 112710479093893) (lf 9150593961442522431532) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737953542169) (lf 16845176912) (lf 35737953542169) (lf 35737953542169)) (lf 122610177982670) (lf 3391845)) (node (node (lf 101715094462601) (lf 918834387998048310) (lf 101715094462601) (lf 101715094462601)) (node (lf 15235342531) (lf 11409653840) (lf 15235342531) (lf 15235342531)) (lf 16175177957) (lf 10470015004)) (node (node (lf 125906229436549) (lf 1080987063388209216) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333810761) (lf 101166478983224) (lf 57730333810761) (lf 57730333810761)) (lf 16712130791) (lf 131955086458956)) (node (node (lf 167133284139057) (lf 117656200757334) (lf 167133284139057) (lf 167133284139057)) (lf 122609976631495) (lf 3260711) (lf 9150503878454858579992))) (node (node (node (lf 11879456909) (lf 918833285130879028) (lf 11879456909) (lf 11879456909)) (node (lf 16711622809) (lf 855758701897170952) (lf 16711622809) (lf 16711622809)) (lf 7181492323) (lf 3457387)) (node (node (lf 1286173) (lf 1116992771602710582) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 122059347820638) (lf 125908377215173) (lf 125908377215173)) (lf 131957436039342) (lf 102266661453876)) (node (node (lf 12416589991) (lf 131949851967552) (lf 12416589991) (lf 12416589991)) (node (lf 119860593524939) (lf 891820485338775620) (lf 119860593524939) (lf 119860593524939)) (lf 16712106168) (lf 125359358771296)) (node (node (lf 12148170899) (lf 1117015861346893920) (lf 12148170899) (lf 12148170899)) (lf 66526426882121) (lf 3506485) (lf 9150395794262824747036)))) (node (node (node (node (lf 1597575) (lf 963856090620674076) (lf 1597575) (lf 1597575)) (node (lf 34638441930775) (lf 137999850618918) (lf 34638441930775) (lf 34638441930775)) (lf 122610245066907) (lf 3375437)) (node (node (lf 100615582834835) (lf 9150566944242804670516) (lf 100615582834835) (lf 100615582834835)) (node (lf 851282596235411612) (lf 104463000387604) (lf 851282596235411612) (lf 851282596235411612)) (lf 61029942616135) (lf 3416479)) (node (node (lf 1297089471455658008) (lf 112157300195392) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 127007083520195) (lf 828744800714293270) (lf 127007083520195) (lf 127007083520195)) (lf 2007267) (lf 125356808634426)) (node (node (lf 1417261) (lf 1008918473831350348) (lf 1417261) (lf 1417261)) (lf 12396716473473078755400) (lf 991329) (lf 6862999526919656341528))) (node (node (node (lf 17716936713) (lf 1080958476085624876) (lf 17716936713) (lf 17716936713)) (node (lf 9076653869361651925158) (lf 138000521838640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832738461) (lf 3424599)) (node (node (lf 31337759301641) (lf 954863182198341686) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738356162593) (lf 855774098549620772) (lf 35738356162593) (lf 35738356162593)) (lf 57731273498697) (lf 125354526933016)) (node (node (lf 1351717) (lf 117654858416192) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 111062084255780) (lf 48933703852103) (lf 48933703852103)) (lf 2007253) (lf 136348502523968)) (node (node (lf 12819243183) (lf 1026937271729553492) (lf 12819243183) (lf 12819243183)) (lf 1531270608053633044) (lf 3277079) (lf 918817891968090136))) (node (node (node (lf 918828891648401540) (lf 1116987273641803820) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11511056563710617616408) (lf 675614712372822024) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 6510338081) (lf 3539301)) (node (node (lf 101165808427158) (lf 9150548930943806783542) (lf 101165808427158) (lf 101165808427158)) (node (lf 46734412161093) (lf 130853293359214) (lf 46734412161093) (lf 46734412161093)) (lf 15906676909) (lf 11543248940)) (node (node (lf 19730841639) (lf 125351439925312) (lf 19730841639) (lf 19730841639)) (node (lf 99135754527523827993837576) (lf 13557383248) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16577781943) (lf 123159530176596)) (node (node (lf 11879686289) (lf 1117012562409242714) (lf 11879686289) (lf 11879686289)) (lf 1108007568553951430) (lf 3440941) (lf 9150548914451132366872))) (node (node (node (lf 792721505079361672) (lf 1008905279020466228) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 172627486793778) (lf 891787498379329544) (lf 172627486793778) (lf 172627486793778)) (lf 15504007363) (lf 3244399)) (node (node (lf 19059154964) (lf 1116994970222854202) (lf 19059154964) (lf 19059154964)) (node (lf 117111747289221) (lf 9396093016) (lf 117111747289221) (lf 117111747289221)) (lf 62129856913457) (lf 116560312827956)) (node (node (lf 11879620745) (lf 954873080621727816) (lf 11879620745) (lf 11879620745)) (node (lf 182524299550788) (lf 108857557385286) (lf 182524299550788) (lf 182524299550788)) (lf 2056413) (lf 15301689444)) (node (node (lf 12550824099) (lf 1117019159479009382) (lf 12550824099) (lf 12550824099)) (lf 66526963769429) (lf 3227961) (lf 819740902544556060)))) (node (node (node (node (lf 873787397950718084) (lf 85770363551772) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 93696104730989123407855638) (lf 138001863884868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 9224371956933029675162) (lf 3178833)) (node (node (lf 963853893275631750) (lf 9150593965840568942644) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823350956087) (lf 9395896340) (lf 69823350956087) (lf 69823350956087)) (lf 108203214782563847118798918) (lf 85772107743256)) (node (node (lf 123705863905425) (lf 963886874261880896) (lf 123705863905425) (lf 123705863905425)) (node (lf 127008023044291) (lf 999881586957287446) (lf 127008023044291) (lf 127008023044291)) (lf 2023651) (lf 109960223064128)) (node (node (lf 164929965760548) (lf 9150611993433217990732) (lf 164929965760548) (lf 164929965760548)) (lf 6107619411) (lf 794689) (lf 8412526029114077249560))) (node (node (node (lf 10268778629) (lf 8265060173910305767468) (lf 10268778629) (lf 10268778629)) (node (lf 9076653868811560468630) (lf 16845717584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 69825364451415) (lf 3473755)) (node (node (lf 31337759285257) (lf 1026920777310011446) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543137) (lf 90169349439524) (lf 4362543137) (lf 4362543137)) (lf 13282160193960349040712) (lf 98966515908636)) (node (node (lf 15369281699) (lf 1008926169741606976) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964745) (lf 882795692287361060) (lf 48933166964745) (lf 48933166964745)) (lf 8121147479) (lf 963880280480464968)) (node (node (lf 16040452267) (lf 1080980467258097748) (lf 16040452267) (lf 16040452267)) (lf 1098999269653364932) (lf 3473693) (lf 1026904284635594776))) (node (node (node (lf 1433745) (lf 819754092523339828) (lf 1433745) (lf 1433745)) (node (lf 101717107974297) (lf 7010438362724686807048) (lf 101717107974297) (lf 101717107974297)) (lf 15101313244) (lf 3539303)) (node (node (lf 102814874558611) (lf 9150593966940080570422) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111478853827) (lf 111063426236478) (lf 117111478853827) (lf 117111478853827)) (lf 62129856929895) (lf 117659287601196)) (node (node (lf 15503515811) (lf 126450951569472) (lf 15503515811) (lf 15503515811)) (node (lf 110514207752328) (lf 855785090176237624) (lf 110514207752328) (lf 110514207752328)) (lf 8121032793) (lf 14228111444)) (node (node (lf 1080961229026328720) (lf 8486529217773582450784) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1108007568553853078) (lf 3178801) (lf 9150620972045170425880))) (node (node (node (lf 12013756563) (lf 1080962874132135988) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 74772696924168) (lf 103916399648923) (lf 103916399648923)) (lf 57731139264581) (lf 3359091)) (node (node (lf 103914654638221) (lf 1080966173606936634) (lf 103914654638221) (lf 103914654638221)) (node (lf 7822338331541218279556) (lf 855774093314916372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132507192107185) (lf 12080463924)) (node (node (lf 101166882275492) (lf 9150593976835685220424) (lf 101166882275492) (lf 101166882275492)) (node (lf 1062970472097464516) (lf 6980042832) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1941725) (lf 15436071014)) (node (node (lf 31339638464533) (lf 1117024657439916144) (lf 31339638464533) (lf 31339638464533)) (lf 66526426865689) (lf 3473723) (lf 1008892084880932892)))) (node (node (node (node (lf 11074117765) (lf 819749694476828716) (lf 11074117765) (lf 11074117765)) (node (lf 101717107859607) (lf 138004682457198) (lf 101717107859607) (lf 101717107859607)) (lf 14832853205) (lf 3375445)) (node (node (lf 1253401) (lf 1035926878798266420) (lf 1253401) (lf 1253401)) (node (lf 1432213955031851066) (lf 130851279847444) (lf 1432213955031851066) (lf 1432213955031851066)) (lf 135805189808295) (lf 102264782405656)) (node (node (lf 11476967587) (lf 1035944469373550656) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 96768433012784) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056403) (lf 14362001472)) (node (node (lf 130303739125901) (lf 112158642618444) (lf 130303739125901) (lf 130303739125901)) (lf 14295916691) (lf 3383707) (lf 7379517368183718068248))) (node (node (node (lf 13490135177) (lf 9150548925446248644652) (lf 13490135177) (lf 13490135177)) (node (lf 66524279136309) (lf 1130534360165761072) (lf 66524279136309) (lf 66524279136309)) (lf 123710025162959) (lf 3277151)) (node (node (lf 48930482233353) (lf 1116992771199598646) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161584323) (lf 104465014292542) (lf 14161584323) (lf 14161584323)) (lf 199018987479138) (lf 123155772080156)) (node (node (lf 15369347237) (lf 119855223881792) (lf 15369347237) (lf 15369347237)) (node (lf 44535120437257) (lf 8191246172719034187814) (lf 44535120437257) (lf 44535120437257)) (lf 8523800631) (lf 1117002667811340360)) (node (node (lf 1450033) (lf 1008923972731666518) (lf 1450033) (lf 1450033)) (lf 48934106488855) (lf 3277089) (lf 1116976278525181976))) (node (node (node (lf 1695919) (lf 9150404814656219037748) (lf 1695919) (lf 1695919)) (node (lf 136901614297241) (lf 720650713075810312) (lf 136901614297241) (lf 136901614297241)) (lf 15101296800) (lf 3342697)) (node (node (lf 102265051635858) (lf 1035927978309894198) (lf 102265051635858) (lf 102265051635858)) (node (lf 125908377182403) (lf 111063963107398) (lf 125908377182403) (lf 125908377182403)) (lf 1648386740367253606) (lf 131952938975276)) (node (node (lf 127005875364007) (lf 131948912394304) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416455883) (lf 8191246185913173721150) (lf 120410416455883) (lf 120410416455883)) (lf 13872496543862660726840) (lf 14362329174)) (node (node (lf 3959873587) (lf 1035951068054077536) (lf 3959873587) (lf 3959873587)) (lf 66526426882133) (lf 3375413) (lf 774704902110019612))) (node (node (node (lf 46732801155093) (lf 900818889976905780) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150619963546) (lf 82472767504404) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1603336999258325028) (lf 3252619)) (node (node (lf 990895282853224602) (lf 1008916274136809536) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8412670172896167501956) (lf 999889283538255892) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 16175186096) (lf 900819990092513334)) (node (node (lf 101166882259080) (lf 1117002666804592712) (lf 101166882259080) (lf 101166882259080)) (lf 1062970472097415308) (lf 8523735135) (lf 16644030584)) (node (node (lf 1387139475112755220) (lf 16845471764) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1794139) (lf 3350935) (lf 1116978477548437532))))) (node (node (node (node (node (lf 1597573) (lf 918820094346887196) (lf 1597573) (lf 1597573)) (node (lf 1098981675520925860) (lf 138000119021590) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 190221820584018) (lf 3293511)) (node (node (lf 152837887819799) (lf 9150539922645040398388) (lf 152837887819799) (lf 152837887819799)) (node (lf 12685058221) (lf 11409653780) (lf 12685058221) (lf 12685058221)) (lf 9003074083391570215076) (lf 3506553)) (node (node (lf 35736342732825) (lf 981896874993221696) (lf 35736342732825) (lf 35736342732825)) (node (lf 1468229559387750471) (lf 999906875724562452) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 811059) (lf 12482773050)) (node (node (lf 102266259734699) (lf 9150566957436944203852) (lf 102266259734699) (lf 102266259734699)) (lf 16040714439) (lf 1040481) (lf 702645113209454616))) (node (node (node (lf 1368199) (lf 981879282807078956) (lf 1368199) (lf 1368199)) (node (lf 105015642742935) (lf 138000119152678) (lf 105015642742935) (lf 105015642742935)) (lf 15101304989) (lf 3539285)) (node (node (lf 18143619768329) (lf 9150422830154240180278) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015844192430) (lf 130852219617390) (lf 105015844192430) (lf 105015844192430)) (lf 1108016365720617126) (lf 963853892201398296)) (node (node (lf 15235080355) (lf 981902372551442496) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964805) (lf 765702107344175136) (lf 48933166964805) (lf 48933166964805)) (lf 9224480056518695862450) (lf 15435874368)) (node (node (lf 8707709976289488437388) (lf 9150593983432754987092) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14698569875) (lf 3326217) (lf 837753097870065688))) (node (node (node (lf 112711552966797) (lf 1008900882987483180) (lf 112711552966797) (lf 112711552966797)) (node (lf 66524816023605) (lf 76974940913672) (lf 66524816023605) (lf 66524816023605)) (lf 53332690018385) (lf 3424613)) (node (node (lf 101715631349897) (lf 7896161326730020814902) (lf 101715631349897) (lf 101715631349897)) (node (lf 14161633475) (lf 11409653848) (lf 14161633475) (lf 14161633475)) (lf 16175177933) (lf 98967589650476)) (node (node (lf 8412526040113556504708) (lf 1117015860944044096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 104465013866558) (lf 48933703852041) (lf 48933703852041)) (lf 16712130775) (lf 13691240524)) (node (node (lf 1369155863667154988) (lf 1117010363788755030) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 118211661586583) (lf 3309863) (lf 8412670144302153367576))) (node (node (node (lf 10805715081) (lf 954862082686713908) (lf 10805715081) (lf 10805715081)) (node (lf 1116994424628740248) (lf 882780299124572168) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 15504023779) (lf 3506539)) (node (node (lf 156132798865428) (lf 1008908577555349562) (lf 156132798865428) (lf 156132798865428)) (node (lf 117111478853765) (lf 13557137512) (lf 117111478853765) (lf 117111478853765)) (lf 131407076245678) (lf 12080119860)) (node (node (lf 11879637129) (lf 136347898544192) (lf 11879637129) (lf 11879637129)) (node (lf 119860459299010) (lf 107758045757508) (lf 119860459299010) (lf 119860459299010)) (lf 2056411) (lf 15033253984)) (node (node (lf 12550856883) (lf 9150621013826612281444) (lf 12550856883) (lf 12550856883)) (lf 48934106505241) (lf 3522869) (lf 810733703289798684)))) (node (node (node (node (lf 1335443) (lf 1008892086894460956) (lf 1335443) (lf 1335443)) (node (lf 31339772698647) (lf 16845717658) (lf 31339772698647) (lf 31339772698647)) (lf 122610245001371) (lf 3457357)) (node (node (lf 118209782161559) (lf 981883683269722164) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564735) (lf 107761535320084) (lf 1564735) (lf 1564735)) (lf 61029942616103) (lf 3383707)) (node (node (lf 1297089473536073752) (lf 1080976068271767616) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 118211393167559) (lf 828744801788035094) (lf 118211393167559) (lf 118211393167559)) (lf 2007251) (lf 12483117114)) (node (node (lf 164929965760548) (lf 9150593979034708475980) (lf 164929965760548) (lf 164929965760548)) (lf 1728595) (lf 991297) (lf 810731500105793560))) (node (node (node (lf 145140366901257) (lf 1116987273641459756) (lf 145140366901257) (lf 145140366901257)) (node (lf 9076653869361651925142) (lf 138001461362750) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1826911) (lf 3359067)) (node (node (lf 48929945346057) (lf 963870381587300406) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592305) (lf 882795696313892900) (lf 4362592305) (lf 4362592305)) (lf 66527500755017) (lf 131951596797976)) (node (node (lf 55528894341157) (lf 1080981565829988416) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874311) (lf 93469494870052) (lf 57729796874311) (lf 57729796874311)) (lf 2007221) (lf 16643981376)) (node (node (lf 16040468655) (lf 1117009263874359380) (lf 16040468655) (lf 16040468655)) (lf 1531272257522401300) (lf 3326231) (lf 954846689523925016))) (node (node (node (lf 918828892453732493) (lf 94566456573996) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11511308769138242404376) (lf 828737101985120264) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 6510288977) (lf 3359079)) (node (node (lf 101165338640520) (lf 963870384271835190) (lf 101165338640520) (lf 101165338640520)) (node (lf 55530505183301) (lf 111062486712368) (lf 55530505183301) (lf 55530505183301)) (lf 15906480301) (lf 109962706092076)) (node (node (lf 161635054829607) (lf 1080989262411497536) (lf 161635054829607) (lf 161635054829607)) (node (lf 110514274869385) (lf 13557383256) (lf 110514274869385) (lf 110514274869385)) (lf 16577650871) (lf 125358553464916)) (node (node (lf 16174686381) (lf 119855224012890) (lf 16174686381) (lf 16174686381)) (lf 999917328870719638) (lf 3457325) (lf 963853891597418520))) (node (node (node (lf 10403111059) (lf 1026919677798383668) (lf 10403111059) (lf 10403111059)) (node (lf 21072691259) (lf 891787498916200456) (lf 21072691259) (lf 21072691259)) (lf 15504007331) (lf 3260783)) (node (node (lf 156132798865428) (lf 102263037624378) (lf 156132798865428) (lf 156132798865428)) (node (lf 125907840311429) (lf 828744798566531092) (lf 125907840311429) (lf 125907840311429)) (lf 62129856716849) (lf 117659824472116)) (node (node (lf 12416491657) (lf 9150548940839411433544) (lf 12416491657) (lf 12416491657)) (node (lf 22280798285) (lf 108858631127110) (lf 22280798285) (lf 22280798285)) (lf 2056381) (lf 131956697071716)) (node (node (lf 12550824083) (lf 1117019159881777254) (lf 12550824083) (lf 12550824083)) (lf 53332287332377) (lf 3277113) (lf 837755296893321244)))) (node (node (node (node (lf 9463472261) (lf 1080949680932519964) (lf 9463472261) (lf 9463472261)) (node (lf 101717107957927) (lf 138001998102598) (lf 101717107957927) (lf 101717107957927)) (lf 9224371956933029609626) (lf 3244369)) (node (node (lf 7896026202252887867526) (lf 1008905281033994292) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 69823216705591) (lf 9395961876) (lf 69823216705591) (lf 69823216705591)) (lf 108203214755541699262988326) (lf 94568200896536)) (node (node (lf 88521156264080) (lf 981901273039798336) (lf 88521156264080) (lf 88521156264080)) (node (lf 127008023109831) (lf 82470352125974) (lf 127008023109831) (lf 127008023109831)) (lf 2023635) (lf 13690830912)) (node (node (lf 97318390292645) (lf 1026932873683042380) (lf 97318390292645) (lf 97318390292645)) (lf 14430150867) (lf 3187075) (lf 9150395792063801491480))) (node (node (node (lf 13490004101) (lf 918828890439909420) (lf 13490004101) (lf 13490004101)) (node (lf 1515577) (lf 138003608846430) (lf 1515577) (lf 1515577)) (lf 1576329145255452758) (lf 3490139)) (node (node (lf 48929945329673) (lf 1035927976698970166) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362477601) (lf 999889286625738788) (lf 4362477601) (lf 4362477601)) (lf 13282196222757368004680) (lf 100066027552796)) (node (node (lf 125906229436579) (lf 119853881704512) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259986953) (lf 8191237164420267802660) (lf 57729259986953) (lf 57729259986953)) (lf 8121147447) (lf 1008916276754251848)) (node (node (lf 12819226791) (lf 1117009264277127252) (lf 12819226791) (lf 12819226791)) (lf 134155184283844) (lf 3490077) (lf 1035911484024553496))) (node (node (node (lf 1695889) (lf 7822239241346715402292) (lf 1695889) (lf 1695889)) (node (lf 136901614297269) (lf 675614716802023432) (lf 136901614297269) (lf 136901614297269)) (lf 123709958095008) (lf 3178857)) (node (node (lf 120407060603027) (lf 1008906380545622070) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907571876035) (lf 104463000600638) (lf 125907571876035) (lf 125907571876035)) (lf 69826572574827) (lf 119858310889516)) (node (node (lf 12282355879) (lf 1080990361923141696) (lf 12282355879) (lf 12282355879)) (node (lf 13490503816) (lf 891813888269008952) (lf 13490503816) (lf 13490503816)) (lf 8121032761) (lf 1008923973335646294)) (node (node (lf 1466419) (lf 1026943867457142880) (lf 1466419) (lf 1466419)) (lf 9076798001593970114710) (lf 3244337) (lf 1116976278525526040))) (node (node (node (lf 14161240211) (lf 1116991671687970868) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 74773770665992) (lf 105015911211163) (lf 105015911211163)) (lf 57731139018789) (lf 3391859)) (node (node (lf 121506840682637) (lf 1116994970625966138) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412634141899923931268) (lf 891802890870751252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175186156) (lf 131953475846196)) (node (node (lf 96768164659336) (lf 1008916276150272072) (lf 96768164659336) (lf 96768164659336)) (lf 990904631520952460) (lf 1941693) (lf 16107044970)) (node (node (lf 1387139475112869924) (lf 1130507969201946632) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 66526963769417) (lf 3506491) (lf 1026906483658850332)))) (node (node (node (node (lf 13221601413) (lf 819749698637578284) (lf 13221601413) (lf 13221601413)) (node (lf 135802102669479) (lf 138000119103520) (lf 135802102669479) (lf 135802102669479)) (lf 14832853197) (lf 3391829)) (node (node (lf 18143619768341) (lf 98964503085108) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911309487) (lf 91269801017382) (lf 105015911309487) (lf 105015911309487)) (lf 1108016365720846534) (lf 10201071640)) (node (node (lf 12013838499) (lf 116555346772032) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 107763549290564) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 2056371) (lf 14630469696)) (node (node (lf 97318390243469) (lf 1117004866230616140) (lf 97318390243469) (lf 97318390243469)) (lf 14698602707) (lf 3178761) (lf 7822239225953552613400))) (node (node (node (lf 7379382255801213173892) (lf 963864886713696300) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737953558553) (lf 138002266783800) (lf 35737953558553) (lf 35737953558553)) (lf 122610245099727) (lf 3318163)) (node (node (lf 48932092911641) (lf 100064014368822) (lf 48932092911641) (lf 48932092911641)) (node (lf 15235326147) (lf 107763549175876) (lf 15235326147) (lf 15235326147)) (lf 199018987479138) (lf 125354795368476)) (node (node (lf 12148056197) (lf 1026943867054456896) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745221) (lf 999890383050309670) (lf 57730333745221) (lf 57730333745221)) (lf 7986798679) (lf 109960223506504)) (node (node (lf 62126769446957) (lf 9150611998930776129622) (lf 62126769446957) (lf 62126769446957)) (lf 52232641372183) (lf 3293473) (lf 83571339952152))) (node (node (node (lf 113261375783046) (lf 819754096684089396) (lf 113261375783046) (lf 113261375783046)) (node (lf 12416622745) (lf 111062084026376) (lf 12416622745) (lf 12416622745)) (lf 1859683) (lf 3359083)) (node (node (lf 119857237680274) (lf 1116992771199942710) (lf 119857237680274) (lf 119857237680274)) (node (lf 117111747322053) (lf 108861047242822) (lf 117111747322053) (lf 117111747322053)) (lf 132507192058063) (lf 136350985551916)) (node (node (lf 8486322024707295297670) (lf 136347495776320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 999903577189843006) (lf 120410282221763) (lf 120410282221763)) (lf 16712122612) (lf 14630600794)) (node (node (lf 12282405043) (lf 123153758896224) (lf 12282405043) (lf 12282405043)) (lf 48934106603545) (lf 3391797) (lf 774704906270769180))) (node (node (node (lf 46732801187861) (lf 8265060178308352278580) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224218816401005428890) (lf 10335911956) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1603338648727093284) (lf 3375481)) (node (node (lf 8117414157133615939724) (lf 109958276907072) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 13557383188) (lf 1630279) (lf 1630279)) (lf 16175169712) (lf 116560447045686)) (node (node (lf 102816082665643) (lf 1117002667207360584) (lf 102816082665643) (lf 102816082665643)) (lf 13893198023) (lf 8523604031) (lf 6715317487938654404632)) (node (node (lf 9002857885867424759972) (lf 16845717644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 190221820584018) (lf 3547567) (lf 85770363207708))))))
set_option maxRecDepth 524288 in
private def p18600 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28be2158bbe8ac714a42b144838a56120a101c52f04050816297820482bf009c0af427b8ad209ea1d9c52d076510562b38414882f159c20b44198ace1062209c56708250c6e014831a8133009404c409b804a026a01fc023007d025e0128096812b009404a44818a561202244c52b091112162958484890f14ac24343b78a5a0eda1dac52d076908062978200840f14bc10341ff8a5e07fa13ec56904f909e62b48278863b00a418e431f80520c7a18cc029063128ae2a28bac944314bc5cc4a1f85822e524fbc02716f1066e0cd89f681270094061809294372fc40164a1588a20d1c50f4a0b804a024a4fcc1930b9f178c07dc6730b9d03e607d857901f1157e2a3855e926f132c1708374864300a419045d58882110c1cf84188b87170c49b45c1943628ec2e0851f0a2628645e7822f14162fdc5208a3f05521bea2e0ca190b822f6c50045c19432286c0cd89f902d228ac5208bcf141608440a585c10d16175451d8a21055a07040c68a149453004417d4a1b9432159c2b480e3001e28cc2b48bee942b2f7c5194a13804e08740494a0980260bea502c9c90b1224d2501c1b509cd23762c387fe8657072c02f419b8656066c2b482a30657159c2b4832b1426038c0088a4106d20174517432b940a0cac5f585670ad22f8450780e300220da41c08a07146e27fc5ed83be8657159c5028a6f0656285c5148bcf14050cae5028a090ace15a419580e3002223741b4432b941228745068be714362fec15d8a150656289e2cb814c94130e0c3468bfb00222f1c5074a05940a2fac5194a039412289c5014a0594322f3c5158a0b140a289e10880a10b8d237646e838100ba301a46ecbcf0a3e144c11a856900ba159c071800f031628dc46e8a390926289a46ec2ff0a26146c2548a39144e281c2c0821111b9286e1c08a1d141a124c17f85130a3612a450d85810ee92916300859e945f159c2b48a13148a28ba603c5670ad228645198a45948a038a602c2590459300e224838a980306a402f4bff80d6017a5fec1d100bd2fee2b38368946b009c0d5805e943f00cc2b5810e939f08442e3475984120a9a2d0c75906d10abe2d0867d0bae0abc0e24759801a017a346c569036a062c009856707060da233bc0a7010d170e2c489ce8adb1a3433b850a87af06dc2eb43bf8ada159c289851d143e28cc2e18a6f077e0f5c22c8a3508961d625fcc2ad03892fde520820d147d171e5fb863f0b8e052a5fbc5a500592fd60d784e68c1317f430448038b06200a5f9c1af09ed2fc62b5810a97df06a40c54beb8ad22faa4e2c58313892fb62c2896097cb01940cf8be497d7048c0d8818a8b37166c31246318d1a18c24efc59513bd187e346861e97c7076c0fc49f18b2627c25efc5690312290e0078bc69463163c4f945c58b8a066e0dd81ad033528460308be28ee7009410d80928bb3163c41845c38ace28cc5378a308b7719f42e1456b8b7606de33e85a0833706dc0cd8bdf144d066e0cd8a11036e15ac28d851309f212842ec85c5036628ca2ecc56714de290c2ec87728be31a3c2f84be992be160c4b04a438926123c5214be78ace283450c849314de285a5e9c50b17a6190a5f2c01d00912f8e00b80488b2f17042cb859f00612f865e78a0e8c0719f43014bcd8b8e18fc3034a2d87021112508c569142228b45e381b3148b003c0c545d989de13b452245ab8cfa16aa2ccc5990bb106de0db85c48b531a2c2d44a3d83660a8a0cdca3d03362f342b7856b037a068c5efc1b30b892f565ea85c097b703c4070419b97b62f340cd8a3897bb1a2c2e04bdb979a2f6c2b7856b0ad206940d381b3023a062a5e6cbcd14711806345860097b715a45ecc1ad054528f62e281ad147903862b4856701c117162b482a28b5b16b433885c497af16a45eac68b0b3d2f4e3478674979b15a45e64bd18b32171a330c68d0cc12f3e2b4856717952f360d98186979701bc0714bc980aa0a8a5e3c5690ace038a5e2c38508892ee61c284548d0f15a40dd82a2876314b416f84290761049e5dc85f0824b049409385268b37166c3434bc3811e08c22efc68d0bbd2f0629781df04012efe294839707652ef61428bbc8bd31a3c2f44bbd8a5207841318200977714b41cb842b07652ee634785dc976f0e4c1d542158106085233cc6790a152ed62d986218d061882317c62f0d1e16c22b0c5290ac116762ce862f07fd2ece31b86410bed2ec630e8baf8d1e18ba5d6c5290abd18a634786288bc31a0c2f04bab801e004423840ff885a010408980fe9753150c1f180830781060e0d98182974f06c40c24ba587b62e8e1c883a8974309ec13f811d173f06cc0c243d585820f52537c37f05820da2536ca6d14ea0cbc5374a6d973a29dc1998a6c84ff15a413f45fb8d1617ea5cec345065a29ca5cdc6710b592e6614081e103fd2e5e02d8014823f047c0908526972b00a41bf831897270e041b44b9189ee13fc0d7838900bd2e3e212837a971b145429083d08ac715142b1463b8d1618ea5c5c42506f92e26418828311dd1596294856487ab0dfc1b043cf87aa145c1e741458a5e05042444137828a04dc00a4b87899e1474287842d051615ea5c2c42d0af52e0e09181828c8b1a343224b81884a15ea5bfc07701bd2df61cd839d00292dee0ee829104d52de609181b102bd2dde218839507fd) (ReplayFast.packedGroup 6 0x7f238dc71b0e6a1cca39bc12f03fa32f423f4735866a0cdc1988b748e671c6c01486a68e3700a40118a6d14e600a40118a6d14f600a40118a6d065a29da37ec4c90af51aa65bc802c8d4f1a9c1a3834916e51a9e5b6834b16dd166e2cd855c8d47119c24146a18a4214541e945ad8a5e2e12253c4a70a2a128a1fcc429188d096e1cb84291899016e02d800d04b50f8e02c82a487c304bc23f425b898e0d8a08cc4c5090104261f0825b02120fe4014802314f20cc45b841098d460f8c1f08053004a008c350811902122c2452e80a115e50f8e1f0825b0052009c012802304ca1a8c2d68b5914f22c5459f8b71041e0cc434c86fc87c329c435183e30a8e0f82351c02900460d5a34cc54904ba158212dc25b07f31a645d643e387c60f84399871a87c71aa41f086a10e660fac35143e187c20f8c3ab83f90e690f8e1f183e70e6d0f8635486a107c21a9a399c029004a0e5c1e9471b8e360fcc1f787368e371d2c1fc87328d33016c2a3844284b7009c5898b3f004a2c5438d8a590aca01640298a7102322cac053825b0d3208441528b5e96270094589871b077a2964057856514e2096c0148027167a016434c8211054a2d72538c2650ac929660148025004629e452c83bd14e11c6e0128029079e1c6a2d6c05b194a110a045c1510b5a022a672c5df03f1042639b86a102121c525c2c28917092f8e03e8be30bca1894659471b8eae165438d4ce388ce1292302c60506620c0a095c5210a4a04aa670c28304f5337e00b8061007d221602b805509cd0d8615d8360881b10340714809850a2e123f1c06301e201223e3c3a10592149a3cac38305920d8a344c65f0c6911d62ee85e70cba1a2423a855c8f071e543e3878300fa20223e3c07900fe1f1a3cac7950fc601ec442462f8c5e03aa66ec39719b7153c2934cd987360bda66bc54904b6158266ac2d11963118c23c45038a9e0f42280c5010a0632c2669c25518fd33462338480999f184432542e98a9e0f3216bc2d705d20052666c0ef176a0eb2514c0031451332e00f80509993118c23d8c5798ae19321e0c61d0c520f02663c4e709f931261658c48998b0b4c661c50b198318941d44cbf8c4a142a653cca70bc932f632485e29977076403c81f8997307640fc4cb78846311a65ac46308f512fe23184be842b150c10a4cb387220f7c1d54cb1875632be0fc8cad8bce189a655c65f0be932a63248478994f18941d54ca58a8e1582651c01f00993286293812904fd10de2238436863f0e1c18f4c9f803200fa64ec2d116d5326e2c1858f12b527d664b89f50b0a16244b149f593ea164c4b34c99936e16244914c978b16160c2c78964992b109c22a4c9386160052648c39f1875323e231847c991b2a5c0578a7c9917018c54a4a45866229141834c898936057a643c1b300bd32160108014990712341824c8189de071263fc1df18fb0a24100418384ee060a63dc54904ae158263cc1a118ef01940264c7584c60802639c46108f50f661c883d9075531c6327864298df109c22b4c6d884615ea635c423076931a62a4856098cf0e7c20a4c658a421202631c399076131860d982a498bf10ec1b14c5d84c2159262dc1fb0a0e11f217ec4c509fd0bce179800705f931665d685150905315e2f381f698ab10741cc83b298a7187c32284790a0a0ea2203c435080d31461cc83b4989f0a4c1374c4d85d60ed2625c1410405312631083a8988f0e5c1d94c4583be080a621c65b0b9531061758486824f049c5f1422f8a9e023c1174c3f884230ea61ec03d06b130ee06c8414987311ac234801497fb07245fe4c37850615ea61ac11300bd30ce0df8190986301fc0764c2f8ba6064a616c5f10b6130ae0ed8270985304740c2477588c61302393c7270b121dd2613c39308090a9e0d98277054d30963038bd10299308e20f841898430d941b482bb171529165228030983f0d0c0184c1d884e040a60dcae909262b7260cc0170095305e03780dc841b0834042411f8a4e047c00a8469028d30561568a1a9827096404d4c11873e106c21c8412981f034c5054c0d868a156c25c4c0b8aee13da162c2c50586149a604c28903fd301e212837497ab2f540a64bf784660bd25f8c4c709ed2fbe32c8be78c660ffa5f0cb9108a92f361558a1a972b2e540a84bbf83be07fa5d0c38506412e76012805e9733008417a4b95979a0c1a0a7c5ad029d2de62b5810c84d7076c1354a4189222b9a51fc2b905e928ee00982f6947314a42bd468f85720c82345c48b06411a0e08f81468cfb0e1c15c831a8cf719742ee4679870e017a07ac0f5009101c600780710402051a17cc2b905f119d615b8a1a8ce7082415242bf97ae00b207bc0f501ee15ea119c2bf057a149a115c22b0a3208ca338c55b049d0efe21783be8cd715a45d04665868e2e722afc5290abd030e0618a128cb31a0c33c462d8d0618b22f5c6830bd5191e34186468c8319f432c45ed8cfa17b22ffc68b0cd517e62ff85f88bcf17fc2f345d38bfe174a2dcc5ff0b7118de32086368c4b190431246118c821842305c6410c1516de32085b68cbf19cc33246538ce6194a307c6730c1d192633986488cbb1a3c33a465b8d1e197a327c68f0c9d17f62fe865c8c3717f430d463f8c7e196a31ec6710c7917be33885ee8b7b19c42de450b8cf6142a33ac6750a15)) (q (ReplayFast.packedGroup 6 0x1c15d805f028e2afc55581cb159613f423b81bb0ee215fc55e427194e609c402e838306fe06140c3801302520d9c06c8415153e2a9c5518517095109c61b2836300260b1c61d8188821b043437680b3056e2b241d8836b158a1044003836307060dfc560827114920064225441181662b1437684b1056e1b6c56483b106d610441c1837f158209c4524867508972aac0fac44b157607d4543467582da13f2225c17109f909c61988271006110465628aa1098a1bb42ba836506c6104400982bb0582051c55f8ac115560c9420b8355007a2b2c23b8a87076a1e0a20bc73b025e1b3a138c59f0c020c0c1dd8ac6833b0014003818500ba0d8a086c6ed09620adc36d8a730ba20ec41b5819d00ba06d41b182c10219067653983b106d60614009836307060dfc086c4c5094e1c9c08686690ba61c342c48724821b119426040b38dda12c415b857504e202cc0318459021a1d6c3b4410d816615d4031845900ca17440ce84c5021a2d445a68b2908961b6438b8764821b01545398185030e047458e40b38ba206741d8836b009a005c02780e5082e2d445918a5f15fe03c459480b3005a168c2de844d0219105e1b5804d003a005c0028a731631068606c8416833b0ec40c684cd099206840ce876f16a22d043ba8667038618442ed837106de186c167838b088e2d3a138c6ed09620adc2e883b106d615d433a805700c601841b2836308b2004c00382bb058e0b04354840300a21d041da82710dda0ec41b58051098a051c36546a98762132435446758ba20ec41b585750db6328c027804d000a001c00b801d0cea0d9c1b1805d06fe06143a086cb04e31b742688711167e076c2fa82708e8315dc2ba86d381b21054292827e8d970ec42ba84c50d961b4c58d8b31165e03c422c8b2708961d94169874c8da70d54369873b059a1d3a369c12f0da51b2e1b88b1f0c1a184c06c85f10ba630ac36546db8ba20ec426484a30d531da426484cd0ede1dd4333861106de11243a245d1876215d43bb86db098a1db409781930b9617445d7861106e20b2c169875109461d9c1da839707321d0233ac00718a20d9a251c57508a9100e02a8057030a004c1b142b789621bb41d88575085e0adc3bb86db098a1db409781930b9617445d7861108060dc43af82cb05a631443a842b78dda12c421783b106d61d145788a5b09462c8c56182b7003a013463c80510fc601845a080e50ce90ade56184c5076210bc3a2836b165a0adc0328c7916a62d346518001002e2d2452f833d08ee1cec1aa81cb070a017a15bc3b1085e1d1415b467596522bfc52f80b30ce90ade5a08ac30d52018c0308b4d1652297c5a782b7017a2852354cac316460ec41b5804f009a0394078801716522bfc52f80b30d52165450d44a394b61bb42588af1076210bc3a28a73094601540c28187023a074c58ec4c5163a2a9455982770d9b1b340338176963b01840bb44a38dda0ec4258842f0e8a29cc52d8af1098a2c7455c84a3164204740a3818515ce006401081b514962b645748c1f091e2f52251ca73157213d40d48ae715d20614247800b02521c9c600838509452c860bb802309fa2aa61c48743836a017a366cad5159e2aa415687430d992c7653983b106d601340028017003a2c660c281a902ed296e37684b1076210bc3a2836b0aee0e041b183650026001c15d82c90582103c5ac8aa1163e2c840268c7900c601845928b1d1632296c19280310b4a166415b81c496b329cc0c4818500aa06cc0da804d04f62a9c5518a9f0a3212a624984a90e4d2cfe07d860f0cbe064c1b884c1025a0b2c22f8484965728ac3934af18ef21624395475b8b0e1de23a2c575099a13243b787750cce184431b837108060b2c169876118a21d4a36dc77709921b6a369c2d30da51c9636686df0e491d0e09787248e831d6c5bb875e8e1b1b8436f87708d971c3436586df825e064a368c0d915e112c62c285930e610ec61d884c509961b7c3a243b187621d04263876f0b0a1dc21d8c3b109621b4426387770dba1c5e3ba812f185e19a2368c4b10da204bc3a1819318861dd2258c4c9099e1d121d8c4b10762133c36fc5930e2d12c609781930b96196c3ba85930e510ec625886cf0da21b6c3ba86630cce188431b83b10b161b7a36ac1e704590ec61d886d30abe1b5436b874794e21a5a36bc07d19650ec61d8838f0732101436b44b18962161437084cf0e8d12c6258812f032617342e58647175e196c23d847f0eea141416884050ea231543af46ed8dda1bc659586f68ddb1bd426286f30eea199c30884c70dd60dc426486c70cd2174c376847703251bb626286f30dea1dd4331864708c6131c37584790cce18dc2ba82cb05a61bb437883b4967b145c5d64b2b8b0a1be2378c38f073210143784b15850209e207ac06301e92c4e29184a489c70e0c0da84e28f1b092c123878c96130b4c64743c387ba0e441e14a6d88460eca526c53f0a6a14ec4f740b9817229323c8c06b08b51a9e3538a6c8e6b1cd443182490f551cd6123824b0f2119963538a770cca29ea353c7350d4d0f161e28bc4881b01dc2064af380c23062578c399082929e6237801494e7048c5d346fd884e0a2c37e411b8236057a52ec01f0091294652880ad15e129661c983a881bf103c06f47578a420ed23a5c491184a0c22399c6270bce) (ReplayFast.packedGroup 6 0x1bd4204840b032e1c9436589430eea198c33386210c22113c0bf880f0b121fd20bfca2b00fe250c3ba86630c8e17840c0847102fe27dc3a888b3121232e45848237025a073c0ba47518b121cec46b417f82fe079c4ae4471859211c2227c5950b0e1ffc489807f05a60db61d7844f06d91d364d4841b08a91d1640c85890ff91c5e4888589133d065e27f819709061e5427b470f82fa2bcc0d346f58836283a368c3a701b61052349c07f0e2d1a460e784fe8ceb0b041bf83628bf30d4400d835686e7108406c874482530e0c273404380860a0c0948283136904a61b9812883a30a0c2b4841f1365067649e8b77126504a60e781a481d706ec27d40438da2159c20f8675008612c45784043808604a402186f50da203ac13781d1033909be2ca85870e6103ae35a86f30dca1dd433485b90bf203ac13782b10dcd010e368841f06ba0d7c0bf828303021d340e880db0086017c34985870d211bd637a86c10ea21c3c6188c2d1855283e2b48c3693c3015402b8a0e8e7b1c6c39e47158e361c52368c6d1085a0a2c02389e11482038c08049e1885a0a2c4dac569136715ec294893588aa26a247ac8f50b12160c49d48f5927a163c4e946d1926a1ddc49a86d10de223d42c98585127a287447748f591ea16244758a1d127123d64e88a1d11e924d650c86d1926a1b424a2c9450b0a160c4d94945936a162c4db46d1850615a43b8842514721b3e36885890d9d1b46492858f136d174636885d08b2316442c9858f0b2a27822c8c5910b1a162c4a2459192c616444a349358506292c49a8a5b884a1152518cbe90b1228c249ac725126a26a64d489e58b1a163c2c18948935326a42c4859513c926a64b38587128d24d62af89350b1216544e489bd072628ac4ee84650a7e1304331865903b2335c46b49358eca0e444d48949126a10d41ff86350cbe28ac26189409353161c3ff893d00fe26a2525c5690d96109451c8a49949213362c784cc949322942c488768a2729242c68512949322542ca88769483003c008818b00ba0da250ecc27176630aa50cca1909ed286e312864a94330e0c0da8a0e942f0b2415d8480825304a40c586a983521aa2094c129023a120a507c18b00260da2506c5210a2a0f324f8c2e119a1278e165848093bf1a042ef861f03f214241d549a996ee2ec41ec49a78a8e0f324b2c545093d257629485690a4e33842a482a4914717840fe478780fe01f43c346a78746149a332c6a70cc91f8e1c98c2717620ea23c1c5830ffd1d6e1c184fa8ceb0a2c33a857b0a5227d233ac675083e1e0a33ac35f06ba1f8c023828b01ae228c0c5875b035219d24a1c9430b1216544ed494392a6161c49f48e791de161c47348a3801604745fe81a68fc7107c06c8783970e10523bbc777124a161449047778b12164c4da47718ee216242ca89a88ee324642c389248edf24542c489a08edb26c42c4891e8ed322242c488668987119426d84c28ecf196433184c08db71d9c2c985950db51d9e3b385870b0a25123b3c9650b2225223b2c9330b0e24a2365c6cb112e1624436476185a22e923afc75f0b1227c23afcbed12b91c96392858913bd1d6e0c5805900291c9639289428e9f08dc2b0474d883e1d1620a850f0ace30da39dc23919711c962c389608e2f179c65c470d85c20d520e8c41f08a9010e029804303a20052385c6590cc51b862c1858b11451a3634685850b1622920e8c1d106fa00840d346dd839e104236dc9e30b122512074c07f075e2ed407446d98e660eba368c595124a1b3e2c189228d9b160c4a946cb8b2a161c43c46a9836a13e2346c8a30b06228233ac13b034d17464d38583135116d62c1880e8a27160c44b44cd8b0621e2254c0bb17990f0e29a83c2889b14b466e444b822231ba20bc1ad17fd101e1ca84068823131c27f43bf81020efa0d0c4210341100e20e86d0876306e464442b788423242138c567143229bc50b8a0f17d628343468a1d0a36144c25441f583c22c520e1c1b1170506763b2870b0ece30ac0ccccab0ee902ce201819d0099016e25886ed07620dac15b85d10166016c5728ac3154a07d40cc86dd09a22cfc2fa8c2b0e2209dc56a857f0ef1066656183b1031a13340cc876f159e1dd40e186670bb6184430d837106de0b3c1c5844715c507d6059805b154a2b0c15b8ae50dda13242628a73157207d402e8185030e047413b8ab315aa09c426f838715ce1c9c2488adc84e32ba42c08771025e1b820fac0b300b607d4059805b1586132453984c5154a1bb402a8185030e047413b8ab303a61b320facae103ea2b740148ac304e2300427e41f59586132453982ff157207d4525802304e2306c253872684e31d0c56141f586622904513405b81661bb425882b70ba20ec41b585750db6016c36e84d1167e16d42fa863518561c440fa86c304e21d043b08367184e0aec16383b50ea507d6075810508b21da4226845315d5043615d83b480b71bb425882b70db602cc1d8836b098a016c02b840306c6004c00382bb0582051c55f8ac115562b14192841700760d5202dc6ed09620adc36d80b307620dac2ba810d04e2016c1c1837f158a2b3456081f5155619d42088a4883eb2b34562841103ea2922208c3310062167c3008c831595016e05985750dda0ec41b582b709621b6c08682711592016c26283630026))) (q (q (ReplayFast.packedGroup 6 0x131c109850b06de26742a0c5891219142e26289e90b0e128c4eb444f803a132426380b30a1615043868721025e0b4c58486d10c961844312844f0b12161c25187f4889f131c251844f101d1d0665783ae8e430074262857510551c3600e870d0b0e162426384a312111c3626384a31322165448946d180fe142464746a98b1e244a309c7950c95150600e85410b12161c26484a3105115062648831099215d42ca87688a17007425186ca816715d4059874087b305ac27f42ef88ca07e60ec85410cb903a6256889a803b0074074841f08aa1dc20bfc1d903ed0076074841f02fe00740fc8612851f2fcc27f427597ea13fa0fcc285083e0d7406c828f082a149413d81b3030a0db40058c86803b03a420f84550039047e0f3854d046100762b4817f01d2107c36881f901ca0074295835f0d9626a4392857b00fe047c1ec85870e42142c1cf854718ce158413a82370a4e11ac233801512820bbc26184890cc604b4451450b8b0e23f44d4876519ae0e4429d83db11660eac0ec861d0c4e19742f386a887b3047c4d486cb00fe157c4a489a90eca335c1c883d9117e189c31281d90a86179c28586a983f6117c0968482823f26a4365855f0b1216544bb807f137a335c1c883db194e1d4200ec2e106fa120450885230e1a00a429582e106fa120424485210a2a007408f41f981d2107c0fc850f0c2711542f4c5d911ba1fd22ecc5890b2a203a287c569050a0364287436d808204020fcc0e9083e07e422a872483f305fc07485d9083e17a430986a90fba07e4097845500fe1d340fd81d9117e161c45941f988aa15a413481f914720db45c447dd88aa1bd62ca846300fe1bd43a8476988aa211a3a6c4630deb178c32f84bd09a613da369c74f03f91aa666b89348c27107c415460d995e1b5a2f4c07f0b1e160c4a98463106204bc27b84d3097a198c2f0864703fa155c23d432b83a60caa2ecc41f08aa1b2a2bfc89709b6224a2bec1d9047207da0e4c1d9047204bc0fb40e9931603a43b481c90af909ce00e8050839316240e4828f02fe15a436787711046069448d841b06c604bc51c8013000e0b1c0288147082a2adc139857f155915f6074817f03920ea43b4828f136e20ec4d6812f0cea06941b18013000e0b1c0288147134e2adc55889a107762ad21d4c5510d9d03a60e4828f01d20ea4204c8150b121fe21d4c98b02fe072414780e9081217642f4860d075216243fb8463025e0b4c0d28b0906c6190c00980070576196c0a38b370afa12f21d4c60d0cea206440981a5025e0b4c1b18b090026001c16382bb0c96051c4d38b33166e1894406839107760ea2306c8070b121fc22f4c7df0b121f722ecc28f0f0514f611e845398ae2c22205c1d9047a07da204c7e70b121f82147c421050a1b4a074c98b01d2084c03f827d051e10242c4836f129910264f4836f85a6184a158c41b14710a3e0bf88351042264c4ce841b06dd09f62a88a308427227c2c4887281d3262c07441f990a6161c42241498d46129c0b084fc81d3183403f81c90cea05fc2ec80e90562161c229857908361024205827d04fe0a3c0eb85190a46079c354874d13b2234c29e874f03f2178c2ee865f0bd2130c10989d502921292354c587131e1aa446186f508c614f42ee865d0722269c4c1445382fe183415880e90bb201fc41f858912160dbe097817f0ad21c5c0d28a3906c6004c00382c7028e105457e82730afe2bd2158c0e902fe072430685d900fe19d4158857908361024205827f03ae14640f388490e9a276c43f81f90bc6179430785b706de114c077487f846e2632424c99f132e264443f85e50c4a0f644d38984856303a40bf860d0bb201fc158883f8e9a20ae22a8942856319d44cf8997025e06941b18013000e0b1c4d38147130a2bdc57e83bb15f503a60bf81c90c1a176403f882101d215e420d840b04fe075c28c82b10b120db62c388288563214c424884705a61d3c0fc85e30bca183c312836c81d305fc30685d9104201fc074858910560b4c2c4817f0ad220bc0d28a3906c60b1c15d8415160e09cc2bf8b0281d305fc410807f0cea15a4429884914720b4c41881a506c60b1c15d8415134e2c145838273107e0eec58182b101d1184e1b886130b7230c2410c8370b1220822ecc58f0b06176448989530e9b04bc169874c8bb3160c2ec498d8ac227aa306c60d1317285c0d283628c1b183420d86ca8c1b15a45248a391316118c4c682d306e2183432d84bd09a6302a4c6c8830b1221924c5c86f0b122262059c0b3050a0364080450f882a143c2bd48918b0626c241ac98d0b0e267237ac87f0b0e230c37a883490ff20dc46286f5825e07640fd46a99316161c4cb43739106161c43f41d19132161c44841c982fe06941b180130d5206120d2c38309ed012e00e804a82ff0a0c2b481d106e605fc0e48a39081609f413f81e7034a0a920e4c6cf03a205fc5188373039116d62c685b483930a0c4d48a490dea14ac0e4895d80fe1d163a287838b1e1e0a0e4c95d0e2e26cc2c481c912a126ce0e489ea92bb163c2c1891312a6072616981c916121426325864d0bce189428481fa839304b40e781a2834b015402e81c906c60694003804a8a1314241d647958c4a0eba3a6cb09032f333c1b8417f82fe1b3c29486f50ee105fe0e88373050615a43a685291472) (ReplayFast.packedGroup 6 0x3643fa80ff0016017c1ae843b03412106078845c8cf70b444b44543923e22b448a840508c619ea084c54302120722344c689080911be2368a78887f131c16f837483ef14dc0fb415588de0554252436d86da26b216ccb7d05b20ed21b6c28501b20e7c15b842104f61fd420c843f053e002c009836306da017a3f0c967048a1f6a0c2c133027e094c0c247d1826604fc00a47718a9a056c236830d09491d961898350808b01144d4472585a6184c58446db85a62c2450d8a5888eb04fc10241f783b208f432e8cc308ea19fc0fb84770ab919ee31686328cb3074c27e45d584be31f2218c645086232d21f7c4c70f29095e4c68c8e8167286c5844045927e250c2af82570db602cc022872519ae28141f785d50b120e5449445d588c61b2c50283ef0b1224a445984350cb10fbe2ea894884af07841428992833b286c64740b38b0e16541f7842b0cf6011412b8c470b0e16544188879025e1c942318765033a18cc0598cd7117d095e49e8a2f04ad19ee1f7842b050a15a433d43ef8b2a161c36d87710fa20fbc48988790e4a20c41698463025e11f42af87e10c8516762ce864287df1f4436d85950b0e2ef41f7457f8afe2c223e8c0450db70a142b4842d0cf726cc36d4045808a21122a3c547136919663168be68bab27242ea884683df0a1400781ee8bab118c46b89bd112e04bc0ec83950a8619ec2be410983b219ea022c2b7085e042406c843f084215a42ea82b7087e0a14294839f01b2151c4d88421008a07b61b1800710e5011621080d9050a0d7c02281ec816718b41c780b282ff2104468817f0fa118b60ec85430cb110c6096820484af2ef40f0828512661efc1ca8431033a080431982570c5a2ea445f43ef922624f43df892507de1f8a4dac2610ac126ce2638a38832704bc0c985cf03f9211621080d9050a2114292896592ca1fd24d8c56919421fd2422c42101b230fc080c845083101160228100935b03644d3c28511b926760978cc89297118c232894a932f1a2425e4679805219e24c9c261040126461d68a1b196105fe11d812f02fd1f8e16987e2931f10ac1db8205004208cc17b498d975e190a4c5c16d06a9260e162832092ef0b4c52c847f943611fa4bac2d30e9924fe49f89a888830f441e98385088125960028872927f1b6c2628c5907b30f642b249358a322eb248cc53f0722330a486c30116e5242e0a0848487430e842934185802a061402c82a503e9242628c856091bb09fc630827a8c1b01f430648d587020d8a469c2cd1749230e1898356914713143514893898a1222439c0fd0202018c026486d8286122242cc2471159215e436824110b1121e2358135090d0fde48c83f711f11cd639a887b0f820914480478b907e1e2c3c782410f2d21161c084429057221c433824110ad2036406882a830b0614439483f906a211441f487f812a08aa0c2c059030921ce14281ed002a07be06a87f483db07b40f78014909314dc29a88ae908b091c11c82450f4920fe45e823b0f7920d611e8249048e1e6a415c8d50472251a410c42b076d20662a6815b08ce1282407c38f0769203611e824711651b5625284a1070e0c6220ec4cb13e108d62a481e7050a09e413d8a7301aa08d21b3c9e905a626720d2ca1106a904362648a0e803b007420e81a506ca0e0c08682c78aea13da086c41d003a06940868366834b131c21481a506d20436163810c883b315400e425d883a314211ac2350daa097404a4809825e02ca3fac27f173e09ea3f0cbaf0339191e211845486670d1419f833316c102ce32380b308f9113e235813509050dbe2628cd081670b2c1da4043883a0e6401083b4803b010c1b787e1016600742b484c7089e1dc2021c36f098e010a3f8c4c509ed0dbe00e836501660dbc0d247e181661b3a3eec2a504f11e260ec8cc48e9b15fc6584611872217a61688cd50aff3304325444980fe33321b9c2450f1107462c6858f127d02ce059857508aa1c9400e80b3098e0d9c1648365070629bc4d48965099201740098185000e13140a382bb089207442c4858712862504414890909b604bc1698b3a83a3161c0e883730afe0b4c5a54449898e0d9c1648365070629bc4b284c90026001c262814705761b2c4a184c709921f740978449132227741698b331676123459c44498b2a244c1698b3708922cd2059c01d0ad21d3429480b30c221094507844e81671d3429480b30c2217a43cac56910111d6e4bf858712e91d3605989a9192a1d12386c9eb0b12254237ac2d318a51b4e01e835681671d6c059801d0ad228c4392844f834a113c1b240b3803a02cc50b81a506d102ce308875b0e1a01fc00e85690dea16242c386d3084a02cc49a46d3928626a4414812f0e9a07ec36981d90a9222ca37ac6110eb61c3400e85690f2a06941b48013000e051c22786f4816702cc22c46f580fe250c3ee812f15fa2be4224894919ae1bd23eec8310b2a211a3caca5b13511d6e00e804306ca073c3ad4769830a09e2059c425034a28e41b480b318411d4603180488e1b00742b4861100861c32390c07b0f311c3652486cb089f06942274611803a142e0d2836482530a3c094444f86d230842128459147202ce00380f4803b0074059836e881308dc2b2419581f6197c0ca84bd037a134c27e436f89461dc2059c01d098e1324059844f0812)) (q (ReplayFast.packedGroup 6 0x254118476d8376139a3afc38506351cb647b829111c901665cb801500b2331a2e9c569050a174a378cb9d046118ce2a6866b0a4d16862d086328193303c0644073846201cc29346a78a9e1a9a36dc4830a4607fa343c4830a46081233dc1e303ca0052335c1e90cd5151e01380590a8d19ae0f580148c6b1a1c2e0463391da0a5c45e40ff854608b2078c0f101fd18b62a783a303d6149a310c42b16fa0eca2e9c57b084e26a22e1c54f1785143e047822a87ef149411643ed87ee0fb43f088a487ef1efc4b3824910f10fb6123850e87d70fb4480892307d6251a1f6c3f707e20fb447e45a1852a0a4c4534585884e28e22bfc1eb0459151e012853d854608aa201c3a708290fce29989c287df109c2bd41a1850a080206cc1a101b20fcc1ed87ce834326843e583e712d903fe07f892281e30fbc1ee83ef07ea1ec206cc97107be1f0a005c045084e0a1406c81e7034214f4263845d08aa044c20180f10fea002c5c8454592060f94499453d81b2135e66b89f489ab0e141ab41a183ce06821f7c91507d21eba0cac195171d03fe49883df0f7903660228427050a036426383ef08ba115428880ff11ba03c4201c37b032b30841ad8b92831f21642a8823d105505fe47c83e5122903664fa80d902fe16242c2882c82ff21442c9883081b3036423a804481b3157c06c875f0eee01142138bad08ba115428c8545022210bc4d381a101e211141c0837705961bc40978c8f0c8619345d7865b0ba6179c25f818f080605fc0ca8400880706fc26b84d512b509fe08883fc81b303642a389f4830b0c2c1ab40d983c20114213828511ba081406c818500ba07d62228454830b0a9461481f48083010402284270946061212bca0b07a5061613f8551008214b420183ef002606142c1858f146223d4418812f0a7a01142138933072a0edc20282cb04ad150645c87b9010624b20c2c27f0aa20614524453d996e0112287c87904961e62268c5510f16092c121885484ff0104022842704fe128e29283b284ff0104296804508060fbc0098569084e0a142bd818509a228c4524846304fe29b41db838f059611f43218baf11ea100421784a2880713444fa4013808a0a141cc80d90fea004c20144d1808a010423acb3d14d9100e213840318be106213fc475025e09fa23ac877025e20ba0f7c83f03dd0b661c185a083df1e2c43b823f10b9061602081850a5a01141f7828503c208141008569027e05bc0998a6d0a2e2df44c7802906ad06160208285008a14b421385690af613440f08285040a08040f78045084e11d416c800d03090b6609982d90fa107b6340855c832b0e4c1c889b8808301042a88a31032a079c0f0851103ae010423185c30b1e325c1f781ed0a1e14f41c9857f103a22ac09786da8a7b209c4588907025e14f2287c86b10aa21941c98537198907b628883ef03d90656020858f008206542c18830832b150402085c30c4206540228551149218b4097850e8c43163c29783ef0c4218b62a8858311ea1f8c4894621850a036433581ff04a6269a2e1c3a90081065607f81948aff118c0fb454383b226722a0cc97008110ee3e881fe856f163c2c5882c8213162c2c789208083010449a8109056d0676169867a821314441f781e703c207b464c8a49021223d41b6812f033a0d9e1698716821321344cd89cd11be257c1698108856f010449a89f483db14940228427050a036461f8419087607b2084c1c9195a2962020c541008204242af8045056e0d9a2a0c0410abe1b3a15bc439056d0426020855f02120db6417827f8b12214a084c36d13ea011426383ef0ad216b413f8a49025e0422225c97f04f71624480419d833a2962084c27b0089010602081090d9e06541b3c8f50fc61c5a11ac11108b9065614280d90fea00141428045084e03644394109808a08d406c810918ba170c3b68367032a0e4c21a84010c66188452c82d30a810d9e1c98367109e227c52c812f0c4618743138649175e179c23e84010a0e10bc0fd844b00fa1f620cac5891259042611a80d9008a0a1421385691472134462e857f02121dbc3f1877b130904262318395021210d40ca87e3080218cc2c48cd7115618b4432419599ae0e542c4854310cd04261ca8463050a06543f18913106e220c0848cd7118915fe2bf872d137515fe231857f0c6a335c1c8853b0b12241c458878910d515fe4c48843134a223c1698391025e15fa3bdc58912091cb62c489268c6b162448b419588c620ec4228405032a18d211ac045050a109c4b24041846a0a1402284270ad21dec4fa84c707de16b407f827f008223d452485890e5a20bc4988435108203c45c88458908304bc3358b91144903fe2638045050a036407f800b0fe91dee022856910a61dec4fa84c70b5a229409780ff0a1f09fc02283ef04f7109c420827a84ff131c5c7801d0702308213dc2850cd6288a07fc427050a0364287827b04fe03fc21d8c8683430a1406c89ad04f60a7c0d043fd884e117211ac235008a211c5d6854907260ff4213828508aa117421788dd088a03c41c0840106ee312431948478ad20a14022842713661dda422c12d025e222413081fe86bb015c22242358ad20a1402284271366211411a829f03420d72422c045050a109c2b489ad13660d761ae85890b2627421aec93d0b0a24e20d0c285008a) (q (ReplayFast.packedGroup 6 0x18f249ec10f013a029c5058a7c8c2b0d2c2cf8615006602f45408c8b088e2692339c0bd0065103e0148277070a321c549840f13c118fe2478a9a8b57185c2d580868c0f008c034805e8197023c046802b0195042e53f8299021609a407280dc8c070414015823701a508ce1198c848777124454d420b9536082c54a4303877a2a5a105ca97037324f40dc8a9d0b0e123464184eb1512181c0b8863f181a2a2a0dcc067127a082c182830309220ef41dd8a8514fa2a640dc83891739082e03380231342180c30b860717a224f402e838915320eec22389a5151205c45458167150a12441058b950ce62a324d2c4f30715268602f81b5150d265e4c18a90854f0a9c53f49698b0e2a6a1b5c36b0ce919b653e8c8d139d175e1c58447152d161e2eb8c8109de123419789690c2e19b41c5858709b925a6277848d065e19042c784b88baf0cbc2eb8603190516965448a9b091a0cc427780310b4a169c31f861b097216341c5493d865a2a5a488c0c5148e19be19a8a968c7b0c6418d83b90792122c54c8a970b02137421b863d0cdd22062758a948ffb00dc1ac47938f261ff4124824512211ff6432824b11011ece2c687b28e5b13240e7893c8237046c0be45a18b421cb23f3c7fd12451f161ca89688f271f143c982470f591e1e228832d07151c863c387210fcd264e3e88202931f0cec5b6498d89a61fc2065c0d31826032a4c4c15b02f5261612a8c4487570e441ee83aa92e30504451496d85ca31946354969932e0ffa4b2c2610ac5252628c8b12928f2a0c23b8a8e894b056c252852304591a462bb86909287073c26484fe8eaf132451c442188520bac3ab8420927f00441d280dd184524f6143813903450b1e16384549273162c497493585a632c243ec58310f9249e0888744922f019c64f4907887211522b8c57109fd24162c1893291f71f6c2c487bc91bf160c4b6482b97a611e22b9c57311be017a0c7c18f1056232411c892281d7072c075442d84b210b246fc43d08a91f96405807d0fc921de01d83568d0f096434347fd8ffa01fc43b48d78b12271a468c1cb02ae05ea45cc1c109ed22ce0ec8cc8889b14b41188073089a025241dc00514751ece2c787b285e30bc400a41c1871220ea030c1c10059005e00b80608b3b0e4c23182d30b3a11e214bc297015122c621583b48f03094c5df477f8f021e14120877e9157160c3df43f78a2e0fda44fc491113d05562a5815508da00521ebc15b02e90d86167847884db0e041b041c187ae0702054c1dd04d9027e04f80a91515229e0378094914b0dfc1608320896b123c0a685c90bfa12d244fcc250609225e2bb84fe911f01f4672488380fe32e2435c08f01a1219e0108a09028d217e010814690bb097c62548598cf6080242bc281040911b6236831509490b26290841508320b2446a48558af20eca200cbb3080115ae0d8805e8217042c2b5802e90a7148c28a823090a3076c32e484f83ae1972426c4c505ca33423f0c42508b910fe214843e8843132c620437988361f8206bc42101ad02d614080b486ef0de42ba83768417082c0a546058c0a2e6c33b48478f9e0112422c42308b9210e143813903fd2106240844f05ad20fe143857a907706bc5ff473d8b1e22e213ac27509ed1a1e01e842d811e033a050c0a31602298c0508b0c8003131400080ff85120504343400181fe1314000842d13521a9e27f81d317c1188604883d30ebe0f422e9c54d02b6024411842f18cd61a9a09ec2f1117e08f443c4059811a08c200fc1cb09c213f2000c4c5089e14ac000828b027a073c35184890906069c28d85230a2a11a400f8bf700b2002431045478a9a056c36a44e791ca259c11c88a480c30184026446b88d20b742404001898a13fc29584c513521f3c000823708d6151c41d44878b060fb2235c9a9000209fc0f743fd901a215a17ac489090611a417a41ef83de20fc26842f18482091c42f418f831e20aa000c00105f903fe38a858f0e7903e626282f110d90006000842b098a03e41b786a308ce0b740b089a9196e1b5428b83b281f313142e981cb01f226a407f800087df256c232896081ff29b428b85210a4a120c0b0816b01fd03e6000842b098a03e43ab848081f3000416e80f91352050c09a81cb14da0e745cb83fd08d6163c1f7446b8e7a30d21f7c715186903e60e581d3000210ac2e984c50912120c1788ca308d6057c1f780f913510fbe133803f02f1000626284ff090e131400084810a3614ac1b789a907de109c42081cb001a302c2738454890f131400085d3090e12240b581891689139e21e84e690831314000848902d605b44d480d98222034a000c4c5000213fa006c00d01b120761c983ac801b160c2c4881d0d9d0006000883b13510006000800d05e920ee0e98427098a2f8241bc4c50d46119c0ad882d028628fa416c54d0949174e29584c50ba5209e28d857a8e5b1cb44b3440d83ce170a1d0c54f07410fce52683f281f3044422b80f9081a0eca40ec90107b624c23f1c4390fc203cc22b417f82fe0f741f888fa8fc310e463347d98b06163c3df47cf8ad20a141f747cb85ba0e6c1da47c3898a120a201c5670cd61e2a06bc0d708051e2e1cf8cda8f13221427c477b9152090c3d5411d823a062205ac1e10401028e52880b50146295a0d9c1b303151dde5fd85c08edf) (ReplayFast.packedGroup 6 0x25404e8027151200945428227043a2a34545802d0b3e17ec04e8209007e01845234025804a2a441dd803f148e00945488009012a003c51383311222322c54586031501009654a8a970012026c04a800f00ae00fc52389fd13f60d1c0128a8900d6034c0b2822104322a144c1848b144d009601f8a47152e0d1c0048095013a003c02b81bd00da045401985a70c3600941c64027807e291c00480950136003c03580ca804b111c03a400f950e2a540078a91005200940138a85007e291c549837f190e017c54681b5153a019c245863d144e0c8c50f4067804e2a1431f8726801f2a540138a85007e291c198800e804f06c454a8027004a2a6c02f80671522161c085402595122a6c01f8a47004a122c03b8025091e124454e8a91035e19e2012c03f148e02240148a91066e009c54280250412165c0a8402581120f8c01f8a47004e2a14012866d1519022604480ab1509022604f8a9d146a022405f8a9081130e1454c803f148e02ec54a4077950a01dc05f8a9101122a5205fc03f148e0a6c54a40ab8156300454340ab807e291c0558067152102ae19b8a26813f06bc063805e807f2a6c01f8a8902ce2a1404f8a9d0ad6060c54a409f807e2a2404f860702ce2a6c542848f09a61c9c549837f094d027e01f81a9151100fe54a803f150202ac542816915160acc05f8a7d013e2a6c279803f1502048c08785bf0b32071205fc03f150202ac542816915162a6c2798009024603145058227151a2fe405f85db1522186c0dc40c5824600fc54080ab150a05a454582b302c62a0c54d84f3013a00f454b83450ab6031454887870c2e18642f686410b32094425d812f038d031654d8a97068a00fc0a7845b0e7102ae54d84f3015629f409180c50bb6186c54b83451349031601f8a81001207145fc82b3151a2a2c062877281572a6c055818395220cbc44f40ab824600fc5408a9b15260b041bf8a97068a02ac4d286170b5616ec1dc868b029902fe5408009012a0f2454b845b017e1aaa091c03f1502114454b410b953a031e1c18a928113022454c8077070e2a7454d80bb869213ac01885a70c36175a044c38500ee2a5c1a38385004e06c402f808780562a6a03bc053146901d62218a9880a701ac540805301761232029c29915362a540358a8102ca2a2c1048009069200cc2cf85fb00a629f41138a8d0556042a029ca95069200cc0358a8102ca2a2c1048a8714fe031c0918a8d039a060a015c031001200ac5458053013a284c646405380a629f410e829880a7167c2d4805713fa27ec14c8209043e085c04483b9077a265a015ca890062168c2f7802b00aa014c00489fd13f608dc060855b0236082433882a9151a089c1148223019e15843e0817d02a608cc1ac406f836e00c2017c9cf150900260438009150a00bc03b8a90801f0eec5134009836200240078a9c8013021c54a802f152201bc53e8075148e18145408075148e00bc54880090b4a126c5ff4087805e2a44037830314f901d6017820b1521003e53f8011001e2a1c03a8a9280ef1d2c54d40758706062c06d8368805f27f44fd8087005e2a1453f807500ee0afa017c06f14fa00bc1088a8d04120a9c5434087952a0044033832100de0c145238c8d06360c8c1dc8a7d096a021a182c01100ce0c8454b831b077201bc53e803f096e2a0454d838b010e2a742d7856b0c362a241b58a92853327dc543408b853229f2017c067002200bc18d848b06320e8c1dc806f14fa27f44fd808b14fe2a1403a82be805f01bc19184991736168c0178a47191a00ca017c4990b5e186c01f8a81152a2a5c5498305005e2a2224cc06f14fa021414cc4b7053100be01781a983522a1a017c06f14fa002402f860700d62a545238a81014e02145cd85a3005d01be0378a7e857f126424e8526849f19bc019424d857e0212063c5a30bde167c2fd80a7055612a412780c7049900be25c802e860b1824191836b15221e1c27484ef060a2a7424584e3150d0e364d28a9a86d70c8c2288a9b09e60dac1c6456b870e06bc30344f182ce129a24dc29b1535053e0a782c11525103e0c6845c829f0e1401f8a810ebe0c641dc83c9152e29f40a78a8509362a7454d8a950717114427583450b560e2a0a7c75f09160e1418c83b9079229f40a78a8d150e103c53f414f8422053a25bc03f096e2a0225cc347152d12de0558a96896b2f5c0194299991a291a0c6c57509fd01861548061053206345438269038512360b28a8a869f0e1c190429b869200c42d3861b0b3e17fc14d8a9d09d612341c58a4515260e0454c843309b90a6e1a480310b4e186c1c48a9909e2300a105c16712d22a220dcc32f1349031e07685b10be230ac2c1829a807f00fc1058a90807f00fc033c37f152500fe01f8067004615ac543403f952e00fc54d8a9503722a443a18a86807f2a6c54b803f068a2a5201fca9b096a2a5c01f80c71516156c5428a9d091e05342e485fd110212e201fca9700362a6c033803f069e2a540dc8a90896b2a6c5428a9d091e2a3c25b8a97067e12d40b78a8b0ab612e432b8bdd029912de5478a9b150a123c2768a8902e205b45458947029a17242fe8a97067e156c25b44b5928e12d20a7c14f01111d0e1c3806700461d0a31eca9d09de122c02e83b9062618f453e89a1150a06c60d88a8693430844045463d862a))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc01782810a5e079c2b4854d02b608c40388295060e0b1441643379132091c4a943358b06204a198c38500bd0cae09f8984865315d41da43258646112a064c1e50191086621c82188193044460e86fd00d6005c06443238b06163c481402d884a00b207ec427022203f45e580cc864317d407d86de863718bc20241ff83fe29b2148c2910ef6240218cc057022d0c56215802b104229b40108cd880cf14840334235885608d2032c065009d008e0118aa8844f008c11342238046088a110c02304410896011822483ff008c0ff413b804604ea0dcc0230371028e01180a28613008c195408580460212183c02308dd0256011809480df008c0374233804608ca182c0230ae5055601181548607008c42c41c180460702030c02300c10bc6011840285d3008c33d42d7804619aa161c0230fa10afe01182d68567008c20b42af80462ff2156c02318690aae0118b90826f008c09b405f8046017a00ac02300290aa60118b7c84a314bc128402d899e00b2153c12f0da10a760ee8cc283db1bd40f6429b8eb6163c2c688fc853306f414c804881eb10942638a5b08ba065403180f5037a0a660038b92833b25ac0ce8978852b008c21d429185221f0411f88c085230904125879c8057128c015418387ea01ec0e640bf85a2118405f40298a4a29b2011c71b0052008c0c183570e7d060e2c4818284f301f439d4269851222c4292820084ab132401641838046060a128c28100d5093e03d83aa849b160c3ef42398652263a114cb6b16e60c945ba42278a9e0f4c350851d0a4a08920a5c535029508961d082f08447159c2938221874e0e9400a421f8836241a0d0c1a11719087600d82fa84330e7c1e84217842e08643d283dd0f4108661ef83f51199085e3cf88c707d2232210ac2870272081a108c5750469083621284ff06f601940de420b84a631fa0ffc52507360e743e8802a839b0b4c3098052838f0e045e3801117f5071628c8523094106f61bd8a5d06e9027e1ca809e837315e42bb86a6836f12b42308360836b073c17e41a98d2206a20d8c579177106a62af89f482cb1e340b282450f5106863af86a081530e4c20080a8830700a41ab8714827704c409d801482e7045c22e4167872e31aa0b2c78d10c1057e0af87e500f601e4443415f8f921e1403f879682a3239c2c4859511e5053e21c8a5a829b037420c414b8a6e14c4467414986be24fa09ec4270fc501062398040819714340654125898e301a091c54b08d903962a880e480e707ac039410f83c20682038c00300e1042e2b3878a81cb14c41f940df906a1342069c2b905860ed2067c4c509be0c440a440cb8a2a148c28d8074818f109449b40b988c212ac1ee80b8818708fc14880c2817302e45d140c586b21a3c1ab40c383ba085205fc0b90ec102f641b836e817714b463640b99952188a05bc2cb06dd02ae05588751142090442d40ab815622ec12388e2815708e411e8962814f04f427340a5924a01fc3ff40a3917213fa050c90903fd027e34484bc813707742b64027804e128204ac50305d20244649408b80c6013a044c07f0db1021e21e845a810b097c21183b30a4a0e6c1ce899280ef280c3b6827880eb0b1418e406f8a96056c5e1850f011e1034292851f0a22148c1e883d317920e1418a805f0c6606b401a801902e501b61fe880d112901ae2638b8080cf0e5c1cd854680c321042278c3905ae21b2029c2d308f100fe0ef8255045d00ce189815b094d006600c80ce8063077c12a85c2805f0a1c09c8780804b0284012802f15de02dc529402f815e0294527402d8a5e20fa015c2890409009e29185150459009605180b1018202e2007c1e110ad00260138009004a29f40078055007e291c5438a7f005a09dc2cf85a90eb20212004c02514fa003c01f8a47151a0024544806b1502029c017802514fa00fc523800f00122a240358a81014e2a34016859f0b5208342464009801e2a3401580091502322c01f8a47153613cc1a482af0061002601f8a4714fe2a4c0128a7d0012029c1568c15005a03942cf85a301ba037c2fd85a90b7a09a454c8677127a10cc14e402b8412009453e803f148e3234126402781160096007803f148e009c0358a81004a02f454b402580662a140158bdd004a08240a54033804a003c013803f148e056c0294025804a00cc5424025805618ec007802700d62a0454a80250772015401f8a4700c22a441e48a97153210dc1528a15151a0a542e340618056180454a8025077200fc523833107760c1a019c0091416003c01f802700d60594069402b8b3e003c013806b15022a5401f8a47152e0d1c3394027952e00fc523802706962a6a013c025004e2a441e48a99152e00fc5238a8900de185c54a84470719009e0138a850056167c5ee83bb029900ae01f8a47152e0cd4018402780662a4401f8a47004e003c54d833700c200ac54b40618012056c5054033807e291c004802714160894012854f001e015c4fe89fb078e0b1454b82bf06360c8c0434027951200940078055007e291c4fe89fb011e009c54883c707960f2454b81251532057c1d8848b153a2a6c30a84ed0bfe13742c082a51519009e04e803f148e009c2cf824e804f003c01f8009004e030c0364027804a023c1dc803f001e0154013848b0235009e3008308804b00fc52380090136) (ReplayFast.packedGroup 6 0x134c0a585510b1e160c36783a114620f8c49988ef0722118c25f81dd0e150f4e05e855107a6160c2c786cf074228c44998913072225d2201c21d0806105e5f8841109be0c22201c323017a10062a8858f0b061b3c1d083e30f7e244c1f88537048607b210ec31306a20d5c10e803b098e0aac52d41ff93ca32dc0ff831887570dfc48943198846211462a845506321112125c24b0482090c3dd424b9176092c3d1421b8502086a181c25f06050afe49583ab1235061601e8c3d030a0bea0f1c52303c6079415f890a833f067c63b43f384be02d215ec28111d507de1ee839103ed087651488c30a960c4c15e821c815f2c2c0578a6087a715441e8c58f01e102f62a880bd13e90e26172889286fb0b7c1be42e785ce0eda1bdc6fd13510af615e825682f70d5c1ac830d05f502f64a180bc8237046c0bd41378a660f4205ec0bd026e0dec26289e5084e0bb627b82ed04e904de09b80bd13ca0dec26284f704ea0e1c36988850712045c22d437b817a160c2c783a10956256a16ac8850cb1069645281a484d30e7c6338413182e19d41e740bd826e02f41bd89e4830f0a24134820105ce0b541744155830e04fc0aa437b803e0dec26f831109fa13c41ab43358a4a079412b41878512081a0aac289060502f605e897102a905a6121824b0fd105562a887450b1e279405e81370aa205a42b480b504a2097c126815501e2160c3df891312a6249403d82d3075e189c2dc80ec82d3155409b89e5003e061c05e80330aae160c4778953117e25840ee8463066a05a41e9838d158d05a63df8033117e14dc4928b4502aa24cc1278391197d055618988c30eca17e40e281691452055219ac25f16890a560f182048093001c02440bd899a04dc05e88a3025a0dbc165884d0aa20fcc11e85550113022436740bd817a15444d4824d98aa191c5368cb7088a0f1428b85210529006600c8146817b0ea42668401017a09340198403066a076411e8583100e114c40a424d88020cd4097824c8807160c3f64401880208f405e84030aaa01fc2c785830db2254c1698912880701fc11e88830bca18941d581370aaa076411e85830e820b2c23b87651381100605e84010066155403f858311b6238439288c4880300cc2c1881f025e236a05ec13707a602f21fec823025e246a05ec5510d9e15443a283f30aa2292411e81d9110601fc2f28625075602f416585550e8102f609b80bd14220d54189858f12090fce01983e38b1e0f7e2c188be817b131c1bb837d083e02f21e9c2df087e318c05e41a783ba1d9a0bbc28709921cb409c81cf13ee069c0bb817504be337a1e8c5350a6e232a1e4c24104861eda16dc4390c8d04de19182db095e326a015c42b0f9600ac1d9839d026d0b6e1918c970792131427b84df05b50f2e12082430f69022652480890e89032612f852f0baa0a2428f80c8878f08f41e343c989660e821e3c24110dd0c1e18384a08207005c08143bd88ce338c15c86d4876b074c17e43a387460ed2194c45f13c500ce0198c96826b050c09a8014835b0aa453640bd94de0d42048c485091214841944033928600cc26289e5017a0a3c27b84ff077a06b4048814104161e0413a8579069f0e2418c8458812300cc26289e5017a13fc0e984f700c2004414783bd01220d3c1e382e1194606b44b6852b0aae0f243e7858f0b06249443c89330f7e2f8c47743c98b06163c004872112490f1e4c58892812313141d180910a0610f413a41ad835a0e121dec1d30777033c02f40bd817a00cc1d8c9e5074b131427b82db05e3108c176c38908a90b6e26284ff03a60a3c02f40bd806606d44f280330aa200041d2854d06de119c0ad80bd05b61b5445184c509fe2f941b780210a9e119c176852b07620bc4610820c87732224123892482bb1534270815d09410ed62a786208763131408c8b9909050e9e46a801c874b160c2c783a4834311a40d043a592b612bc481437f86fe2fc2019c0330743163c366438d9996005c1ac438b8ad209421c2c6d3187a1a3c1c28387058d00ce2c784ab0066160c4ad412997e2131c094820c86ff134c25e436b975618b21b0c41b0af50c5e1c386d285db137c18b849e853f086c118429589be127a12cc29f00bd086e0ef821b0401092621483b308520aa417683b6831b063422a41c5898e00de52d80a30fc100ce0e28c97006e056c189803304b2138443b805e806f00dc0e2c58f0b060d8201bcc970aa20a545248c9702b609644f281c50aa2163c01b836b01e100de2c78037046e325c4f2894302b609640e2824906d6160c49287bf1266254c41887ff014a04bc399824e8493163c64b89e51286056c12c81c5003e0ab44228583124a1efc499895304920104477437b884e0ab422e436b8c8e0da662a8444806f325c0ad8259003e1dc42a6803706122622159c57f10fd00de01b803b05ae1bc212cc4df0622129a0e2c01f04b2071401e86d313120c440e982b3173a034214ac15b0a9a077c1298295058a08b21b0c9030966254a021c39900850d7e01a8178858b007c15141c584b2056c2a68c05094a07141c384e100be0c2401c898880df0964037424983b6092430641eb914a0d520d6c08f04b200f44358115035a055c115840d17b205ea0d6c05f061e1b4a013c54d035a06bc013405983d60162021c52d0ace010c34142959442)) (q (ReplayFast.packedGroup 6 0x2ebc61340ab8aa2160c0b3858b128621d40558921026e1fec349864c803b106c6088439003a09a20b3c111084e115c3678953122610bc21c859d11e904de490894f126a243a05dc9e500a615440b389f50c8e0b6c264826d084614b40d480bb021a0a842e0406d8aa216340e88513105201b42a141198b1a01b2029c58f00a5026e12f8214811304443f04053992e014c01581ed0aa2160c053805313ca05a401580bd023214dc2a8813702fe157434086850bbe194c044809b0cc2187c262816f035605dc469850703b20dfc43241ab923a119417d416f91f2218c0ec817681130dbc45182cb025a022209bc4c5070a0ed414783ba82330ec4029409b922a06ac43440538742160c029809b1266156401580bd0722069c3a681370645026e0fb83a880a70e840fb81190a6e02f4231858b00a62484497816f07221a0433f809b057a080a029c1f70b0614dc05e83a900a61a042ae83dd1265014e2c184630c8a198402983aa83ef27941d08423076e0b2c05e85511962190c5d78c5508460ecc1c78647085e0ffc47a4119805602f42a881f9023208f41e3818f10d2069c1c883dd0e9a218c09bc2cb187904660fc8169023221bc3fb891b040a01fc2f28625057d046605e81f90aa2046409b8a4908c6076466481f707f904662c585511492118c08c81f7128624ba102c86f0fee220c48d41f993ca108c29b80bd0aa229b41db838f059608140fc83a0840b076452441f988c620aa0f6c85d0282148c3e1405780ae03120f1c5d10b6a220c28941d785c230f20d5c8830fe5069e1f2861082ef187c1c88ba3065215b20b7c55d07ba24e20b4c02b04fe279208cc943124100ae2c788ab0232163c455858f00560fa42c189e5196e24ca0a2c5830aa229241d08543106104de43488250a8624aa08cc02b07ea0ea207cc94313e9032e2b3841b04a901ee262820d08222fc414781d30706017a015c58f07be09f464b80cb043a00ac0a088930596052c0da80f9017a01ec0948ccb15d901ee29b85510ba216d43d9807b0486166c1d740f9836a050407c842100a202f457640cb8aa227d401584c501fe0872015cc97074200ac05e858f0195037e16a8172819714dc06584630aba07b4340866106fe160c489402b8752163c01580cb848622aa015c02b0d9a02f429b855d0d02191465882cb02ce2792048c519066a0c2c174402b81221cf404889c50196037c05e814b026e024408c855d0cfe18a4340861f005622442c78141029615044aa87b90786093c18087f911fe0a240f1820481bf032c0a581370122046401580df1122163c05e81190aba1a0430f89550f7224b44a68461049e0e443fc809b008223a208cc24104861ee206fc0cb0272052c09b8091005602f42ae858f0d0204dc48f8955125a253423083910136003c47440cb812200ac39e821301be02f429b81d90aba1a042c782508123163c1f18091109200ac05e85510232037c06582430522052c31586510f5e1edc3d884650602125c10783c28233160c49980bd10921574340861f012200ac2a881ab13ea1b3c1c88ba30596051419185e9074102461f1858b109200ac048823701be092c121814b0f5e1ecc3db87b10722119408c83cb0282051451082cb053a1e9a08cc465072202e416987ad0716069c3d34091817a1544048814b023102462c18933017a21242ae867f0d02187c2c5802b0aa20244367839102de255c3dd8465049e026c4758169001e080c0a0894e82df1a0430f8ba30596160c0a2816f0f7d0516262814482df252c33f862901060f0c17f86810c3e093c5d182cb072215b404d81d702d20804102816f06a905a614482810fdd024605e855104ce05a41c880910f6e0bbc3c7416984ce02443d7409981322c5a065c61f0c8a212405e823701be052c06588ad0f3622bc45b8391049e11942b6816903ae3024096814118e622d2065c2370c8a0f2412184650f5e1ec41c8809b0f4e2884096814118e60f2a048c08301322c3a015c551146200ac1f185830b1e090c3df402b8b16163c1268137017a1574342865303f200ac45b88af1176119404882fb115100ae0fc80bd049a16342c78551012227d4262844f08d60c7406582eb05ca00ac0a0817719961f0c28d829b01760a040c48aca85f70c044c6849485370a6c494890d12810b9605e81ab8aa204661338b5a8197154409b858f0b16157404889f5098a1634172814508461a042ef855104ce032c43a81ab12ad032e4498119025a032c2058b5710c621c4180886885cb164414d89291282046418080cb16e507e61d080bd049a04dc2ae868108c6198426041ab88ca06aa048c2e506b202440b78b5a83030aa40c0812a82d315440b4877e835719fc40781f88343119c0d040c999a60322013c1ab004d08ee11d8cba84a3247c44787b8849b052c10ec55104ce037c05e8b5a8437086c1fa83f10f55086e3d783fb11f1080e2318391109e10c20ffc943192d052e0a585510282228c4fa414b8296325c0ef854d04a6056c116823104360b120a5c14b192e279412681ff038a0c8c05e82f30aa21b3c1d083f1193907fe01e83590da60c340ff81c505f507fe12f813f0372081a0eec525073a0e6c16182028297325c4f281ff029615a412883d313ca325c0a5856904a207fc05e821d08020c8a0a5c1ff192e279420183d317e2) (ReplayFast.packedGroup 6 0x13dc09482750b5a0e0c31a404d83a61e22018c00f003e00c402a804c819317142e040bb8b06163c2a2404d801e007c0188c7f0aa2013418c89a8809b00c42a8804c80ab0e5c0384031801e082c018403f8b06163c02a4031801e02ec01980310aa21d141d085830b1e1b3c1f7891303061efa018c03102ae00fa05dc00f0416003c019855101760c8c1d085830b1e03063678a31034e24ca05dcc97001e279400f8bc1015b15dc2bc80ac815f058444b40ad89ee0e141a78274807f0a8c01f40a9872a1012046c08d0a7902164bb891280ef003c00f8c4480e321545e040558f7e0fd4492402583d60dd200fc253001f009400b8261001e02ec00f8141003a1684262844f12e2224c150818901fe03040948ccb157900964a180ba803f015400b8261003e27ac00b8261001e00940cc89f2803f162400f40558b1e007e00b8261003a2544007896712be0664054400f815e007c00781e1050201dc02e8055010a0a52022c58f04350106256844a801f005c05d800f02d613f200fc0170ad202ec130852f01920dec06480bb0a5e0114423801f09c2137c27a82ad081d007e05d81e1050201c425380410cb20c4400f805e808302ec0f0828100e2129c0648045084e005c1308971003a097c056812301a60034020870c819302ec4a180bb03c20a0406884e101921f72068c0bb002e097c32c80c109ee15d40b940c99852003a060c01704c226a205dc01704c227d2057c139001d02b600781e105020b0c06a88dc8153007445e829711d9021661487dc80e3056453987dc80d70b8c3fe405580ba02ec3b44017802e02a40dc814480a70c7c27b404d810a26a2012c01d11ee259c5bd88e4802f00940878025028a14bc05482a100aa005c263806b029e17040aa82bb00a5005e1038139028a009405480c900aa047409f82a1003a01342b281870b4201c400b88fb015e03c410b823f168501c601281450152007402685650b42081c0a081390192015403882a104020554186894902c602b447d404d828a00940548207028204e40648055023a1594150801d0b420c540264055828a02a40e28145040e0094100813f0272109c292851903ca03040718872809b00345a34017833e013400b80548183304421c815505820f3205dc05d054902c6230849518e211ea02ac055023502be1508ad6814306bc0ea409b80720454068402992b216244f74025804a0fcc01440918b0609ea016c091066600b45b4832d16c90246114823916ce0cbc5b1402d86720c9c5b74029805204e405080291086147c4d4802d005204e406089f4807700ec04889aa805302a42b28029028202ea014c0a9028a0a84012809b0a5e00a403584c70606159c2e0801d06b630842d08a11033500a6012809b028a00a405480b101f20c9417980510542007406f85a1015d03e60c28384816300940a28029013602c401e817a8163051401480df05e602c419240df803a1c32058c01d0b42026c028814500520a84057c03b15a5026e09f820681230b34168899480770b3c1688980804b02d42b280f9004a23ec3ec8025840e0504012814513ea081c150809100e200742d080ad007605b408b840e812300940a289f5040e04fc15080910136007406f85a10aea02b404bc16d09fd01c60388096815b02b405880ae812308040388091012d04de01d80f5822e2112060c1cf09921c3a012c145004a04dc07a8069081e02a62b289f4804b02d410085190ac20804103813f05d2079428c8525028203040b382f305f2052400e825702d2168401280a882d307945054167816e0c920a7c56706c103060a2802980520802056cb1114ca02b45aa40b18162030452a41458aca26a206dc05f06220d5a054c0db0fa61e943e480a90f5104060808414826f327c103412580220e8a08cc665147e02de08c80b706960cfc1a28a66823302dc08c8341067229da08cca6b068e2da207ac917040d02de05b80f506760cf453d40f594ea0d0c5ba40db8f9a1f4c21a87da8177131436d40b796d62d9c1a48a688157077c2a6829e814f0b443098cd481370c4c2a583350401024e168847f0ec101b62a7808f0431014e52d8a2d024901266358647078a0d4200ec3e304fa163c00e402b898e02ea00ec09b0056014c00e806d012627940538c97084a14bc26387e1029e296c07a82a1022a15ec21e819500921dda053c01d13ca01b41c58c9681270074049802a813700ac04d806d992e0074029802b017a029c036825b0156075c03d855107d6046429b85510aba1a042ef81e2815700ac00e806d0aa202aa036c0a7003a131c029802b017a02dc03680bb884a1f840a78a5b022a0a640ca40b7814e007401580bd011201b2053c1b5014d02ae0eb8000814f014c0d4801d098e00ac05e855113ca1f8452d8115087a0abc27d8023034604b42c183a11492029c45940938aa202244d4401d992e163c02989e5005600740648093196e02f40f681368127106c21c826908360de4608843901b619d422b83cf012602d200ecc970b1e014c4f28169003a02ac29b80bd0aa202ec0a285830d9e029c43c88f50e8a244c0ec88830726178c2ee860f0cba0dc405b83ee828b02f44f280ab074a02ee2a88583014e0512055c58f0aa227d405e802b00a6279405d81b50aa202ac4fa80cb026f160c2a886cf12a6244c47a89350c86))) (q (q (ReplayFast.packedGroup 6 0x112a02fc8d71261015649189b7107223c4149832104d500964bf89c713de00762568092800b015411b8059046a007412480050086029c0128a6c803b08dc02a805900be108c65b801d0992073c62a81f505e213ea02fc03d0c8e211408a88d106621b4a00ec0550d3214b40038237196e00740a9815b00be145c28e8525055201d401a86650895017e5368054803b11cc006842314da0edc1cd801d06be0bda02cc69913e9009609881530302009202ac699135100960a9812b147a0fda003c00d015600342ac823703fe001c4f2803308e60094036805500de15444fa802b00cd01562c785830aa22924367883111ea02240978084808b010c047809b0222021c4358035028e017c0ab850f081a2f640ba404383d2054c2e1402587f22eec02a854f196e005c021808c800f00342ac80b900d207fc01989e5004a0164191803d070a001c165804480b301644f280250b1e160c16880b5014901662c180b90771009603480b9046e009c04a4007884a00941a98211114a1f8422a8377000e1d42013c03d1312009c2a6815b00b20714369806b0622139418340b980d207fc2a889e5046a27d4053c4c708521f8452d8115037a0e041b44069801a01a40ff85590066163c2c185510d9e2924418891312660b4c5d1812f014d02d605c8932812b00cc04a40458dc20adc0228a1b07c101a600689e5084607fc2398237016a02f400b80c105ce06b40908c9708ba0e1408a815d00d10306211801d076d02f621181110206036205ac9e50372325a058c54d02b601643b8813b0151029e2a886230c9232d451840a5913a091c4ad40958aa2160c2c780c10645019e2a885830b1e0314489405180be0c1421e830f012a2834292822480930b7c028401d9076217a00bc017003a0e8201fc4350f89007605889e50b0602d400e803f017a154c2ac8cb7046e15444fa804901520e12024c0490b1e02740198209064602940338a6c814b24cc4ad8461036e0c04321864b0c9e182c24b85c7069900fe2c780bd0b0602d411b801d006615442ac80d102b60294191800d0d9e00fc0538a3081a3003400e80330aa20316367895b08c200fc0e640bd8b0602d42a8800d07d902ee16983ac816b02d405840398072017a05ac00d003a02ec01985510b0602d429684cd0b1e27d44d48423021a20c4024819707c101262a882cb059e012419140b5803a00cc2c1858f03fe02d205dc58f003a1334019858311de25840ed899d03fe20c2024c25d009226a205ac8791062249401f82d30e6d02c62c186a88153056c052c03d02f102860978aae80d300f406d405184ba0122027c065009e221427e40458b16163c0848ba3125d007e45183d702b620640bc80690141005e00b88a3192d005e2a889a90aa227d400b8427098a0bb200bcc9713ca007c0068423002e13140da828d00a1005e0068045003e224c211852b021a0b741d380170ab22b8a022c55113ea15444d48045003e0e2465b80ba808b160c022801f017a03942ae86810c62154462a858f11ea02a44994045803e154465b89a8803f15444fa81b5003d00fe0528878803f00340588551090e00fc058855107a202f4006801e807f02c400680bd008a00fc055c551090d00fe01f80aa808b02c40068551090e131400680b1017a011417e838d15a205c41ab830f04e90116022801f8aa22924367801f0f0502c6058855113ea131427b831704e902c62a889f51126325c00e852b0f86146c291851508d200bc5fb831d0036199419140ab8b0615442c5868d128a007c40b408d872e153c047844080a314ac4138482805f023c0d0401f80fe14044ef855c802f022c22e400f96fe1fd2003c00717410036028800d12ca0034007854d03be007c0ad822d015615dc046400d801e335c006820b001d00364fa800f005e003409489a8801b007c00b820b001902be26a80c4815b335c4d4407798d227d2028c01f0169003600f80b5003e034403b8051001901de66b801680e30e144fa400d81a2007c00b81df0a5e2f046228579026604fc4fa80af001a08c40388222801b007c00b8bc1188a034400689f5015e02b42bc8517016201dc11540b18a2e007c00b80d1001a2f042bc82a300ba034c0088363082602c422140d38a2e15e406e8101016302b44fa408d854606ec27b89f480ef305c0804071982e0b22006c01f002e335c00f80d1001a0146297801703be042c1cf8567178231142bc813302820dac238814c80630c04058400d8062007c00b802f01a20034038807700760cac0288bc1188a15dc2bc812d026627d408e80af01a6088420c814d182e0234075822a81a7229406a80d30c86196c3ba8a3080ef077c42e400d80e2007c00b802f006201dc01d82f3001a31141398ada81ab26fc4f3897906022b02068c01f002e335c0718031003e005c06a854f005e077c2978bc1188a15bc099814104e61c341b580d104661f1c06f8ad881c7007c00b805501a9037e1b386ce8083010401440d5803e005c63d801f002e00bc6228141178215dc01889f500e2035405689a881ab09cc179803b0a162b6201dc03b033901c600f8071002d015e09b805681a711f4647846113d9015e02b80f4806300c4017800e806300c403bc14100ed00c60a5801f016a00c2068c52f178231142b7836b058501c60ee80708063325c01884c713ca) (ReplayFast.packedGroup 6 0x109c52d8001002e025c323800f00420462007ca5b08aa15d42138001002e025c05b40078c8e1154005800110fa237c213807f10050006007800108aa15d41ec4001801e04b40058455084e191c52d800708e600ec5248001100a2604368899a800329243238a5b0016001c239803b001e04b422a84270032004400080bb0a0a142423e4001802619342f381fd03f600040ec88c88027323c4d740118c46189c32485e718b5001e5248647001e04b400584550836109c52d8011002a001c367807f100a0b344004007801e04b422a84270c8e116c082801308aa002c00a82cb06de003c213845b003625ec003866912fa130c4bf401b94b6191c22a841b0016005400d82cb06de003c213845b09a60b344cc80070c4e19545db8327067e266c4cf84650a72125200dc9a3130e0b344b9401588aa106c00a893b0b12274a00ac647001e1154213845b002a00664ae86ce802b04b42138105000e189c40e80139016004c0fe85e50b6e03ba009c001031d001e09681050b72179c0fe81fb000207640034011807620444e589ab072601fc1d686270bce07f40fd800103b22362007c00b08aa106c2ba864714b6134c0078c5911260bd424186a30cfa0042007c455084e116c0c68791001e29c408b400f88aa109c52d845b031a073c045800b0c8e0bcc00783870611004600d845f141a19944b78973013e25f2007c02d112621ec4bc883300760282005c455084e116c0c68791022e06343c881af0cf21b4a003c0ef0fd50016031804a800707bc000c00d0002135c0da8007000a335c2c18002800f135c00081b519ae00144a8858900070cdc4f540018006001c0568001046e01bc0058687024a09fc021808f0056005c00c802f098a0042003c003015a08dc0058007007a0e144c488d103a6036a003c0ad0016000c000800f098a001c13f805300f6013c0198583014a163c191893306022b7a007c001000a0e82005cc970001000e0558001846e00fc00780010016007a000c00f007e02b402084c5009a113c00084ff043e13dc03081cb05b2000c0648050800300fc02084c5089e003c0568cd7000232dc0948031005e0494008c08f0a5610b401a8015044e0ae4240400f807e08dc02084c5001e001c0088060801f00fc02084c5015a011466b852b00920e1403084ff076a13dc0148027001e29341c880130f9e00e400e82ab18dd00761f681c101ae00740128465086a0162009c0130061012601f8041008a02b466b800100f6292402f80010d9e013c02482b50fce0022024c44b07221c5c3a282cd089100c611b815f0061011601f80ad074a010611b8076807f001466b870c80271074009403180122844032827302f9004e06384cb05c206945c54011802214ac2a680cf083a056c2338363019201ca005c14302b6048c16b85d30269001e2a6836f02b60ef2002c0050a921d3a002c00b000e00340028013001e26a41f689f5003a087c0128393128601045248589025e1ef403e8031038a1e4a018c0b30175002e003800d000a00c44fa80131352250c020800f0052009c1f6801d0a7e11841c88a490b1204bc3de80f10dae01f430e872510a21e4c01c800b025100c6003800d000a27d400e815b0026003c0148391135208dc1f6853b0062009421a803f0072047c0408a490b121ef407883c10dad00fe00683ed086a14ec231839100b100c60ad854d0ace106c159803109be1384151825903ce047c0e9876f114e10442b882c900e500c620d854d17e2128442988a70591004e4d48cb7008a079c003800d000a00a44d484230a5a0fb402a802708c227d40868041003a136c01f800d07da136c211852d021a14ec524812f00621cd4024801300ad00c6256803080ab00140f38569046e15340ad844d0a4229b2022c9a9000a001c022800d0052009c23083ed003a136c02a803f807e009202ac00d003a27d41f684db08c2108c1cc8055097e29244048662808b08dc002804513e901665f781db149101564a18040808b056c2a682c5056501064178373103500e60b288ec8053222c3e682451261009e3ea8959048a226a012c88d0fa6091449d401d84261f5c122895e801f1f244918245110d00160568699000a11cc11b800f004e00a2007c041007200940f380ad0d3200140068007046e0074047804300da08bc04d8259010e10f408883cf0a0606c4007401d8d9e011400e80e910f500763678045003a20cc256884a808b2924022801d825e0072022c833107a02fc4254039807201064a18058807302b434c8005001a001c2398059082e00ec367827f14920db451882a70e89009611b8473000a02b401280270d3200a63438070804f003405880a9187a009c433402580721a64003804100b2009434c8005000e11cc36e803b004a00a40d480ad00da08dc00280670d32003452488f514620e4c4c8807f01fa1d12014c0070d32112c00380050072019c34c800d05a200a4524805f003a11840f983db123100e6012823700b213240e784f91312137c2708038804b1a640068a49046e001c00280ad00b2015434c847300ce00a41b68461025e0074047806d008a23d401d839308fa192c31283ad00fe249c066401d8052017c012801d0121011600680450055019e34c86ce80ab1a64006806f082e2924239803b00aa28c402f836d025e323c32586250ec2)) (q (ReplayFast.packedGroup 5 0x1b0c09786bf00021762008c00700261acc35c800d0d6a004435d80090d8206442e685cb0bc2196c13c84c10d2a119413280148023001c008800d0d69004600d842303e2001c35c805b0022005a00dc0070045005e2c986c28027004c0048007002e1d8c362873100361d5461383930c720c6c2dc810718621ac437c828704c6242463a401b84de005c3b580070d8a004c3b18423188e1d741ca831b020a211200bc26f002e16243914017802e199c31b801b184e101c2c48719196e1c7200dc0130b121c7a00bc009003a130c5954013802e004c00b801b0df2032c25887788037005c009801f002e1c4c14181f10012001c00d805b0561008e35e80070b2a1ae200fc017000e1b1462a80170eaa008c2fb85b71862007a011c0171856007e00686f8802f005c00ec5890e51005e00b84b1003a007c012826f004500963888c4f0e55008e0118c4f0e46032c37340238dca032c0a8401f803a005c61585890e0d00762fa865f09861c9c5158008802f16241418009000e006c258872b0eae106c00b4007800e002639785890ef9001e003800880331654355401784de1c8a004c26f0011004e137876a80131c8c2c4876a800f00241458007001a0062003c5690ace09c400389ff003a2802003c2711486159c2b4804717b6004c003818b0b8201741b2401384e22f3c5038a33077e071c51b4009801209c45ef89ff14662f6c0e38c6e8013003402d8009145616141428727084e14a422e8455022603dc0798aa1154a008c0e18aa7153e124c55188a5027a0f52008c45d01460042004c7e114b6044c009805b003e005c3f08113084e09fc52d8a2b0e4e14a42c2879501ee03cc012837d15420024011807d154e1d5426c8752803f1f840898a5b0a521b9c376858501ee03cc55080230b262fc437b4017802e1b9c37686e90b0a0a1437280270dd600dc00f4027804e1bcc5158727036e190c2f88cd716f61b8a013c001003f164c37b4017803229c414280170abe0a1423a801e802f005c37385890df1005e012800300fa005c38385890e25009634f86970d3a30ac2fa80fb0dbe30cc010c6ad00021aba00fc7190d4a1d243848c2b0be617ac0618cd70dfd00765208bc680370384138401980b6161200bc127185500562b187268027131c155400589fe13dc2b28a2b02e202bc0024011800a0b1a007c09d01310006007841b00021172007c00f00261314008401385fa10f4184401186ba0aaa007c4c5000a13da000c00d0fe2000426280a280070274204800d0005002e3c785890f31001e13b81b2800b0034000c00b000e116c52d8455084e000400b80050011002e22a85750016) (q (ReplayFast.packedGroup 3 0x1c03c80ec800729c4004400180260004001800d0d8d000e000801300121d1c0008013000e0024083807901ce16cc2f0823b19ae1b22000c00914e2000400c8001001a1b2c00381070002002403c80e70b66178411d859519ae1c02000c009000a00042c98003001629c4010400b8dbe173c0e4400399ae29c434d4001800a001c0048107000601e42c9819301ce16cc2f0823b0016335c00087028017335c38240058012335c00686ed00121b8c538800b0b261bdc000855f0de61bbc00280830dd20f9c5158727095a003a003c00700221adc66b80088023001c00686b50d72004c3598011002a27e42be4015837e) (ReplayFast.packedGroup 1 0x2163c00085830e61000600080030d3e00343738007001200142d985e10476335c37d40058002000c34f800d0dce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18600 : (runProg 6 (evenMask 217) (s18600,get4 s18600 0) p18600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h5 h8 h23 h64 h74 h79 h84 h96 h104 h108 h116 h117 h127
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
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
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u9 := (R u5 (R u1 Z12 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u7 := Z300
  have u71 := Z301
  have u3 := (R u7 (R u5 Z307 5) 7)
  have u15 := (R u7 (R u5 Z308 5) 7)
  have u39 := (R u7 (R u5 Z310 5) 7)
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
  have u6 := (R u7 (R u5 (R u1 Z195 1) 5) 7)
  have u13 := (R u7 (R u5 (R u1 Z205 1) 5) 7)
  have u21 := (R u7 (R u5 (R u1 Z206 1) 5) 7)
  have u37 := (R u7 (R u5 (R u1 Z207 1) 5) 7)
  have good : Claims4 f s18600 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5000,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1337 u74 74),(R (R Z6080 u6 6) u37 37),(R Z1337 u74 74),(R Z1337 u74 74)⟩,(R (R (R Z2318 u13 13) u46 46) u61 61),Z3642⟩,⟨⟨Z493,Z5371,Z493,Z493⟩,⟨(R u126 Z1533 126),(R (R Z6886 u6 6) u74 74),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R Z2607 u116 116),Z3859⟩,⟨⟨(R Z703 u74 74),(R Z5596 u96 96),(R Z703 u74 74),(R Z703 u74 74)⟩,⟨Z1773,(R (R Z7133 u74 74) u108 108),Z1773,Z1773⟩,(R u57 Z2940 57),(R u5 Z4343 5)⟩,⟨⟨Z1054,Z5715,Z1054,Z1054⟩,(R u71 Z2018 71),Z3231,(R Z4738 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5236 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1377,(R Z6328 u37 37),Z1377,Z1377⟩,(R u126 Z2384 126),Z3710⟩,⟨⟨Z548,Z5415,Z548,Z548⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z6920 u6 6) u13 13) u21 21),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,(R Z2661 u116 116),Z4002⟩,⟨⟨(R u65 Z847 65),(R Z5614 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1817,(R (R Z7336 u13 13) u21 21),Z1817,Z1817⟩,(R u121 Z2961 121),(R Z4442 u96 96)⟩,⟨⟨Z1118,(R Z5760 u127 127),Z1118,Z1118⟩,(R u121 Z2123 121),Z3353,Z4804⟩⟩,⟨⟨⟨Z288,Z5289,Z288,Z288⟩,⟨Z1401,(R Z6580 u37 37),Z1401,Z1401⟩,(R (R Z2451 u79 79) u127 127),Z3763⟩,⟨⟨Z566,Z5452,Z566,Z566⟩,⟨(R u65 Z1698 65),(R (R Z6975 u6 6) u21 21),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R (R Z2744 u21 21) u37 37) u54 54) u61 61),(R (R u5 Z4107 5) u117 117)⟩,⟨⟨(R u84 Z905 84),(R Z5633 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1833,(R (R Z7637 u21 21) u37 37),Z1833,Z1833⟩,(R u57 Z3033 57),(R u5 Z4531 5)⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5806 u127 127),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,Z2212,Z3498,Z4847⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5338,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1435 84),Z6839,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u57 Z2509 57),Z3803⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5505 u117 117) u127 127),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1750,(R (R (R Z7022 u6 6) u37 37) u104 104),Z1750,Z1750⟩,Z2858,(R (R u5 Z4251 5) u127 127)⟩,⟨⟨(R u84 Z997 84),(R (R (R Z5649 u96 96) u117 117) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1919 u69 69),(R Z7798 u104 104),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R Z3119 u116 116) u128 128),(R u5 Z4639 5)⟩,⟨⟨(R u121 Z1268 121),Z5850,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2247,Z3566,(R Z4939 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5015,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1341,Z6208,Z1341,Z1341⟩,Z2326,Z3651⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R Z5381 u127 127),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨(R u126 Z1545 126),(R (R Z6890 u6 6) u74 74),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2612 u116 116),Z3864⟩,⟨⟨Z777,(R Z5601 u96 96),Z777,Z777⟩,⟨(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z7198 u108 108),(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R (R Z1791 u3 3) u33 33) u39 39)⟩,(R u57 Z2947 57),(R u5 Z4383 5)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5731 u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u71 Z2023 71),(R u64 (R u62 Z3268 62) 64),Z4782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5240 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1385,Z6424,Z1385,Z1385⟩,(R u126 Z2391 126),Z3716⟩,⟨⟨Z552,(R Z5431 u96 96),Z552,Z552⟩,⟨Z1611,(R (R Z6940 u6 6) u37 37),Z1611,Z1611⟩,Z2665,Z4022⟩,⟨⟨(R u65 Z856 65),(R Z5618 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,(R (R Z7428 u21 21) u37 37),Z1821,Z1821⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R u5 Z4455 5) u96 96) u117 117)⟩,⟨⟨(R u71 Z1158 71),(R Z5773 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2157 u46 46) u58 58),Z3422,Z4824⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z5302 u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1410,(R (R Z6719 u6 6) u21 21),Z1410,Z1410⟩,(R u64 Z2462 64),Z3780⟩,⟨⟨(R Z593 u74 74),Z5471,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u65 Z1704 65),(R (R Z6979 u6 6) u21 21),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2813 126),(R u5 Z4195 5)⟩,⟨⟨Z917,(R (R Z5637 u96 96) u127 127),Z917,Z917⟩,⟨Z1837,(R (R Z7661 u21 21) u37 37),Z1837,Z1837⟩,(R u121 Z3048 121),(R u5 Z4555 5)⟩,⟨⟨Z1212,(R Z5822 u127 127),Z1212,Z1212⟩,Z2233,Z3506,Z4866⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z5343 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1447,(R Z6859 u108 108),Z1447,Z1447⟩,(R u121 Z2541 121),Z3809⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),(R (R Z5517 u96 96) u117 117),(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z675 u13 13) u30 30) u46 46)⟩,⟨Z1754,(R (R Z7026 u6 6) u37 37),Z1754,Z1754⟩,Z2878,(R u5 Z4267 5)⟩,⟨⟨(R u84 Z1004 84),Z5661,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z7810 u104 104) u116 116),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u126 (R u121 Z3157 121) 126),(R u5 Z4663 5)⟩,⟨⟨(R u121 Z1276 121),(R (R Z5859 u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2252,Z3572,(R Z4953 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5045,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1358,(R Z6252 u13 13),Z1358,Z1358⟩,Z2339,Z3677⟩,⟨⟨Z535,Z5397,Z535,Z535⟩,⟨Z1554,(R (R Z6894 u6 6) u74 74),Z1554,Z1554⟩,Z2623,(R u5 Z3947 5)⟩,⟨⟨Z797,(R Z5606 u96 96),Z797,Z797⟩,⟨Z1797,(R Z7261 u108 108),Z1797,Z1797⟩,(R u121 Z2953 121),(R u5 Z4411 5)⟩,⟨⟨(R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54),(R Z5737 u127 127),(R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54),(R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54)⟩,(R u57 Z2086 57),(R u64 (R u62 Z3278 62) 64),Z4787⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R Z5246 u96 96) u127 127),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,⟨Z1391,(R Z6468 u21 21),Z1391,Z1391⟩,Z2402,Z3735⟩,⟨⟨Z556,(R Z5435 u96 96),Z556,Z556⟩,⟨(R u64 Z1616 64),(R Z6952 u6 6),(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z2678,(R (R u5 Z4047 5) u127 127)⟩,⟨⟨(R u84 Z891 84),(R Z5623 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1825,(R Z7509 u21 21),Z1825,Z1825⟩,(R u57 Z3019 57),(R (R (R u5 Z4467 5) u96 96) u127 127)⟩,⟨⟨(R u71 Z1167 71),(R (R Z5785 u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2183 u108 108),Z3451,(R Z4829 u96 96)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5311 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1420 u20 20),(R (R Z6744 u74 74) u108 108),(R Z1420 u20 20),(R Z1420 u20 20)⟩,Z2472,Z3786⟩,⟨⟨(R Z597 u108 108),Z5485,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1726,(R (R Z6999 u6 6) u116 116),Z1726,Z1726⟩,(R Z2821 u117 117),(R u5 Z4211 5)⟩,⟨⟨(R (R (R Z943 u3 3) u17 17) u23 23),(R Z5641 u96 96),(R (R (R Z943 u3 3) u17 17) u23 23),(R (R (R Z943 u3 3) u17 17) u23 23)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R Z7675 u21 21) u37 37),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,Z3071,(R (R u5 Z4575 5) u117 117)⟩,⟨⟨Z1224,(R Z5836 u127 127),Z1224,Z1224⟩,(R Z2238 u108 108),Z3533,Z4880⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z5347 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61),Z6866,(R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61),(R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61)⟩,(R Z2556 u117 117),Z3823⟩,⟨⟨Z680,Z5549,Z680,Z680⟩,⟨Z1758,(R (R Z7049 u74 74) u108 108),Z1758,Z1758⟩,(R u64 Z2895 64),(R u5 Z4283 5)⟩,⟨⟨(R u84 Z1013 84),(R Z5679 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R (R Z1949 u6 6) u37 37) u46 46) u54 54),(R Z7827 u108 108),(R (R (R (R Z1949 u6 6) u37 37) u46 46) u54 54),(R (R (R (R Z1949 u6 6) u37 37) u46 46) u54 54)⟩,(R u126 Z3204 126),(R (R u5 Z4691 5) u127 127)⟩,⟨⟨Z1288,(R (R Z5870 u117 117) u127 127),Z1288,Z1288⟩,Z2256,Z3589,(R Z4980 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z5056 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1370,(R (R Z6272 u13 13) u37 37),Z1370,Z1370⟩,Z2346,Z3694⟩,⟨⟨(R Z544 u79 79),(R Z5407 u127 127),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1574 u15 15) u23 23),(R (R Z6898 u6 6) u74 74),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,Z2655,Z3990⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5610 u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1813,(R (R Z7295 u13 13) u21 21),Z1813,Z1813⟩,(R u121 Z2957 121),(R (R u5 Z4431 5) u96 96)⟩,⟨⟨Z1106,Z5745,Z1106,Z1106⟩,(R u121 Z2115 121),Z3326,(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5275,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1395,(R Z6492 u21 21),Z1395,Z1395⟩,Z2428,Z3741⟩,⟨⟨Z562,(R (R Z5439 u96 96) u117 117),Z562,Z562⟩,⟨(R u65 Z1689 65),(R (R Z6965 u6 6) u37 37),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2691 u20 20),(R (R u5 Z4071 5) u96 96)⟩,⟨⟨(R u84 Z901 84),(R Z5629 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1829,(R Z7544 u116 116),Z1829,Z1829⟩,(R u57 Z3029 57),(R u5 Z4487 5)⟩,⟨⟨(R u71 Z1174 71),Z5793,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2189,Z3458,(R (R Z4834 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5320,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1428 84),Z6761,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R Z2504 u104 104) u128 128),Z3795⟩,⟨⟨Z635,Z5497,Z635,Z635⟩,⟨Z1743,(R (R Z7010 u6 6) u37 37),Z1743,Z1743⟩,Z2830,(R u5 Z4227 5)⟩,⟨⟨(R u84 Z950 84),(R Z5645 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z7763 u108 108),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,(R u64 Z3090 64),(R u5 Z4595 5)⟩,⟨⟨(R u57 Z1239 57),Z5841,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2243,Z3550,(R (R Z4900 u117 117) u127 127)⟩⟩,⟨⟨⟨Z452,(R (R Z5351 u96 96) u127 127),Z452,Z452⟩,⟨Z1495,(R Z6878 u108 108),Z1495,Z1495⟩,(R (R Z2581 u54 54) u58 58),Z3837⟩,⟨⟨(R Z699 u74 74),(R Z5588 u96 96),(R Z699 u74 74),(R Z699 u74 74)⟩,⟨Z1762,(R (R Z7090 u74 74) u104 104),Z1762,Z1762⟩,(R (R Z2926 u116 116) u128 128),(R (R u5 Z4311 5) u127 127)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5696,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R Z1973 u104 104),(R u126 Z3209 126),(R (R u5 Z4727 5) u127 127)⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R Z6008 u37 37),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2260,Z3596,(R (R Z4987 u96 96) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5001 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1338 u74 74),(R Z6144 u74 74),(R Z1338 u74 74),(R Z1338 u74 74)⟩,(R (R (R (R Z2319 u13 13) u37 37) u46 46) u61 61),Z3645⟩,⟨⟨Z503,(R Z5372 u127 127),Z503,Z503⟩,⟨(R u126 Z1535 126),(R (R Z6887 u6 6) u74 74),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2608 u116 116),Z3861⟩,⟨⟨(R Z704 u74 74),(R (R Z5597 u96 96) u127 127),(R Z704 u74 74),(R Z704 u74 74)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z7137 u74 74),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩,(R u57 Z2941 57),(R u5 Z4347 5)⟩,⟨⟨(R Z1070 u69 69),Z5718,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u71 Z2019 71),(R u64 (R u62 Z3265 62) 64),Z4745⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5237 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1378,(R Z6386 u108 108),Z1378,Z1378⟩,(R u126 Z2386 126),Z3712⟩,⟨⟨Z549,(R Z5416 u127 127),Z549,Z549⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z6925 u6 6) u13 13),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,(R Z2662 u116 116),Z4010⟩,⟨⟨(R u65 Z849 65),(R Z5615 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R (R (R Z7337 u13 13) u21 21) u37 37),Z1818,Z1818⟩,(R u121 Z2962 121),(R (R u5 Z4443 5) u96 96)⟩,⟨⟨Z1124,Z5766,Z1124,Z1124⟩,(R u121 Z2125 121),Z3355,Z4810⟩⟩,⟨⟨⟨Z289,(R Z5291 u127 127),Z289,Z289⟩,⟨Z1404,(R Z6648 u116 116),Z1404,Z1404⟩,(R (R Z2452 u79 79) u127 127),Z3775⟩,⟨⟨Z578,Z5457,Z578,Z578⟩,⟨(R u65 Z1700 65),(R (R (R Z6976 u6 6) u21 21) u37 37),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2745 u21 21) u37 37) u61 61),(R u5 Z4111 5)⟩,⟨⟨(R u84 Z906 84),(R (R Z5634 u96 96) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1834,(R Z7643 u21 21),Z1834,Z1834⟩,(R u57 Z3034 57),(R (R u5 Z4539 5) u117 117)⟩,⟨⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5810 u127 127),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,Z2213,Z3501,(R Z4848 u127 127)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z5340 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1436,(R Z6844 u108 108),Z1436,Z1436⟩,(R u57 Z2512 57),Z3805⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5506,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1751,(R (R (R Z7023 u6 6) u37 37) u108 108),Z1751,Z1751⟩,(R Z2874 u117 117),(R u5 Z4255 5)⟩,⟨⟨(R u84 Z999 84),(R Z5650 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7799 u108 108),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R (R Z3121 u108 108) u116 116),(R (R u5 Z4647 5) u127 127)⟩,⟨⟨(R u121 Z1270 121),(R Z5851 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2249,Z3568,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5019,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1346,(R Z6212 u37 37),Z1346,Z1346⟩,Z2330,Z3658⟩,⟨⟨(R (R (R Z519 u3 3) u9 9) u15 15),Z5388,(R (R (R Z519 u3 3) u9 9) u15 15),(R (R (R Z519 u3 3) u9 9) u15 15)⟩,⟨(R u126 Z1546 126),(R (R Z6891 u6 6) u74 74),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2613,Z3866⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R Z5602 u96 96),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨Z1793,Z7248,Z1793,Z1793⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R u5 Z4395 5)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z5732,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R (R Z2055 u8 8) u39 39),(R u64 (R u62 Z3275 62) 64),Z4784⟩⟩,⟨⟨⟨Z141,(R Z5241 u96 96),Z141,Z141⟩,⟨Z1388,(R Z6428 u37 37),Z1388,Z1388⟩,(R u126 Z2393 126),Z3718⟩,⟨⟨Z553,(R Z5432 u96 96),Z553,Z553⟩,⟨Z1612,(R (R Z6947 u6 6) u21 21),Z1612,Z1612⟩,Z2668,(R u5 Z4023 5)⟩,⟨⟨Z859,(R Z5619 u96 96),Z859,Z859⟩,⟨Z1822,(R Z7483 u108 108),Z1822,Z1822⟩,(R u126 (R u121 Z2996 121) 126),(R (R u5 Z4459 5) u96 96)⟩,⟨⟨(R u71 Z1161 71),Z5777,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2159 u46 46) u58 58),Z3425,(R Z4826 u96 96)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5305,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1413,(R (R Z6725 u6 6) u37 37),Z1413,Z1413⟩,Z2463,Z3782⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z5476,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1712,(R (R (R Z6980 u6 6) u21 21) u116 116),Z1712,Z1712⟩,(R u126 Z2815 126),(R u5 Z4199 5)⟩,⟨⟨(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),(R Z5638 u96 96),(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23)⟩,⟨Z1838,(R Z7666 u21 21),Z1838,Z1838⟩,(R u121 Z3058 121),Z4562⟩,⟨⟨(R u84 Z1215 84),Z5826,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2235,Z3527,(R Z4867 u127 127)⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z5344 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),(R Z6861 u116 116),(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,(R u121 Z2542 121),Z3818⟩,⟨⟨(R (R (R (R Z676 u6 6) u13 13) u30 30) u46 46),(R Z5518 u96 96),(R (R (R (R Z676 u6 6) u13 13) u30 30) u46 46),(R (R (R (R Z676 u6 6) u13 13) u30 30) u46 46)⟩,⟨Z1755,(R (R Z7028 u6 6) u104 104),Z1755,Z1755⟩,Z2884,(R u5 Z4271 5)⟩,⟨⟨(R u84 Z1007 84),Z5670,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1924,(R (R Z7813 u108 108) u116 116),Z1924,Z1924⟩,(R u126 Z3197 126),(R (R u5 Z4671 5) u127 127)⟩,⟨⟨(R u121 Z1277 121),(R Z5862 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2253,Z3575,Z4964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5046 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1363,(R Z6260 u13 13),Z1363,Z1363⟩,Z2342,Z3679⟩,⟨⟨(R Z540 u79 79),Z5398,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1557,(R (R (R Z6895 u6 6) u37 37) u74 74),Z1557,Z1557⟩,Z2632,(R (R u5 Z3971 5) u127 127)⟩,⟨⟨Z799,(R (R Z5607 u96 96) u127 127),Z799,Z799⟩,⟨Z1799,(R Z7284 u104 104),Z1799,Z1799⟩,(R u121 Z2954 121),(R (R u5 Z4419 5) u127 127)⟩,⟨⟨(R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54),(R Z5739 u117 117),(R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54),(R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54)⟩,(R u57 Z2089 57),(R u64 (R u62 Z3279 62) 64),Z4788⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),Z5256,(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1392,(R (R Z6472 u21 21) u37 37),Z1392,Z1392⟩,Z2407,Z3737⟩,⟨⟨Z557,(R Z5436 u96 96),Z557,Z557⟩,⟨Z1623,(R (R Z6953 u6 6) u37 37),Z1623,Z1623⟩,Z2680,(R u5 Z4055 5)⟩,⟨⟨(R u84 Z892 84),(R (R Z5624 u96 96) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1826,Z7539,Z1826,Z1826⟩,(R u57 Z3020 57),Z4474⟩,⟨⟨(R u71 Z1169 71),Z5786,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2185 u74 74) u108 108),Z3454,(R Z4831 u96 96)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5312 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1422 84),Z6754,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u64 Z2474 64),Z3789⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z5488,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1729,(R Z7001 u6 6),Z1729,Z1729⟩,Z2825,(R u5 Z4215 5)⟩,⟨⟨(R u84 Z945 84),(R (R Z5642 u96 96) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R (R Z7676 u21 21) u37 37) u116 116),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u64 Z3078 64),(R u5 Z4579 5)⟩,⟨⟨(R u84 Z1227 84),(R Z5837 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R Z2239 u108 108),Z3534,Z4881⟩⟩,⟨⟨⟨(R u65 Z428 65),(R (R Z5348 u96 96) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1476,(R Z6867 u116 116),Z1476,Z1476⟩,Z2560,Z3830⟩,⟨⟨Z681,(R Z5571 u127 127),Z681,Z681⟩,⟨Z1759,(R (R Z7078 u74 74) u108 108),Z1759,Z1759⟩,Z2897,(R u5 Z4291 5)⟩,⟨⟨(R u84 Z1017 84),Z5685,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1959,(R (R Z7828 u108 108) u116 116),Z1959,Z1959⟩,(R u126 Z3205 126),(R u5 Z4699 5)⟩,⟨⟨Z1290,(R (R Z5871 u117 117) u127 127),Z1290,Z1290⟩,Z2257,Z3593,(R Z4982 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5206,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1373,(R Z6284 u13 13),Z1373,Z1373⟩,(R u126 Z2377 126),Z3696⟩,⟨⟨(R Z545 u79 79),Z5410,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1576 u15 15),(R (R (R Z6899 u6 6) u74 74) u116 116),(R Z1576 u15 15),(R Z1576 u15 15)⟩,Z2658,(R u5 Z3991 5)⟩,⟨⟨(R u65 Z840 65),(R Z5611 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R (R Z7308 u13 13) u21 21),Z1814,Z1814⟩,(R u121 Z2958 121),(R Z4434 u96 96)⟩,⟨⟨Z1108,(R Z5748 u117 117),Z1108,Z1108⟩,(R u121 Z2117 121),Z3337,(R Z4800 u96 96)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5276 u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1397,(R Z6512 u37 37),Z1397,Z1397⟩,Z2429,Z3750⟩,⟨⟨Z563,(R Z5440 u96 96),Z563,Z563⟩,⟨(R u65 Z1692 65),(R (R Z6972 u6 6) u21 21),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2692 u20 20),(R u5 Z4083 5)⟩,⟨⟨(R u84 Z902 84),(R Z5630 u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1830,Z7545,Z1830,Z1830⟩,(R u57 Z3030 57),(R u5 Z4491 5)⟩,⟨⟨(R u71 Z1175 71),(R Z5795 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2194,Z3471,(R Z4835 u96 96)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5324,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1429 84),(R (R Z6767 u13 13) u21 21),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),Z3799⟩,⟨⟨Z644,(R Z5498 u127 127),Z644,Z644⟩,⟨Z1744,(R (R Z7012 u6 6) u108 108),Z1744,Z1744⟩,Z2836,(R (R u5 Z4239 5) u117 117)⟩,⟨⟨(R u84 Z952 84),(R (R Z5646 u96 96) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1898,(R (R Z7764 u108 108) u116 116),Z1898,Z1898⟩,Z3091,(R (R u5 Z4607 5) u117 117)⟩,⟨⟨(R u57 Z1242 57),(R Z5842 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2244,Z3551,(R Z4903 u127 127)⟩⟩,⟨⟨⟨Z453,Z5361,Z453,Z453⟩,⟨Z1496,(R (R Z6879 u108 108) u116 116),Z1496,Z1496⟩,(R (R Z2582 u54 54) u58 58),Z3840⟩,⟨⟨(R Z700 u74 74),(R Z5589 u96 96),(R Z700 u74 74),(R Z700 u74 74)⟩,⟨Z1763,(R (R Z7091 u74 74) u108 108),Z1763,Z1763⟩,(R (R Z2928 u104 104) u128 128),(R (R u5 Z4319 5) u96 96)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5700,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R Z1974 u104 104),(R (R u126 Z3210 126) u128 128),(R Z4730 u127 127)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R (R Z6030 u6 6) u74 74),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2262,Z3606,(R Z4988 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5010,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1339 u74 74),(R (R Z6148 u37 37) u74 74),(R Z1339 u74 74),(R Z1339 u74 74)⟩,(R (R (R (R Z2320 u13 13) u37 37) u46 46) u61 61),Z3647⟩,⟨⟨(R (R (R Z514 u3 3) u9 9) u15 15),Z5376,(R (R (R Z514 u3 3) u9 9) u15 15),(R (R (R Z514 u3 3) u9 9) u15 15)⟩,⟨(R u126 Z1536 126),(R (R Z6888 u6 6) u74 74),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2610 u116 116),Z3862⟩,⟨⟨Z758,(R Z5599 u96 96),Z758,Z758⟩,⟨(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z7145 u74 74),(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R (R Z1788 u3 3) u33 33) u39 39)⟩,(R u57 Z2945 57),(R u5 Z4359 5)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z5724 u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u71 Z2021 71),(R u64 (R u62 Z3266 62) 64),Z4749⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5238 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1381,Z6390,Z1381,Z1381⟩,(R u126 Z2388 126),Z3713⟩,⟨⟨Z550,(R Z5417 u127 127),Z550,Z550⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z6926 u6 6) u13 13) u37 37),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,(R Z2663 u116 116),(R u5 Z4011 5)⟩,⟨⟨(R u65 Z851 65),(R (R Z5616 u96 96) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,(R (R (R Z7338 u13 13) u21 21) u104 104),Z1819,Z1819⟩,(R u121 Z2963 121),(R (R u5 Z4447 5) u96 96)⟩,⟨⟨Z1126,(R Z5767 u127 127),Z1126,Z1126⟩,(R u121 Z2126 121),Z3357,Z4811⟩⟩,⟨⟨⟨Z291,Z5296,Z291,Z291⟩,⟨Z1406,(R (R Z6684 u104 104) u116 116),Z1406,Z1406⟩,(R (R Z2453 u79 79) u127 127),Z3776⟩,⟨⟨Z580,(R Z5463 u127 127),Z580,Z580⟩,⟨(R u65 Z1701 65),(R (R (R Z6977 u6 6) u21 21) u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2809 126),(R (R u5 Z4119 5) u127 127)⟩,⟨⟨Z910,(R Z5635 u96 96),Z910,Z910⟩,⟨Z1835,(R (R Z7648 u21 21) u108 108),Z1835,Z1835⟩,(R u121 Z3046 121),(R u5 Z4543 5)⟩,⟨⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R Z5813 u117 117) u127 127),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,Z2226,Z3503,Z4857⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5341 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1440 84),(R Z6852 u108 108),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u57 Z2518 57),Z3806⟩,⟨⟨Z652,(R Z5508 u127 127),Z652,Z652⟩,⟨Z1752,(R (R Z7024 u6 6) u37 37),Z1752,Z1752⟩,(R (R Z2875 u117 117) u127 127),(R u5 Z4259 5)⟩,⟨⟨(R u84 Z1001 84),(R (R Z5651 u96 96) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z7801 u116 116),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R (R (R Z3123 u108 108) u116 116) u128 128),(R u5 Z4651 5)⟩,⟨⟨(R u121 Z1271 121),(R Z5852 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2250,Z3569,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5028 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1347,(R Z6244 u13 13),Z1347,Z1347⟩,Z2334,Z3671⟩,⟨⟨Z522,Z5395,Z522,Z522⟩,⟨(R Z1547 u96 96),(R (R Z6892 u6 6) u74 74),(R Z1547 u96 96),(R Z1547 u96 96)⟩,Z2619,Z3875⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R (R Z5604 u96 96) u117 117),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1794,(R Z7253 u108 108),Z1794,Z1794⟩,(R u121 Z2951 121),(R u5 Z4399 5)⟩,⟨⟨Z1076,(R Z5734 u117 117),Z1076,Z1076⟩,(R Z2056 u8 8),(R u64 (R u62 Z3276 62) 64),Z4785⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R Z5244 u96 96),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,⟨Z1389,(R Z6452 u21 21),Z1389,Z1389⟩,(R u126 Z2394 126),Z3719⟩,⟨⟨Z554,(R Z5433 u96 96),Z554,Z554⟩,⟨Z1614,(R Z6950 u6 6),Z1614,Z1614⟩,Z2669,(R u5 Z4027 5)⟩,⟨⟨Z864,(R (R Z5621 u96 96) u117 117),Z864,Z864⟩,⟨Z1823,(R (R Z7506 u21 21) u37 37),Z1823,Z1823⟩,(R u126 (R u121 Z2997 121) 126),(R Z4462 u96 96)⟩,⟨⟨(R u71 Z1163 71),(R Z5778 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2161 u46 46) u58 58),Z3427,(R Z4827 u96 96)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z5308 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1415 u20 20),(R Z6731 u74 74),(R Z1415 u20 20),(R Z1415 u20 20)⟩,(R u64 Z2464 64),Z3783⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z5479,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨Z1723,(R (R Z6981 u6 6) u21 21),Z1723,Z1723⟩,(R u126 Z2816 126),(R (R u5 Z4203 5) u96 96)⟩,⟨⟨(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23),(R (R Z5639 u96 96) u117 117),(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23),(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23)⟩,⟨Z1842,(R (R (R Z7673 u21 21) u37 37) u104 104),Z1842,Z1842⟩,(R u121 Z3059 121),(R u5 Z4563 5)⟩,⟨⟨(R u84 Z1220 84),(R Z5833 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2236 u108 108),Z3530,Z4874⟩⟩,⟨⟨⟨(R Z386 u104 104),(R Z5345 u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u61 61),(R Z6864 u104 104),(R (R (R Z1470 u13 13) u30 30) u61 61),(R (R (R Z1470 u13 13) u30 30) u61 61)⟩,(R u121 Z2547 121),Z3821⟩,⟨⟨(R (R (R (R Z677 u6 6) u13 13) u30 30) u46 46),(R Z5519 u96 96),(R (R (R (R Z677 u6 6) u13 13) u30 30) u46 46),(R (R (R (R Z677 u6 6) u13 13) u30 30) u46 46)⟩,⟨Z1756,(R (R (R Z7032 u6 6) u108 108) u116 116),Z1756,Z1756⟩,Z2885,(R u5 Z4275 5)⟩,⟨⟨(R u84 Z1008 84),(R Z5671 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1945 u37 37) u46 46) u54 54),(R (R Z7823 u104 104) u108 108),(R (R (R Z1945 u37 37) u46 46) u54 54),(R (R (R Z1945 u37 37) u46 46) u54 54)⟩,(R u126 Z3198 126),(R (R u5 Z4679 5) u117 117)⟩,⟨⟨(R u121 Z1279 121),(R Z5864 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2254,Z3583,(R Z4965 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z5053 u117 117) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1364,(R Z6264 u13 13),Z1364,Z1364⟩,Z2344,Z3689⟩,⟨⟨(R Z541 u79 79),Z5401,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1560,(R (R (R Z6896 u6 6) u74 74) u104 104),Z1560,Z1560⟩,Z2634,(R u5 Z3975 5)⟩,⟨⟨Z802,(R Z5608 u96 96),Z802,Z802⟩,⟨Z1805,(R Z7287 u108 108),Z1805,Z1805⟩,(R u121 Z2955 121),(R Z4422 u96 96)⟩,⟨⟨(R (R (R Z1102 u6 6) u30 30) u54 54),Z5741,(R (R (R Z1102 u6 6) u30 30) u54 54),(R (R (R Z1102 u6 6) u30 30) u54 54)⟩,(R u57 Z2095 57),(R u64 (R u62 Z3280 62) 64),Z4793⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5261,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1393,(R (R Z6476 u21 21) u104 104),Z1393,Z1393⟩,Z2413,Z3738⟩,⟨⟨Z560,(R Z5437 u96 96),Z560,Z560⟩,⟨(R u64 Z1625 64),(R (R Z6955 u6 6) u108 108),(R u64 Z1625 64),(R u64 Z1625 64)⟩,(R Z2689 u20 20),(R u5 Z4059 5)⟩,⟨⟨(R u84 Z894 84),(R Z5625 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1827,(R Z7541 u104 104),Z1827,Z1827⟩,(R u57 Z3021 57),Z4478⟩,⟨⟨(R u71 Z1171 71),(R Z5787 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2187 u74 74),Z3455,(R Z4832 u96 96)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5314 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1423,Z6755,Z1423,Z1423⟩,(R (R (R Z2501 u104 104) u108 108) u128 128),Z3792⟩,⟨⟨Z631,Z5492,Z631,Z631⟩,⟨Z1740,(R (R Z7003 u6 6) u37 37),Z1740,Z1740⟩,Z2826,(R u5 Z4219 5)⟩,⟨⟨(R u84 Z947 84),(R (R Z5643 u96 96) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7737 u108 108),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u64 Z3088 64),(R (R u5 Z4587 5) u127 127)⟩,⟨⟨(R Z1232 u96 96),Z5838,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2240 u108 108),Z3545,Z4896⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5349 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1479,(R (R Z6874 u104 104) u108 108),Z1479,Z1479⟩,Z2563,Z3833⟩,⟨⟨Z692,(R Z5585 u127 127),Z692,Z692⟩,⟨Z1760,(R Z7086 u74 74),Z1760,Z1760⟩,Z2908,(R (R u5 Z4299 5) u117 117)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5691,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1971 u104 104),(R (R (R Z7844 u104 104) u108 108) u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 Z3207 126),(R (R u5 Z4707 5) u127 127)⟩,⟨⟨Z1302,(R Z5872 u127 127),Z1302,Z1302⟩,Z2258,Z3594,(R Z4984 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z5209 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1375,(R Z6292 u13 13),Z1375,Z1375⟩,(R u126 Z2380 126),Z3707⟩,⟨⟨Z546,(R Z5411 u127 127),Z546,Z546⟩,⟨(R (R Z1577 u15 15) u23 23),(R (R Z6900 u6 6) u74 74),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,Z2659,(R u5 Z3995 5)⟩,⟨⟨(R u65 Z843 65),(R Z5612 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,(R (R Z7332 u13 13) u21 21),Z1815,Z1815⟩,(R u121 Z2959 121),(R (R u5 Z4435 5) u96 96)⟩,⟨⟨Z1112,(R (R Z5749 u117 117) u127 127),Z1112,Z1112⟩,(R u121 Z2119 121),Z3341,Z4801⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5283,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1398,Z6532,Z1398,Z1398⟩,Z2432,Z3754⟩,⟨⟨Z564,(R Z5441 u96 96),Z564,Z564⟩,⟨(R u65 Z1694 65),(R (R Z6973 u6 6) u21 21),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2740 u37 37) u54 54) u61 61),(R u5 Z4095 5)⟩,⟨⟨(R u84 Z903 84),(R (R Z5631 u96 96) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1831,Z7615,Z1831,Z1831⟩,(R u57 Z3031 57),Z4506⟩,⟨⟨Z1182,(R Z5801 u127 127),Z1182,Z1182⟩,Z2198,Z3472,(R Z4836 u96 96)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5325,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1430,(R Z6789 u108 108),Z1430,Z1430⟩,(R (R (R Z2506 u104 104) u108 108) u128 128),Z3800⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5502 u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1746,(R (R Z7016 u6 6) u37 37),Z1746,Z1746⟩,(R (R Z2850 u23 23) u39 39),(R u5 Z4243 5)⟩,⟨⟨Z961,(R (R Z5647 u96 96) u117 117),Z961,Z961⟩,⟨Z1899,Z7779,Z1899,Z1899⟩,(R Z3095 u58 58),(R (R u5 Z4619 5) u127 127)⟩,⟨⟨(R u57 Z1248 57),(R Z5846 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2245,Z3563,(R Z4924 u96 96)⟩⟩,⟨⟨⟨Z456,(R Z5362 u127 127),Z456,Z456⟩,⟨Z1497,(R (R Z6884 u6 6) u74 74),Z1497,Z1497⟩,(R (R Z2585 u54 54) u58 58),Z3854⟩,⟨⟨(R Z701 u74 74),(R Z5591 u96 96),(R Z701 u74 74),(R Z701 u74 74)⟩,⟨Z1764,(R Z7092 u74 74),Z1764,Z1764⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),Z4322⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5703 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R Z1976 u104 104),(R u64 Z3219 64),(R (R u5 Z4731 5) u127 127)⟩,⟨⟨(R (R Z1314 u30 30) u58 58),(R (R Z6032 u6 6) u74 74),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2295,Z3613,(R Z4989 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5011 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1340 u74 74),(R Z6188 u21 21),(R Z1340 u74 74),(R Z1340 u74 74)⟩,(R (R (R Z2321 u13 13) u37 37) u61 61),Z3649⟩,⟨⟨(R (R (R Z515 u3 3) u9 9) u15 15),Z5380,(R (R (R Z515 u3 3) u9 9) u15 15),(R (R (R Z515 u3 3) u9 9) u15 15)⟩,⟨(R u126 Z1544 126),(R (R (R Z6889 u6 6) u21 21) u74 74),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2611,Z3863⟩,⟨⟨Z770,(R Z5600 u96 96),Z770,Z770⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z7149 u74 74),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,(R u57 Z2946 57),(R (R u5 Z4371 5) u96 96)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z5730,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u71 Z2022 71),(R u64 (R u62 Z3267 62) 64),(R Z4750 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5239 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1384,(R Z6404 u21 21),Z1384,Z1384⟩,(R u126 Z2390 126),Z3715⟩,⟨⟨Z551,Z5429,Z551,Z551⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z6931 u6 6) u13 13),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R Z2664 u116 116),Z4014⟩,⟨⟨(R u65 Z853 65),(R Z5617 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1820,(R Z7399 u21 21),Z1820,Z1820⟩,(R u121 Z2964 121),(R (R u5 Z4451 5) u96 96)⟩,⟨⟨Z1128,Z5772,Z1128,Z1128⟩,(R u121 Z2128 121),Z3359,(R Z4813 u96 96)⟩⟩,⟨⟨⟨Z293,(R Z5297 u127 127),Z293,Z293⟩,⟨Z1407,(R (R Z6713 u6 6) u74 74),Z1407,Z1407⟩,Z2459,Z3778⟩,⟨⟨Z589,Z5464,Z589,Z589⟩,⟨(R u65 Z1703 65),(R (R (R Z6978 u6 6) u21 21) u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2812 126),(R u5 Z4191 5)⟩,⟨⟨Z915,(R Z5636 u96 96),Z915,Z915⟩,⟨Z1836,(R (R Z7656 u21 21) u108 108),Z1836,Z1836⟩,(R u121 Z3047 121),(R (R u5 Z4551 5) u127 127)⟩,⟨⟨(R (R Z1208 u8 8) u20 20),(R Z5816 u127 127),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,Z2230,Z3505,Z4862⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z5342 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1443 u96 96),(R Z6858 u104 104),(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R u121 Z2535 121),Z3808⟩,⟨⟨(R (R (R Z673 u6 6) u13 13) u30 30),(R Z5514 u96 96),(R (R (R Z673 u6 6) u13 13) u30 30),(R (R (R Z673 u6 6) u13 13) u30 30)⟩,⟨Z1753,(R (R (R Z7025 u6 6) u37 37) u116 116),Z1753,Z1753⟩,(R (R Z2877 u117 117) u127 127),(R (R u5 Z4263 5) u96 96)⟩,⟨⟨(R u84 Z1002 84),(R (R Z5652 u96 96) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z7808 u104 104) u108 108),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u126 (R u121 Z3156 121) 126),(R (R u5 Z4659 5) u117 117)⟩,⟨⟨(R u121 Z1274 121),Z5855,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2251,Z3570,(R Z4951 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5041 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1349,(R (R Z6248 u13 13) u21 21),Z1349,Z1349⟩,Z2336,Z3675⟩,⟨⟨Z529,(R Z5396 u127 127),Z529,Z529⟩,⟨Z1553,(R (R Z6893 u6 6) u74 74),Z1553,Z1553⟩,Z2620,Z3881⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R Z5605 u96 96),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨Z1796,(R Z7255 u116 116),Z1796,Z1796⟩,(R u121 Z2952 121),(R (R u5 Z4407 5) u117 117)⟩,⟨⟨(R (R (R Z1098 u21 21) u30 30) u54 54),Z5736,(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,Z2083,(R u64 (R u62 Z3277 62) 64),(R Z4786 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R Z5245 u96 96),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1390,(R Z6460 u21 21),Z1390,Z1390⟩,Z2401,Z3733⟩,⟨⟨Z555,(R Z5434 u96 96),Z555,Z555⟩,⟨(R u64 Z1615 64),(R Z6951 u6 6),(R u64 Z1615 64),(R u64 Z1615 64)⟩,Z2674,(R u5 Z4039 5)⟩,⟨⟨Z882,(R Z5622 u96 96),Z882,Z882⟩,⟨Z1824,(R (R Z7507 u21 21) u104 104),Z1824,Z1824⟩,(R u126 (R u121 Z2998 121) 126),(R (R u5 Z4463 5) u96 96)⟩,⟨⟨(R u71 Z1165 71),(R Z5784 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2162 u46 46) u58 58),Z3430,(R Z4828 u96 96)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5309 u117 117) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1419 u20 20),(R Z6738 u74 74),(R Z1419 u20 20),(R Z1419 u20 20)⟩,(R u64 Z2471 64),Z3784⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R Z5480 u127 127),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1724,(R (R Z6986 u6 6) u37 37),Z1724,Z1724⟩,(R u126 Z2818 126),(R u5 Z4207 5)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5640 u96 96),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1848,(R (R (R Z7674 u21 21) u37 37) u108 108),Z1848,Z1848⟩,(R u121 Z3060 121),(R u5 Z4567 5)⟩,⟨⟨(R u84 Z1221 84),(R (R Z5834 u117 117) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z2237 u108 108),Z3531,(R Z4875 u127 127)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5346 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1471 u13 13) u21 21) u30 30) u61 61),(R Z6865 u108 108),(R (R (R (R Z1471 u13 13) u21 21) u30 30) u61 61),(R (R (R (R Z1471 u13 13) u21 21) u30 30) u61 61)⟩,(R u121 Z2548 121),Z3822⟩,⟨⟨(R (R (R Z678 u6 6) u30 30) u46 46),(R (R Z5520 u96 96) u127 127),(R (R (R Z678 u6 6) u30 30) u46 46),(R (R (R Z678 u6 6) u30 30) u46 46)⟩,⟨Z1757,(R Z7043 u74 74),Z1757,Z1757⟩,Z2888,(R u5 Z4279 5)⟩,⟨⟨(R u84 Z1010 84),Z5678,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R (R Z1948 u6 6) u37 37) u46 46) u54 54),(R (R Z7825 u104 104) u116 116),(R (R (R (R Z1948 u6 6) u37 37) u46 46) u54 54),(R (R (R (R Z1948 u6 6) u37 37) u46 46) u54 54)⟩,(R u126 Z3199 126),(R u5 Z4683 5)⟩,⟨⟨(R u121 Z1280 121),(R Z5868 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2255,Z3585,(R Z4966 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5055 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1369,(R Z6268 u13 13),Z1369,Z1369⟩,Z2345,Z3691⟩,⟨⟨Z543,(R Z5402 u127 127),Z543,Z543⟩,⟨Z1566,(R (R (R Z6897 u6 6) u74 74) u108 108),Z1566,Z1566⟩,Z2637,(R u5 Z3983 5)⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z5609 u96 96),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1808,(R (R Z7288 u108 108) u116 116),Z1808,Z1808⟩,(R u121 Z2956 121),(R (R u5 Z4427 5) u96 96)⟩,⟨⟨Z1103,(R Z5742 u127 127),Z1103,Z1103⟩,(R u121 Z2112 121),Z3318,Z4797⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5267 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1394,(R Z6484 u21 21),Z1394,Z1394⟩,(R (R Z2426 u15 15) u39 39),Z3739⟩,⟨⟨Z561,(R Z5438 u96 96),Z561,Z561⟩,⟨(R u64 Z1626 64),(R Z6956 u6 6),(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R Z2690 u20 20),(R u5 Z4063 5)⟩,⟨⟨Z899,(R (R Z5628 u96 96) u117 117),Z899,Z899⟩,⟨Z1828,Z7543,Z1828,Z1828⟩,(R u57 Z3022 57),Z4486⟩,⟨⟨(R u71 Z1172 71),(R Z5788 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2188 u74 74) u108 108),Z3456,(R Z4833 u96 96)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5317,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1424,(R Z6760 u108 108),Z1424,Z1424⟩,(R (R Z2503 u108 108) u128 128),Z3793⟩,⟨⟨Z632,(R Z5493 u127 127),Z632,Z632⟩,⟨Z1741,(R (R Z7005 u6 6) u108 108),Z1741,Z1741⟩,Z2827,(R u5 Z4223 5)⟩,⟨⟨(R u84 Z948 84),(R Z5644 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z7752 u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R u64 Z3089 64),Z4594⟩,⟨⟨Z1235,(R Z5839 u117 117),Z1235,Z1235⟩,Z2241,Z3547,(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z5350 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,(R (R Z6876 u104 104) u116 116),Z1487,Z1487⟩,Z2576,Z3835⟩,⟨⟨Z693,(R Z5586 u127 127),Z693,Z693⟩,⟨Z1761,(R Z7088 u74 74),Z1761,Z1761⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),(R u5 Z4303 5)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5692 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R Z1972 u104 104),(R u126 Z3208 126),(R (R u5 Z4711 5) u117 117)⟩,⟨⟨(R (R Z1310 u30 30) u58 58),Z5996,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2259,Z3595,(R Z4985 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z5221 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1376,(R Z6304 u21 21),Z1376,Z1376⟩,(R u126 Z2382 126),Z3708⟩,⟨⟨Z547,(R (R Z5414 u117 117) u127 127),Z547,Z547⟩,⟨Z1590,(R (R Z6919 u6 6) u13 13),Z1590,Z1590⟩,(R Z2660 u116 116),(R (R u5 Z3999 5) u96 96)⟩,⟨⟨(R u65 Z845 65),(R (R Z5613 u96 96) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,(R (R Z7335 u13 13) u21 21),Z1816,Z1816⟩,(R u121 Z2960 121),(R (R u5 Z4439 5) u96 96)⟩,⟨⟨Z1114,(R Z5752 u127 127),Z1114,Z1114⟩,(R u121 Z2121 121),Z3351,Z4803⟩⟩,⟨⟨⟨Z189,(R Z5284 u127 127),Z189,Z189⟩,⟨Z1400,(R Z6548 u37 37),Z1400,Z1400⟩,Z2438,Z3756⟩,⟨⟨Z565,(R (R Z5442 u96 96) u127 127),Z565,Z565⟩,⟨(R u65 Z1695 65),(R (R Z6974 u6 6) u21 21),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2741 u21 21) u54 54) u61 61),(R u5 Z4099 5)⟩,⟨⟨(R u84 Z904 84),(R Z5632 u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1832,(R Z7627 u108 108),Z1832,Z1832⟩,(R u57 Z3032 57),(R Z4510 u127 127)⟩,⟨⟨Z1197,Z5805,Z1197,Z1197⟩,Z2207,Z3473,(R (R Z4837 u96 96) u127 127)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z5326 u127 127),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u84 Z1434 84),(R (R Z6823 u21 21) u37 37),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2507,Z3801⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5504 u117 117),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1749,(R (R Z7020 u6 6) u116 116),Z1749,Z1749⟩,Z2857,(R u5 Z4247 5)⟩,⟨⟨Z969,(R (R Z5648 u96 96) u117 117),Z969,Z969⟩,⟨Z1902,(R Z7791 u108 108),Z1902,Z1902⟩,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R u5 Z4635 5) u117 117)⟩,⟨⟨(R u121 Z1265 121),(R (R Z5849 u117 117) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2246,Z3564,(R Z4936 u127 127)⟩⟩,⟨⟨⟨Z459,Z5366,Z459,Z459⟩,⟨Z1498,(R (R (R Z6885 u6 6) u13 13) u74 74),Z1498,Z1498⟩,(R (R Z2586 u54 54) u58 58),Z3858⟩,⟨⟨Z702,(R (R Z5594 u96 96) u117 117),Z702,Z702⟩,⟨Z1765,(R (R (R Z7112 u21 21) u37 37) u74 74),Z1765,Z1765⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R u5 Z4331 5)⟩,⟨⟨Z1051,(R Z5707 u127 127),Z1051,Z1051⟩,(R u71 Z2016 71),(R u64 Z3221 64),Z4736⟩,⟨⟨Z1336,(R (R Z6056 u6 6) u21 21),Z1336,Z1336⟩,(R (R (R Z2316 u37 37) u46 46) u61 61),Z3620,(R (R Z4990 u96 96) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18600 ok18600)
