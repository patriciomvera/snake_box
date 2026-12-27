import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s30888 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473789) (lf 828759099465662500) (lf 90117)) (node (lf 1035923583015338118) (lf 136347495612440) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614661) (lf 7379562420672666271798) (lf 114912455614661) (lf 114912455614661)) (node (lf 1144045712696983726) (lf 828753600028393480) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 79174032212100) (lf 1138740) (lf 972881985465417790) (lf 79174032212100)) (node (lf 4362477615) (lf 102266124582956) (lf 4362477615) (lf 4362477615)) (node (lf 6107619411) (lf 1053944574500356154) (lf 6107619411) (lf 6107619411)) (node (lf 136904768684216) (lf 828755799320117260) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 14027202705) (lf 100062001020939) (lf 14027202705) (lf 14027202705)) (node (lf 11585104751532957909018) (lf 139651399532616) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 193520556818520) (lf 136347495645260) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244315) (lf 8191246162823429537812) (lf 3244315) (lf 3244315))) (node (node (lf 156132597465100) (lf 139647305891936) (lf 156132597465100) (lf 156132597465100)) (node (lf 6644392003) (lf 1035922479141044268) (lf 6644392003) (lf 6644392003)) (node (lf 9076843046387410583718) (lf 114358605537292) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195211) (lf 828753601236353050) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1138823) (lf 1138712) (lf 909828290939273254) (lf 1138823)) (node (lf 129205167038635) (lf 1144040757645852696) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035209) (lf 1053942375476985910) (lf 128107132035209) (lf 128107132035209)) (node (lf 974947) (lf 936856483759947784) (lf 974947) (lf 974947))) (node (node (lf 42333143965709) (lf 1106016) (lf 122059750834270) (lf 42333143965709)) (node (lf 3959873587) (lf 704564) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 1035933474257289280) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204243271902) (lf 8781695091172493295628) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 29138736029715) (lf 105562176667712) (lf 29138736029715) (lf 29138736029715)) (node (lf 35738356211759) (lf 15301640282) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772442819) (lf 125351037190230) (lf 15772442819) (lf 15772442819)) (node (lf 3195179) (lf 909815095725998102) (lf 3195179) (lf 3195179))) (node (node (lf 14966579351) (lf 12214255640) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 102260621656116) (lf 55530505183301) (lf 55530505183301)) (node (lf 136355080093924) (lf 101166210785318) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490139) (lf 8560262112390119358490) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 229383) (lf 8191327237512327004198) (lf 1409392645)) (node (lf 11068532857727317475340) (lf 126450682724380) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128656686538890) (lf 1116992771199860790) (lf 128656686538890) (lf 128656686538890)) (node (lf 135255098540210) (lf 6493920523659648335884) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 385035) (lf 94567328825388) (lf 1071971073275052094) (lf 385035)) (node (lf 11437512784544503578662) (lf 126456051843126) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769369) (lf 1026930672914759752) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 855771900063236116) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546404981246148614) (lf 136348770959436) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 140200686117047) (lf 139653412798566) (lf 140200686117047) (lf 140200686117047)) (node (lf 1044961022799544484) (lf 125351037239386) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522869) (lf 7453277321781414592534) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 109955995041816) (lf 11208532131) (lf 11208532131)) (node (lf 56629748359235) (lf 125351037075508) (lf 56629748359235) (lf 56629748359235)) (node (lf 130857656139946) (lf 1071978764957499486) (lf 130857656139946) (lf 130857656139946)) (node (lf 3408231) (lf 111063023747146) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1105927) (lf 6040027147) (lf 8560262121186212380714) (lf 1105927)) (node (lf 4228243499) (lf 136347495530524) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 9371846811632964010042) (lf 14027448519) (lf 14027448519)) (node (lf 16712130791) (lf 936831195260567564) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695903) (lf 5771788299) (lf 8560262136579375169606) (lf 1695903)) (node (lf 7010591510958326464662) (lf 12885524544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690001951) (lf 1117002666804510792) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293455) (lf 7453250299084138692628) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 6443188235) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 900814488574951468) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643239) (lf 1117021358502264928) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408193) (lf 8560181045397803286550) (lf 3408193) (lf 3408193))) (node (node (lf 125905692565667) (lf 109956934729752) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 125351037239348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735147) (lf 7453160220494521352200) (lf 8523735147) (lf 8523735147)) (node (lf 3424627) (lf 1044943975939375174) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 1044936279626416164) (lf 155659)) (node (lf 1400875) (lf 126450683035672) (lf 1400875) (lf 1400875)) (node (lf 119311039013063) (lf 8412580088802280210486) (lf 119311039013063) (lf 119311039013063)) (node (lf 9372022478413690945710) (lf 7453277314084833198088) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 109960827576454) (lf 12482723851) (lf 891820490707484740) (lf 109960827576454)) (node (lf 106114751783085) (lf 11543429164) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564352197) (lf 9371972912422530613306) (lf 14564352197) (lf 14564352197)) (node (lf 1007675) (lf 8560081960708442816524) (lf 1007675) (lf 1007675))) (node (node (lf 1812127763) (lf 1035927979182309430) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276699) (lf 15301640268) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181475939) (lf 128649974775884) (lf 7181475939) (lf 7181475939)) (node (lf 3391773) (lf 972891878654148628) (lf 3391773) (lf 3391773))) (node (node (lf 6375596059) (lf 1117018061242564708) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 9150611975841031946284) (lf 14161584323) (lf 14161584323)) (node (lf 7047274597) (lf 114359276625942) (lf 7047274597) (lf 7047274597)) (node (lf 3391821) (lf 7453277323980437848090) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1204363) (lf 9328754712) (lf 1044936279760633894) (lf 1204363)) (node (lf 8633913991695816810634) (lf 12214255644) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8560226109437932765320) (lf 100062001283126) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1007699) (lf 8191264170624869285896) (lf 1007699) (lf 1007699))) (node (node (lf 42334217805837) (lf 15436144742) (lf 1044953873154637912) (lf 42334217805837)) (node (lf 12550824099) (lf 15435874356) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 1026926274868363328) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1148553160883421374) (lf 828744804740546580) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 29139004465157) (lf 105562445135936) (lf 29139004465157) (lf 29139004465157)) (node (lf 69823350956063) (lf 17046683738) (lf 69823350956063) (lf 69823350956063)) (node (lf 57731139264549) (lf 139646433181782) (lf 57731139264549) (lf 57731139264549)) (node (lf 3375405) (lf 1044923084547358742) (lf 3375405) (lf 3375405))) (node (node (lf 10805821584) (lf 622616) (lf 10805821584) (lf 10805821584)) (node (lf 11953940561512599404548) (lf 105558888153140) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925227) (lf 111063023394890) (lf 1925227) (lf 1925227)) (node (lf 3375457) (lf 999889287967916068) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630683653) (lf 94567328481308) (lf 8560081977201117233194) (lf 4630683653)) (node (lf 97318390243469) (lf 100061598367772) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495254455082893380) (lf 9371981917422762115126) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2023543) (lf 7305577262904345001996) (lf 2023543) (lf 2023543))) (node (node (lf 1187979) (lf 1026915282369413164) (lf 936857587298123844) (lf 1187979)) (node (lf 101717107957927) (lf 105565599039546) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 1144024264971223112) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 972865490375082004) (lf 3211529) (lf 3211529))) (node (node (lf 819742003734659206) (lf 9060483158) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911309471) (lf 837764092583641132) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731273482279) (lf 139646433230938) (lf 57731273482279) (lf 57731273482279)) (node (lf 3522871) (lf 114361558548502) (lf 3522871) (lf 3522871))) (node (node (lf 11476983971) (lf 900819985864507416) (lf 11476983971) (lf 11476983971)) (node (lf 47834057990211) (lf 6040502324) (lf 47834057990211) (lf 47834057990211)) (node (lf 893035) (lf 6493884492663606050824) (lf 893035) (lf 893035)) (node (lf 3441003) (lf 130854233047150) (lf 3441003) (lf 3441003)))) (node (node (node (lf 581639) (lf 125353654517788) (lf 1044936280431722544) (lf 581639)) (node (lf 7449600047) (lf 136347495612444) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 1026922976333365306) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 738678309214519308) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 136348502523956) (lf 999913480042299466) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 125357211287616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451415) (lf 8634112164368642523208) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227925) (lf 909828289731313684) (lf 3227925) (lf 3227925))) (node (node (lf 50031738724379) (lf 128649974726667) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691323553) (lf 1026915279751970860) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805324288199) (lf 9150621013826612281444) (lf 135805324288199) (lf 135805324288199)) (node (lf 3547567) (lf 999913476552638486) (lf 3547567) (lf 3547567))) (node (node (lf 125355399856260) (lf 1117002666804314136) (lf 125355399856260) (lf 125355399856260)) (node (lf 1646665) (lf 1144039658134208564) (lf 1646665) (lf 1646665)) (node (lf 69826438324327) (lf 936833394015420424) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408249) (lf 1044946174962630730) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 3506559) (lf 1044949473765949476) (lf 548883)) (node (lf 90067113590792198824411146) (lf 125351037239320) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595147913) (lf 8412616117599299239990) (lf 128106595147913) (lf 128106595147913)) (node (lf 202317522370664) (lf 909828288926007304) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 352267) (lf 12886040640) (lf 114362498351174) (lf 352267)) (node (lf 97318457409680) (lf 126455380754476) (lf 97318457409680) (lf 97318457409680)) (node (lf 1777813) (lf 9372062984415078187066) (lf 1777813) (lf 1777813)) (node (lf 69826438225983) (lf 999900281742016524) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161191059) (lf 102263910137914) (lf 14161191059) (lf 14161191059)) (node (lf 104466155454618) (lf 737366) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181459491) (lf 1053967664244621388) (lf 7181459491) (lf 7181459491)) (node (lf 3195173) (lf 828747003898052630) (lf 3195173) (lf 3195173))) (node (node (lf 10805829787) (lf 1144042956669141003) (lf 10805829787) (lf 10805829787)) (node (lf 15235342531) (lf 9372062976718496792620) (lf 15235342531) (lf 15235342531)) (node (lf 7047274569) (lf 12349341813) (lf 7047274569) (lf 7047274569)) (node (lf 3408215) (lf 7453340374375221149722) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597587) (lf 6039994379) (lf 8560145025396877279270) (lf 1597587)) (node (lf 26941055131685) (lf 786460) (lf 26941055131685) (lf 26941055131685)) (node (lf 50033081294923) (lf 1144014369366655030) (lf 50033081294923) (lf 50033081294923)) (node (lf 679987) (lf 1044949471886901256) (lf 679987) (lf 679987))) (node (node (lf 774698310208405636) (lf 16644137080) (lf 1071984267011932264) (lf 774698310208405636)) (node (lf 1387172460461703204) (lf 102266795671606) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332287348809) (lf 1026926274868412480) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 7969669061156398088212) (lf 3227907) (lf 3227907))) (node (node (lf 10000416900) (lf 109960491696200) (lf 10000416900) (lf 10000416900)) (node (lf 96111964126363120197550110) (lf 16643981408) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 107598678076773038304280612) (lf 136347495694422) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178801) (lf 7453223278585886048278) (lf 3178801) (lf 3178801))) (node (node (lf 12886220944) (lf 15301640216) (lf 12886220944) (lf 12886220944)) (node (lf 15369576645) (lf 109956934729780) (lf 15369576645) (lf 15369576645)) (node (lf 109412288176133265261609002) (lf 127555697860712) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3514795) (lf 999890387479543846) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 100064886702108) (lf 7453340383171314171946) (lf 11074084997)) (node (lf 95119165653132) (lf 1116998268757737500) (lf 95119165653132) (lf 95119165653132)) (node (lf 1695823) (lf 864793388808405050) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 8191020978444014092300) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695889) (lf 100059182432267) (lf 1044949475913433156) (lf 1695889)) (node (lf 135802505339063) (lf 12482986042) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765696389844702937114) (lf 1117002666804428872) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326217) (lf 6493992585651732906004) (lf 3326217) (lf 3326217))) (node (node (lf 819742003734659206) (lf 128652189450326) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551833759) (lf 819749695282135084) (lf 140200551833759) (lf 140200551833759)) (node (lf 56631493189671) (lf 1053968763756265562) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522875) (lf 1071957876451164182) (lf 3522875) (lf 3522875))) (node (node (lf 15235113123) (lf 1026920777309929496) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 136347495612468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893029) (lf 828743704423596040) (lf 893029) (lf 893029)) (node (lf 3375473) (lf 891820489096872004) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1630343) (lf 136348502523932) (lf 7969903263730184568880) (lf 1630343)) (node (lf 16040468655) (lf 139646433181724) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 1144016568389828666) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583256) (lf 114359947853836) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805715085) (lf 837769595577647158) (lf 999917878491463768) (lf 10805715085)) (node (lf 136352328261814) (lf 13422395464) (lf 136352328261814) (lf 136352328261814)) (node (lf 14966964382) (lf 125351037157452) (lf 14966964382) (lf 14966964382)) (node (lf 3277079) (lf 1044936278552674324) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 136348770959450) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115624206496) (lf 94564040491052) (lf 106115624206496) (lf 106115624206496)) (node (lf 127008828350631) (lf 9150639029324633423974) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342661) (lf 738678310154043418) (lf 3342661) (lf 3342661))) (node (node (lf 10846928735012479320070) (lf 128649974611992) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745223) (lf 7379535399074901999670) (lf 57730333745223) (lf 57730333745223)) (node (lf 140203773485287) (lf 891800696276959240) (lf 140203773485287) (lf 140203773485287)) (node (lf 3506553) (lf 127557308776552) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 136348770959367) (lf 7453277330577507614758) (lf 1138821)) (node (lf 102816082665643) (lf 139646433230872) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502109321) (lf 100061598548022) (lf 119310502109321) (lf 119310502109321)) (node (lf 202317388120112) (lf 1044936277747367944) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 1400971) (lf 704523) (lf 1071965575314260038) (lf 1400971)) (node (lf 3691421747) (lf 12482723892) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 1053947873035124800) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310388959) (lf 7453376395475658784780) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12013756563) (lf 1053944576715079738) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 15704342614) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 1117021358502264908) (lf 15369789603) (lf 15369789603)) (node (lf 3227943) (lf 765699907649880086) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 109955994845208) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 1144014369366392884) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 118757994225752) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359067) (lf 7969903251635556663322) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 125353654517784) (lf 936859784308146214) (lf 872488965)) (node (lf 26941055082509) (lf 17046683676) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 1116992771199811638) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023603) (lf 720657313635139596) (lf 2023603) (lf 2023603))) (node (node (lf 139275) (lf 94561490010123) (lf 8781541996272953114686) (lf 139275)) (node (lf 1499191) (lf 12214517814) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 9371972915721065496640) (lf 48934106505241) (lf 48934106505241)) (node (lf 3318163) (lf 7453178241490100633620) (lf 3318163) (lf 3318163))) (node (node (lf 47830836387863) (lf 126450682920971) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115691405495) (lf 136354743648356) (lf 106115691405495) (lf 106115691405495)) (node (lf 125909316706469) (lf 1117019159478976598) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391797) (lf 7969741119849947774998) (lf 3391797) (lf 3391797))) (node (node (lf 3422855203) (lf 17046683672) (lf 3422855203) (lf 3422855203)) (node (lf 1026930679425286276) (lf 1117002666804314164) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411962027) (lf 118761215402072) (lf 131407411962027) (lf 131407411962027)) (node (lf 3457381) (lf 909823892490108976) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221601413) (lf 5100503051) (lf 7969903260431649685546) (lf 13221601413)) (node (lf 3288719399) (lf 1117002666804314140) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 9150449853951027707962) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 6051207673089068548108) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302663) (lf 109960223064116) (lf 999913479773864006) (lf 1302663)) (node (lf 105015642841255) (lf 128655343566906) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690034775) (lf 1144024264971337800) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 828753600833699860) (lf 3162383) (lf 3162383))) (node (node (lf 48929945329673) (lf 139646433148935) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 837764093791649836) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 1035953265466703968) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277119) (lf 936856484699471894) (lf 3277119) (lf 3277119))) (node (node (lf 55528894341157) (lf 1053944574500093976) (lf 55528894341157) (lf 55528894341157)) (node (lf 113812943986883) (lf 126450683035700) (lf 113812943986883) (lf 113812943986883)) (node (lf 7315693613) (lf 7969660047360073564168) (lf 7315693613) (lf 7315693613)) (node (lf 3482023) (lf 909835987118014534) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79791760533807327459983364) (lf 11543085067) (lf 972891880533196848) (lf 79791760533807327459983364)) (node (lf 12819226791) (lf 1144042956669141020) (lf 12819226791) (lf 12819226791)) (node (lf 14027440272) (lf 1116994970223034426) (lf 14027440272) (lf 14027440272)) (node (lf 136904835801273) (lf 7969732107153134878732) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11879456905) (lf 100064886964278) (lf 1071978771064406110) (lf 11879456905)) (node (lf 16644571321) (lf 125357748158536) (lf 16644571321) (lf 16644571321)) (node (lf 139652943691934) (lf 6443188300) (lf 139652943691934) (lf 139652943691934)) (node (lf 3424537) (lf 936856484565254164) (lf 3424537) (lf 3424537))) (node (node (lf 837756402512576650) (lf 136347495694343) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033730115) (lf 1116987273641639980) (lf 5033730115) (lf 5033730115)) (node (lf 135805189808295) (lf 666609718516678668) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260743) (lf 114359947968538) (lf 3260743) (lf 3260743))) (node (node (lf 88859811120685952352403462) (lf 6443155480) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 837769592691966006) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203773485231) (lf 999887087334047752) (lf 140203773485231) (lf 140203773485231)) (node (lf 3375485) (lf 7453232293481722200100) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 936845490522554404) (lf 155653)) (node (lf 1035927981061849222) (lf 139646433148952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125765) (lf 864791189785149494) (lf 119310502125765) (lf 119310502125765)) (node (lf 1076488969238724782) (lf 7453232278088559411208) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 900799099506311300) (lf 12214919222) (lf 999903583229689918) (lf 900799099506311300)) (node (lf 4362477613) (lf 105564659515436) (lf 4362477613) (lf 4362477613)) (node (lf 1728707) (lf 1116994970223067194) (lf 1728707) (lf 1728707)) (node (lf 1040507) (lf 7453250294686092181516) (lf 1040507) (lf 1040507))) (node (node (lf 1204243) (lf 100064887046198) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957843482) (lf 704588) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 23623114840) (lf 139646433181772) (lf 23623114840) (lf 23623114840)) (node (lf 3277083) (lf 936859783100186644) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 1035953267949748324) (lf 1302559) (lf 1302559)) (node (lf 97322144410151951708749891) (lf 1116987273641672748) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9076870068535266164902) (lf 999876090942701580) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244363) (lf 7453232287984164061210) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204359) (lf 9328558104) (lf 114361558679590) (lf 1204359)) (node (lf 129205167022243) (lf 1144042956669141016) (lf 129205167022243) (lf 129205167022243)) (node (lf 128107668906121) (lf 1116992771199696950) (lf 128107668906121) (lf 128107668906121)) (node (lf 974931) (lf 936857583271591944) (lf 974931) (lf 974931))) (node (node (lf 42334217707533) (lf 1138784) (lf 127557308973160) (lf 42334217707533)) (node (lf 12550856883) (lf 737332) (lf 12550856883) (lf 12550856883)) (node (lf 65427317907527) (lf 1116998268757917760) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204243271870) (lf 5682272796012252938260) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 29139004465171) (lf 105558888153099) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356211743) (lf 15435874394) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772442787) (lf 126450683035734) (lf 15772442787) (lf 15772442787)) (node (lf 3244331) (lf 114359947935766) (lf 3244331) (lf 3244331))) (node (node (lf 14966841503) (lf 12482723864) (lf 14966841503) (lf 14966841503)) (node (lf 55530505150469) (lf 1116994970222805044) (lf 55530505150469) (lf 55530505150469)) (node (lf 128108541542600) (lf 101166210834470) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539291) (lf 891802896910827556) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483134469) (lf 229387) (lf 8560289140584953397286) (lf 2483134469)) (node (lf 11068532859376786243596) (lf 136347495333916) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 128656485138570) (lf 1144014369366736950) (lf 128656485138570) (lf 128656485138570)) (node (lf 991349) (lf 828743704692031500) (lf 991349) (lf 991349))) (node (node (lf 647199) (lf 94564040146955) (lf 8560262132181328658494) (lf 647199)) (node (lf 11437512784544503578646) (lf 128655075131446) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426767385) (lf 1035937872303718472) (lf 66526426767385) (lf 66526426767385)) (node (lf 3547567) (lf 891800697082265620) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546408279848181766) (lf 9060434006) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 140200686117039) (lf 136355146301546) (lf 140200686117039) (lf 140200686117039)) (node (lf 125909249589412) (lf 126450683084890) (lf 125909249589412) (lf 125909249589412)) (node (lf 3359031) (lf 936845489583030294) (lf 3359031) (lf 3359031))) (node (node (lf 11476967587) (lf 5771788312) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 126450682921012) (lf 47834058006599) (lf 47834058006599)) (node (lf 130857655943338) (lf 5460866824533992112136) (lf 130857655943338) (lf 130857655943338)) (node (lf 3457383) (lf 13960151200) (lf 3457383) (lf 3457383)))) (node (node (node (lf 73735) (lf 9328869404) (lf 8781695107665167712298) (lf 73735)) (node (lf 7449468971) (lf 139646433067036) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 102260353368122) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 7969669056758351577100) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695919) (lf 9060433972) (lf 8560289158177139441734) (lf 1695919)) (node (lf 9076653869361651925158) (lf 12885606464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701903) (lf 1144024264971386952) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326223) (lf 7453277320681902964756) (lf 3326223) (lf 3326223))) (node (node (lf 32437673631771) (lf 9328918618) (lf 32437673631771) (lf 32437673631771)) (node (lf 21475369008) (lf 900814489917128748) (lf 21475369008) (lf 21475369008)) (node (lf 135805726957799) (lf 1144042956669141088) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440961) (lf 936859783234404374) (lf 3440961) (lf 3440961))) (node (node (lf 125905692565637) (lf 109957203165208) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035937878814244998) (lf 139646433230900) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523735143) (lf 936831194992132104) (lf 8523735143) (lf 8523735143)) (node (lf 3506547) (lf 114362766590026) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286731) (lf 3408255) (lf 7453340379872779288612) (lf 286731)) (node (lf 32438747504683) (lf 128649974726680) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035271) (lf 8486367065097252634678) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976937) (lf 855785093397463048) (lf 7449976937) (lf 7449976937))) (node (node (lf 1138699) (lf 12483387450) (lf 114362364133444) (lf 1138699)) (node (lf 106114751766673) (lf 11543461932) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728709) (lf 9371981919621785370682) (lf 1728709) (lf 1728709)) (node (lf 1007725) (lf 855785093665898508) (lf 1007725) (lf 1007725))) (node (node (lf 10134659219) (lf 1053942375476805643) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 15435874380) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 136347495694412) (lf 7181492323) (lf 7181492323)) (node (lf 3440925) (lf 1044949472692207636) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 1144039658134208523) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 8634112148975479734316) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755045) (lf 972859991139221526) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457357) (lf 909828290133966874) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335435) (lf 9060401176) (lf 1071957877524906022) (lf 1335435)) (node (lf 8633913990596238000266) (lf 13422362652) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769480) (lf 1026920777310191670) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1007667) (lf 8781559980984648679432) (lf 1007667) (lf 1007667))) (node (node (lf 80999653353768227677749252) (lf 15436177510) (lf 1071975470918910040) (lf 80999653353768227677749252)) (node (lf 12550824083) (lf 15704342580) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 1035933474257322048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 7010438369321756573716) (lf 3162371) (lf 3162371))) (node (node (lf 10182728842672787832836) (lf 105559559241739) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638576148527) (lf 15301640288) (lf 34638576148527) (lf 34638576148527)) (node (lf 55531981545509) (lf 125351037239382) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391789) (lf 6272631657866327261206) (lf 3391789) (lf 3391789))) (node (node (lf 12886220958) (lf 704536) (lf 12886220958) (lf 12886220958)) (node (lf 13490495683) (lf 105559156588596) (lf 13490495683) (lf 13490495683)) (node (lf 61030211084363) (lf 111063023444042) (lf 61030211084363) (lf 61030211084363)) (node (lf 3408225) (lf 101166211137574) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630814725) (lf 3489890315) (lf 909828291207708714) (lf 4630814725)) (node (lf 96768634470564) (lf 1116992771199516700) (lf 96768634470564) (lf 96768634470564)) (node (lf 1495254455082893324) (lf 9371999931821271629878) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 8523817079) (lf 7453151215494289850380) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187975) (lf 1053936880133685292) (lf 936859786321412164) (lf 1187975)) (node (lf 101717107957911) (lf 109963645616186) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 109957203279944) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 999887088139354132) (lf 3227913) (lf 3227913))) (node (node (lf 86871553228934) (lf 6443155467) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200551866551) (lf 94563100688428) (lf 140200551866551) (lf 140200551866551)) (node (lf 61029942616135) (lf 1035953265466703962) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359035) (lf 972878684648833046) (lf 3359035) (lf 3359035))) (node (node (lf 12013854883) (lf 100060658843672) (lf 12013854883) (lf 12013854883)) (node (lf 56630151012419) (lf 6443155508) (lf 56630151012419) (lf 56630151012419)) (node (lf 7315742821) (lf 7453115184498247565320) (lf 7315742821) (lf 7315742821)) (node (lf 3457387) (lf 891817190561988670) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122439) (lf 126450682527755) (lf 7453340386469849055280) (lf 1122439)) (node (lf 11879702699) (lf 139646433148956) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 1035930175722324026) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 101165808320524) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 136348770959412) (lf 1044949476316086346) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 126456722931776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451407) (lf 9150620998433449492552) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 114361558532116) (lf 3162391) (lf 3162391))) (node (node (lf 32437673615379) (lf 128652189450330) (lf 32437673615379) (lf 32437673615379)) (node (lf 106115288670369) (lf 1035922479140929580) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608413863) (lf 9371981942711529554020) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359043) (lf 1044949472826425366) (lf 3359043) (lf 3359043))) (node (node (lf 1026915284114751620) (lf 5771984920) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 1144040757645852724) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076833839) (lf 738678308946083848) (lf 61030076833839) (lf 61030076833839)) (node (lf 3424633) (lf 1071967772726902858) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 3539327) (lf 828755801064947750) (lf 548899)) (node (lf 90068884478223274941366282) (lf 126450683084824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311039013061) (lf 8486403093894271664182) (lf 119311039013061) (lf 119311039013061)) (node (lf 1657385143260479536) (lf 114361558433800) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 614411) (lf 13422878792) (lf 972886383511928902) (lf 614411)) (node (lf 105564995960976) (lf 136350985551916) (lf 105564995960976) (lf 105564995960976)) (node (lf 14564237461) (lf 900825483691229248) (lf 14564237461) (lf 14564237461)) (node (lf 14093884496544902529118) (lf 1044936278015803404) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10403111059) (lf 102263641784378) (lf 10403111059) (lf 10403111059)) (node (lf 104466155389082) (lf 786518) (lf 104466155389082) (lf 104466155389082)) (node (lf 15504023779) (lf 1117018059967332428) (lf 15504023779) (lf 15504023779)) (node (lf 3227941) (lf 7453178242589612261398) (lf 3227941) (lf 3227941))) (node (node (lf 10805829783) (lf 1144050653854679160) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 900819985864507444) (lf 14161633475) (lf 14161633475)) (node (lf 8121032805) (lf 111061412782154) (lf 8121032805) (lf 8121032805)) (node (lf 3424599) (lf 936856484967907354) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597603) (lf 9328869400) (lf 8781505954281794551846) (lf 1597603)) (node (lf 26941055131661) (lf 15301640220) (lf 26941055131661) (lf 26941055131661)) (node (lf 50032947060803) (lf 100062001315894) (lf 50032947060803) (lf 50032947060803)) (node (lf 111830139851395718072385586) (lf 8191327221019652587528) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 79174300680324) (lf 17046757502) (lf 7453367415764194721854) (lf 79174300680324)) (node (lf 1387172460461703188) (lf 105565330604086) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769431) (lf 1035933474257371200) (lf 66526963769431) (lf 66526963769431)) (node (lf 3252619) (lf 8191029990041315360788) (lf 3252619) (lf 3252619))) (node (node (lf 1237015) (lf 6040420363) (lf 1237015) (lf 1237015)) (node (lf 96114251527134608856825886) (lf 17046683744) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 107598678076773038304034852) (lf 139646433230934) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211569) (lf 7969732112650693017622) (lf 3211569) (lf 3211569))) (node (node (lf 1335331) (lf 15435874328) (lf 1335331) (lf 1335331)) (node (lf 13490495621) (lf 109957203165236) (lf 13490495621) (lf 13490495621)) (node (lf 109412288176133265261412394) (lf 999903578733396030) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375461) (lf 891806195445710890) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221568645) (lf 102258473926667) (lf 7453367404769078444074) (lf 13221568645)) (node (lf 96768634421388) (lf 109956263641116) (lf 96768634421388) (lf 96768634421388)) (node (lf 5302214727) (lf 864793389479493690) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 8559955859918876213260) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302667) (lf 100064886702132) (lf 8560262135479863541828) (lf 1302667)) (node (lf 101717107859607) (lf 12483035194) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388194831515674) (lf 1144024264971305032) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195149) (lf 828752501322055700) (lf 3195149) (lf 3195149))) (node (node (lf 13745439023113) (lf 136348502523990) (lf 13745439023113) (lf 13745439023113)) (node (lf 7084410014100092207262) (lf 819749696624312364) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 65428391780423) (lf 1144040757645852762) (lf 65428391780423) (lf 65428391780423)) (node (lf 3162431) (lf 7453340372176197894166) (lf 3162431) (lf 3162431))) (node (node (lf 8338730055520019054755) (lf 900822184887795736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 139646433148980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893005) (lf 7010429355525432049672) (lf 893005) (lf 893005)) (node (lf 3408241) (lf 909834887606386756) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13745036271621) (lf 136347495137291) (lf 8191264192615101841456) (lf 13745036271621)) (node (lf 11745452199) (lf 126450683084828) (lf 11745452199) (lf 11745452199)) (node (lf 14027440328) (lf 102260621885498) (lf 14027440328) (lf 14027440328)) (node (lf 1693419988130267224) (lf 972865489838211084) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 11879456909) (lf 100064886882358) (lf 1044953874765250648) (lf 11879456909)) (node (lf 136352328261814) (lf 13422477384) (lf 136352328261814) (lf 136352328261814)) (node (lf 17047478430) (lf 126450683002956) (lf 17047478430) (lf 17047478430)) (node (lf 3293463) (lf 7453340371076686266388) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 139646433181707) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115221553312) (lf 94564443144236) (lf 106115221553312) (lf 106115221553312)) (node (lf 135805726941383) (lf 9371999958209550696550) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162439) (lf 101165808435226) (lf 3162439) (lf 3162439))) (node (node (lf 10847144907794593103878) (lf 136347495530520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964745) (lf 837769591349788726) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411994831) (lf 909815094786473992) (lf 131407411994831) (lf 131407411994831)) (node (lf 3539321) (lf 999917875270238296) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 136348502523915) (lf 855785095410728998) (lf 1204357)) (node (lf 129204361732267) (lf 1035953265466703896) (lf 129204361732267) (lf 129204361732267)) (node (lf 128106595131529) (lf 100062001201206) (lf 128106595131529) (lf 128106595131529)) (node (lf 958563) (lf 7453340364479616499720) (lf 958563) (lf 958563))) (node (node (lf 1663115) (lf 1138774) (lf 114362766786634) (lf 1663115)) (node (lf 3959857203) (lf 12885426228) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 1116998268757835840) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204310388927) (lf 7969885229540465754124) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161240211) (lf 1116994971229945914) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244535) (lf 16643981398) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772475619) (lf 1144042956669141068) (lf 15772475619) (lf 15772475619)) (node (lf 3260711) (lf 792721505414152214) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 126450682527768) (lf 12819095707) (lf 12819095707)) (node (lf 42336097181763) (lf 900822184887795764) (lf 42336097181763) (lf 42336097181763)) (node (lf 128108608659657) (lf 122056529059934) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391835) (lf 8191264180520473935898) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 128652189450264) (lf 8191264187117543702566) (lf 1409359877)) (node (lf 59926672416781) (lf 5100699676) (lf 59926672416781) (lf 59926672416781)) (node (lf 99740291233317385788735498) (lf 1144014369366687798) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 6051198665889813790732) (lf 1859795) (lf 1859795))) (node (node (lf 253969) (lf 819749693805658123) (lf 936859785918758974) (lf 253969)) (node (lf 34638307680295) (lf 12214550582) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426882073) (lf 9371981922920320254016) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326211) (lf 738678309751390228) (lf 3326211) (lf 3326211))) (node (node (lf 47832447000599) (lf 128649974611979) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691405471) (lf 139653278580836) (lf 106115691405471) (lf 106115691405471)) (node (lf 128108474179749) (lf 1144040757645852758) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424565) (lf 6494019608349008805910) (lf 3424565) (lf 3424565))) (node (node (lf 2886000675) (lf 1026915279751708696) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 5771984948) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 122059750285406) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506533) (lf 114361021759536) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074183301) (lf 9328754716) (lf 8191264189316566958122) (lf 11074183301)) (node (lf 4228259887) (lf 125351037075484) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 900822185827434554) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 6272568601973985820684) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433735) (lf 5100699659) (lf 1044949476047650886) (lf 1433735)) (node (lf 105015642742935) (lf 136351925076026) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 1026930672914923592) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 7453232284685629177876) (lf 3211535) (lf 3211535))) (node (node (lf 1261056275853262868) (lf 139647037456470) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 175926223028272) (lf 837764094731173932) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214755541699262988326) (lf 1144039658134208608) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3309887) (lf 7453376400973216923670) (lf 3309887) (lf 3309887))) (node (node (lf 55528894275589) (lf 1144016568389681176) (lf 55528894275589) (lf 55528894275589)) (node (lf 127007083520195) (lf 128649974726708) (lf 127007083520195) (lf 127007083520195)) (node (lf 7315497005) (lf 720658412878348296) (lf 7315497005) (lf 7315497005)) (node (lf 3539313) (lf 114362498154566) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9740205138888510980100) (lf 11543863340) (lf 8781695110963702595632) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 1144050653250650140) (lf 16040452263) (lf 16040452263)) (node (lf 114912791167120) (lf 1144016568389910586) (lf 114912791167120) (lf 114912791167120)) (node (lf 136905708339416) (lf 8560027917512914272268) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14026940553) (lf 100064618561590) (lf 1071984268622545000) (lf 14026940553)) (node (lf 1531963) (lf 126457259802696) (lf 1531963) (lf 1531963)) (node (lf 193520556818520) (lf 125351037190220) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522841) (lf 7969876226739257507860) (lf 3522841) (lf 3522841))) (node (node (lf 15944730714125) (lf 136347495694347) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570601027) (lf 1144008871808516140) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266394310) (lf 792710508083281932) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293511) (lf 972865490777735194) (lf 3293511) (lf 3293511))) (node (node (lf 127005875298467) (lf 125351037157400) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259970569) (lf 8412553067204515938358) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773452495) (lf 6272631650169745866760) (lf 140203773452495) (lf 140203773452495)) (node (lf 3391869) (lf 828755800930730020) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 8560081973902582349860) (lf 286725)) (node (lf 1035927981531652230) (lf 6443188248) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595147973) (lf 864791190053584950) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144045712696787118) (lf 6494019600652427411464) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 900799099506311300) (lf 12214255627) (lf 1044939579503476798) (lf 900799099506311300)) (node (lf 4362477585) (lf 109962706092076) (lf 4362477585) (lf 4362477585)) (node (lf 1728659) (lf 1144016568389943354) (lf 1728659) (lf 1728659)) (node (lf 1007723) (lf 8560054939110678544396) (lf 1007723) (lf 1007723))) (node (node (lf 1543675923) (lf 1026920777309929483) (lf 1543675923) (lf 1543675923)) (node (lf 11585104749883086422042) (lf 737356) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859683) (lf 125351037239372) (lf 1859683) (lf 1859683)) (node (lf 3293467) (lf 8191264177221939052564) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 1053967664244621323) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 1144008871808548908) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 87970997510166) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342667) (lf 828755800259641370) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335431) (lf 102263909990424) (lf 972878685722574886) (lf 1335431)) (node (lf 6862972516324592599178) (lf 11543085084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8560262142083443769540) (lf 1144014369366573110) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 974899) (lf 8191246156226359771144) (lf 974899) (lf 974899))) (node (node (lf 24740957888517) (lf 15301640203) (lf 130855843856494) (lf 24740957888517)) (node (lf 12282388643) (lf 786484) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1144019866924793920) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204243140798) (lf 720658413683654676) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 29139004497941) (lf 105562176700480) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823350956087) (lf 15704342618) (lf 69823350956087) (lf 69823350956087)) (node (lf 8634112179769926238370) (lf 128649974726742) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260715) (lf 972865490509299734) (lf 3260715) (lf 3260715))) (node (node (lf 8191210140627843104918) (lf 12885426200) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953832472922519257092) (lf 1144016568389681204) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136355080093896) (lf 909820591069544490) (lf 136355080093896) (lf 136355080093896)) (node (lf 3318163) (lf 909817295420342308) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 1138716) (lf 8781650069469870669862) (lf 4630618117)) (node (lf 97318390292645) (lf 900819985864507420) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053955576127045770) (lf 8486529194683838267446) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 958565) (lf 7010429357724455305228) (lf 958565) (lf 958565))) (node (node (lf 647215) (lf 94567328858156) (lf 8781623061066245931070) (lf 647215)) (node (lf 11437512780695877238806) (lf 136351656640566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885001) (lf 1053952271081635912) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 909815095591780372) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546408279781031942) (lf 6040502283) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200686117023) (lf 139653681234026) (lf 140200686117023) (lf 140200686117023)) (node (lf 127558718357668) (lf 128649974775898) (lf 127558718357668) (lf 127558718357668)) (node (lf 3408183) (lf 7969786155846221561878) (lf 3408183) (lf 3408183))) (node (node (lf 12013838499) (lf 6442876952) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 136347495530548) (lf 56630151028807) (lf 56630151028807)) (node (lf 129207784521898) (lf 6051162634893771505672) (lf 129207784521898) (lf 129207784521898)) (node (lf 3359083) (lf 118759605141592) (lf 3359083) (lf 3359083)))) (node (node (node (lf 188423) (lf 6442680331) (lf 909828291610361904) (lf 188423)) (node (lf 4228243495) (lf 6443155484) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 102260621803578) (lf 16040730831) (lf 16040730831)) (node (lf 17114783975) (lf 828747003226963980) (lf 17114783975) (lf 17114783975))) (node (node (lf 7600842271574581133446) (lf 6040223755) (lf 8781650087062056714310) (lf 7600842271574581133446)) (node (lf 9076653869361651925142) (lf 12885639232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701855) (lf 8486529204579442917448) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178773) (lf 936845489448812564) (lf 3178773) (lf 3178773))) (node (node (lf 32437539397651) (lf 125351037190155) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691389105) (lf 94563771973676) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777095) (lf 1144050653250650208) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506497) (lf 8191264178321450680342) (lf 3506497) (lf 3506497))) (node (node (lf 94569074278532) (lf 109957605818392) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177416278150) (lf 1035953265466703924) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8523735119) (lf 8191029983444245594120) (lf 8523735119) (lf 8523735119)) (node (lf 3252619) (lf 972888580924571722) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 3441023) (lf 7453367401470543560740) (lf 548875)) (node (lf 32438613270563) (lf 136347495645208) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912455614601) (lf 900819986804178998) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944113) (lf 882806691161735176) (lf 7449944113) (lf 7449944113))) (node (node (lf 106507) (lf 12886007872) (lf 972885284000301124) (lf 106507)) (node (lf 864788446912544912) (lf 11543511084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728661) (lf 9150639005135377612858) (lf 1728661) (lf 1728661)) (node (lf 208915397509228) (lf 909828289194442764) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10403094675) (lf 1053942377691824182) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 16643981388) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913024067) (lf 139646433230924) (lf 6913024067) (lf 6913024067)) (node (lf 3490077) (lf 1071971070456479764) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 1117019160754192486) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 9150638997438796218412) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 765696606900404250) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490125) (lf 114361558581274) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 9328836632) (lf 7305766428382346068006) (lf 1597579)) (node (lf 8633913991695749628042) (lf 704540) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8560262142083443753096) (lf 1035927976699150390) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 811091) (lf 972891877848842248) (lf 811091) (lf 811091))) (node (node (lf 81000834017446539126980612) (lf 15704612970) (lf 1044957171689521246) (lf 81000834017446539126980612)) (node (lf 837769598262853778) (lf 16643981364) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511405016791359471638) (lf 1053947873035239488) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3187075) (lf 7453160227091591118868) (lf 3187075) (lf 3187075))) (node (node (lf 10182836929063844724740) (lf 1116998269764829248) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638576148511) (lf 15435874400) (lf 34638576148511) (lf 34638576148511)) (node (lf 57731139018789) (lf 126450683084886) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440941) (lf 6493992586751244533782) (lf 3440941) (lf 3440941))) (node (node (lf 105563922088080) (lf 737304) (lf 105563922088080) (lf 105563922088080)) (node (lf 125907571876035) (lf 105559559241780) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076604459) (lf 13960151157) (lf 61030076604459) (lf 61030076604459)) (node (lf 3440993) (lf 891803996422455334) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9463472261) (lf 9328558108) (lf 999900283755282474) (lf 9463472261)) (node (lf 792728653582860428) (lf 900822184887795740) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12249124496039062568972) (lf 9372062982216054931510) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8121147495) (lf 936830095748923404) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302673) (lf 1116987274916986924) (lf 972891881875374148) (lf 1302673)) (node (lf 105015777091751) (lf 12482871354) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765696389844703002698) (lf 109957605933128) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260681) (lf 1071944682177413140) (lf 3260681) (lf 3260681))) (node (node (lf 100065692762246) (lf 125351037157387) (lf 100065692762246) (lf 100065692762246)) (node (lf 140200551866543) (lf 94564040212524) (lf 140200551866543) (lf 140200551866543)) (node (lf 61029942616103) (lf 1053967664244621402) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391803) (lf 999900282413105174) (lf 3391803) (lf 3391803))) (node (node (lf 15235080355) (lf 100061329932312) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 125351037157428) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315742797) (lf 936825697433911304) (lf 7315742797) (lf 7315742797)) (node (lf 3285391) (lf 909831589071503422) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 128649974218763) (lf 7453367408067613327408) (lf 1237127)) (node (lf 11879702695) (lf 125351037190172) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 1053944574500241466) (lf 14966972615) (lf 14966972615)) (node (lf 13872496543863466164312) (lf 891800696545394700) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3288473609) (lf 837769595309211702) (lf 8781650089261079969866) (lf 3288473609)) (node (lf 136902151184567) (lf 136352327729216) (lf 136902151184567) (lf 136902151184567)) (node (lf 105785658223678075989245982) (lf 9371981927318366765128) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211543) (lf 972878684514615316) (lf 3211543) (lf 3211543))) (node (node (lf 50031738740763) (lf 136347495645191) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115624272048) (lf 1053936877918847020) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407143526599) (lf 9150639028225121796196) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178821) (lf 1071971070590697494) (lf 3178821) (lf 3178821))) (node (node (lf 125355869642884) (lf 125351037075480) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259987013) (lf 1144042956669141044) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438291535) (lf 792721504474628104) (lf 69826438291535) (lf 69826438291535)) (node (lf 3449251) (lf 118761215754328) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060122635) (lf 7453250308979743342630) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622602) (lf 128649974775832) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 128107132035269) (lf 9371846809433940754486) (lf 128107132035269) (lf 128107132035269)) (node (lf 202317522370608) (lf 972878683709308936) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1155211) (lf 13422911560) (lf 999907981276201030) (lf 1155211)) (node (lf 105564995944592) (lf 139649520484396) (lf 105564995944592) (lf 105564995944592)) (node (lf 1613973) (lf 9371846814931498893376) (lf 1613973) (lf 1613973)) (node (lf 14093884496544902529086) (lf 7453340366678639755276) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013723795) (lf 102260621656075) (lf 12013723795) (lf 12013723795)) (node (lf 102816283967642) (lf 15301640278) (lf 102816283967642) (lf 102816283967642)) (node (lf 15772459235) (lf 1144039658134208588) (lf 15772459235) (lf 15772459235)) (node (lf 3162407) (lf 738678309885607958) (lf 3162407) (lf 3162407))) (node (node (lf 12819112095) (lf 1144050654123114616) (lf 12819112095) (lf 12819112095)) (node (lf 15235375299) (lf 100060658843700) (lf 15235375299) (lf 15235375299)) (node (lf 7047258185) (lf 111061412831306) (lf 7047258185) (lf 7047258185)) (node (lf 3490135) (lf 7453376403172240179226) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7158066364012550996100) (lf 6442647563) (lf 936857585284857894) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 15704342556) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979623499) (lf 1026920777310224438) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 5534689831825006821388) (lf 2023651) (lf 2023651))) (node (node (lf 94567664820362) (lf 17046683659) (lf 7453376422963449479230) (lf 94567664820362)) (node (lf 11363716796102272647188) (lf 109963377180726) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287348761) (lf 1116998268757999680) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260675) (lf 720660612706942996) (lf 3260675) (lf 3260675))) (node (node (lf 47830433718291) (lf 6443073547) (lf 47830433718291) (lf 47830433718291)) (node (lf 96114251527134608588390430) (lf 126459138850916) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 128108474425541) (lf 1035953265466703958) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244337) (lf 828753600967917590) (lf 3244337) (lf 3244337))) (node (node (lf 2617548835) (lf 15704342552) (lf 2617548835) (lf 2617548835)) (node (lf 125907571875973) (lf 109957605818420) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288167125515646877738) (lf 999907976779907142) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391845) (lf 909820593955225642) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10000375941) (lf 102263909990428) (lf 7453376411968333201450) (lf 10000375941)) (node (lf 1433647) (lf 109956934729756) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 8412580091001303466042) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 8781316788803793485836) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433739) (lf 102263641554996) (lf 8781695121958818873412) (lf 1433739)) (node (lf 135802102669479) (lf 125356808634426) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825607806998102042) (lf 109957605965896) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244301) (lf 7453223277486374420500) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346069) (lf 136347495612427) (lf 48929945346069) (lf 48929945346069)) (node (lf 9371810785588483047582) (lf 8633895976193365557292) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 61029808136231) (lf 1117021358502264922) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211583) (lf 7969849206241004863510) (lf 3211583) (lf 3211583))) (node (node (lf 1351717) (lf 1026922976333217816) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 6443188276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 892973) (lf 7453151213295266594824) (lf 892973) (lf 892973)) (node (lf 3441009) (lf 114362363936836) (lf 3441009) (lf 3441009)))) (node (node (node (lf 40133852274697) (lf 139646432673803) (lf 8560199074089963962416) (lf 40133852274697)) (node (lf 12819226795) (lf 136347495694364) (lf 12819226795) (lf 12819226795)) (node (lf 114912791167120) (lf 1026922976333447226) (lf 114912791167120) (lf 114912791167120)) (node (lf 136905775456441) (lf 828752500785184780) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14026940557) (lf 100064618528822) (lf 1071975472529522776) (lf 14026940557)) (node (lf 16644513974) (lf 13422510152) (lf 16644513974) (lf 16644513974)) (node (lf 139652943691934) (lf 136347495612492) (lf 139652943691934) (lf 139652943691934)) (node (lf 3326231) (lf 7969849205141493235732) (lf 3326231) (lf 3326231))) (node (node (lf 86871821664394) (lf 139647305891930) (lf 86871821664394) (lf 86871821664394)) (node (lf 1597507) (lf 1026915279752052780) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 9372063008604333998182) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211591) (lf 891800697484918810) (lf 3211591) (lf 3211591))) (node (node (lf 10847144912192639614982) (lf 139646433067032) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259986953) (lf 837769592020877366) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411994799) (lf 114359947821064) (lf 131407411994799) (lf 131407411994799)) (node (lf 3187075) (lf 1044957170078908510) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 9328361496) (lf 882806693175001126) (lf 1335429)) (node (lf 102815948431523) (lf 1144039658134208536) (lf 102815948431523) (lf 102815948431523)) (node (lf 128107668971721) (lf 1026920777310109750) (lf 128107668971721) (lf 128107668971721)) (node (lf 958547) (lf 7969849198544423469064) (lf 958547) (lf 958547))) (node (node (lf 1155085) (lf 1106010) (lf 972888582535184458) (lf 1155085)) (node (lf 3557187619) (lf 13422362676) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 105559156768832) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310257855) (lf 936859782563315724) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7748434236364146507923) (lf 1144016568389681163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244527) (lf 17046683734) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007363) (lf 1144050653250650188) (lf 15504007363) (lf 15504007363)) (node (lf 3309863) (lf 101165808402454) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 11543085080) (lf 14966579355) (lf 14966579355)) (node (lf 55530236715075) (lf 102259682132020) (lf 55530236715075) (lf 55530236715075)) (node (lf 136904835915977) (lf 792723702625468452) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440987) (lf 8560199061995336056858) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 136348502523928) (lf 1044949473900167206) (lf 2483101701)) (node (lf 11068532859376786292772) (lf 5771788316) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 129206509461699) (lf 1026920777310273590) (lf 129206509461699) (lf 129206509461699)) (node (lf 1859763) (lf 6124985642184786214924) (lf 1859763) (lf 1859763))) (node (node (lf 385041) (lf 819749699509993516) (lf 8560199081786545356862) (lf 385041)) (node (lf 34638307581975) (lf 12214599734) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 9372062987713613070400) (lf 66526963769417) (lf 66526963769417)) (node (lf 3449251) (lf 765699907515662356) (lf 3449251) (lf 3449251))) (node (node (lf 84022336846697872777953286) (lf 128652189450316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200686117051) (lf 128658296356966) (lf 140200686117051) (lf 140200686117051)) (node (lf 127558718603460) (lf 1144042956669141078) (lf 127558718603460) (lf 127558718603460)) (node (lf 3473717) (lf 828755799991205910) (lf 3473717) (lf 3473717))) (node (node (lf 3422871587) (lf 1035922479140667416) (lf 3422871587) (lf 3422871587)) (node (lf 43435608825923) (lf 6040420404) (lf 43435608825923) (lf 43435608825923)) (node (lf 129207851638955) (lf 127557308424296) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539301) (lf 972874287273410608) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221666949) (lf 5771591691) (lf 8560199070791429079082) (lf 13221666949)) (node (lf 7449485359) (lf 126450682920988) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 8486403096093294919738) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 6493929530858903093260) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695879) (lf 5771788295) (lf 1071971073811923014) (lf 1695879)) (node (lf 135802505322663) (lf 139650460008506) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690001999) (lf 1035937872303882312) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244303) (lf 7969741118750436147220) (lf 3244303) (lf 3244303))) (node (node (lf 1261056275853262856) (lf 139646433148939) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 175926223028272) (lf 9371783753541599313964) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777123) (lf 1053968763756265568) (lf 131407277777123) (lf 131407277777123)) (node (lf 3350935) (lf 936857584211116054) (lf 3350935) (lf 3350935))) (node (node (lf 10773132750418740527108) (lf 105558217064472) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127007486189767) (lf 136347495645236) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 828744803935240200) (lf 1957999) (lf 1957999)) (node (lf 3359091) (lf 972886381901316166) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9740205143286557491204) (lf 1105972) (lf 891817192172601406) (lf 9740205143286557491204)) (node (lf 16040583343) (lf 11543150636) (lf 16040583343) (lf 16040583343)) (node (lf 14027391120) (lf 102261024571450) (lf 14027391120) (lf 14027391120)) (node (lf 136905708339384) (lf 828753600296828940) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 11879587985) (lf 100061598367755) (lf 8781695136252470034526) (lf 11879587985)) (node (lf 34638576050203) (lf 128656283091016) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818520) (lf 126450683035724) (lf 193520556818520) (lf 193520556818520)) (node (lf 3162395) (lf 936857584076898324) (lf 3162395) (lf 3162395))) (node (node (lf 156132597514260) (lf 136348770959456) (lf 156132597514260) (lf 156132597514260)) (node (lf 5033746499) (lf 94564443177004) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394278) (lf 792710508485935116) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342663) (lf 828752501724708890) (lf 3342663) (lf 3342663))) (node (node (lf 127005875364007) (lf 126450683002904) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 8486340043499488362550) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203773452463) (lf 6493992579054663139336) (lf 140203773452463) (lf 140203773452463)) (node (lf 3416479) (lf 7453250307880231714852) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 909828290805055524) (lf 548869)) (node (lf 8486322024707295297670) (lf 125351037190168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514274869385) (lf 864791190456238134) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144045712428351662) (lf 7453250292487068925960) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 109960357789828) (lf 12214951990) (lf 1071961177267748926) (lf 109960357789828)) (node (lf 11215908654132681342992) (lf 11543347244) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777875) (lf 1144016568389992506) (lf 1777875) (lf 1777875)) (node (lf 1007707) (lf 7453277316283856453644) (lf 1007707) (lf 1007707))) (node (node (lf 1812111379) (lf 1026920779927552054) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276715) (lf 786508) (lf 105015911276715) (lf 105015911276715)) (node (lf 6913040483) (lf 126450683084876) (lf 6913040483) (lf 6913040483)) (node (lf 3375389) (lf 8781559987581718446100) (lf 3375389) (lf 3375389))) (node (node (lf 4228112411) (lf 1053967666459263076) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 1116987273641721900) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 87970997559318) (lf 1908841) (lf 1908841)) (node (lf 3375437) (lf 7453250302382673575962) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597575) (lf 109960491499544) (lf 999900283486847014) (lf 1597575)) (node (lf 8633859947400709554314) (lf 426012) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7969930299079227113608) (lf 100061598629942) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1007715) (lf 936859782294880264) (lf 1007715) (lf 1007715))) (node (node (lf 42334217674757) (lf 15301959780) (lf 999917876880851032) (lf 42334217674757)) (node (lf 12282388627) (lf 15301640244) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 105559559454784) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203706269886) (lf 6272568606372032331796) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 29138736029701) (lf 105559156588555) (lf 29138736029701) (lf 29138736029701)) (node (lf 69823350956079) (lf 16643981402) (lf 69823350956079) (lf 69823350956079)) (node (lf 1876069) (lf 136347495645270) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 999887088273571862) (lf 3309867) (lf 3309867))) (node (node (lf 105563922088080) (lf 13422362648) (lf 105563922088080) (lf 105563922088080)) (node (lf 11953940559313576148996) (lf 105558217064500) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136355080077512) (lf 909820591472197674) (lf 136355080077512) (lf 136355080077512)) (node (lf 3342687) (lf 972867690203643940) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483200005) (lf 94560953008139) (lf 7453277332776530870314) (lf 2483200005)) (node (lf 97318390292621) (lf 100060658843676) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 9371972910223507357750) (lf 42336231399437) (lf 42336231399437)) (node (lf 958517) (lf 7231790286609372577804) (lf 958517) (lf 958517))) (node (node (lf 81605370723245044590002182) (lf 1026915279751708683) (lf 8781695118660283990078) (lf 81605370723245044590002182)) (node (lf 105015777091763) (lf 139650191573046) (lf 105015777091763) (lf 105015777091763)) (node (lf 16644776136) (lf 1117002666804346952) (lf 16644776136) (lf 16644776136)) (node (lf 3178761) (lf 114359947919380) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488019) (lf 9328869462) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911309487) (lf 139654620758136) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892455) (lf 136347495694426) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 909828289865531414) (lf 3424567) (lf 3424567))) (node (node (lf 15235063971) (lf 837769590141796376) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 139646433067060) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071985919098699946) (lf 6272523563778688778248) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3391851) (lf 127555698163816) (lf 3391851) (lf 3391851)))) (node (node (node (lf 319495) (lf 9328918556) (lf 114361558761520) (lf 319495)) (node (lf 7449468967) (lf 126450683002908) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 102261024456762) (lf 13893198023) (lf 13893198023)) (node (lf 17114783927) (lf 7453178237092054122508) (lf 17114783927) (lf 17114783927))) (node (node (lf 1187857) (lf 125351036878859) (lf 8781695123058330501190) (lf 1187857)) (node (lf 9076626847213796245654) (lf 12885688384) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909938767) (lf 9150611991234194735176) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195157) (lf 7969786154746709934100) (lf 3195157) (lf 3195157))) (node (node (lf 50029725442067) (lf 126450683035659) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691389089) (lf 94564040409132) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407277777063) (lf 8634112179761805312100) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522881) (lf 972891878788366358) (lf 3522881) (lf 3522881))) (node (node (lf 125355869642914) (lf 1026930672914726936) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035941177349128326) (lf 1117018059967332404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523735087) (lf 7453178234893030866952) (lf 8523735087) (lf 8523735087)) (node (lf 3375481) (lf 999910178688843850) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 3473791) (lf 7453376408669798318116) (lf 286739)) (node (lf 58827831877675) (lf 139646433181720) (lf 58827831877675) (lf 58827831877675)) (node (lf 128107668906183) (lf 900819987475267638) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315726385) (lf 891813890416492552) (lf 7315726385) (lf 7315726385))) (node (node (lf 221195) (lf 12885426187) (lf 909835988728627270) (lf 221195)) (node (lf 105564995961004) (lf 125355869110316) (lf 105564995961004) (lf 105564995961004)) (node (lf 1777861) (lf 9371999934020294885434) (lf 1777861) (lf 1777861)) (node (lf 2089087) (lf 114361558466572) (lf 2089087) (lf 2089087))) (node (node (lf 12013707411) (lf 1116992772206690358) (lf 12013707411) (lf 12013707411)) (node (lf 104466155454634) (lf 17046683724) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181459523) (lf 1035953265466703948) (lf 7181459523) (lf 7181459523)) (node (lf 3522845) (lf 8191327227616722354196) (lf 3522845) (lf 3522845))) (node (node (lf 6375858207) (lf 1117021359777448042) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 9371999926323713490988) (lf 14161600707) (lf 14161600707)) (node (lf 8121032807) (lf 999883787524096026) (lf 8121032807) (lf 8121032807)) (node (lf 3359063) (lf 999900282681540634) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 9060433944) (lf 7453340380972290916390) (lf 1335443)) (node (lf 1417261) (lf 737308) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1116992771199778870) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 999913475613114376) (lf 811059) (lf 811059))) (node (node (lf 95117487743109) (lf 16644104312) (lf 1071978769453793374) (lf 95117487743109)) (node (lf 29140480991253) (lf 17046683700) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 1116998268757950528) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 936831195797438484) (lf 3195139) (lf 3195139))) (node (node (lf 10182836931262867980292) (lf 109960223211592) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 69823216705591) (lf 15704342624) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304280644) (lf 128649974775894) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457325) (lf 828752501456273430) (lf 3457325) (lf 3457325))) (node (node (lf 105563922088080) (lf 786456) (lf 105563922088080) (lf 105563922088080)) (node (lf 15369543875) (lf 1026926274868150324) (lf 15369543875) (lf 15369543875)) (node (lf 109412288176133265261609034) (lf 13960151163) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3490145) (lf 909818394931970086) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000343173) (lf 100059182235659) (lf 1044936280029069354) (lf 10000343173)) (node (lf 96768634470540) (lf 102259682131996) (lf 96768634470540) (lf 96768634470540)) (node (lf 1495254455082844172) (lf 7379562422871689527354) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 8121147479) (lf 7969660049559096819724) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433745) (lf 100064618266676) (lf 999913479639646276) (lf 1433745)) (node (lf 105015777091735) (lf 12482953274) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696389844703002650) (lf 1026930672914841672) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293449) (lf 6272631656766815633428) (lf 3293449) (lf 3293449))) (node (node (lf 100066162565254) (lf 125353654517846) (lf 100066162565254) (lf 100066162565254)) (node (lf 140200551833775) (lf 1116987273641361452) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731273252903) (lf 1117018059967332442) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506491) (lf 1044936278686892054) (lf 3506491) (lf 3506491))) (node (node (lf 12013887651) (lf 100062001020952) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 126450683002932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742765) (lf 720657313366704136) (lf 7315742765) (lf 7315742765)) (node (lf 3309935) (lf 114361961283646) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1368199) (lf 128652189450268) (lf 7453376415266868084784) (lf 1368199)) (node (lf 12819243183) (lf 126450683035676) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 1116994970222952506) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583272) (lf 909815095054909452) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 9731940489) (lf 837769590141796363) (lf 8781695125257353756746) (lf 9731940489)) (node (lf 12886417590) (lf 139650862661696) (lf 12886417590) (lf 12886417590)) (node (lf 17047478478) (lf 9371999941716876279880) (lf 17047478478) (lf 17047478478)) (node (lf 3227927) (lf 999900282278887444) (lf 3227927) (lf 3227927))) (node (node (lf 50031738707987) (lf 136347495645195) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115624272032) (lf 1116987273641558060) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407143526567) (lf 9371999957110039068772) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195205) (lf 8191327228716233981974) (lf 3195205) (lf 3195205))) (node (node (lf 1368103) (lf 126450682920984) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1144050653250650164) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361574202983892762670) (lf 101165808287752) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3473785) (lf 122059750637662) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 9328869383) (lf 828759099599880230) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 136347495694360) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455598217) (lf 100061330112566) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317522337840) (lf 999900281473581064) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 1269899) (lf 1106006) (lf 1044943977549987910) (lf 1269899)) (node (lf 1466419) (lf 12214255668) (lf 1466419) (lf 1466419)) (node (lf 118761350267028) (lf 1026926274868248640) (lf 118761350267028) (lf 118761350267028)) (node (lf 14093884496544902398014) (lf 7453367388276404027404) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14161207443) (lf 1026922976333217803) (lf 14161207443) (lf 14161207443)) (node (lf 855786745484361882) (lf 15435874390) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369789635) (lf 1053968763756265548) (lf 15369789635) (lf 15369789635)) (node (lf 3211559) (lf 747685509140365334) (lf 3211559) (lf 3211559))) (node (node (lf 14966595743) (lf 229400) (lf 14966595743) (lf 14966595743)) (node (lf 8338874188302428700867) (lf 1035927976698888244) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121032777) (lf 13959954549) (lf 8121032777) (lf 8121032777)) (node (lf 3539287) (lf 936859783502839834) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1089541) (lf 9328918552) (lf 8191246172719034187814) (lf 1089541)) (node (lf 59926403964941) (lf 16643981340) (lf 59926403964941) (lf 59926403964941)) (node (lf 99739700883462732043010058) (lf 1035927976699183158) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 5682263784414951669772) (lf 2023635) (lf 2023635))) (node (node (lf 94567463469188) (lf 17046790270) (lf 8560181067388035842110) (lf 94567463469188)) (node (lf 1387172460461588500) (lf 12214435894) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526426882121) (lf 1144019866924875840) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293443) (lf 6125012668180596998164) (lf 3293443) (lf 3293443))) (node (node (lf 30238650343447) (lf 125353654517836) (lf 30238650343447) (lf 30238650343447)) (node (lf 96114251522628260181950494) (lf 128658162139236) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 128108474425509) (lf 1144039658134208598) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375413) (lf 7453232285785140805654) (lf 3375413) (lf 3375413))) (node (node (lf 2885984291) (lf 16643981336) (lf 2885984291) (lf 2885984291)) (node (lf 15369543813) (lf 1026930672914726964) (lf 15369543813) (lf 15369543813)) (node (lf 131407411962059) (lf 999910175803162698) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424613) (lf 891809493980594224) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074117765) (lf 105557411463179) (lf 936859784576581674) (lf 11074117765)) (node (lf 3288719403) (lf 109957605818396) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 8486367067296275890234) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 720658413146783756) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695883) (lf 105562176487476) (lf 972891882009591878) (lf 1695883)) (node (lf 135802102669463) (lf 126456320278586) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 1117002666804461640) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 7969732111551181389844) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346057) (lf 136348770959446) (lf 48929945346057) (lf 48929945346057)) (node (lf 9371806279240076607646) (lf 9150404810258172526636) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 108203214782563847118798918) (lf 1144042956669141082) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244351) (lf 7453367393773962166294) (lf 3244351) (lf 3244351))) (node (node (lf 55528894275619) (lf 1035930175722176536) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 125351037190196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693645) (lf 936830095480487944) (lf 7315693645) (lf 7315693645)) (node (lf 3457393) (lf 999906880153960516) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9739988966106397196292) (lf 139647305891868) (lf 8781560002974881234992) (lf 9739988966106397196292)) (node (lf 16040452267) (lf 139646433230876) (lf 16040452267) (lf 16040452267)) (node (lf 114912791167120) (lf 1035930175722405946) (lf 114912791167120) (lf 114912791167120)) (node (lf 136905775325369) (lf 7453223273088327909388) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805715081) (lf 100061329932299) (lf 1044957173300133982) (lf 10805715081)) (node (lf 136352328261814) (lf 13422559304) (lf 136352328261814) (lf 136352328261814)) (node (lf 139652943691934) (lf 139646433149004) (lf 139652943691934) (lf 139652943691934)) (node (lf 3408153) (lf 7453367392674450538516) (lf 3408153) (lf 3408153))) (node (node (lf 102265185853578) (lf 125351037239307) (lf 102265185853578) (lf 102265185853578)) (node (lf 4765294659) (lf 1035922479141011500) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 9372063010803357253738) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227975) (lf 909815095994433562) (lf 3227975) (lf 3227975))) (node (node (lf 10847144912193109417990) (lf 6040502296) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745221) (lf 837769592289312822) (lf 57730333745221) (lf 57730333745221)) (node (lf 140203773485263) (lf 972865489569775624) (lf 140203773485263) (lf 140203773485263)) (node (lf 3219847) (lf 828753601907441700) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 1105944) (lf 891813892429758502) (lf 1597573)) (node (lf 129204227498147) (lf 1053968763756265496) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311039013001) (lf 1035927976699068470) (lf 119311039013001) (lf 119311039013001)) (node (lf 1007735) (lf 8781505937789120135176) (lf 1007735) (lf 1007735))) (node (node (lf 24740957921293) (lf 1138778) (lf 118761215950936) (lf 24740957921293)) (node (lf 3557187603) (lf 622644) (lf 3557187603) (lf 3557187603)) (node (lf 52232641470535) (lf 1026926274868330560) (lf 52232641470535) (lf 52232641470535)) (node (lf 140203773386943) (lf 8781559983183671934988) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1220629) (lf 105558217064459) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 786522) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007331) (lf 6443188310) (lf 15504007331) (lf 15504007331)) (node (lf 3162411) (lf 891800697216483350) (lf 3162411) (lf 3162411))) (node (node (lf 12819095703) (lf 426008) (lf 12819095703) (lf 12819095703)) (node (lf 55530505150531) (lf 102260353220660) (lf 55530505150531) (lf 55530505150531)) (node (lf 136904835899593) (lf 101166076616740) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473755) (lf 1044949473094860826) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630585349) (lf 139647037456408) (lf 1071971071664439334) (lf 4630585349)) (node (lf 11068532859376786292748) (lf 6040223772) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 113263322349706) (lf 1035927976699232310) (lf 113263322349706) (lf 113263322349706)) (node (lf 1728691) (lf 6272559594774731063308) (lf 1728691) (lf 1728691))) (node (node (lf 647185) (lf 94567328743468) (lf 8781560010671462629438) (lf 647185)) (node (lf 65425170161703) (lf 125356540198966) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287234073) (lf 109957203198024) (lf 53332287234073) (lf 53332287234073)) (node (lf 3482023) (lf 101165808386068) (lf 3482023) (lf 3482023))) (node (node (lf 84023517438318590189256710) (lf 136347495530507) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115691372719) (lf 136354877866086) (lf 106115691372719) (lf 106115691372719)) (node (lf 127558718603428) (lf 1144050653250650198) (lf 127558718603428) (lf 127558718603428)) (node (lf 3506485) (lf 7453250300183650320406) (lf 3506485) (lf 3506485))) (node (node (lf 6644097059) (lf 1144008871808172056) (lf 6644097059) (lf 6644097059)) (node (lf 47833655337027) (lf 6443073588) (lf 47833655337027) (lf 47833655337027)) (node (lf 130857656139978) (lf 130855843307630) (lf 130857656139978) (lf 130857656139978)) (node (lf 3359079) (lf 108864000491590) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221798021) (lf 9328836636) (lf 8781559999676346351658) (lf 13221798021)) (node (lf 3154468903) (lf 128649974611996) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 9150485882748046737466) (lf 14027448523) (lf 14027448523)) (node (lf 17114800375) (lf 7453160222693544607756) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433759) (lf 9060401204) (lf 8191327255104513048646) (lf 1433759)) (node (lf 135802505322647) (lf 109964048269376) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701911) (lf 1053952271081799752) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 6494019607249497178132) (lf 3260687) (lf 3260687))) (node (node (lf 1261056275853246472) (lf 139647305891926) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 21475369022) (lf 864785692495446060) (lf 21475369022) (lf 21475369022)) (node (lf 128108608643271) (lf 1144040757645852768) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375425) (lf 7969885235038023893014) (lf 3375425) (lf 3375425))) (node (node (lf 10773348923200854310916) (lf 105559156588568) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 927851487757353094) (lf 139646433181748) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7449960551) (lf 7010438362724686807048) (lf 7449960551) (lf 7449960551)) (node (lf 3391859) (lf 999907979665588294) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740205143287027277830) (lf 425995) (lf 909831590682116158) (lf 9740205143287027277830)) (node (lf 1450033) (lf 100067101294636) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1026922976333479994) (lf 1728595) (lf 1728595)) (node (lf 136905708208312) (lf 7453232280287582666764) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14027071633) (lf 100064886997046) (lf 14027071633) (lf 14027071633)) (node (lf 11585104751532957909034) (lf 136352864600136) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 23623114846) (lf 128649974726732) (lf 23623114846) (lf 23623114846)) (node (lf 3195163) (lf 7969885233938512265236) (lf 3195163) (lf 3195163))) (node (node (lf 156132597514252) (lf 139646433230859) (lf 156132597514252) (lf 156132597514252)) (node (lf 6644359235) (lf 1026915279752085548) (lf 6644359235) (lf 6644359235)) (node (lf 8781695141208057757862) (lf 114358605488140) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457353) (lf 7453223280784909303834) (lf 3457353) (lf 3457353))) (node (node (lf 819750800901554310) (lf 128649974693912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12101532535098123534344) (lf 9150422830154240180278) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1144045712696983758) (lf 828752500516749320) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 3441021) (lf 8560054952304818077732) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p30888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37c348833524130d6414951e980c648243d2871d03e2003c00291e8a413018c36786f324111c5638a81f6a52b1b7c3acc7cd0eb14a4e117828ca52304240c2809105fa0af40b8927b24021c028f7c015018e47bc357528f8f4a1c9a8f8c09923e14a36036814ca51701b40d0814aa50b01b40859284a513070c1275287821648da942c19302951df63ae877ca5070d9414952818386079293fc6db018d49f69308362a3f307048fc527b821204f2108c2fd042149e624084d9099d49b606f926ca4ef024410852518c86494293ac31f06b949ce1d8853ca4e3202c3a6c7fd0e9949be3e68724a4db0334149526b81e64972934c0fd05250f7e1c283dea4cf1c9c3d286d6a4cb03cc124828ca4c702540798249243149863f58762a4bf1e9435b525d84920a4292dc26d03fd496633792578d1a1fa43fe87faa4ab01b4929c10b02994946325866ea49f202c3cdc7fd0f3549362cc853ea497480439147eb8fda1faa924c6e1018d491e3ca87b1102145e6323829b05651c7e38f9179050d49160dd9215a42a476234bc65509be1a5a921c29b056149060cd8356a47f03c48ea51c188ca1812403c809100e470291ec46501c948e691c83568d5b03bc356523b81a2181291bc06d033e48da91cc0e10c0948de1678148a46b0d9c07b81a6a467084c918c0c723de1c82917c7f50e3d48b60778080a4571f9438c52298fca1b2a90fc067243d489e03280c723fe05123a5c8090e9548960708356a447191c15891bf0cdd48860278082a43f00ec03b46d38fee1b4a892c6330d1a44943ee521d8d8a1a5a90dd1110f65486602b80b0a42f024403381bb241a4856109871723fb1fdc3904715a3fa1c6235cc06724191ab604a804d0161001e38a871d0d5a1ae4363877b000d1dde36e80c68d67031c36c86dd0d5a1acc3638777000f001c03d52138fca1dda908c7152419483e38e87a50ef548360dd81f2a4170df425283d6a41301dc001813ca40f01448a75205809e0202901c09b08be0392900c7e50ddd47fe37791fd8fca1b72003c00707a147ee02b81e4a3ab02548ea46eb8fea1baa8ebc077018e475c36351f984f201bc16681fea3ef1f3438151e5a3ca1c528fac185027947ce3fa87148dff1fdc37f51f1838608b23b9c7f50ee547be3fb86da82ef025c0bb51ed819a0a328f5c10b02911bc637887cd0e3547a609e807723cf1bac8f2c7f50d8d478e3fb86e683db02640f65161813645828f0c6b90e39477e0268080a3bb202c3e3c7fd0f8d476e38e80c70d721b820f6c2750451079e0f3801d03d947660dd81f0a3af1fd436c51d580aa02c23ebc06f04f207040ff408780d6021a35fc6bf0fad2dee3278b7aa3a7444c33651d180e20e141f151cf803e00cc0f2513580a644d28e6c6950d8b201c36287f98ff21a328e5c0f7010105e604b8178a22b192c88a4749897a165c8c646c38d861d228d6d1ad0e9547260e581cd0c81471e26291c58b3a19ea8e1c16902f94706325873aa37f1fa439cc7fd0e7146f613f835ca37703fc0d651b98cb20f1c25451b18d1a13fc8d887faa36f198c176867e8d831ebc360876506bd46d632b8696a3671d7c3a1c8090e8546c63fe87aa8e771a0c34b46bd8e760d7c35e8762a35f201c8d6c8090e6d46ae15991678d1a459c39d46718c8619c28d4c13b05851f863f086328f331e644048706a34f197c35151a581fe0dca8d1c8090f3146863cc88090fcd467e35e874705851e3e404878ea33b0c4418982a9044d466e38591998fda1cea8cbc1d104ee089a8cac65d096a464e09d84aaa32309cc113518f8d061a4c308880710121f428c6c66d231713ec23ec7eb0fda1eb2239c47301a211f28c4c33d0621461e03580f9010146160d581a9032a0db28c1c10f026144ee1c6913aa303026c233838d088945fe0858130a2fb38b471883f11c4545ee098802f03d145e63fa8730a2ef033406884f0a2eb068427847538fea1d4a8b9c0d101c206a28b8c07107bd020e03580f7010545be3bc916d8f9a1bc22b4c55f0ad219028b5c0d701ba00d2299c6450a6645a634687b722cf1fb43ff5165838a071c320516380e2119c1ef516188d211128afc0710cf619841f3515d81ee456e0c981a6a2b311c40724f0188c6455a759cf0f1d6612747805157832e13c28aac0f7032606a28a9c0f722a301ac04041b181ee01ac20c8082835706c406681aaa29f01ac2108084a29b197c33f514b88c611ea8a4c29301be06b28a3c5a70b464516330867ea28701ac07c8084a28301ac20d8084a27f03f489ec36b052544ee04d8467087d44e60cb81a8a267026c1c3913289e711840388401070a0f82277c4f301c213ba897c461225d44de0cb846309e944d603580fb082e020a899c45f087d44c6230840d07bd44be206847aa25b1a341ae87fb0ffa1d82895c651098219c2894c687086a1734893c4cd0d1a1e64892c8090ff1448e13b8228a2430724112511f8d0e173421a85b2a23b190c337853122371fa43dac7fd0f69446611e872f8d1a1cbc3ec8800a22f1a1c21a84d2a22b19bc34a91138fce44464048806a21f190c32784bb0ce1443608d8174a217190c3288670a213120c2428034a20f17541418618a20b07241398206a2071a1c26c8481099944068808c0d097a30a2880c4b3096e303a87fc2830baa08f2336c6430cd9) (ReplayFast.packedGroup 6 0x1ac407580670086485c055801503be05ec1e585891de642d485e841124411b8602691ca810302047c49019208e3d04047818705fa0424033826503760af410b87030e461c843f287f70dde1d540a2929d066e0d642748fb920e603dc0cb81a68103096c1cd8edb0eb63e1c79f8e83011e061c08482bd07923ff4028806b010203ec82b43c981d6019c03581b5008607c438e87a50dc21adc37980c7002a05141ba83c920aa44c482b475b84b602440dd875b1e26397c17e82170e421fdc3998f47046603ac143835905dd47561778fc08eb70af40dd809100ce096c3ad8e670466485289bd15300a23dfa3adc2bd03760244033825b05fa1d6a76dc25b00d640547c18f371cfe02440c382fd021208cc10a87270f4a1c140b8817b1f5e3b6c07b920487cf061c03382bd24f50e6e02680ef016702540594335866a0e6c817906b1f22414470d83e71ea542ce02a903b812a03c405943e7a0763f321efc06707be0f9c36385470fea48421efc07700fe00fc1f483df216540ee07681bb011e0964078903b02a63bcc8ea822f04261c843fb873325fa0a1a81dc109030a03b40dd808f04b2019c81d92170426151c39187210fca1fdc36586ef0db6487c03b807f027e031c779803707d20f0c2288131216a008c01883e0a07703c47b2c095045e08c490c900a8e07023c984439b866a0e6c80c90151c063e0c79b809105fa061c084870302e63d947d74ff986661a3c2774f6581da018c048825b01e21f3439087f70db63d94063903b08a2455a7b2c7210fee1d5436d930e8f9b024404a8217042a06dc11792191ff11c0e17e809104b61c0c3e68725042e08540d981b7045e47ec7fc47018212061c076806305fa024412d870102e63d5c81d8faf01e244e27abcf57244e051427586f325f20cda7abc4e909ce4a5419b470180c6024438087030fca1f34377872524f608540a9822f1f5e48fc76d439b866a019c132839b057a3c4c7a08de11e7e023c0c380ed05fa06ec10b87230e421f943fb86cb0e321b6c3aa81f3018e151c2288f571eca3c840c380f1032e44dc8ecc359034d44de0cb826506663d6e34784f49eaf03b4063845108b23d8c7ad80f509e63d5c01f807b20730fa423d439b84ca019c1cd8de71f123e1c78980ed012206ec0c591d923d23ddc38c81530fca3ae4391923f045e084a1cdc26500ce023c980818704ca02548238f3f1c0e03b47da91e901e2054c770805501650cd61cd92ff066a491480c90151c063e0c73f825b01220bf40c38233042a1c843fb86db0eaa3ebc987903b25fa096c199868f226e40e2987c0ed00c6096c06384eb06664bf61ac81aaa48b0af497e8f12866b0e6c922839b25fe023c0c383352032405473f825b05fa08cc10a87210fee1d5494e930d86b206ac7d74335830e023c0338265066a38248238f411d0e0bf40dd810901d200e410b87230e421f943fb86b10e321b6c00a81f9018e4c2e1ba83cb0a8e1144837930580e20f9a19ac26500ce023c19a930185fa06ec3adc2170e461f9438c91d8866b3cfc70380ed1f6a4c041328187011e0d6419a905b032e4c142784335821209940338187011e4c2c19a87570eb61f943d286ef0dc2051427380c6a617099427584e925710e6e817906b1f22414470d8f531d2a019c12c808f037603b40c28109007208cc10992170e461c8439385470fca1fdc3d286b10d961b6c36b801500f6031c056839b077a42cc85a84f3217549167c18f891cce3e1c0338265011a08cc92252ffa5fe2aea984c17324df49bc10b5307832e13da982c06708a211b4238871520aa155482f5303a2e613da980c1ab1f694bfe97f8f83057a3c4a97fc08f030e4bf480c90151e6e39fc12d82fd021208cc0b9821524df49bc38152fd830e023c0338265057a3d046f08f3f1cbe03b417e81bb0072085c39187210fca1fdc36586db00f6031c1f484511e423d8c97dc0ff08ed4be63d2875aa5ef09940338187253a476438c87e50ead4bd681092f3857a3d1a3c2c75d0f094bc602891868dfb1fd437e52ef8fca1c4c38c81df0b1207ca92fc01524be1c72976c25125d703cc14952e980de064c1698148a5cf064c07252e5819a034427c5231a462085a891c09922454b8e035805101094b862659124a5bf11b42c252a381c24a8a96ec04d22a51b7e36f80c6a5b701448a9529180ce4a4296cc10108c2039296bc48122514b5608092d388c60392968c1490036472a954c27105251b7603180c700c61b743f286ef255204f2967c7730d8d1f6e3ed87690ece0d8a966c6ff0ee94b2e037840b0ad60f9238ac715018d4b2612f91d8a58b040496252c78eea1e063fb8780a58b026413580e48883026c22046d980c6031c36c87f50d8e01ec00291daa58703f40d452c182d220728ffc0c723fe04fa222c09b08894afe037826d01c94ae60c3808f25714af606880e305214aee15e91e8a573042415e9226a56f00e405652b581a20a4a959d2290e454a9e0768453254d4ac607684590a9e4a9a957c0c70dba48a403d46e38dc6031a956c691066d4aae06680df05214aa615c81fea54f0fd4359c0630d654a9636c80c6a3b7476c0f95295a52a031a951c0df0c090bce33c82f28fbf1ff43ef8632a543102423d529f80c600f403b529d85fa0cc294dd2290e694a66031803f07f601e294bc183019a)) (q (ReplayFast.packedGroup 6 0x48b273fc215037609641de8081057239fc733823304261c8c91592349cff06ec12c8e7f042e084c17e82331d290ef610a808105720ef48358f89208e098417e81bb23bf085c73fc723245607c21dec39b042a020473f8f871c0e0ef47da51db81ea02c21ded051030e023c15c90b31dc2041c1de81b51e6e3ff28dac07b05da40ee1f484c6a05f11442a383e9078a0f9482a43bda1663b8401d80ed04b2019c0f8871723c21b3c924845100f61abc1f48375077a3d968b890549cff08540408e7f1eca3f327c1c21723fa1d527b2c1bb04b20ae491a871723fa085c17e8f769cff06ec12c82b901e239fc91a871723fa3d941094e7f857239fa79bc057207539fe07881bb04b248d438b91fd042e084c17e822f04623dfc701c05701610ba6083875a85c30b8431c82e88f9b07dc380d20f07a1085604082b91f0640bc80a901905fa09843808e7f046608543928759261a490a380d02f202a406404082b90736380c7d78f830e023cdc0c9818705fa03c413081a70f9a0d64392875906611b7603786dc9eaf063c7ab46e784ae1b9a001c261000545f603391da8e2b019c38a517b8d06487288ac093254d202612c92b0800f01a4003475b84c21d6a108c0910421201613292b89007115490548018d0644523ffc58722f91ff602d917a8fef03f48a447f581f2477a3f6c07125b11f9604692b68fc7097c90b47e180b607923ecc683236901ee031807a80ef018c03b407d80c601f203cc06300f101fe031807e8b671a142d945b58d0a16d22d8c6850b6116be34285ae89ab1a1c26a44d18d0e1342266c687099905c6047817083e3019c0f840ad811a02b2109c091042505ce047817287a701a41e943d180d20f42055c08d015510e60498438879f01a41e743d780d20f5a1eac06907a907d603381f483f3019c0fc41f380ce07ca0fbc06703ed05160328144827f019409f414180ca05020a1c065028504f6032813c886f024c21b42b58c8e0ad2159c64705650ade32382b68563191c15842178122085a21dc093087519be321866e8d271a0c34942ff8d120bfa269c68709a5133e34384ce860b1a2418243038d120c0a180c689060119ce32186728d2b1a0c34a421581220852297c6450a5d14c632285308f9f01b490247cb8fda1f823c9c7ed0f251d1e3f687468df31fb437c47b78fda1eda3d8c7fd0fc51e263fe87888e571ff439547098ffa1c22358c7e50d611c4e3f287128dd31f9437447698fea4a92355c7f50d551d9e3b487668ea31da43a847418ed21d02387c7690e1d1bee3b486fa8f5f1ec43d747a18f621e823cac7b10f291e363d8878c8e1b1ec438647c58fb21f2a3e1c7d90f851e2e3ec878a8eff1f643bf47b98fb21ee235dc8090d750e0e40483828f7f20243e247a790121efa3aec75d0f4d1dc63ae87708f4b1e943e746af8fee1aba3b7c7f70edd1c463fb87108d1b201434647fb90061a323f1c7fb0d191f76400868c8ed71ffc34646338fc618ca35dc7dd0c650e0e3b58382802b1aec00a46b78d6e005235ac6b500291ac635880148d5f1abc00a46ab8d560052921c2fd030e0984198523580ce4b228fac10900ca47d2916c05b0261486623092caa41b01bc92d52078c8e490a8f5c68724f11a5e3418696a38f065491a51978cc2471a8c8c099232d460e04c9190a2c7016c8c1513180e244c2897c0fb225d448607f914a887f026c21f40b7812a02da0ffc06f03fd110e04d8442840f01bc103420380de080a100c06f040108160378204845b0264116422581320892113c099044d08a604c8228a21b0264890422b813208aa1f0c07107c105460368150811301ac04440b1812a02c205ac0950169052e036814a810b01ac0425105812e44320bac09702e90f8e03883e287cb01c41f250bd871a458a393c05122851c7e07d92068363014c0d8470580de4412063c27d2479020604080c70dde3f32373c71f04251b8636487f70dce04aa0a6c06d0dc1031e04080c7029a3e2480c90471d0e023c0c3826505fa06ec10b87270f4a1c1485e414d8dde3ddc7d7814d1f691c8628b8396829b096c03681bb23f6053238cc22f03c91b6e6ea817b1b951b2e0c9806d23d5031e04080c71f72052603681930292006c81d40c78102031c3778fb4866b148401a40c7866a020490c8faf1eee01b406392531d89031e12d809103760bf410b87210fee1b6c39187e50e321b2c358818700ce041c6f980ed0076031c906801500f611442a3837507820fa41f08fd8a43f03b490f521981021bbe0c9814f80da053a19ac0810dde3e2480c9047011e061c17e82650376085c39387a50e0a0cd474390bda17a3ee490ac06d0326052285ec08f0206042c0b8817b1dc51bbe04086ef217a41cc7da521180ce4bbc39150bda0e60cd485e8f76a3f7040c085875b239739bc0bd8ec4a17b06ec85e82331cdd42f612d8e6f01d6000c0bd90bd009e3b12001c09105fa085c39387a50dae1d6c00180aaa17b39bc0bd917f1d8941ce036819325a11cce10987210fee1ccc8ec82869db708cc1188e768eb702440c382fd24de05c2377d1551f5d0cd6026806d2459020619a8081205e41ac7c890511ea63f340dd8109030a023c12c806725ba3a54075823304261c843fb86db018e1bbc38ed2db20151bbe12c808f037608cc10987270f4a1b5c39187e50e26) (ReplayFast.packedGroup 6 0x3a7c8e582fd009e085c8fe927f08b63a64206808495b34b4413880910d5a08bc89782130626170c8fe927f15b20bf485f845b21694b460c38fcca597472c17e87cf042e397c39192b7a4020f9a958c00f01be06b4144836b1d1a1ab4708524586b20dac92182b90d964bd2907c26f06d20a4a7d7d20f1f5d484602a80b2a41f003c81087f786d61fda8dac35522b30a8c18a507586ca09bc149507186f6003a836c5c5038e14540f44f8983463e22835c6070c0a419628d85c4a08f0ddc1e7437b80d61fd2007c00f06f64192063c19f00da031a80cc14b006245c21bdc00f06f6412a10ac47104293ee623693049f1309f48ac4f4188da0f92771c5150b893a1e90783d49b2b146c2c0437b801e0dec7c546cf88da45c210ac69f1b25003e00782150d9e40646ca8fb89c1308d48354d95a08e3e24743819506ce471c70480e9007246d477192871e820614908815720e2124c8368d9520ea19e417c4d9584be0fec03d86c723e63fa435c80d501b6033c6ca522d80b649128dac195236a054c7b28f40a36b05ec083803901d246d28a7d207235a0bfa73fd2871c95106620c80868e6703ec8a746cf9cfe085400786cf1f0e399c7bb81bb032a471c6f3873301fe3e5a367c00f06f63ed41b381952376415a10ac00f0d9e08547dc521d88c245c2908c08f0212097c0dd806700ee1b1c8f987690d564c2c35c506f8de207e282fc13f22da1ad282dc46108e91b3e1cd800f20de405470386cf1dc2015492990568d9f3ed482b80f500763e1c076808f04b2019c04a819506ce476479f818502a61b3c90f82b90d8e1da4908905f08ba3c0482d521188a209f4072835500e21a7c82a845920b547660ca8f64a0ef1d2c3fc506fa0de03c483b51d5870a45c2874c033077141de1bd8f76a0df003c1bd92b71eed36a60f987170ede0e9a6d3c4a5028936562a6854f20ee4ac48374d9384fa181a3f2c1a309e11b9e27890e88a1b0e149824025804a07921bdce7f0376095c048800f06321434076837b1b4e364c6ca8e6f0466084c373928f0dae1f942e987189b4f003c6d480ff1b4e426a817c07700723a327f4c1bb23e648bc0f88217057236ae17d83529b530dec2868e7f001e06540dd8733256e3a32399c0ed04ae0244119873286f70dec7e08da906f6003c73f850d1b5640bc76292871e42055c7f280550376095c7f482b923aa48d27f4c05501da06ec12b809101623cdc1178fa504261b9c01e921106b20bcc7f4502f82a63c849338fc09b570dec2868e7f001e36ac8178fc0a2c70ddc7ec502fa50e3c8493c82b9205e3e9479b80cf019a03b490b9163045e0c54916921c9e6f015c0594dab86f614348178fa500ae39fc0dd82571d8a487c363922f042608bc0588da981ea3f8a1bdc50d01da39fc0dd8091001e0654078821523b203b418c8ee9020e36a46d5837b1e6e401a964d16503d54ae6914807aa52b0e141f051d58e2e47f495c8212a05f03b412b823124153b6e90f803b0dc1369635d87368a1b39fc0dd82570122003c94a850d1cde08cc07591d48a1b14340758dcb1d1a06ec12b836725b63b6c1098723245640ba286c1bb04ae02446d28dcb046614326d2c31901ee471c6d292a780a245426d2c1bb04ae4a9c76d8da91b563a346d29006a05f07c415c82ee8a1b084c373872306b248ac0f882b905de38421bdc1bb00ce095c0488231205e011c3f1821324221c8c389922b0d62077c0ee81f10a1a174414c865b06be1d843da87df06f614ba95cc22f01614ade0ca92b386ce06ba8eac2130dce1c8c1ac922b03e20ae48ea4da584261c8c38980431b494ac613e846f01c94a9e048902f0dce08cc73b51d9a47e08bc8ec86e6a52b4a541cd8df2a54b07940e385c4a53b17443d85295801e0e6c10a8e10a4f71a7c27b5279a46a1bc48fa526f882a11d2319c7950c65499e167925b833e053a929c0f5016549163fe9163026214dc088864105a219d417a522d86b20d4a73fce7f1f5d487612b8091050e1b9c39a8005245201da90bc055016d482e0db803d042648169598076a36b1b8403b506b808606dc0559267042540be0488231036e1b9a73fce7f001d1ba6374812a9ecb0b3c0a74e7fa042369e1b381aa9b4b077c2e887198d1a0e2e3b3835e87130e2c1c486408d9f01dc8f391f4842b0d9c0788081832a069a007c081042a003c7c486cf208d1bf636286928d9f41ac0dd826105fa0ae48ef43c981ee0f0e027915085d305ec174400f801e39fc7da43bd8ff608ee3d784fa801f020410a8e7f1f0e0ef474183c320a20ae41e48e07007203ac0c3808f04b2019c00791e10d9e492403d845107d24bec82b412f88921e343fd400f8326061c12c82b903e207dc00781b51ffa1c640978ee102e3042c0a5412f807203ac0478da51b4e0964033817124fe1b4c8f186ff025d05c601c80eb1b4a369c7b286c70d921bf436991e3025f05c4055823b0ed64664903812e9ecb40bc03d471982f6481477043c987924b6c7fe43c981d609640da823903e247cc398828706b245721e1d05105c23cfc15c80eb04b2061c04781090792381c8f481531dc200e41e181b51ffa016c0ab905903661c6497e803901d60a1c39a9229236a06aa1e1c06703e21c6c8f0916d0d9e49240a2845100f61adc1f483c306ea3d921e4c25925b60f247fe52058216))) (q (q (ReplayFast.packedGroup 6 0xf042a38e971fb10dee0018081017202f40738faf001e0dec3fb8ee9020e00ec83f81bb00ce0bf410b8723245248ac358807d0d720dd41f483c10a8e423c74bc46107c10dee0dd90bb05fa085c391920107ce3d8c1e5909a8103000c7d7800f0102379c073837b1cce3e5c7bb92db01123dfc2068421046a3e547ce854f0fc50206001800f0d5a0202743c05524a51ab63568fc1032a0da407381a69cff1f2c3ce84cc8d5b09bc07392828103003c04086ad1cef27646f94e2ba46a265e15c928c8d5b02040078faf00061ab436dc3c91c211ab605e80e713b20f2c356414d9d8a041c3ad8fcc825741fc0dd83de81033ebc007800301ce02f44cb808123960dec6f940818db604ac0408e8d029a3842040c1bb01021ab2095c1bb07961ab496e8e950256397a356c1bb1c363784095c2fd07ce492c10b40819d1a1ab411782130e4641fc95b8f468007003c001812b20960d947da80fd010104ae001904b00063ebc095800f1f0e41440c3826525763cfc7da86ab81fa0f2a1e2c05522fd05ae74381f48257000c0078e071f0e2764770837b1d0601060bd899680073ebc0078003008204ac0b583c51ccd17b60808292878b00e403b86c71f1606ec12f922f042608bc137836523da3fa20b5c12b1f1603cc137836524ca3dfc137825f2526482a095c3c50312060c137825f03760244033812b0bda39bc7f3803900ee1b1c8f9922f246a1ae410b82b90a8e0bec0b583570d561a7c1ba8feb0aaa3ee47ec45ed825638ac1e2818304de097c1b485ec9c570f140c2818304de097c1b28fe90d8e4a7c03b8039007638ac73f8e5e9c570d9413792651e6247647d24ad9880a0f821e2c12b15b20f147e04ad982560f14137825f06d206542f6cfe90d8e40ba1e2c1bb04be0f14109822f042e0bec13783651b960a340668fe906a61b1c15c807724f200e472f412b82563f042f686c704be06ec9178213045e03cc1378365051917b6079826f253e4bac1b2925d200d04ae1b4826f25d5010600780410bda060c7bb80fd02563e2a2f6c0030082003c7d785ed1f22399c01c825f03760f1403b82170d8e47cc91a831b1f163ddc1b589a48bdb03cc12f92631efe482c11780b48083000c7d7800f008203cc07e810121764b4412f81bb05fa0f1410b416382c60f2c1efc5ed1d190f2e0c9812a849339dc1748ed482c7397c1748eac82570dac0d3404180063ebc12f81bb001e09241e5818725a2010474a803900ee1b1c36491f3245e478c91a82170572058c0b586cb02563bca020c18725a2097c0dd8041247e3bcc083803b00ee1b1c364922f23c6085c0b1812a87973ebc001825f0376024403383cb078a085c17e8e95007201dc363876908a211e485d43c584be0244033872323fa48a4915927f00ee01fc35c8451007e00e41f483c50a8e3a5c94a8e988797003c7d7800304922b6412f80411f9a01b412f81bb0122019c91f8ef3020e00ec03b86c723e61da435586b908a20dd41e583df21692b6612f81bb0122019c17e82170e4647f49319229245649fc94f807700fe1ae4228803f07d20f142a3900d252a403a2f6c2e91dd1092612f81bb04923d4c17e82170e4648a494f80771e6200e42f6424984be2b648f482bd20fe0ae4177835904923d4c97b92f306d63c822f6d2631cbd092612f91e9057a41fc1b58fcc808308bc124920b2015000e7d7800f000601042f68de69bab17dc35045ed81f209bc2f6829293b303e41e145ed86ca3e2a020c5ed008241d470847cf93b249fa020c7cf241e06ec12f80411f811b5e28a853c80830274137836507860a348e5822f04264a3c36b80ab0082011477b91351e051f3e3e7837b1cdd372e0cf826f06ca0b3c1a947cf8f9e05347469153003648da3e7c19504de471c7a3825f0376019c0c287cf1d19276614691fd045e084a3e7c06b0122025435680e5045e11449194003801e000c2f6c0f90202389a001cfaf001e000c7c88de71eee4b7473385ed1e26457438ec36b1f1517b615e818b0bda0f2475c45ed84be06ec082813d0dda47f41098235226d000e7d7800f13b2000c2f68df304be382438e92f120151c7612f8e0903760ba4948871d0f9e4bc476a471da5e23cc22f6c09d04be06ec8e58df31f9a0bf410b872324020f9c3e78f208007097c0dd809100ce1b6c38e8e1b05fa061c17480032522085c6ea822f1bc21c8c39291fd0d9648ac3ac927f057207e492283370bda38ac138828c8e3b097c704871d03760ba497883c91da91b6e04e825f037605ec6e58e1b0db60bf410b87230e4a48043ac83e7248a456c6f04dcb9b960f247794dcb84be06ec17e82170e461c94900875907ce372c8ae836b248a3ba26e5c3c91d5927664ec8dcb1be63ebc0dd90711d3d372e4ec8faf04be06ec0078dcb1c360bf43ad9291042e041c6f087251baa064c3ac9245034d3a7e74a875b2522041c72f87cf1c95372e9588e9e93b33ebc4ec8df304be06ec1cd92cb1d2927664ec8faf04be06ec04880671d3e386c6e582fd030e025410b872323fa480493f83e708a2378485fc06d25cd3a7e7d7825f03760244033806b25ba3a5417e8187042e1c8c8fe920124fe0f9c2288e5f03260394189882495b3061c0c28f5293b33ebc007827125622b6470d82fd0626170c4ec4ad9a5a209c412f81bb0122019c7f18ad91d2a) (ReplayFast.packedGroup 6 0x3e0e8cc87629eff0ce4151830e9eef2ab47abc593154d3d4e28385309e7f1ebc4084f318bc21a52789c7090f553c1e2e887f89e0b09d41aa4ef7871a0f82779c6470fb93ba63ee86bf0c313b8614c874105611c962e5872489ab13a426a45b38b9216ca76ac31f06053b162e9876a9d730a6419282c29d5b1f743e285b49d3f088418a45b38bc216ca74ec5150b7d3a5638687fa9d1b1eac27d4e8389b6134273bc7f10ce139be31883049c57192c3384e298ba6112a70dc5190a2e00d2704c093012217242d94e07a4c20d7a6f9c283047d379e3e287dc9bc3164c336493986320d7a3fac7f50ba624e26e5c2210b81265e346861f0ce1259e3fc829b0e960c12435d2570cd91fde110830e8feb21ac04780930d961c1c38791a312ce1a1c269861d0d191f3e14d83048ef7070c113475b812602342254725812602442b947038fd61f2236dd2570ce11b2e047808d02fd1aae8f5879d0fd619c22b9c5090b6913ae13a830b24810f2e033877b242647843bb800b03e50f1604a80f101c90f0600d81e486f7016405942e985fa0cda0eec05b03d105361be83f502930f44967807a8257065c07f92d2820f0194252880322de0512058c03f01da0fec03d40818a3616fa039c0f90097014c8a0400f83160af409e4003801e000c03990151f6a412c07e804b07963cfa025c04b1c0e02040ab849120b102060258e071dc2054c3558f3e80973ed482b8f8725e23ff489a9053009603e40da808f00ce27649078ee1011241440838421081a099482e90550a9e0ddc92f81f280e7000c0078faf0256039c040807301d205247f18e6f1f823ddc12f81bb00ce02c40a68f21250e042c7e682fd042e1c8c9158e2a829b05341bd8fcc829b097c0dd82fd057a477a058cf770d963b140ac8fe501623f3491b8dcb022a0c52058c10701220bf43ad8217024a1c8c93187130d623e940ee822f0162006c02c82e922c63f4a0a4c14d0fee3e2c3fb81491d0e3a320a6c7f7213502060408f77010204ac7d7800f1cee06ec6f98fc100d6039c3fa91cb20ea0532040c3c501021b6a124c41f011104ae124812b1eed0ba6204928d05ae4872095c249001e3f8c1e0812a834b067c0a5412b801e000c7d7812b04923f8c174857309d6037c0d2810b0e051c7608082908e07040412f81bb1f9a0bf410b87250eb2265c904924289d705c49688fcd05fa097c0dd8067012213ac790457384924b440078faf1fc61ab47e681bb04be037c2f682fd042e1c943ac8572866b148c19a46ad88c613c22b9c3591ff115b62b685730c8113ae08482bd0e063d5c7f342e984be06ec03386cb1f8213ac7f192670376019c17480df0bd90ba69688fcd0082114408086cb00da3b141748e6f09e202547f380e508ba09c47f544eb9f821b2c1ac836525a23f3417e80410e3a085c06f81a10e4a1d6419984eb0d1e114483586ac89d7041c38184eb1fcd1c761ac806d05fa010410b84510e4a1d6492182b902a200a400d91fb01e6039414480b08d973c840a98ec4849304ac7d78003001e09247cb871d078603f406f80e1032a064c0cb8f911e263e6c0ab86cb1f32116423d84091f291b2e12f81bb00ce02440c587ce8493003c0018faf0256092407e920f0d95149629286408d9703f48a4825f03760dac704907e87bf03f4908424981fa05263fb824903261b2c3fb8249032603f483f81a7037605241ef46ad9de63c1c782818708ba0102124c2491e8d0f0e07e81a6829306ec12f82fd042e1c943ac818706b20cc415c814925e509260a98ee8825704ac1248df287234c1421442499f5e003c7bb80f907864bc412f81bb0d5a4bc407c806b0fea472c124907507211ab61cd91cb0d5904ae7d7825f0376003c07e812b0792379c74181a704be06ec0338091030606540c981971c36378471482fd02120af47ab8702825704ac3fb8e10825704ac3fb8f8a9d070da470d8e0985fa3e0c92246ad9d1a382480343c5801e1fdc708800f0fee3e2c0078faf02571fdc07e839b241e04aa1c8ce951c12402a124c75b0492041c7048e4a85af0b2c16b838f87220e3c32040818fee003a020c09104c20bf49184003801e3ebc00180e7017a02040208e0701d23ed482b8e831f0e0f149318ffc878b0f143564e9987ea153c03e8e67a3ca07ca356c1b520a2058c79f83cb2095058e15e83e70de207c2020c0811f6a020400180bf017a3ebc007905700824884978913507d210342108ffd20a6415482e81b50a9e0ddc38081f2808302047c392dd1d0601047704081800602ec05e80e71f5e003c04080e902c63ddc7cb8e670d5a3a1c75c46ad80761ab41378369032a3fa4363807d1cbf0fa423946ad9f220dd478983cb1f150dd615e8105246a1bc409e41638006020407480bd01ce3ebc00783751cde3a740b186ad241e3a52365c369034d1ab60dd82fd042e1c8c90083e7250a397a0b1c1631d2a0f161b4826f0bd9058e0dd82fd042e1c8c90083e702c50dd60078375078a42cc74c43c586ea000c7d781bb017a003c3568fcd05fa085c391920107ce0f1479046ad837648fc11782130e4648ac91a82b90d961fdc97a907e86eb000c00786ad06e93a667f183c19f820dee13783650bd90dd600180811f5e06ec05c80bd00ce0dec7e68ec51fc60bf4083803b042e1c8c914922b0d620dd403e86b907d2)) (q (ReplayFast.packedGroup 6 0x40aa106c8b1121219bc3f48739240e2202105c7b70fa9028e40e85870416028c33e820d1161028e10580a3041b163c45540a38416035440e80d7116222ac32f808b1136182445b85e30146228a105c88b103a0354069820b0cc219941ab88b101ae035404d80990b26221c45388b71dc60cbc45686050bc2421a105c587041a164c2cb88a704162252106c81d0b0e19f4458420b8a2649ca0f5c6610cf905be1cc849682db399c03d416589ae13fa053c643097a1b6a001c0031115028e06b80d309be13dc857408b81ae035404d80990c6a198432f88be800708dc40e809b0132000c46689711282022c412898e811708dc001881d128225c44668819013602540458019013200ac04b8ee3131223ac0f581d91efa39d48038ffb02da05bc05380a304160834219409f8b3614f2001c003013e207442f80d701a6025c4a384f11179000e04f881d02ca251c428809b012e026400184c901a6032404b924482cb251c4608099012e083c42f81691f09029673084471eb1027e195881d01ae0354069809709e2027c32f8357014a3e3c841832f241605a443b40a5814a258c26f8974814b13642748980813f035c06984f10656207491880c9005a025c33f84c522e206a446488f302763c4404f886709b2218a04fc18901360254045809902d20594462881712c6137478c8e571e423c7c105820d013e02941be91ee91e720cc26c88369193025c7c788c9258220ca464c13b1e9922f60b48f8e90a30354424c02b03fd0cae47f885102d2240c45e89070d12035c069809709e223e48f584d90f42363c3fd4237903a212411b885111fe05a404a80971cca02a44794237a4622074424832b10ce258c32180d5012a0264015809702d20a843448f851cca3c4411b868d0ea20c0415e81ff1f0121368888694904b083c21a904a8657212419586430d1220943468741119221a442681d9240d232643186430d1220943fc91a301360264771886f10b6217c21a9102904b026c04c85cf0bb221bc77188688657212432186890656241c3fc91a311fe05a48f588f8865748c440e88490c861a2419585d90f621fa43468751054220941808169221612cc4a34825a462207442486430d120cac2ec87b10fd21944412816911912096918881d1092190c344832b0bb21ec43f48651104a23264a384b31bc1209619783192462207442488250c861a2419585d90ff2468c06b80d3013602648f5895f09e21a9431a85c4917f181c2e348258c861a2419585d90ff2468c45f896b104a47ac4a848bf8d1217643fc87bf0542035c069820f0a12456c6c685b1063205a42ee920b065b13c4353432b8ca2190c344809b012a022c04c80970baa1fec3d887af0fd244ac33884b306562544771894e86570a84107915b1f0a3cf4740904b065a0cac04f907f08aa13fa424c8bd103a48c406a802b03fe231415086430d12025c42488bf02d223247888f810d1a0af4486524583523dca464c09b01322322920c2b311971d043f986709193175c2e688c91dc6232a8fdc0950132093a8d4c53122cf1ee439e4ea7853204941594ea385320aca219c431086647ba484c6510c9a2422478d167240d234e3f48739240d215644081d9114d20968fd886e904710d4266481d903a21144108125110120760148019026248c404c80971046214442a881d109a0a8415987370e86217c1508ea6904700a400c813101aa00ac0ff923111a623c4411882491e3222c4698029003204c49188099012e3a8c09d889a91a723c4469829b05661cfc386817d02d223fa751cea31d4a0d9c7554ea78cba04ec1618ea39d4e0bf47514eb78cba46a2411c2a1012e208c41982b302d21cdc7518eb70e960af41805237803200ac0f25233812a0264128523181a600a40a8455d8aba190283bc7dd0d7e18426c6c6890132025c1828d8d20ed48863ee87b90a5d483e3e285b0a41725d419788fea413093c06a80c905250536229814ca3ff006401581e89bcf379c2d8493d8fba1afc30a4937813602642e485d30ba224f47718936a3f705a44b551e98d121ec28adc68922b5261e2e885c9130d478e32891e2a33f467c40651e58ba61fea8e3c741238d478e16186710d861fca486c7510601241e04d80990b9e1764483890ca3bf0a6c8d549079dc6241a8ecc0d501920a428e5c7b50f62189c29851c78fe619ba739c17b1ce5458e13981c904014576136912ea2b7173c10787f90e960bfa0e8c1cf03a219028a4d1030966450626c91378f363a32897c1c1040144b627b90bb819a11e285ad2c70875423e080847895b30e1456c428d81fa0dac146507f82123ed283ac19b061605e2838c6530d29417607e9059832e039282bc46f07c94156135824520a7070c1125051832a09bc1b483529ea717447a94807900e1f9a817c28322594056309900f8d7e1fba806ce4f02ae38d2805d24f099d3ff607f80f11c993fe62bb82069fd71ebc3fd4fe7813209d40724fe5a266392a7ecc105021238da7e9c11902f13f3635786c89f6b01948ff4faf846606ec93b4f9d80be14ec0f44f9b80be00d228ec51d1f3319a4320421384ae06dc11882129f2f038c0688201003a02127cac1990226054277bc4671ded3e460cd830b04ea0d4a7c5c5b11f0f0c64104830e852b1e84408879f0f8a17842d786210d250a3e14a80cf051d) (ReplayFast.packedGroup 6 0x1b8606c80cb25651b561418362815743241fd90da804b3abc2c180711f7e1e547db92d900e201b478f8105023e494c01d8e6d01d239dc37486d5015608bc0128fa30dc24a7a374ce7700e201b478f8105023e494c01d86e89cef01c473680e900da3c7c0378fad023e494c01d8f751cee3f2c0c592869cef008c06c817905f6036c065807106ca41d47d9929300de01c47d681bb04be03a490292768f2b160c038806d1e3e04140378fad023e3abc92980d90046487c12c86c7245e1bac0078fcb0f2a4b647368f7520ea05e47d982fb1f5d1e56038806d1e3e041408f925300de3b6c7d644a98c9e12a43ca8e76804b005c01252d98196005c0594eaf87d20374065847b00d601c4711458387d20374065847b0b0601ac7098eaf0b064b64038806b1c464bbe94a8e30a5b34bbc96c52f580da01ac6f152f3a01e18422c1d2ad0b064b6403884911df902b611c80aca5df19e481d52dd8a2614f2844c4a51055160e1f48eaf07de0374065806d0b0611dc7ac4583a5ba160a757d2d907d2124c844858301ba032c23a806d25ba3aba844c071255a3bf424992d89c1f1d0415b4e0d9c1a383c1fc90889c1b0fcc1f58e0ca5cf193c33852d9a55a160c03892e725d64bbc96c90d700e20fe424a90c8a5df01ac97783f307d6125471052ef80da4b747b352eb81b2032c0d451bf8cde46fc15952e780e24b9c77e83f31e114b9e0358dd6a5bb129444b52c780e24b1c84883f3213d4b4e1f992d2a5b301c40358df0a5a70fd487952d1837645f235cc25f0d714b2e4039250a58f01ac70952c18cbe19ea6e6ce27088e3732803c667200d232e4659178a56f189415952b1a1ae0ff486d52ad87d23c822c1c583114106f60df81bd0d7548c62a8866d0d761f9a2c1c8932462160a94ac3ed1c41160e449858307d20374065806b08f6131c716529180d6037406583e908f638b2941c5130a7d434e2d385a50a26150a2c1c58307d2224c26345838b06161c86983f325054a1e13292baa1c3224c45750d3912648c41f480dd019601c494845838b060fa406e80cb00e2434c87083fd07f64a1c948c47b21ad4a1e06e80cb00e2124c23d90c8a1c30fa4449923100e2224c26390e0a1a70fa444983ef07ea0fcc94384c721a54a1e1f983f50b060fa406e80cb092611ec879458387d2037406592870b060fd423d8f0a8b070fa406e80cb00e24a422bfc5830c6a15fa943c3e901ba032c0389287252311ec77e528787e6161c941c893115e49e68c58672a4bb0fbc8454f759eea05ec736525380e201b478f81531d85492e18482aca48b192c3495231897a12c44a9443786fa10da87ec7e921cb1ce415850e3802600140a4507f8cbe19f2822c76f0d913fd62e883bc9f0b198c176867c9ed312c444b4f5d9ea638968b382b09127224c06e80d909e1224e7ae889300da38947b7907f1126389406c80cb035e3fca712c06d1f0a38947b44f8580e2225c24e90d91c4b037406584789bcb01c4036806b1c66379424e8e249ebb224c7ae806d00e2429c84a8f4d093a225a7aec0dd01b219fc32f84f69127037406c8f5d09ee224a79ecebf02a63c720a2c1f90de20512449c4c501b2032c0368f3d112606bc1768f211f0a3da2449c4c51e7a19e403588931e4238ba449c07111253cf62628f3c91273fd44498fdea08701ac6fc489387ea224a70bce171e9a054c7775037a1c6410c81b854b2089438e87e90e30a9a439287ec54f0aaa43f2905c6630cf945ae11d873aa257178c349423b84762042836c35d1ff71d9c4094f7d9efa46527aecffb0cf201c403684c520da0bb4449912b22d63e147ae83f51ed545ae036806b1f0a378a895c4c51e4141fe1768f84a0db036406581af00e201ac4498f211bea3f6c1fa8ff0a0cb0cf41b8504b89e21a92803c06f00da0d2c15182ea9ff7197c06e80d90cfa401c20e8ffaa00f037406c80cb08f63fee27890a09f0b207c44b813b11053df63c787a89e7b4284790c0dd019611ea78cc42301113c4600e81fe9d0309648be4007800e07ca73ac22d1ccf0a8c188490984ce07ca026c04d121110660298418804f007c013802d0066442424b43e1a2d60f82732c46f07c1398628d85c69bc317cc28d857a9b1f0344067869f0c1136361c3843e9303199c351497584ba03ac3bb496ba39207fa4b1c4c902e5257e0c78269255925460c281090289251e12f81f8921b062c0a2490981de0212483c3b700b6150a481c209085e171a47fc7c50f3d23e626787998f3205fa475c6650d412336326866c9193013c04348c58c5e0ad2460c5090a5d22f633383410d49228e2e484db114618b431185af23ba1a4a451c4db0b920a541da48958c9619b204fc513013d21de3c687ba90a3145410d85c0904b176c05487dd0f16113a1dac4db09990eb61d683b500692066192835e902f016405b40a381360264832408b9116000c40e80d701aa034c05188871156206440b865f01160d5c30488b7065e178c84348198136025400c80990b92094483688ac902f2074051867f0cfa221c455865b11160a8400186890136025401480990056205c4538ee3115a094415688810a1614dc320864708fe449240bc52704191f561b6827f0c2510ce32388f08657380480e83ef203d083626285a28147028c4458003012a026412881d5041908de80990210b5a)))) (q (q (q (ReplayFast.packedGroup 6 0x228a15ac1d505694f8626c9137a26e440a9efd10f1a794bce26f86550bc21a4a838d2f311293e2e28585e91f1641c25b6c5c916d92d562ea8b54a7bb137c259823b24894da632784b726d14f6e14b82b0a7b341b434a539786720a8c9cb53d78bc6163c30853d58b0215f49e9c46f22e14f469a5832520d94f3e2748692a79b45940f253cb8d061a1c6ab53c982c24f1e151834b06214f16151834b061d4f0e3289368a7831ec49dfc76106c5112e054844aa70f3dfc19c9386a77b137c27e47918e721e429ddc79d0f2646525b6c5d30baa2db29c5c7930f394c6e98d938aa6534ca430f862b2481439688e87e90c5e4392712c6251c494ee634b8d24a76f191c385870f23321a3431582b2899b1204266534f89b64d3a9dac1d915194ece0929342918b466446253b18cd2147c32053af89d2136c69853ad9f5e0c3a9d2c63b0c6e4e929d5c315062209d411353298c864ca29d4c6430db54e9e0ec8a8aa74b07ec2c2486b8c8621aa9d1c63d061d4e8608f8ea2a6534da43b5862526514e7e25b8d2aa73b0a8c1a3830ea737191c77053998546198c320539782960baa9cac6470f614e4e8c58894a7230a8c18b516983b22a0a460d16911814e3e3a0862505614e360548180a6b707649ad51b582ea46d4189538b867a4bd29c4c4df0d251e9e3d387e68cb70a6432d86baa37b19345cb5167863246f2885d167056d43f687e910aa70f3ebc96c53858cbe1a829b6c64d26d94e0e2ee934aa70307649bfc2990561383e707868c9dc33b84346537d85460ce4188537b8e5e09029bcc0a90ff61e34226537785324dca9bac3250e314d0e192934286c31c3c3b38315061e058418c817f06c2027413f824ea6e7075415853718c7246229b7c09d04a54db62c5866ea6d70d2c33386a4a6d3191c36d5367854614729b2c4df07794d8e1c58812a36b05d48da52f5a5ea1a929b0c2a306920c3a9afc31526bb0c3c0cd8174a6b71a1428485cb26b345a429850fd853243f29abc6610b094d562598d24a6a71a0c75753518982279a9a7c4df1a412f9e321864517cd434e8698544a69b190c32388e8a627193c98942b585320ad293ed27d0ce115ce2e58572a697195c19286949d5b1a2432391de8c373ab430d861d0b6a4c2647f84d29d5b1fe475691a326114d263328584872b0e541c3853ca6574cac40653478b1e23329a2c2e5033306640898174a6871af4751531b867a4c6a991c68326454d063f4866ea56f1ec43b587e923324adc337533f8b32144c84452dd8b324b72895c65322554226330857a8fff1ffc844533d89d234b299dcf8306c54ce62749082a66f007c0f4533583220dc2999c593223911f6281847d0ce546b63e791ad240d201e4038670a663193c5e9532f878e3bfa996c1e30a854cae3f59250a653466415953278bc641c2992c19101c94c8e3d887e924a13ede2a78fb69d5b1a1475653218d061ec43f48894a63f174434648d9804a2362381c59314b116ce38185b29e27140c789817ca63b0724139822ca6371a9c352866521c54c6632f86a4a4e349c434a49678d12259a98bc6830c961b6a6b6c5d11ad94c5692b867297db1a0c3428beca62712cc36d4f5d8b123d72020c187008125d60468974a25b118c8964107831a041a174c26105d10dd60c5837482c709940b140ad832205d2021c04301594a561fa92949147178445149638312258a14ac5c90529135624084d48eb7174c3ad421184c20842401c069100520063218800a563072c9585311833a05d289fc271227d3d4e2c48f529ff309ec7fc530f864a1f6278cc19d1e313d662b08f58a61b067488251918b724642886c27322194c2e2aa8006a61318b42695301811e02443e752ff88e209dc07252fd8d061a1c4b952f78c8e1a243ee52f58c720c3a977c7eb0cdd4bae0e081fe847f1cbc11f52d985460b8a969c33d0d4526061a08980a58f09b410252b3805e006c0f452b18592080a956c1c104054a4e21f8ee2a52318f42c052538a2a14fa1e9c37707a5487e07a80b4a1c711ac13b85bb0c05001e87180069ef7068c93d49478376251a688c5c90ba617446884e739ce63dea902c6590c9e19546ba4feb8b2a3faa6b4c5950b22165c6b44ce999d233b42ef8cee99d3178c2f08ce8a3a719a4289857aa3072bfc83ac58f15f51ffe83a87fea22703e414950899c6241d696992b0a0772be47f5c597167133ae2c485950b2633aa672cce70b1e33927e5c1b504ca07c27dbc64b23a61a4a7d9c31506ad3ebe0e491829e33046c0bc460181ee3c622ffc5ff01c618027d1c22104953d6631a863b23923b6e13682009bc703e478c49498112021c068801f22e124262eb852e8dd30a6489245838aaa2422012c06d07d200942c186e912920fcc7908f66929301b403592ad1bc51ba62c18025255a123c03692f507de3d622c1c5830dd2054c7d146e99db62524374802520760fa403586791e424bba7d1c0251f4640ec4a44fa3a112224a7bac5d10c213da634991130ce13a060da8e809db7123c4a44eaf9fd6140a4a4c3e901ba032c23d802512920fcc06e80d91d5e129427890f09d5f160c4a48153105539de3d7850292930094948849d1ed22522736c3630a061ebc3b246e980d61ba49568e128dd31ba4956848f258d1e560c684a5027d1ba601283ef255a422a012d2eb0049) (ReplayFast.packedGroup 6 0x22be490832511e91f3e2e082090f9d2276a75889d115e538445054eb915e53a645084b3112d539e037806d20820af47b754e58b761112a71c16923d553863249408a7434e8424b54df89b204ec41754dd8982490244ec8971142136444e4fb78aaa3edaa6dc3ef21a1250e4a188a0915f228445788930cbe250e459895b09b6250a459c4df116521c641e80d9019601b4011801710e204c40d481251d49403e807866e9f9b3f3403d54d985420c6c16054d784fe0db29d1cdcb04424e8aa6ac3b1013d534e2bb8fa0a4bf06d492f8fca85d3061c17445af8b9616baa26c5cb2899010e0758042990b1a0c64254a18d0652825f3c64717cd1ba632386e8a9a31a1c970529784d24a5a7fac6451fe93fa612f8fe88e0315543808582a99f01dc00281f2a6774cec8bc51cb8c8a472aa66c28b05120392a65c65f0d4209f498c54c9824a45e2a63c04f0109531632784bb0cd9530e33285fd0d4548f607f923ca983470ca5fd19b22f152f635182771a560c4c08c81749c0f381c33754bb853649060929240a0bb09c482e54b9868a0d0c0724f839f06522aa5bc5c90ba63462a5aceed1c2a054c7a554b384a60944144822ca963136c3ec54af80a6021a91dc0cf247552b62e0910d0b0952aea4c8290a9530b4432054a79a7a358c26c8d56926318dc31c811c906f145c1d7853c904f20dc25e84c1104d20de41b84c3126134e63258d388aeb15d432045818cd21602a52c5cd262551be28c81e10a7d4816902946ea9472a7425e8aa49e7b3cf46f754a18d121a146474c858d0e1a24642549f812e026418a54978136525aa4ec1a30621526e1358228a93309ac13885c0a8730334a1c52718a2a14fc938943b80be14f28f6c0df23d9071631e81c528750f0601783c0a92f0e1c01a53218c864c82a4ad42f1d91524e082813e9bef054c6fb549184ea08b21c9c393087d069617381a505c51af635e82b09a73481469c548f84f20802a46c27d0c113ae632b8eb8a9170c7c1af49a385fa268a855d081214e1a448554a05940a3bd2a44c66920c219024f2c31f17e127864f089e4a90f0b9ca42c1170c8149c628a85c5250214fa830c2a520c1430e06780d10c11418615380349f4309ec1004f69a0c2430c17e8fa09eab192c7b44e1d9a1a10d46a44303863e49c418149678c8e259a5fac31f064a2fd2502cf5502a638724fbc9f7140a13a44fc5483941e520626c8a02a8ff0ab41c44111821e044432054618c965182a3ec0d101c206baa3dc2a705c551e614d829917f151de4699250a35f46bc9a5547583760102a39c31f264d51c63278cf6a8df193469d532ba6564912a36c5d3231d51ae2f0918ea8d333bc25b8d3c9a73194c69c5467819e03341aa45af8a1216ba8c9c4e9232551961378354a8c70c941ae48958bc2405444a51938902464aa14d4290ff1518632a8657185d4fbe7fd8694a71712049c5500b8caa13a4240900b0d2534ae1a693ef061d284650884bb1a55517e25984c113f54c4e3219312a7d30a5c8d548ff8b5e23fc26852478d0a4fa2712ce250a6112ae92384aaa82318c426748078c96201a964c4d728211aae25986aaa3bb017c96445b18bc2504c8ee85b0a8bb135c2ee86a8a85f37dc0a98f24a717197409d938b099d213642687d08f230acc3c884aaa75b0a8c9d692d88f7b1ef43da87670fa60d74a178612a8b7195424084e920161ceaa2cc2ef20fd515e3db8f52a82b1784a0a545583b22a52a29c2990cba1f2a89bc4b5226d514631184cea89f1ec43b086d4a35f46bc9bf49f789b6137c4fb544d8a1216c2a25c5e10b61230634288c0a8930a0c11f47db8fb61862a23c6870d0a3532907c7dd0a12483aa22c35f1f073e0c15946f78e721bdaa21d1a708e24c621cbc3d9072d4e2e9c584aaa88310d40974449886a1122a1fc0f701114d6e322935aa777120426c93bb23d550f61c79304a87714f402f81e48d57193c355543981c211d2a1bc5dd09ae4e12a1ac0e304ee0cb2a19c47109e150c608b928c9efb3df427d542f8bba0c648d3542da716440a98bc643262d50ae1418ae4927b0a0c49e5429a346133aa13c6870d0a33faa12c4df2255508e18c9318a843120426c9194a83f0eb429e541d8bc24d2a9b9c29726e5506e7d79419859a0c3a782c3151e0a0c42a0bc2830c2550562ef8d5e95cf0a0c57354138bc2195c349519d867a46729ebc6830d0a35da9a3d3d7201e4d1aa08c5dd0d4149de14c91aa8e4706dc358872324ed503e0e193f0a81b144c2a0540b89ae1a929e1c685278550268c58670a80f1a1c3428d449f33144c7cc53cb8d0a4f2a36dc9970e820ac431586250db550162c78b2ca8074fe41875141a28247aa5edc50b0bbe16c24e1c6870d0a2f6a4e0c9c3138212d45d849c3897e12c44e15401a8022f7c26c8bd2a803137c26d8bc8938b50044e284bb1795500626084b313854ffe2cb8a9ca62b190c98a53fd812e026418953fb88e2455a4f0c4c1096612f44f049e593ca12ec2618ccc93cb279425b89f8a7f30aa41558034a33b0c4c18880990c7246728d5c64723554dc69b893eaa7ef0cf41b753f58d0e1a146aa53f3886a4f824cbc7f3132d4fc61358226a33b0cf48ce831327df09dc35153ed81c613c28c8c30f232219029f5c33d0d494fa63fc91a3222d4f9e1c38444a7cb192c92053e3886a)) (q (ReplayFast.packedGroup 6 0xc3498691909e4f146c2f885c09e3f0a6c8a742d985b2190278bc81f0b093b0e1a8814a9d670b8c173819f290e052a735c1d9094d395e2f8857a9c6717744c04e25803a43a26fcc5f1130137c607b81a89bcb11c482e4da787d227826cac5f12709362e23884690101361e0ce949c9b0b19942f8857c853b0a74159473b8c9e13648c644ab8caa12ac39d4cbb80ae476a62bc32f05420bfa411c481104530361108313061e046498848f591ea39aa605c5890bc6194c8c74b0b813209dc91e499384ca07da3e6c54f04ca1f324adccbb18ae0cbc605494388b64c2a497c36b255124b6074807a924b17fc30184710d49246e13b822c922711841f2469389b644448d194510d25243ea5c86a492130e8448448fb9ff62062302c6051b2a181a380ce471c7a392422d81b506ee0fac38048f582f63dca476c8df1672162459f48e996722ab40ec8a9291c7403c30c48df8b26163c59a48d980a24f32424c84901c90b56102820105aa472246bc02f02612356084813e9167145445948cf822204c2465d16503b922cea4c92d49153074411248a188d236322d3c66b0b4d22761be845307a1225e01c8078912719443278c0c911b117c9f34871803621c2441c1a1029d21f658580a9152121c601883b8907b00cc018947e849303ec124482f80a214f40f4482b8a26493240fc1c904e607fa40dd2eb00a2033c8a848158cc2081406f814e9013013c8bf446788ce0e3498247df801a1f56009917c8dc33d648ae85428d7711742f7455b80ca019c16244e38b16156a270c5e509c61a4a26ec27b0409129e25386211c49129e872866e8947136427e449f8bc24914a098c40879b0c643e987d486ff0c64a6b431d8c864c8a0fac4d728460d7a0f8c645241d06f63448eae826b15542a6909681bb018c95740db831a126ca4940d9813209cc07240cb88a60df41e7406d831a369a030c5150b81005e44b882b113a01c4036801700c221f432382990196224c960914d09ae1a9437094f101b204ec40f40d98632224c32e807100de01b47af8f391b160b0c7b3849f0e8a3c843ef859d0aa222a2065c8a1002e036c06c813b019620f206dc4b3096a20f206cc061002e0ae403682f51e95018603088931142136401284c5125d0186030881e8197005c45092e70fe21ebca6f84fa80c3018445080dd01b2032c24884f111c606a426c899281830c64a0540bd81da01ea030c01700c204ec4384061802e0a64415813b095e227406e80d923c60c64825401781ba0364278882b114204d426c8017117a23ea00bc135002e228426c8924802f04d406580d9035e129c038806b0046005c03084a51be2054c0988ec2817319e47944061826a032c06c81af00e201b478f849f094601ac6ed8d871142227441584a710360c744418647096a009403084dd06be1d8c3af86f9037a056c0938121017201ec36391f303e207d406083cd1f9902e6323806d1b0e06f40358ddb00e23c7c06d8061017a02e407680e903e23c6c72b871724ca1abc78a837f055e1aea26ec82b113a0c64352431d896a1374270802500e201bc036806b102a233c46b900711aa1a24441888d1b0a3c7c6ed882f0946127c1af836306320c7440480ed26320bac00388e9052e48c2446c81509ba1384012807100d601842528df102a620bc761835f06c6124c18e80ed1fa21ddc01f92b8910701c4037806d1e2e12947d6482f91b21d8c3f5910f098a23a240dc8a1096a036406588831036233c45e81af105d220e44e888327d622f44764883914212d406c80cb00da01ac0118017035e04c4a4a482f80e201b4441481b914212d4a70889d01b2032c038806d103620bc0d788839e4a12947ee482f80da01ac45e86a5121e0d9c327942f1195206e98c8319103622348db888290370a6c06c80cb00da01ac1ac9445035e50ba253c8a1026a136441741359142224c09a883d094312cc41f41359056227445080d9019612d409a94ef1fe606bc1b386a4826b224c9a6802510560364065807100de01b403580611166237c487881b117a401c49681af1bca246c08f84930d124cec7938df91f623f7c7eb917901da128409a84a7007e0ddc39b81bd1f99237e45084b525ce462c45048b3914212d444988e9107f462c973482b907e22cc41584af29e62282457c66b05e920ae459883f095e227446f882b023e22bc4ad864b01b201bc0118e2b11961fa44898739272e3a8c47a49218a36372a457c95b095e01bc036892127ca38ac45782970fe60bac3b389389057037406c84f7128603640658e33105522be47a8299124222bca224e338352264e03689929bcb0364065806d035e264e8218ecb02a63c9a4a9c655233e1a5a41fd4ed01ba036427b88a100e201bc036883f0d0622cc321864b12a638ac3f391111326137c34b8de521be41047b78eb329ce09942508fb7020a062c0a9813d037a41ba4c9c8b3107e254ca7680dd01b213dc4a1802500e201bc036806b21be41047b78e331e1e3d544038fb708b60f54082818b02a61de48b6813e92a753a4459c8a1107e22cc26f90e09167254c4a18892907f256c450883f096a22cc4c994f3a5ce1fc43d7894309f922ce4ad88a11166224a097c5d3025d53c624d84991e3d53be038806d1e9a429c24e9094a9db008c00b8130a9d73feca4554e180e201b484984a51e95) (ReplayFast.packedGroup 6 0x38e20e6c1ff005e4a32035c27b08de180a01bc06b1c9200dc4c78e531b8e393c72691351c864b6c8a9914f003a006c9748e35093a07341008fa104da1c0472a41cda81a2c52035c06b006e2624839406b931e394c01b806b01ee07347288197004211b4072827b12a239520e6c2cd006e0734a6942cd9caa00dc1668e450d22135c71a8dc71c9e126c2bc8da91cd311847264da9806e263c729802101ee254695f87018c1a39022bcc037059a037c0e682010af21aa458e403781ee00dc72a89511c824bc404491511c76014c6e38e4f132a1c024a8c98f02d900de71e80f712a2390401b8e49132a022201bc98f1ca6371c7278e4d226a391c1bb83f10a9e096407b915125b600dc71d914f036a36a26e3c2491c99254613880f7131a0a4a166ce4304f20b347889152828b151c72682731c7e09b4720827b1caa019407180cf18a6484c3068e530ad6392481c83d4801713dc72840098012002c0a241f983f21bc44a84711849a08c454242db9c6a0b6c722414d829a371c6e1414d836e07542bb8e490ace394c2a380e701a200f41fa807b029a1b1c3648e4b245e39643888e410462084c0ef85a927ce453a730d27b1ca1397608a94849cb304047264dfd9c96119c7244dfb9eca390a6f7cffd1c71372672191f91c75371e07d8e4c997316a411640118022004c09f86f103e5322e8988e4c990313c47284c53812209843bb4c0784b2097c72092c51c7d2ff61c48f9a97f7062c72182d31c692fe671a81991c6d27960a88e34839b070471d81cd003a02144cac40d1c9907360e681c91c7e075406880f91c82093411889950822101c7298541229e2a3a4cac03322e1263e07b8e4d084202224c6c36b1c8526261698e42930f0b34721498380ce1b8c8be8785002610ea4bec09125a11c7e38f816d8c1a394a000c001001605b24b8c19708da13da4adce35201a4aea2b1c183029d15762b1855c915743341f78e2c8f4f1a1445544e3a6da1e9c27148f591ea3afa4abc95b19160c6c624494f988e32e418d8c8892832504604832f18a92506192831f17f523ee4ad8325063e2ff2479cfc51bde055c78e48f1980e0cbc62944e38a0e138a45fc15702b23a9245bc8b7046a08c472e48b79cb208cc79648ab8d0e1a2464048a79e06111c726488188de4c1218ac31503360c3a437c1d51f4521a618f832517f10dd60a9837490cf03eca634863864a279242fcc7b18620c6c652485b953645a4574483b8bb6090241cc647104920ce07c8088905b173492345298a524492414c6890d0a2462010c021110110963fd870d02f9027e7398ec88043008404f8425126e425c32188330d0e20e442d81250ff220ec8d1882d105223cc411485ba12e21bc42d8867086a4f8442f4839926e4ca2419c8631066209e0929328884b027c010858f0b2620e44c184252652049443444258146261a04fc0210b26161c04f88390976253a04fc4af104e0ec406b80c9005a11e404f93050849215632591cc8dcf190c9e044f591f64c3a069c4d711790086010897112fa22ac0108dfb128225c406984f5086a2654453898e81a7035c069809b0dcd13d64be89710d0e035c069868f09ea21546dd91b0916313641de48ab89b2255a453c021212e26242c4898d0be2222a010c02101ae00b498280d7005a00848cb9170913f198433d4891846a08cc768488b81360264730487b8c7218f42bd48558ba217244c49097131d21262ea902e908b02a42274821a0d6170a1adc29b1f0502ae2c383f50155008601088b0834f39a47b8817b1d75008642480210b0e069c90582c70632527c44588810536224404a80991042094412781d504fe0ac439c876106b52086440829b0d12191c43d915b115a425c45388550bb223c20d3c0211092025c04c9391111600a400c88810262208442280d30192026404b8125034e3ad475e82fd1d81212601082ef1091221e06b80d309e1212606980d50042026404b858720fe0d5433e8639062e034c06b84f901aa0d544488887116e222c44f889b06364ce2010c5871f0a008440e81eb0115008601080d301ae032406a85871f0a212401480190132025c9fe833d1f6618e431e91590cfa22fc1b38609026222b445b88ab1102208442285e9024a3b326e2c54d0a9640d21a9cdc706a637141188dc886a708cc11a8dfc80070354069800306a5456631c9290a29f38ec2968e46a23f026404b834b2721446e04c809722b13816197917a917f035c06a809b013222fa6fdc0d7019211e2401c803259a258a6e3cdc71bf608e47024e578cca146c72b510f85260932874c03300620ab278bc5131e2d439634285cd0f6102e679280b91e39438628a80310442372c77190df88d610fa84bc09901363b8a837c3b7265941761108fa320970944821c0f301650c361868640a0830c7c9f7948a853f0a7c09182b2a01f446c7a94be58b26163c5f24141820a0502803c651238e4dfa7fdd3b516553f7e31782b09fa317442534fcda59e032a7dbd25726d939ae2ec8e6a9f6308847bf4fad8d8e01da7b9c18b29253dbe2e88e078a0e4882460c5cb1181286e3288e068857164c2c78a1a81eb03d4077842a93ef27dca418a1891ff19a4175462d91fe10d488f862d261123fe2e6843511fd3d6628d85c09eab40a47a782bd21093d2e0c892c29e73065c0c893709e53))) (q (q (ReplayFast.packedGroup 6 0x392415d8e3f04be08442d485bb1ca2392c22c84c913050aee0c38101006206ec17e897d0d72114c38b8e4b23fa11142d482168423097c2dc8dfd0c81010600586bb022638dc12b8e3d022e045401885b71bf601047258dc922c10106018800b1bf61aec0898e37011e04040c382571c7a019c08a81170b6e49249478c070eb247dc18c8103005e35e46e3825f0c1238fc347869903760bf417482110c8201040b982bf057614142e794d09b8f019c06285a91bfa19042dc8dc69bfb1a6427c4dfb80161aec0898e37011e04040c382571c7a019c0188115022e16dc3718785180e47dc18c8103005e39446fd8e4b0992258c17e8e3f04be16a421d837d197137ee71b84451b93019c2d485bb1b8f51d471f45b78b6e394422c8cb9910239222dbc8811c9216dc2298e4a980f002c0898e37030e023c08082571c7a019c35d86df134700a401180c5132711444c4cdef01c916de30186070b6e1a6432046bb804600a406280e70e360392005c0230052031400580e70d760392497c5a904be38fa35dd1731c71002e72a800b022638dc0478101030e095c71e8067125e49243d280311312394435d85550a9a392472987cd8396393235dc69102021aec2d487cc931324bc0188fb91c92220c12b8e3d0aaa044c71b808f0202061c15c8714925f116c22b8dfc8017395412b8e3d00ce044c0628547125e19943e6898908a2117400549898b52151c72a8e37030e023c08092490f4a17bc3488e511b16031427c47cd822638dc0c3831904ae38f40338115020200bc3e6492f8a8e39540898e37030e0c6412b8e3d00ce045c08a8101005e190428d87cd84be38fc0dd82fd0f9a085c2d68e4b12fa00c422884448f9b023c08091fd24fe116c22b8e492302392a12fc3110459095e4c487cc829b10ec17d8cb8826703140a7410184aa00bc12f81ff04ae39540998e49029a097c0818029018a0ae4153892f0a8e17c42f98575022e38d427c8e51020e392c2dd8e3f02023932497c25f04aa09a6017820084af097c12a802f03fe09a44c98e448267097c497813304be00c413482571ca9264e4c3825e925f097c12a87cd805e07fa0a6c25f04aa00bc0a681fe8e3b258c725414d84be053472a8269026505360a6871b88ca39320a6c25f04aa008c014802f018a039438d822d1c7e09847228201029a372238dc02904aa008c12f8031003600bc9fc871b040215d62b785748e3700c4014802300364fe417d825f04aa040c01780c5022e046c71a84451c6e392c38d85470aee392418888031cc11c6e1038609069639d49c8425f804638f472682671caa03142328c068203040412f8e3c87cf03146fd900c87ab06340c48bf883f303140a541cb881648720e4c2a5274a4ec20b5c267094a15540fc416382f238da0a1c5470aaa458c71e41099c82394c3068e54818b39340e6892f1d76031472980e1019a0424739871a8213042471e82bd03060384066816307ce050c71b819d1ca2126c2528e4f254239220b1c6f323c2042471e82bd0306037c9438fcb246a03b471d8e3f1c82091438e40c5821238f471c81930322065471a8e371c8a0af406281c902c61bcc8b6800523c21b340e58547132503160848e3d018a38e40c98e35032e39440ca8e4502d6392407080cd25421c6a0b5c2bd0a9e0fd425287cd002605aa146c1d1045907de28d85bb0af9031607080cd2072031472a80bf1d6a394422c8e4903ee1b1c22a8e4b00fe3af438d40c5817e03140848e3d0306117475f8e510342068c4ad8e4483ef47cc06281091c7a0a342a386b903ee38fc1ea8e35057a24be72281951c710f5607081a11ca21154725838d29c90a36760845508ce392a126c0ed039b38e401b8dc2839701f41fd83f51c9a391c2798e488393064c0c88e3523ea38da084c10901be07347214109859a0422099c9871c8904260e48e551c6a370c0998108839338d406f81c903fe534c15c8e49059a370c71c8e430322065c0ca8e371fb23944722828d00d907260e081c91c7e072c0668e390322065471b83171c8a390c17e892f1c7e38ec720824d04622a02146c6ed0dea47f43be83d5036607040e48e3b1c7e08441178231051a39021eac20129a6151c2b38e491ca611641fa83d4821338e40ca8e45032e39440c88e3701be268c0ff8ea5057239548fa845d04d21bcc08492f901da371a4d1ce39032a39140c88e37039607244d18e3e9d4b037c10085671ca6534c72481ff0572151c0c180cd1d4a3b346e183f51d6a394422c89891c6a12941ea916f02853b36729915108320144a06914f13613a967278ea51d83394475ac1971c710f4e1e98e469d4b534c72484991355268e18b89a2826704cc38dceb5201904ce7528e39032640347218ebf01be1c6c71e81331c6a073616981cc9d7f116c22b8e491c9a392c75ec40921791c6e2a6871b1d7738d475ac1931c711c6e13381831c7206440cb81951c6e3944722808f057a07dc38a871b01da1d646e3d2971c8104ce71c8e430266371c80643d5894a0f526e3cdc71d4b394c07080cd1c9a39ce20e847a9b8f033406f860d227a39026d4c00d1c7e0f5c2a39162931f102472646dd848a0a42084c109011e060c06f86dc92a30ae40ff470180e20084072826f0e0115e62318e4c84af15dc440410184ae098c7208e550202119495f42cd806e) (ReplayFast.packedGroup 6 0x42437f8781094a38fc728804109e1031e12680131caa003c71e800b1c6a00047248031018a038c13e82771c8a38fc15e810908b2114c7288e4b088a17e427c4013801e38f40058e35030a000472481010aaa116c00980c71c82093408382bd05763912063c01301c60004724800f1c7a002c71a80c504d609bc71f8e4503760af40b58c8080270004724800f1c7a15540058e350206008c01480c5018e004c073824d017e03947268e41057a118c22f8e451c86394472583651b56200a009c0011c92116c0078e3d0aaa002c71a8185011e019408092490dc647843be8107026639040e585831b86004c00283d70276475a099c00b1c6a003c71e81071c860af472283650bda3932083c0011c92116c0058e35030a0404047800f1c7a155438a40c78002392422d800f1c7a15540058e35030a023c08082b90e2a02fe0008e49001638d408180230052031407380e51c9a118c22f8e51020e392a007c02f001e02fc1268edb1c8102fe00780bf005e031c13982791c7e39140998108818f003c13440bf800239240118029018a116c72a8e4d04f648f471c400f805e003c13c898703fd003e0058161126200bc007824d1c9a3904906826d0bda0a9c172836b1c71003e0058e350a8e39140078e530ace39542b080bf00ca0004724845b030a040404792490206489c2528e510f4a042471f80c705f64c742d48d8b0bde03147ad40c7801638d404781850202019492492f9018e0cc2084c00b1c6a023c0c2810100ca492497c9243018f0d640d58e38817f00047248e5508b6002c71a8185011e01940808103006200bc06282b90422390412681ff103e49fc92480e31c7e1bfc3d282fd0b82111472585ad12c617bc7ad8e50801f0584000800b004600a40628587001e09ec4c9800b000205842c3800f04f61aec71a8185011e392403281010206008c01480c50dbe45b40a6806d1ca211c44c4400f926221ec2bd863b0239000609f8dc3018e151c00782b9001638d40808031021238f415e8e451c86000405d818d030a04dc7288e391c6e11b41b38f911c7e06ec0f991f30d8e0622000c1091c7a00a40058e35001e0af47228101018e151c05f82bb018a000412b8e40800304fc6e180bf018e151c0808031049a0ba4237917107d2000436c42e99caa183472980310f990aee13782751c8238fc126897c8213031c00782b9005e15dc2b5920d021102fe05f8dc3027f00c464540bf88a2003c15c800b1c6a008c014802f018a02fc8068ebf1c7239547fc8e3d057a391413e8ffd01c902fe09f80bf08a200c40c4413f9c9a00c422881030186002c71a86c70dd604fc8b880c50812393c24d8c80818f00c47349304801f39a4018917100160fa415d916d0d9a26546e1800f1c820ba48068403081e031c72342e9849a01fa167c409081610048068e532532391a15dc00b1c6a00c406282cf1c8a0aec0c28e391c6e046408d93050ada39347fe8e5508161c0472942bb801638d408182ba859f002c71a810303160aee09e82cd1b86263c806400f801638d40818031057609c4136826f04d6395471e8e451c7e39348b884090816394c2a6894723c210343798dc3201a003a15fc6f1128d0aee01480c504af1fb4726421184da0536017895082670ae410140c78162394a005c031029a395412b8cb90016053472a827b1c7a031c13b8e3f246a0ae409940c78016053472a827b1c7a019c0898e3704fa391413b8e3f05fa06ec1388e41049a031c071808f020200c438b922b23fa1ddc10b84530b52084212bc00b029a395413d8e3d04ee38fc1388e41049a09f472280e3022638dc08b81150a8e15b415d8e48829b002c0a68e4104d609b471f8e3d04ae1c5c15f85470d710afe12b871700160534720826d1c7a09ac71f81bb057e160c72442bf8016038c018930484af044c71b800b029a39041378e4504d638fc17e826d1c7a06ec0718101006247f410b85a90b5a08462228e4a829b053471e8e4305a604ca0e5c24d0aaa3a0471d871f1c99062603f83e922e10536018814d08b6393472481cb02d90536126801b029a370c3068e530e6639320a6c0c7022638dc04781010016038c01880c5029a39242aa87150572053a0a6d30522e2151c1f486d8818f002c07180cf022638dc08b8115020200c40118029017606240c38e511c7239147c4803704f239546e18e3d018e39244a183e908f63932063c0c50e02394c2b49304801700a401180c513123934108814d1c7e1144068800b1c8a095c71e81131c6e04040148461018e118c7248e551ca215540c4897c8423002c72280c51c9a0b346e180ed1c8238e41b491ba829b002c722814d1c860b3c2b1414d829a117c726414d822638dc047810108a2095c71e80670dbe47dc37187850082002c7228103005e392c0a6822d05f6258c108414d9c961144047810100ce1b8c3c28777245216a474e814d099208462bc8e50829b1144018801b08760df41bc8e491c8e0ee41f484070806370c1f3807e80831144081802f08de11c42358e491ca2392c264896306fa0532005c2571c7a019c0898e37011e04540808103005e0c640c3800b0d76301c8fb804108a211bc238846b0dc639247288e4b0f0a13244b1837d05fa24bc21d404180161aec0898e37030e0c6412b8e3d011e045c08a8101005e031402085470ada)) (q (ReplayFast.packedGroup 6 0x370c036800d1c7a38d47268259049a250c22d801307d212948a58e50800b38d4036800d1c7a09641668dc3049a018c0078e550aaa116c00987f522fa1c543b4800502763eb2007ce4d00da003471e8259059a370c126802508ca153c1fa91151c96438c71f86b923e61b1c03f80b1201a0104723400d9c9a00b4036806f07d209cc71f809104f2391413d8e5504aa09341668dc30c1a394c20584151c92391c22d803f00f60374363818f001e394471c800d1c9501be016827b1caa01b40b6806f24323922037c06f1fca00b41398e3f04f639542d6806f01c601b41668dc301b238ec81c80c681b307047ce406f859a370c72383ef00de00b41398e3f00da09fc06c92ad0e2238ea06cc2cd1b86391c1f7803f005a09ec72a845b04e638fc04882791c8a0954036824d059a370c5fd80dc80df00b413d8e5508b6038c036824d059a370c2a3926f1c8e00fc1bb83ef029100b603780c51c9a480c725802d01b23922016ce4d00de031423080e5005a0084729856b08163a5a06cce4d00de01b41668dc3018a040c728846301b2039471f8021004a39542d6914b07d2031c71d912f111622b2081ce4d1cbe114c0498e4d00de01b412682cd1b8605340128e5504ba040c35980dd0a8e00f48978e3a820700040628103031a27920a6c06d059a370c062802101ca119472a854b04ba0f5488a406d9c8201b471c80c5035d051629385a28287177c5a2413fa392080209bc3f5000d04ce0289280821309ac36e4107882215ac7cb83e4820706340c782da820338d40c5895a81cf14542a140c7807a0974126894300f638f4363806f245e031412e8213128638fc06c8e3c804b394c72180c71c82009471c403788ca11ea012c0bf1c9e03fc1268465004a00dc71f86c7245e040471e827b01cd02fe07f80be806f00dc6e1846500020314257810300fe052c806410387f20fcc7238e490aca2b62080c001018a47cc35c92350a8e0ae490a8e35057a391413e83670c0616a47f44025806e370c07f8465018a026413b8b0b217e01c40128e351c92040c727900d093a01fc96781008207107479041018196392c87185bb0a8e22341e940e7818a01bc2b380d9225e180c71f8e3b0b52084a063ce43227e38e205fc4651ce501b64c68e388083104c23a4029800207e2007c37d08ae1dcc1e885551c7a151c034922f01260004062800f1c7e16b40148e4104da08040d9821705f60bf40b14029849a1da4011c18b030e2fe2007c37d08ae1dcc0a183d0801300040158019005a026c0108e4b1ca6114c724856508160f82000c03100023924004845108a604da006c46922ad0026004800b9ca203143568e4c801300bc0048e3d004609e44a880091c7a008c13c800b1c6a06340008e49094a003c71b811b02320404081802f00da1bd43be8029244e0244049800d1c7e392c1eb830b0a8e4c7410385bd05ba1902014c02f0081008e0048e3d005e39140118029049a39041368041817e151c10040299c8a01040008e490206002c71a802300da1bd43be9201001238f40c684a5001e38dc08c8065020200bc9138c53001a38fc1eb82730a8e00a41038e5505ca199c348895c808300047248103001638d4011806d0dea1df490080091c7a06342528065020201049138c531b5101060078e3702360934720826d05aa151c05f4023801238f41088e41049a0ae40058e35031a000472484a5005e080c0a281fe8013002c71a8009057a039c7224009804639040008e49008239542aa80c7001638d40c684a50202040c05f8009244d039e0118e41000239240208e550aaa031c26b80c50572390c1b28355270a0bda063c0011c92002c71a810304d609bc71f8e45057a0afc0364041804639040058e35031a000472484a50202040c06282710d7600a491382bd1c7239141b483c2805300c4014402380460732009c5550025008e126800b1c6a06340008e49094a040401880130aaa153c72a8e53004600a604880931c7e392c23594e48047002c71a8101031a390c0008e49094a040c7da9227201a0ae415e8e391c8a0d9c179401387961f7c1eb400f800239240058e3500ca04040478185001e38f40848e4101ce09342a380131ca2129422c86e30efa1f541eb4013802639540208e450d3e00a40848e41018e008c062810725ca0392020c1091c82003c71e800b1c6a0af40204109802639540118029018a09c40838e5901c9041e009871b1ca9039e0098e550e363904126800b1c6a0614080808f00ca0424371875d001e38f407382bd1c8a0ae406380131caa0584018801b004600a40628f7b1ca204cc08380011c92002c71a84a5030a00c434784ed099204de21f8e4a82670004724800b1c6a03140098e551c82031c07382b9001e38f415e8e451ef6394425280290046039412681850202023c03281090dc61d7493f86ff020600c4099868f09da1324a728e4a8267031486183570b760bec38e4109801638d40078e3d01ce0af472282b91c82031c0098e5502c2000472480310036008c01480c508a2116422980e51ca2392c34f8d8f0b76041e1ab93f91f65039e72080c7004600a406289931c820104722824d002639540058e35030a023c0008e490202040c91384a5042a3942020c0c7049a004c72a800f1c7a002c71a8185011e00047248065020203144d1927f100a) (q (ReplayFast.packedGroup 6 0x16342838908912f09542c242dd85ba0d7a44ac6870d122e82446c6450ba247a243dc6451181219e0ce8176909b190c95b481590c63182402c0f725c5200e2cd92828fdb1eac3b080c186be030427e47df949a04944e947d98b2e11f23eacdd302ae3aaa3e6c35f24c249423d2c5d30ba234523c9c5c915551e162e885d318d11da62fa80808ebb05a409294bf02f91cbe344831b0e310d6e092835a89c71934271471f8b26129a38ec63d027d0a9e31e82a7283d1c6e2e88b088e2f150c202853e8e2b25044a747118c7218fc1464701865e1f6237dd4610cba313237bc5d5282d052615381488de319549c446e38cc6205236ec5c92895172e2e88c0a8aef037c2e5443788a610da035c57700d51b6e28d8d848db303a444b46cd807224b206dc15501b51b1e3478d388b7719ac2dd441f883e219a35dc68326e91ae61a694bc8c371a1c30d46b38c8e1b6a2d8c5c90b611ab632189968d23175449e45ef8caa464a2e7c64728a5172e1a194348b7b05546fb45bb8c9648122dbcccb19b2137c66a45ad83ce4a240f445838c86191c5ee45798802416a2b6c18511a9158e2b188ab07e60fac7104563a1ae43241fc8e228ac318d431e820684f309e4102452d898249e2280c4df22d50b063a382c089f3137c27a44ed8bc641da26ec6430f6111ee26f8e0488af16740f54455a296118c06684f688a3065c98144418ba618420e9c1fb03a50a861508eb6887705a4a14440fa02a19ba203c5d50ed5100e37d879687cf16647c243e18b9222520e3c1c70a6e07721ead36d23d21fa21e9c5e10bc635c21e8cd750bbe35da121c0a90e5e090a1e5c5f101010b9e33382e31d860b9a1e1c51b0a3e08b21d3c5c50b7e0c0613b860685ef2134308406f8bc601ba12bc257116e396a107c13b041d088e11181d285e7442c7a9413f85ca0b9c13c813e85d3049493b426984d21a9216ed1b305810b6e32882d58c864962167c33d04d24faa166c5dd02ca1aa20aec6470fba1a343dc87411fbe14c2031c06500c60572161c4b325cd0afe18f8696857710742394273896222c2137c56709b909a61b7836d1bca1a8a12ec80b0e9a1e6ca08830084af027445b8f2b04723cea12ac38f22e1093607880b4846b1784a264133848a04ca118c6650d49085e18d832f19290856296807d208a0e9a109c45f087d084607090ba84171dac313852e84070884870935e83f3175c2e68d6e83e33a548e141cd83f2073467b85cd279612bc699820b17a507360f881cd092212bc27782031a063474686848109b227d41088c25232a1e4c3d684a2842327d45e381251d9606ac1768eee841f04940ad86f71d45082e3238eae840f0e3c1f1420383f212bc59993f3165107e60f881cd091e12bc6b18d1b1aae35dc2628cef144613bc69e84d9090214043d587ad0f361e4c8f59195237205840b48c4b1ae6323c96e937d1ade06ac1d08fd683e307c46b18d57144607e43d687eb27bd07e625784a31a7907c60e681f103f251c425786711c3a07e44fa8d03095e1fa43f887090f5e13f4264817d024a2f1a0fcc435165107c60e681f10b9a12bc0fc8a19104e2f8a0fcd3cb039a07e40f8864313ee283c96b8a0283f307c42e684af294a209c5e941f19a0634348a48cf6839b29e45318a71086a29dc25793e114d5072e5fa8c02837717140d7c46b1b19063e0c785890b222be20c7cafb0b2a2cd2004cd69001106261858f1882db0144043416b844209420b1c5cb03e1053619e944282934df47bf83390226458c175413d8c4e447209bc64f1a3d040e7d788fe8203193c3268d2281bb00c400f813081b3117c22040c7813611a482c40c589b244da005c00b1d1239ec1188e8481873d2477581531c2502c669184df1a8501eea5a807b1d5205646ee407b82ae05546e840779f421702038c663268901be2e885890a0e1844105852e80db0a6492040418bb64de201fc5db01524dea016c5c917b500a631a9272804b177403040238586126c3ec4013841e315a007c2210b89003631e863505c5002e0059049046a4012005c23904663ffa004cceb19c9001e2ff860708d61712002c13d23ce4a7a000cdef1c9a00140008e4900e201b40068e3d04b20b346e1824d00c603142308007004a008407282771c7e0244004877712fa48a42a380b109e6391a004c007000239240388461018a009401080e504fa008c72240078002392423084771caa0004724806d081605b2002c0011c9201c4036800d1c7a09641668dc3049a03142288029000a04048068e451fce38fc72680070012395427984571c8e392c01f8ef700ee102c3638e5323e6153435c4009818a00047248071000e395422b8e4b08a201b40068e3d04b209341668dc3005200140808e451fce38fc2a386b9217a47cc36382ce800f001c728806d001a38f412c824d059a370c0148005020239140008e4900e200247c4400780da003471e8259049a0b346e18029000a040472280011c9201c4062845d08aa393472a8e4b04fa480a002c451000239249508e4c80030004062800701860012003c00d1c7a393400582cd1b8601b412c800f049a001c1f48001018a38e40a58e35031a4484728400f80020314002c14b0009002e2aa854f004a3952002ce4d00da003471e8259059a370c12680050a8e003c72a8025026e1164005400f859a) (ReplayFast.packedGroup 6 0x2bda665d4392375330679b824e98b718f40e2853e989f175c3d84c1589be5022608d3a71545040e151833926fa3dfc0cc8102981f05a44164c0199aa355a1c2c38527a52fc632584db28112ede2c98b62976b22f423889808487176c1214bb38baa0a0c3734bb18ba602ea5cdc5fd0bf603924f3c4df0c86279a5c9c5d31d5d2d8e5958b1505d22c824f3ce8d13ce1ec252bc683239929569898b14948b042c04f49e78c164f72134c2691655278e670864084d328cc56a8b1504d22c824e4c2f52151254e307860b27a1097619794b109b605a412e48878b6e136c2748ccc8a5314a421948638276254a41fc4db22f5205626d84f48beb174418e45f38be617d40724217902a300440a8217189d205640a831b10c630523efcccb01011e664d381f115e508ae0e8822a8e07066417544cf8c8a48821eacf3701e20dc2174c4b3107d0a8632183d484d305a4355420f8f32134a0f8c4b5041d034e4d380d304d2330451581f105d2133c32288b705420c6498c84d715ee191438142a1916e1fe434687430e820a847538bb083e307c40698269198228ac174865f27d6135c32288b715ee1c0e3468ff50e823a9c4e044cf916e1f7c5cd42e9916e279c1748bb684d307c4069865f19821c0c32284cf13920bb41a088bd110e09a24e4c8b713922e4c092868d0e1e05f40b089e317e24fa48c449e3824a22dc8ef44cf916e295c52291b7099e22f2381ccc103e2034c45b8c1119b62edc8db88bd0c8e133e25784d70779034e5b181f119821c0c57f8593116e191434687410ff2468c16a86230c92194432789e301a6316c9f584d714aa4f242674a558b262ed2069c8b701a6303a4f1c8b71766278c092884c93332494351470399822d8c32288b714b21c0c4cc87b10fd2531452a4ccf8cca0b3a0f8c1f115bd323e16a864f15e52ed62e88893916e224c16a4b639982339c4b188b7191e0b520f8c1f1176a372457c86451982333c4d38dab16c612d45794ccfa582161c52b8645116e33420f8caf914562b2c2e88645134e2bd445b81f1024a2a72607c9c929922e4a3efc7df24ed2ed657f8bb50b26174432288b705aa1ec4324864f0f56333438c8319059a41da5dacce719b64d446674b638ba2191445b876b0f621c648cc876106321b548d3931916c617746068cdf02c608249e28c0f1d4e2ed2667c8b719ce336c6678dc70c9e4c4c307927c9b9312bc6e48af915be19142e88dab916e1fec6d587af06324c6426b84fd15ed372625789631b8e2bfc2e88cb89b8f339c23e8cda9b8739dc3f84dab916e1c626d4c6650be21aa2660c5d30ba233026c7cdeb1f4e055c78a492d86d224b26c2cdcd1c4135e6747909b088e422a292c83d055a1492001c3410006340a6bbc6a527f61a8a6bac4d923611e4632e87909ae34bb41254d69a1d2095244bc63b0c7e225a4adc33d27d650cc35140f381e602d200bc01712b5265e00b8996859f005c167492d802e24b2497c017125d0a9e00b82a684d3005c13440c7802e031a6b1c01724052ff600b8bfc9aaf005ca444d43802e386a487c017121d22ce00b88b29a73005ca014d1f802e5332681c017297133ae00b923c99cb005ca4b4ce1802e41821d6c01707590f1600b83c48257005c0954cd9802e3e22072c01701c900d600b803499ab005c8844cd382c21092668d1b1286e41da41fc4d9107d332e85e8584997322dc98a40d381a610ea13ac22d123609d43514c958a3652b2647c64f199d322e72b913b0795320631b83931036375205bc0b7102e015c07344f788e213da630c5a50a7d0cd600b833486bb18341ae4c538be224821a6c34d0bf21a8a45bc68715e90f4e1e988b6981708240124c078be223aa360c6c10a052fee3439126800b03b40024bf9861605da4a1ce5d0295099e133894297c70ec40734bdb8b924c525eac4fb2592110239dc4b30e752f2e34382d48f2304ec14c8790978f37b478d81571f792d162c78b449713431c819854f21712d1632685c90bbe103a05dc6870ed501e605d80789617141c3de853095b3173498a4a638b92177c308452f8a0e162429742cf867a4ff41674a4d9c62536c86d4a238c9a1944560471184ea1c424fbc88324b64c624fad0bd1d3927a62cf84c50cf5279628c81c10a7d274e7fd8aa4934739c40bd8ec692cf05a44b34997812e4c924a8d40112a22f524c6ca89096e2a124b1c9630b2640ea4b1cfeb15fd041e083816c905f190440dc469072515c60b4945a8adf18ec24b40a5814a3d8a083c05122a2033c897898d0382041c2b3856f105d041e40d81070ae1206e40d805122a2033c89781c112c607a22b8c05122a2033c897898d038215c44174995890a19024c9c60d20cd263e549828315d9263602881c1076207a23b4c5150ed20e9a4c4c6871edd261e34287b088d7003c2358dca90df09fc43749838d061a24648497d8442093a4b1c59b23a5256e04c92fe8613066c1848fd2928703a44a1495197c613a45e5494f89b6136466948d391a619b24a3c33d061d250694582ea927b51545574135a16204d4814489191220002498d0f50c1a41e2497d061295124b63518de50d49242624e80ca87a7278467084b513d10f461e983d091ab088403048c1a6c64c9a45bc9e11402334425f8d30915b22b468985db171122b62ec85d716dd22ae2e987f88b1b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38b621e85f70b7d37be30f8ee89b0b3a542e285c1003e37ba6a9c8911d9d311621f88a11c592fd6739831091e3188474648a78b1e3112434cbf510d223c2113c0df044e0c520cfcf951e0a067c188423f815208fa1a9c30f062a0d52052c8a71b0a054c052425784ae054c1a94c8780a602124ddc5d50ba226ea628c3fd0bbe4c9ca53454b8a9a152c8164bf5990e32dc18d8c4290bf033c06886068397072c42f42c18cae1a54160880c8397072c1978bf518a11bf634186fc87fb354c1fe43d98d061a1c61d438d871a0f641d34e95a096092a747c5d30ba2344a746c64526b138b62fb86a698ff1a1c3448c7e844b089400349b38bbe26ca5b4c5d50ba617445b44d538162354c26c8d3a87fb02c46af43f988d21a821fbc3f91c5a0ff41fb8e209d1336341d348a7914e3be21fcce2d21a20fe47184e859d0a26dc25e89ae9d0b130c25f8b309d03144c0854e699cd22bda716d0cd1c5a0fec8794e7588de1a8208ed26702390d5e0ca83569ce706641704e539ca6427a738d0bd20ae3a72734c4df160109be40f826f00c1398613e836c9cab017c1dc43d387a6278472a4e15a04a055c79a4e0d9c1a385272fce5f0a9a153c84c4e5fa03e152c8154007800e170272ed0bd0aca3a7272dc0fd2955396613b8224857b420c7a682bd204d338e06780df035129360768259050e1cd4914922b299d253e122940e910f09f491c45b7910e16dc4a78ce2815702ac52642f78bc20bda709d09124ba384a72ace55097e12c45004e55942e12e46984e539c260fcc8484e5188e6158a498c93121e5393e7a090572709385670a908c9c9b04ec62044f7a54613da725c0e32449392607f84789c8f09c43014e159c2a0fbc8494e45a146384c1fd908a9c87318c26c8c66994319343278ca09c83193c259886a9c7f174c6104e3d8d121daa71dd20717ed0b3618c82cc8e4b0cbc993420b8cde1fa43f587b504151c8e04c8095241116be0ea90068ae710d413144b7896e2d92131c7250b5e15cc1318722923718e448d83070d45286e18d8a1a88ff17243d8416f88fe05ba71cce3b1c7a38e44ff84b3142938f671c84c1097634bc71dce3b1c7a1a1462589cd0c9e172416a4e3d9c7238ec26084bb185138ee62586850b920b6a71cce35158638d44da8e351896194433687e90e722aac7538a349c6f190c3b54e3598962f6e3428bda862f177c220425f84be0c5a70ec64721c9000e19e80028df7193c37d413d8c3e04f2297c5d10a5d1c462cf8028860f0c1c3884e1b8c8e47a2011c655004538163238fb69bd70c2c7944de78d0a379a0ddc1bb0b8101c617680708417191410542738d0e09ca10ac06724bd00f601e82148d73037c35c4de58ba24cca0b1c68502c504f6345813c80db1944036465b8c8e196a219c6890865112e2ed844a9167425c4594d39a7fa34e26eec6d51695373631b88969b93528498a4dab85b630f26a8c33d1331345e6e991c09423517c5084cc18cca3302668c14f24b6064c1b7443b890213a421d4ccd8ca22ae2660c5fd0af9312e6258aab0b921a1455293131541312e2c781c5028e161c6668cc119be312a666ccc129aa0712660c5931a222cdc595868514a908c619e823098970ec46608c4b1581330634386851aa1312e321868d05321d046ee82b0976f193c3288c2a936717846b541a18342067c35249578ca2193462248fb91f6255a2c5c58b13f5250632891bc816302c426d933c91b3357c2608a2087bb0f74278438b8d061a14625434f82c220b20e2c1c51ba10a9e1cc81d51a2d0796660824a838b165c0e285870a2614fc0ea93ff054e0792173c0f1049d0a9e66690fc815702ac94a8e2284f7192c34a4201864a2c020f2c147156907163358962828f161c5db89b30cce051c36b83b119a1051e4d98bb70cd600842c381e507620714a3794d50a8a14f415381e30c76350c0a383190682379417c810b1bd60b9a0a3c66704f62664352814727d907165db89b303ca0ec43358dc91b9a07141a0834f225e0802173c497095e0e2a100c3c105f20b9c31e8daa838b37241e083b10cce161c0e2853d0c7623643528201128137261d88d1699a3374428980210b0e20dc6e441e5976e00842c38dd10a26079229cc53919a1371e68b83b11b8e37426fec64f0c9a2f3a6fdc8811f721a826fbc0611dc637be2fb843e84db458c1364ded8cce250445e46ad83420baa1c5c38b0d5909ee33389990d4609ec1754deb8b1e337a4f2c3af13c937760ea85448d8b1b143784d178b0e15125b5c5d50ba62daa66fc5c90ba6345a4d9cdcd1366337c2609404875b00cc1d64cdf9b9a2edc2c38dd107621b5c6ee85c9279616ec9d443918b1e2aa2100c58703820eb41c88200827f0ec42a2410b8c6a18f431d813f0216052c06f819f19bd26ce2c789b29bcb163c575439181c6374c1c84ddd8b1e2cf21d6c031003e0eb26eac0cf06f509b6100826d04950a461b780fd0521374e06780e308f137462cb90749b9b2edca6a8bb70a2600842c381e583ca51bc29e883713c937269ea81fb13ca14f26e3c5130b0e14fa6d5c5870a79279628983b7180107965db85872506144c29e805f0cd207948e789e499cf423c8d2847893cb27949ea4077a2c601da522c19914890eb60108587075a350c29e4cdf8a3208040064cd189121902666caf30966) (ReplayFast.packedGroup 6 0x19cc3f3878f0fde1afc3bf87e90e722aac69e8a791ae633bc98a83c7053e209c31483ff095a12a43598619031a00120d2c5d3262d040e3438b84801b16fc40d86a88017002c401800b076201b40068339067e38fc0818365045a150c2a286e10c7618f431a828d034908b6081827f1c7e01b400683390682371c44b41039c7e002c1d8806d001a0ce41a08dc7020616ec11693408207040c12542778c761c72006c00b1c7e01b41d88f970a8a161400682770b0a09fc00583b107c212bc7cb8e3f00da371c38188970a860a2c31d8519092e4844a59489796da08b43e986188b0b01b400583b11f2e38fc435800b07620f847cb8dc70b0a1fa433792510c9a23621f0c00b07623e5c71f806d07c221ae45e8bb51e5a13c21f0cdc700160ec47cb86730fd201b42c283e1001a15121f0ce3f0016371c1d88f970ce61fa42c2827f00da21ac2a1828b0a8a1b8431d863d0c6a14647b794b32422125c2dd81cd11f616ec3c9822b07c22d442e994bb14bd21ae6e386730fd2161471f806d25563e6c151937d1eb600bc0ba458580160ec47cb806d112e21ac2c2489780160ec471f822d0496150c31d8635051a338c1b8422da942190c116486b87623e5c381c2a326fa3d940cc82eb0c6a150a006c00d0a8516161518f7f22c62fd2116cb6d0f6108ae2e485d313e106960d2801b1d29040e2a185192921002e4f0800b1c7e01b4116851302060a2c2a1837b04a2026428985430cd241bc1d7822b2966122c0e84103845a144c0058e3f00da19ac081949b03a64764435422d801638fc036866b0b0a0a2c14490d30b4a0dec1db853f28de094431a822d013205246a14585801638fc03685851c7e2db40368dc70e06372415183391efe3ebc5fa400d8dc200322c2c34104ef199c4c08271124907b63338998801701b400585131c7e07b412582530a8647ec1bd8059075e08ac98e827722ee22f213bc66901a248ec8b885848457087460041ed80da002c289822b0cd238fc08181ed03a62db46e3866b04ee21ae4f290d284ef20a498a422b80da002c6e38e3f02063e6a0e9c2a503a508a63348faf0452448c11580e3112d002e71f806d0cd6002c1258c611ba9002e005806d04ee0d041b642778cd638fc5b6800b00da371c7ce886a801738fc0368dc70cd6169438183410cce26044cc86730bba033c13b87ef016a002c35f8f148e0701b433585a51c7e2db46e3847319723d8c3818f9b96da3722381c2a306724df47b287029ec718d47b184c7295e47443ff4c6198c23e6a435d4a10b7621aa170d47b25160b827cec339275a318631a8c609bab1694869946f1ba93e6e7bf821d06720a8c1368f6e90ab190c42a4e3f81ce0ebc84b806d076e14547c18bdb8916355a5a8c5c90ba631b24dac5c91c7d224e2e485d314bd0c5e2ea85d316a101b603684af11260ec47cb80e71b8e288c33787e90fde1afc18b89b50e720ec42a1863b274129c62e98618946b2f6c555406d91260ec47cb80e71b8e19cc3f487ef0d7e0c5c03689b5956e3874561406d9b8e224c1d880e71f2e19cc3f487ef0d7e0c5c39c8a71278628d403689b4862f2a7c555831715513e5e2cd940c9f2b1a1c7c8c68516493a1607c82529127224c7ca8f911b8e3a1425e847c9d0b22dc57885d31d093e466e38643157a2c1c328866f0fd2387459780e71f222b4c2e991e89f2b371ca51847d15492d2e2e985d516953a1698a82db2201224e6e38ebd0cd60bd47ca8e8511253e5675e84731b5e4c526a4cbc902d228f2662c5c90ba6331425e8d0894e317242e98a7097e7174c5f94987930e1fa2538caab14be308475389f0941f190c3d893210d0a346a47dc86b26421a1c3158a7117be3524a6e8a0e837708840dd42178396085c1e388fa9f23417402c816a83ef3bdc0fb4f89a8562a2a5b0c61f25dd12de2ea85d3096e2d827c1d25301ce19ac7604f7b885e177474e4f6f8e060c426ead4b31baa08b27b2d16328313d8e2d285409eb74fc41b2830e96ab17245aa4f4d896a4ef25acc5d50ba62d6279dcd3f14d231e412e8c2e819302ac21480d2812b026404a80c901aa443a796c66701be0d444cc4f2b8be20182794d0971d993c861cd92f1049d3c766e985ec897712ec4db8b1b096a2cc278dca37161a02a454947df8a361f7a78cc5870db6237a0fbc5150cca17c40fb87de9e2b11045434ecd8bf217dc07246338cba18ca2bdc6650be2301c3518ecd0fc90f762e98d048347199447586a30af6068c1ee4f118a3619942f88ef7079644ec2c24f0583a209d2781c34329853bde2f8881f1eb13bae25e85029db7174c2e88c968e37174c38d4ed1841210bc77142638cca17c41e58c070d4611a41a284f082cf059c1314ccd8c9e33320fbc0611d3a166c40f81f69d9f166c72e4ecd88d20f2a765c5090a162cd2319c63328413b0e92980e71d830ec42d244bb8976130425989aa89772c4c25d89ae96b71a1c3448b5a86eb413c7788f4f205238641ba90849d7f161c36b8c4a9a5f17542e98b6e942b34bc25d8a149d7b17542e98a869d7715dc8294eb58cca146c603882f079535b62e48d6c9d57515c3b541bd897e06f2754d4cb0c053a9627486fc8c3710d430d4e978b8a16fc2fc90529ce7199c172928b0d490e1e6fb83871dc507b689181ed0d45066e0bb819b033a1a92721ce4318c9)) (q (ReplayFast.packedGroup 6 0x2841468229055e1a1c17582d4855f0abc5a6422997522eac39d8bac842b37bc4714103802a02840a38215002a051c2eb831d05f6190c73584a70c52082c0ed839f02060a349e582d50ff2193c3df8a6b12b234f469481230ae5040e735831d0206116a10ac5d7063a08a43438bde814302842eb8015028e190c3d382d50c46193c58c8acf145a303c58840a185b6175c10a80a1002a051c10586290732047c22e868905420b5498a864f095e125c31d857b1b0a299c691820912cd11760a383e10d0e2b421f0c629023e082c1cc82d5262a381432784af092e18fc75a8c7685b70b6c00a43058a36355a16dc5d7028e0c741f04215802a051c10a85d70c860b6c34482d50d1a189432787511bfa3c9c1048d4906090b6e44a814705aa193c5cf42158bae0854344831d0451028600a814701420b6c2eb857b0d510b6e0a385d71cd60b6c344845b9cd60c745bd82d485b70c745ae40a18142175c00a81470c860b6c344868d0ece1b5453e42eb8c9e2a8216dc5d716920abe14187da842b0c745d240a180da00545648689028e175c18e82d50c9e32842bd8ca4802b164c00a8ab70ca238e4321866f0fd2028454f8e6b150e0a348f48acc8143005455b806d15c238e40028b69051a286c56640158b2608542eb82eb094e075c0ed831d041618a41d0839f0a560abc22d80150ca20b6c33786870d121f9c3a1855b01422c7a00ac1db1c722b1c78880151581116e51482db0d0e28ba175c06d042a38e4559806d0bae39ac16d8a830d120a3456442158bae0baa050c6510cde1fcc3b387f10f5e1fbc35f87e90e721c2414f86cb06be1ad43588323064247dc0b9817f01421ddc220845d09fd00560eb8e6b1c7219349b68e050fd21fbc3f986870d121c243e187670e62292409186cb06be0854271855900d2116c35b801525f21df44af84a1079d1cc6344868716a60a3463e471d8fe212f473b420b8c86082c310861f24411c467358bcb16cd1c0e2258903007d1b860a388a68beb17442fa46a99cd62d6c70282d50c9e2dda314c84d0c3e18ac8df45f58ba62f020e7c1cf1235074e28f81d28b77148471645858e2227a22bac5d3077914063438e7e898319144c4447b8caa11ea25bc3411bd912b60718768867f1954280403d87f600f204ac7310ea60cc2036c00500da02543358147189623b477b8f18812b01b40028643012a0cfc4c085dd0e3612a42569076895322f44c0866706823ec47bf82a326fa086498689250aea069219fc09500da001438d833f095212b6343868915a10cfe38d833d05c60cfc56186850953333416a433f8e363e5416d42e38442303497a409580da001404a833f130217745b484a905c639ac78a8a810d7e4bda171cb690c860b8c54c44a980da07e419fc095000a2da41758e6b14fe194419f42eb952e194417543ff85320a6c558433f9cd60b543438a8a85d72f2c551409580da00143218095130217740fc8b6915aa0b8e344907683f322f44c086671efe37ac9be4095800a2edc5b482d50d0e2c82036c0950b26001404a81fb000a19ac0368095189607e40a38b2b15aa28cc55f825d164107e682e801f11da146c116409585c602540028b0f27962ccc0fc833e85c70b8c04a85d105d60f8656e868916660cfe7208b1c85d70a3403642e3812a01b40028d5b0f4a0a3464486891c8234da04ac005012a17d492887e90f360c741ee85d314b631a467d94e319e10a36110905d0036007c116863d26ba3a7a04ac06d0bea0252116c00f08d610fa04ac64b0d060b5400283dd1a224d3c9658095265508a699882d48447285425984c113fd025618c85dd274501b60368223012a08a40a38e6b152908a604a8aae827b04f447882d48447001459d8095800a01b40a380948217178c220406d800a01b408581fb8b262cea085c5930d06190c5b4868d0e82295408541c993da3d34678406d800a190c5b4932300d9042e4e98be126fe30f204acb69063901b654a8b3b1cd62aba005c27d06e10016005800502160254289854300da41bc1d78bda82170014289854300da00142898803021607240fd822903a61e9c5b68dc713ca0b54327889a83f70014289854300da447c1a58005054619a44f281fb05d606649e341c99006494c84b80e70be2279472e81c88217371c1118b6d045a042c146422d9b8e088c5b693cb2629088e03680050a26371c84b80e713ca0a940fd8223190a08b425b828d85aa0c74136c64f163908b6002851300da039c84b89e5054a07ec1118c851b8e3af498a41cda2ee005a0d2c2a31edd042e341868528d100167c1810b039a00146e381a4839b1a1c3429355280d069616a864f0c9a2c5a085cdc70ce600147c186430fe21ebc3f589870176140c6a240059f06042c00240c199e612cc68340059f06371c339806d000a199c00585d30b921fcc3b387f10f5e34240608c98800b371c7c180050b76042c9e582d4821712bc005806d0cd633141d885430c76125c17c810a800b3e0c6e386730fd200140d28a0f0762002c3358dc70ce61f9c888806d16da150c31d863d0c6a146417c8e81092e09b40e682e30632201c6288800834b3e0c2dd85d327964ea2002cf831b8e19cc3f48005141e19cc3f786bf19be06945318d1a834b17246848bf119fd00160368f831b8e19cc3f482b90c86069487285d30b76) (ReplayFast.packedGroup 6 0x12941bb83cf0efa1b443664b739f562d6c8118b65a87206a20aad02304923eac0aa83c91db105568128fab02aa455479a4b619f562d6c0d4839b1c023eac0ca81931e6a06ac0a9836d07be3b625aed0251c2a05649428ed896b7408c07f8faa96a7191478349f58bba27d25a6c1d51b8d2d26a4c81e4966f0c6435284d723612b36110877e85ef174417b483f8cae0cbc41f4623824a188c7534629896a450211dcacd165628cc58a84df04764bcc3789425166e177459a892115aa2a9c323862916412b365958b15096a26c2564c6550bc24f3a561c5c928d508061008ab491af137c11d86f084af0ae409d88d70cf22a3c12b86ef1fb92a3e1f483e3122600c49468f6691af0fa446b83e3122600c49468f6a91af095c3778fe084af3d8433c8f5e8003095c0008d52803b007446b414986724df47d88a830546527c0fc8175220a006c0188305029218d456192bd151d2b0e19c937d1f622a0c0ba82a3293e441400d8031060a052431a81f906e245cc547c43f074d2a0e95593348c33018474e913b1e2d18562e986190c2a00946254a818d1a4e3c16a489b8cc2226a0ddc5150376039a53cd4eb057d2666671899894cf174c37e49f593ea4cfa44bc89715d1012e07b804a94c708848da4a5583c6078401a4a4985de198c17c4a3d94962d5c9c68c2294370944129826b2225106e20d94ae90ab1a0c42a4267a036382c83e8e8b04ce421a50ac5d11d55283e19e82e289c7138c8954a059d3e18f400749e99dc612b482949a583aa10ca4d1cd6922e126763238e0e9313159482b498783aa001245fc195032e4c622ded495117e261c2de8dda930f22fc6e74967871e37ea4afca8905062b8a3efc5f10fbd256607192b48fab28143ea815902aa377a48dc39b1d0a0222113c22702ea4eaa481ccd5092d23ee76388f19bea054c79148e39e82415c35048dd88ca181a46cc66706820b8445e48cda30a0dca462c47125bd116680f8459204d229e27785ff19d216dc857445d8c8a117244dc5990cf9225e1418a8e912b267414189a491030f1c0548e9a83a708740e9438d8b36119c1c688811d39224626291b6909b3aa49c2482793463de2403d48f1f42469a22dc45b06dd146628c81e10a8518ee31d906f19a9200e06e802685cf0b9c0f2480189664e4a0e8d16503a11f3e3438d748217164408547c38d0e13642ba47a583aa082488c477f8a2a001a3bbc50b1bcd1da621784cc8ea7137c0e047318ac2474429e41c189f63cfc8954077838201da388c647154d1b9e2f18d6e8d6b12045fd46a98c8a313a31fc2210fee0d8418c88130d2d18a614d86550d0605a4240900b29c617743ce87a30f961d4428287ce8c47466c0c0445ba5860db21dac5d907690006000889104723b7a152c45b133900be01782a51ce501c6151833900e24df22c0cbb509e222f221ec3d3098e43c21cbc43d07560e5a253c6450ba2129a280c4810a0115ce1dc84968ab71a0c9b2455985461fda299c2a308fa34ac1a589988a571a0c27644e3a43614ba253c6830bc61b121edc66707b507460e88e9488fb0a8c1a587f688bb21ec2998e07155607645c543b58d060ed222dc1d9133d0ed60ec864507690f862f08aaa87870f0c98e858087b70d2c96c43b58ed62314746438d87b60e321d1c46d08de1a9a1cfc033266d0d4e0f3806c869f403c46642eba16e155481842db9e4e207c36d42cd84420d4a09ec52702790a8634182298d0e2ca20d1c22106c104f62c9813d002a07547e8413d953e00540ea85d70e3e3d5c2eb801503aa04f20b3cce5001d008e21783b4802b001401180151a0a33c41748cfa8047001400a85d30046051c0b3864f05aa1a1c1578d4082cf001400a8b148047005400282290542059c01186871a8212cc6e182c28047001400a8bb71c72174c9b482d52626336c2c38c3d1a820a6424080230dd2356c282858f1ab217c40d141678542001400a8be102ce12cc6e142a1800a00541148e390ba6190c6158d210d0e1c64373831b04fe31d47d18bb316e908a60368005002a174c64f8cb126261a1c65440238c861a0c98b832500461fe2105c42f041217120b3cbcd05862f82011d1110e86008a09bc7f301831d9ca4540a1a0ee1eac16640158142005409b80c1284e08a2060c015028e02841058e6b026e03041468166841704dc060806d014200540a38ba7177e082c1508aab0d0a0b6a150c28d1bb9082e32187610ec62d843d84137800a34440608005026d030605080150ba2030410586890453051c16a864f1605082e6368c670d0a4c4c63140c1828e0c74175834f04521a24150820b262a18a41cc84af023e125c0608c8107950d3e6388d0d0d124c4c67b42eb973a2efc34482dba6262eea114c3e10d0e31920b3cb650c9e1c4209bc28d16d1040e3fb91671f450286050801502060d2c15185d702ce04dc188816104524c4c3558f90845308a434386851a4908a62eb81470c860b543fc862323462c6488b8b10826f175c0a3834b0546190ca0382d50622188c3278137069e2c620b3c5d7002a051c0b38e6b01420a3411482db05d22a2216dcb71055f12cc23e422996e62df43278bca82cf175c00a814704160e7c1d1813d01420bec321822915561a1416a87f90ff6188c32787bf0f1a28f45e488dd086a20b42258166845301b42eb8015028e))) (q (q (ReplayFast.packedGroup 6 0xdb21bbc14905f20f6a1a7c40b069e1fa439c842b133e481c7e889d5200e0ac44e8862b08fa26ec720434f86ee27f41a789fa881719cc973837682ab05544dc44058ba61aca1f9c22b07ae12bc1f9864f080a19b43f786bf0fd2146c0aa899f081628742e88e6b137e10344ed8dcb0bba3dd2206c64323d1102e11583d7080a0fcc257813d0c9e19b43f4879b079610bc8818a06880b164c1d289b087e705542578a030cca27ac1f98593074a27ea1f9c6730fde1fc435f87af17a90fae3439314845712bc1158e3513fd08ae25783eb04564c4c34289f087d7312c327866d0e76267c5058e1d0fd10556257864b02aa0fac33687e722220fcc4f592f313e10fce1f983b1095e192c1f5866d0fce44440aa86d70b3627aca1289ee87e704f40aa89ec87d705542c989ed074b0ec475f41558c9612bc0aa83a50b2630544fd43a58ba64c820aac5d3095e4d1c1d88ebf2726055426f89ff074a27f21ebc3b107490ea62368e74874b166c36b43798b32227a19dc1d50029092e40f87d704950cce377925b06e10cae165928c861750ec29f4261a10241f41f98e0a846f194c32c8d3e8373145c2a141b781aa035c30441b38bb61daa0d6d1cf25024a4a0c9c33b06e104d672f813483232cfc58d83c715fd063654b8a7f03b22afa0c5c93d1675062615289b0830b23a480441838be624820a0c5f11e06301c332814082ab17242f090708283144c7958c951b16443445490530e2e3732096c05f098a0ee208bcb4715da410456d410592a61f3206dc16d1235032e0ea8f5c812f06546f8408382e2052c08b849680fb10148e8407985062a6a034c06903ce0052034ca93051e263c0f388e920020bc40348d9d115a3ddc5f3911908662bb41048adb10920a8c18c830e80d32ce414781e7131e23a46ce88ad02ba2ab2032c2050cca25aa024d03d21f6155486d4047a07e153c86e40458bc6178459e403da1aa3a8422390ee8077224c51d8433149d005e01d901d002e2dcc200902280772dcc1f480451db2011c700803b007a1b2403e403d808a3b640aa80471c020fac8108379002e2dcc01d83e92046102c814803d1fee2d6c3b783a5088e3cdc73e4047a046092489a8017081a11847d580471e6a064c80c4047a04a407400b840d16b64b8c7fb86cd008a3b64082806507d640841bc80491f56024c03486af0dda011a034c3eb20420de422380451db2012403c83a9020a3eac0aa81d7025a01a43724079808a3b647d5876d00d31bac023c0db083d005e7d5801703262d6c0d44017a03e3eac5ad8f35002e129489c9026802f01e41958f3507d6408480f818d0196025c3768781086e005c81384c91f023eac0c883e902ea006c0414017a03e0fac810837d08a63cd4195818d07ae025c3768781087216a437992f90a8e3eac5ad8197008e005c809818300d2406c0a08f8102ea219c00d80311a71050613083590a8e061417e83330d1e17fa034c4710d3e5232023d01f07d640841be84531e6a0cac0c683d7012e1bb43c084390a1610dc37992f901960fa403c80451db20414034809316b636846d1902b046e17ac2a985ab0bd24b8c7fb80470d5e06e40a092e11f01060e7d5819716b606b20a0c06907d6408404980451db204141be80470d5e06cc7d5819708a61e0421c85a916b6050480d818b035a0d6419982fb02ed05061859490812f0fac810901f1e6a0cac0c680cb07d20df42298079008a3b640828069012605545ad949302821e542b68f7303060ae48138f8120364b8c7fb8047012e10e43c186b1036e2fe4809409796b6025c66c83eb0b5206220c6c0451db204141f5902106fa114c0aa8b5b0eea1de43c0916d087205043ca856d1ee616a415c90271f02406c04b8cd9031308dc0c484eb06161a7478240799e6a407c1f59021008a3b640aa8e01007611640c680790195063622c80451db2380401d832b1e6a04141f59021203e0df422980691f56024c0aa83e920460fcc1fa9025205202fc81586d9204e06343ca905f0dda1bd40d987810efa10e41eb85a9046e17ac7da80ed01d2405c73e824727e1116679a901f094a409c8118f011f550cae0228ed91e6a04141f59021203e114c0aa8b5b2046116480e84471cfa0e6c195857908c501e63bc877d22da1b4403c949288b33cd4811901f16b6126473e84591c02105c8a59027031a3eac22c8e010362409424e8417008a3b641f5902108a601a40aa8b5b29261bd4900877d01960fc48148073202e11dc4ba8465205511661f5902102aa1dc422c90248ee3104c23946d996b6452a366c04d1cf9162e00d81748af31e5425286f50efa411a24ccb5b06f5107e890902687d715e4811407d9c02055403e43cf88e20392022d02316b60f3c80e804520b611d48a58465204e0fac20f832b0b6e4e1426343eba04e407c81283eb09322bca022c3cf203a15e4810837902aa2d6c1f48491204a484473e8045088e0e943b687710ee61b4436c8e01081a202480f89091e6915e65ad8578879f2d6c1e7857988be11e21e7c473082e38045ad8579203e124c8129021079e118e813846308f10f3e0aa8499079e3eac8598e7c879f0fcc1e7445987e612741e7cfcd0db10dde4fe858b140105567d581551c022d745b08e7d02aa38048118fab16b606a489c8193204e3cd45b983e90812104c80f8459203a) (ReplayFast.packedGroup 6 0x30cc60d84e90bc6299a30cc399229a161c2958c170c321b642718ab50b3e3072295c6470ba614aa370c3d90cfe1a042c38649228a45348db8b970bc62e544a8946c87b345348db8b990c8e30c46218c2507b21864366c5d32361186626f84d91875099e4f98bc51a021d74637426184c2099a2f2c6450e2115b62b680d2890b12142418a55000915b625e856c8447088c342813d1896284400281d50b9212744e241cd8cce4f1c1a593c526d606740e686a28adb4e7c57c44ff8d122e4a265d3bb0456132c2b644f78b261b8205ccf49199602e2253ce13093110ee2cf907e87cf2a1c1418ae086fb2b9c54642fb9c9e384a15fc4df0d0607242e991b10d1e13bc0e485d305f617942f1865509be0afc6dd847307d2366c27f8e490f56118422f879b1b6a36dca71837d216a227217dc4df0de220443d784fe857f1a3c2d485e10dfa0afc89684f71b7d0afe6e08d171b7507260e48a7905f5072621d84df0d060f9c25382bf0c321c0440588110d3a1ebc0e4461989be1a0c30c84b51fea343c60e859d1f0918664f7859d1f0a272a15fc6830c320afc64b869d0f563d344ee46198d06202c409869d0ece522c64b43e78c3229e41f346198402137c34184b109f61eac3cd869d29c633ea1f3cc9719263b6c32284b10ab50bee21d86e50d9a0bec64984b1069e235c4fa8c9885f71b3417d868f07ce1862372c585087710ec372855309be331c25884fb0f561e6ca718d008877154c6898e8f0c8a10ec680455389be1a0c2a988008dcb129c17d86830dca05a4a71900b0f3a17843f586f3167e0f5c68c46e589be1a3c3768d01028e2002253c683284a202c406879b0fd6538c3798d01094e5094405879b29c6161467d46cd8dd61b3437246eb94ba1b6452946cd89be05a4a71900b0f36178c3d586eb1985186637684df09de321430c8a47065e1c04405874d0f361a7462b91030d9a08242178ee31126297c3d885e11b82221c6d946198dda32140b4825d29c6402c8d185dd0bc617845a98c1f18421b3433086188ddb137c6428c1918ca1c04405880d10221a743f587af0d9a1bb437985851a011bce32a84b30aa619b2376ccbf0dd712c427d46e599fa32fc36cc4b10ea51b4628a85c10efe217c5a446cd94b633ec68a8c1d04ba31a2364c4b51ef91b16a0a8d5c8d5f19848e2469f8cc619ea34ec645253918fe33d8a490d0118ce0ec8b0a842b190c10a4609828e19ba2f9d1990fd64dfc5a6866e8bd700142f4d19926ed176e0aa84c688ff1a1423f45cd8bbe1a142e890768b5f23cc2c645ab876e168a2c6c273136216344d44405935626a413989b10c8a26bc3e189ac84e710144d789ab0b56161424c899f0c8e09cc4d645ab8ba626a2202c4bb136e267c00281d5080a26a22c6c9ab0bae19144d787cf135915e62c2849882330464925439789060e5a13bc63504ed0eb61d6839e865705249c34115822a0caa11bc64d046d15b634386328aa712cc4f3400d8c6e0032299cc45088510ee343843a8a2f1a0c36244c18b121302275c5db108911262e68448896f0b247b244a58baa37ca0bec12502f9126624c86471539126624c8ab515ee080456f8a2b06362c045798a7915960a8c73488b7236217242ea8afd0c7e2a1224ccaf306362c041008adf1cd213d2100ca9d06362c045158041134e2bdc57981251e9a08043d58ab50e7201c48bc8aca86370c6c020865f145612641678acb134e2a7409294c115e9126618d8a9d14562bdc02082ed0f322ad218dc041153a191c57b8adf0cbe22dc57885d3166e1c62100c9a703e22bda020c8b715fe2bc40208afd18961734647404195fe0cec54e8aff15e222dc02085d3093901b6151820280832bfc0a38ab526fe1ce43b089630b0e2bfc0a3806d1596010456f8dc70a2a0c2c18d8201230610ce62992811e550c6e020835f15bd01b655a804115be0c6c1af404195fe2a7403681d509322be40208acb240e1cdc888874b086612940a38ab50ca212dc580832f18ae302c34a44b78b0e322c8c144a5953a481c3a087f328ee401c3378b01156a19346fc8afa88672a7457f806d03aa01045658af115fa1734219404195fe2a7403681d515e222dc0208afd1896173424ec643150101060208b0115fe2a7403681d515e2190c45b8149141e2ad454281678bb63b82020c49915f22bfc03681d515e2190c45b849d18963afc28a839900be28ac0208a8503c243840b3449d95fe2a7403681d524a21fa424e90071569127654e8af10292387457e4499827a2bfa23bc14724a1118e9598174852b0a54411445982a63daa229c65f0a65113e33787e90fde082e39586bf21fe302c37b41418be219949698140808300fc105804087bb17441ee44478bb2191ca274439818e0f2a21bc33d0cca1a8c2f88ccf054610aea0d81a4861b4c341864143808a050a20fc8330c020dca206c5af0009102e2d78f8287e71664a2c43dba58e09e41b643778b1a0e8443b844e869f178446b42f9a4ee3102115d42d284105560aa84c5142e28042578a0d0d0e13644cf86470aea27ca0aac9af098a12bc11583f302aa0cec00a834f074a145403b86730fd21ce41ed82f908160ddc4cf90071341102e4cf9207200e0ac44e382970cce3aca1edc99f240e14541ed90070562271c14b8667132a12da1edc377067a0bd4171845b2556)) (q (ReplayFast.packedGroup 6 0x3ac409c8abb045e0d6424c83a11df652bc2de8dd906ce0dac03a94c10faa3b9c12d8095050d0076090858d056a46dc00e81bf024e2a5c092833f028b0de42c28ac1093205149974127a36e0ad4090801d037e163409d81271d62049479281f3049a398a0dfd431251a1bbc5228817092d049e2c68a7d00df07c4546401d8242163415a91b724aa007406e87e100de049c09d8f3304ae46dc02582b50b1a495400e87e1024e04ec7998f2506d648fc0df425794fa07c47fd41f381522a7a0dfce6304723d12093d1b7056a16340909255003a03743f0806f031a29fc7d3923f1cf202a455b406f823e0de42c2849907c6485c0378ab714fe2204560406f827601bc43e8e62824328c415a858d236e28a4090811f144e28bc24084d90f2104860258a270c8e46dc5148299056a1634517837f024e0484518813b0cba210c4209421099608ac3cb83810d863adc1628265037e1adc8f081f30a8e141c2a885491466095c2bc437f945e1634514813b1d62220c78784d9146107068db928d0dde070452243578cb21974560433f83ce3ac476b813b03190ad655091b7157228b42c681251d46191c3a0873f0f5e2c4c1508af30b0a2c542e8868d0d0e2c42150c4bf0a05070694683330036410a0c9c705256209e4187414587c647440134143a556064a085c7ff23a20fda07cd3fd103901ce12980510b59012e039804b236e2a5a039c04b229a2abc34080f90b3e012c5508aa700e6172c02584df154903e602580730d02161c33f86490c7203e42f1814315e605145cf810b06320c441b68161154a09fc30b87d10d262f22085c5e302161a520a2c14315e603e402580730e4a042e40786bf02162eea0a1c0f9093201cc02586d9154903e6025914d155d01be09d83c709722a3c7af92551dfd012e34080f9009601cc03785871d461cf439b86bf22224c9c18c85e329ae185a07cc681236e050c2cf8abf00e6012c34080f90bc60e642c385d10a5e1ecc3da91110fa64c9c1bf86128287012c03991b702862ad436c8abc828701cc8db8af3139a30a425f81c109b6309a025c0f9073201cc34085870cfe18d431c9145229a012c2cf8b3b0ba214bc3dd87b90f6a1e343e98b0f14724bdc275844115ba2a5427181428097051407c804b0d0105161ec829900de45340a2914501f247442398e52828b22dc8d585d3199103e68a691b701f22b1c07c86470d0246dc150859f156a0cfc0a282b4867f1a0403980f90b0e46dc2958c16806f217c01b42a1a36e03e4323833f00e6178c34085870cfe1924150433f8ba20bde2e98c1c856b01cc2f186810b0e19fc32491b7062e0a820a2d1b70cfe03e403986d9028a30f42f186470d02161c3248635228a45342a182a1136a0ad442894991cc10ad6566877f20aa0dcc1ab836c85431a0c52b87b1079909761b68245061d05161f4814481f31a0412e80f8847708ec59d425d8d02167c037914d04ba1744150927684bb2cec341823b16d249da07cd14700e619fc31a9145229a03e412e87270a8509768a6914500e603e433f86350a8620141b940f98932383448990571ce2050c85240738d0219fc31a9145229a46dc12e82f70b3e01cc19f82b501ee03e41b9433f99ba34b47068f4107c6244c1f290571ce200c484f80e10d8a0544850849b1ea10ad6971854280e70cfc8db914d0d024514037807304ba0bdc2cf83b50cfe18d431c8c1315e60ad418c832f07fa317215ac69710161ce415a8542867f451419f8b1687fb0c3c1b6836f01fa04242a1433fa29a1a048a2806f04ba0bdc2cf83b5067e12c446b83190bba427c22a90aa876b34ec6af8ced0962427c77689131c1a013c399433f89620cfa17bc07300de4514340914d236e0bdc11781e7076a31246b5818b053217641fe43b58b0e0ed459a42f780e6191c8a2914d236e2cb45a08ac1166a0bdc2e8883f16450bde340867f0c924514596914d16822a4458b84df236e2b042c386350c722b5c2718b3d1d960bdc7c385b089c711ac6e58d930fed130686f85c487fb367c8d5425da28a01bc8a6825c85ef2d0459e82f71669097627783fd092a3bba0e4cdb90ab501ce8a28aa880df01bc8a2914d023e19fc31b83fd09de125c34085870c9218d40398beb154a2f645e18a4127c6174c555918f0bba16fc0e491331b7501ce08f867f0c6e125c1cc806f228a45341fe80730c3218d432384c1024a28245108a1313de1a1c12e93e313ae287c4128e8908d626f2260ca7314de266c24086c8839319fc31b811f092e01cc0378635228a45342608b6b19be174c744846b1a0e072463544c18d0601bc8a2914d0cfe0ff434085870c9245ec18c836d04fe3ba2039c06f228a453469d8bcf0d06191c6968cf307fa1b32037d14500de047c33f86370d02130424b91d108e62bcc729804b80e6012c1b9406f8d02167c260867f023e161c31b914d092e0e642718b1d00de14ac67844e397a62f344a884e2898319fc08f86490c6e1a0424b83990982178c3708aa5160e2c7c32385d31d491b862f1858709be1b64a1284e30932203c2cf86bf08822c22260c67f0c6e047c24b8399229a13bc3408b331652136485384b1093213042cf8b3a828b45140a286808c331b843239145236e18646168c1f187e30dc2e987ce8c3319fc31b811f236e125c370864707b2192434086191852) (ReplayFast.packedGroup 6 0x23c40581f5118e314c4909383131502360bf888501261fa4328866f0b2609940bf820f110a023404884a50e5a17ac43f408f856a222404987e90e8a07d40bf820f011e1944a6c866f03de161c45a86db0b1e1fd2047c0930fd205fc04782410cdd023e4688091011e46b40ea817f1b8e164c48242b581261fa40bf82b524a2023c048820f02fe192c18180930ec2183493a42b581261fa40bf820f11de4944405934b0ec21834a31426592ee0b0c4a64093858a1d3498088890f361ce4395808f01260ad417c81d5056218c4186826509a624ca186c08f0126134c46142f9802a05fa15ac17f067607d439c817f06fe1e6c158862f0c6218946f2808f0126134c4b24265811a024441d422d873211320fac1f502fe312c116867305f21fa2116c22302fd07d60bf8c4b045a1f243f581f4845b1a140bf8e390c86024c04885c90b6a188492b860883fb144c33380e30bfa07f466093490b360952107c17f027a22940bf820f04ca19bc2cb858f0fea21fc6258587011e024492981d5235a05fc625851b0b0e0c2c9298499075a22240f9822d250109960bf864d0fea192c327820f111e09940a38673044637e44ae426582fe1944120c64f11ed083e107817f027a090448287e90e7205fc473833b26fd09063f48789056a09043f482650fd21ce40bf8331061a242a198c7e906621ce41bfc1bb03aa4f6c10143318e9a4c0439c817f11de0c364c3937e84cf088436842658d0a172426e817e848305fc09e8241118e22ec00287e90e7207549bf88b8848317540bf813d0fd21cac046809104820754132817f000a2592132c17f0fd2190c34387b0841f223c10787e904ca099c3f482c58f120ad6049808d1c52236a133c7e904ce1d3498082b5058a052417cc78901260234714893a858b1d34980879b011e024c5698e8312290ad63f4879b011e024c15a891d117a135c2688914856b0a8c7bf937d067205244c889810cce22f469589250a260c32132c7c704ca38242ee89811169099e3e3874d11ce4c0448b8149130a09947048e33131509960bf8093012216cc23b422b8c763e62107c13d02fd07d6111867282ff05fc115888e82ff07d443c8283041e4efc047808d0e1205fa107c8610456215c0fa82f9108d07d6049826703ea2184432884b10ba191c26c910309021e743d191990ea24c0442981cd109e21649bf912903aa0a3443641f584ce023410781f50d961c1c3a59301122a073447e8623106107d6115809303ea24ac49182b5220507d61338265011e024c36587070e1a468c3b281f509a1083e0478093011a23944708481041d099e133897f04ce023c4b08093058a13544a542c584ce2a9432392fd234622ac49a42678456023c049826710ae21d44308e83058a1e8c42787670ea20cc4151837f10da24e43fb437f86fe2182133c08f012602341338973041e12044ae4267a5fa023c04986cb0e0e1c3c8d18e8311ca191c34682670b9225a2133c08f012608ac365870723463a0c47282670e16466438792fd0c8e1a34499828d0bae07544b2937f00da23f215ac79f0f160ad21bfc09311450d5e25a87ec867f191498f43318456023c04888531daa215a17cc08d0122129417c91a30e510996439896f0d96023c04987072346099217cc687011e024c17c861d09a50be604680910baa5122162c325011e024c741924f29610ad63ad891e84cf023c048874b04ce249c4b98ed51229099e3a591a3011e024c0488e8309a639bc48e426589a612044aa422b84ce08ac4b7809304ca440c4aa426584ce08ac049808d0f3e1e2c714893e84570ad42c682c50126023c11584d109ae440c741808d12ba22f4132885c8457023c3d1870f0ea205f4980822a85e7131400e422b90ba024c115884f00e2214a162c01d095e024c9f088e0856b251441888e5011e0ad448a93010e9e1c340be8860856b2394418807111fa07c4430426792f625844a58481003a12bc047809309a62a943d1875126022b4c03882b51202197c9f584d704cd0ad64bf80711202252c00e84af011e13a4133d38b1069099631188f6849b159c7d040d78d56440c0b0842f14090356308945d09f5026e29380688133026404d80d501ae2082015c2f91549006600c802a843f4a2412940338066087a015c02b212e093212bc68d05aa1d0427b937f17c9087e291821f03e509360f4923283e713042e041c1809a3a1404241bf84ce29820c9c2b11549051666b858d1772317c3ae8a58812f0db404b83728273065c1e74127a8c21bec69f41218822252204ac5bd0b19012e02586ce80eb197c4b3404b88da3ee42ce915e803b0ad42c6801d096a2a948db82b50b1a007425c8499232e0d5c2c285e5096a012c14c8a31163e2cb459581251d461a1c24085071b49012e15a858d003a12d48db8abc803b007408f81210b1a0ad48db804b157a2a5c55d8ab709b2191c34385748097012c14c81f11d462c7c39b84810e861e3c3c88eb70bde135c18c93191665012e09d8aa3154a5084201815a803b04840e082b50b1a007409d8f2522e639247b3401d8242163415a91b7152e04947588139003a465c764804b236e2b0415a858d02422a5c0928145157e2aec1ac836706d6530477a8ee71562096c0c983311dba1d5c9158fcb05e500768db804b056a16340908a97024a051455f801d156e)))) (q (q (q (ReplayFast.packedGroup 6 0x134039419585da0d040ca40b9935a2ca40208595041e453425781ef037a27dc1f48abb162204ec05c41ef9652149c02083e903de083c5888b2913ee085409d8aba842b01041f484731e91083e0208595165206f4107801d13ee19e455d8b1102760fa42398f6a841f0bbc0dec5d10c8a2ca40208b1f039a06f456841ef8cbe3e1417688bd068226042d1856705c105be7c28df90b45050679c906482034f04657409b8fd21ce405a4041965205bc551814101360404020800503aa0e9480381cd15750406551816f008200140ea8101041e08543a087f30ce207bc58f4215a6fe38ea107c6090fd21ce49038ad081372ca404d8141154604f46a0820f19f6174c10a8c4b288e07bc98a42158ba611f46298c351a96163c10a886f200d083e6a08c7f1a4233ec0fbc5d3262507be2598b108203535408041af8c72251c2bb8665067a180c3538d8706590506594816f164d026e594816f01362c9a074cd8d0dad026e594814101362a8c0f7816f00820a3c03481f70b0e051c6258dc71d7e0eb493882f1042606bc07441f79f12175400281d5239e07dc30f849c83ef00140ea85d50cde1fa4395823d041237dc9e28e3881372ca40a0809b16fe07dc7c48b670ba608520fbc1471896163c0fb8b8081372ca40a0816f013507be0b78aa300d207bc0028b2683df07bc0fac5d30baa2d9a0f7c9a515a105065948aa302de2ca40f78b27028207d410741419896163c0a08b22841f103455d41f5917a0d045da858122ae4aac1b841ef964e2c842e88c110e3d07ae1a08f8505da16740cac65f0d4a00bc40382e082df2c4418d8aa302de16142e885d319f505be32384c52582161c00e91970b0a065413f8f8916422c8c32c81ef15760a647ae81d502de3e8c0f5416f898a465c59185851642141c960858715a21a2475684cf0dd2047c0b741ef898a007457291970cbe114c56889ad163e386c1ab41b3824a3ab20cac4c52582161c00e91970b0a06cc0ca8a8a8367191c26292c10b0e00748cb858516422c8c57287bd1ea607540d9828d03d7173459241b3898a4b042c3864715a21a24774419596422c8c3198ae4826b1754a2740ed864a2cea05ecf85026a0dbc18c8373017a007425781eb20fe03b40ca858c81db4b1c00b854d0b123f24076823a826b02f400e84af0cfa18d47c281eb20fe04d41b683190b1a06542c485910476126429e80ed082603a20cacac116822c5c596813b10c6137c31884aa826b07ac00e867d026a02f40ca8635051241fc1458109000e0bcc83f848f08e63914453419583d619f431a801d0a7e13140c74135803a03dc262808881d3264c85240bd9f8e02f407880e9032a06a2074c0bd03d63e140f783db1f8e33441b683df048e0dd205ec1eb1f0a07bc1ed81b31f8e007483f822f06b23a4c05e828903ea45cc30381350812428a05ece1901d200e400b906904b20a1c39a9229017a0fa40fac473214507be00e8249214506ce0d981eb1f0a0f6c6688fc706d23d5456041b39c3207ac7c283db002e08bc1ac906915822c5c526813b06663d3a076c5ff1b2609f45668e4a80ff005c834825920d238640768287253601fa0bfc49925f602aa0b3c345051600646818ecd0b82170c31a83f8825f16842d2853b084d039e4698b510d6502d65529479032502a6332866706da09fc32f80a9016a04f40738aa516562af45968b450b1e102c59740e781ce199c33283db01520dbc1b686670cca197c05a813d0dde04bc0b38c4b1b8e3afc122838682cf199c37786490c6a19bc3f887af02ce0014122853b02fe12bc281417f89ae1a9c3328635100607cc8b98e4682cf14fc29e92db092a123c03d858c825f23b42d08f55186a0ba461540e781520db426b86a704e20a4205acb271662136458d40a98cbe059c5568667158a0dbc1b6866507b602a4549864901ce04bc593817f27022ce424080fd1e3602d451b8e9111f205a48ab869908d2058456d8e9d233905fe32f8aad0cce2b1424086870c6a1cdc32d850b1cb62d0a0b3c6670c92199432f836f06da0f6c05480e709422af4552836f06da199433383db0152192432f80e7027a12845958a8d163e1a1c3218005160e07540b3412f8cbe199459f8b2d05d22c8a073cb110d0e2c6c321813d162a2a245508ab90be606cc58140a98cca02a409e812f02fe039c69a417f8cca2c5c324863903de161c33780050fd2075412e87391542481c567412f815204bc2508b1e825f02a409e866505d204bc0738d58825f02a41748aa50cca192431c812f03de2cb2097c587000a075412e824515a6481c46987370446468c3b48ee28153197c3328b3f01ce0a2407e8667015204bc0bf824522e6265c85f9157057a420c8268f8f05fa2ffa0f7c0170cca18d429e81f5074604d434c81ee83eb455c28681efa15a153c84a40e78cbe199447685a101ce42b41d1915682ff197c33286350a863b0429f412f8c723d2c18840e78cbe199447685a1215a1a6409a40a9a7fa022a049cd91077902462e980e724a60e642c3812f1ef641da047cbc5148602a45a7408d82fe024c3f4808d0c12193c44c408d81261fa40fa817f011e2214328866f0b0e163c3fa851b0122371c1858433116a083c442809301220234047880b03ea4d2c2ee88d510f10246046817f041e221404987e90ca219bc2c787f50b26) (ReplayFast.packedGroup 6 0x3f1c47a8537119d026e0028008801b0024002866b001a026c17a8372813700240358085001a092c04d858718961b6c1d28dd0813704bc042806b0012078404d949105cd026e073812f03aa003404d8029025e00341318a230cda1fa43f787f10e721afc3d780b504822f549038e4281cf002403581e123f600a4097800d095e088c28a863b0c820ab408884970762278204dd279013619ca042c029001a19ac6bb82f506dd00a6004806b0cd618dc31a8665000a00a41458109010a14f42d280e7095e088c2e081671e5207e40988211084d04c6257819281cf0034097802901ce04c40a041f988ce0e8c7718e468327276424b41418cd60bd47e24131801a04bc01480e7001219ac3328635010a14f42d2842305ea33442ed84911e79039e8288032810b00241d8800900d6001429d8029051604242478085070e088a042c6651ba20034181402980d60024014824f000a0f5431a80290d3617046258223146a002431a80290d3617046258223025e00140ea864901cd00a6004806b025e1994002857723e207841748085001a022c01a85bb0cd600a4137853b05ea0ccc098880319ce025c0618154810b002431a80050cd60034097857723e208c42df8031087e0bd406888cc80530024035812f0c6a1994002857723e208c42df820903aa0ba429e8395226610fc29980d10632123c014808502162bcc13284b3126104be006866b067a02a4004833d27d635dc4ad917706e20674189810900090036004812f001a21aa097c06b001237e428a800500ee075413687f10f5e1fa439c88bd09ae0d04333866b0b0235dc8bb821105d60dc49538297048a0e1c771853d227604bc25784fd032501ae0358009000a3aec8e78df70f4e2db411e406b80d60b3c0fc88ae80d70504004806b0cca3e0c8e78ebb1bed08c634d86670cd602a617a80a88283002403586650c720cf48c48f8307822a0c0ba406b8cce088c32480091f2a4ea44c3830c80670dac054400b8d4a11c43514009806609b43f4800b0d1e00241f480410d0e00540ea87390c861ec42fa92070f0900ce00a81d5001200cc2bd813d0d1e0fa402086870cd6190c4ab88ed04ae17d480382f68067088c6258d110d1e00241f483eb0081002e1a9833d05c6002c332823112b605040ce8313129e0052004c00900d60d4c005c33d05c6002c31c9189128e00544a7814108c5002e35c8d508013002c4c0813d00d619ac004856d0661002e03585a7001600540198805073e399472a80c88067119497d400b801601ac0198603176a04f423784730cd600242d380d3002a09c439387ff095e0cc2019c03306a617dc00a827123fe347a138c06b0cd600240698371068204f463f8331097a0f74196403388e60d4c005806b0b4e0334070860320ae005401992e3065607a2005c27100150cc600a81d518fe0c6c98a41cf8676401a035c5a700d60cc419e82db027a31fc0e780d28663034c332806b027a1a8c2f89447039f312c688832c80d719942d380d30cd60d0445e89811bf2135c198835703360d4403588ff039e369c1a243518b4e0d5c45e8df906823c0c1a84357895210da1a8c0d31b4e135c332866b03360f0c1a2c4c7028e3da4569852d0b190cc645e8bb522e90cb698a84bd1b550cae02f80c8863717d487e82f684df09bc2d286650fbd0c363c990fd16a90c0e33589c883b307645c440479b8a011a17ec37b04a50bae33383510d5a1a920dbd097036d090655084d9154508f66258223262907f60b4862883b3152c175406f83b20902000c00114fa29fc512806f151107ce2418720804b1754114400d85fa144c33482a30c82003488d81d30c750036012800503aa051c0fe94d508e619a417e8513000a00341518641090648dc11e81f303864a044f2830b00a23b3c2438563060507f65b682e0801b0a8c00681fd0ef64f1216cc2d90655074e0f081d2860716dc27790f0847b08f4111909705fa144c33482a30c825354242898c847b08f401242fd804a001417e826d0fd21ce40ea9207028e2d6417042fd804a09b43f487390a2600140ea920705fa19a40f0863b27b6190217ec147212e20a448c891104462b6216cc2a302920ce42154025a9aa2a94a51826d0fe21ebc27d8aa5280209b43f786bf028e00944c08df90bba1e4c30840258a260014334826d0fe21ebc3358025154a528c53e81e109f6135c17e8793126e1f7c6d4863b05b10bf613687f10f5e1fbc35f87eb028e190c06a834b1c7a2a6217cc16d295e150a006c5f10a260a8c1a5800d1f3108a613687e9028e190c3d8831d045109b6304864d0c9e2c5c13682f90c12193c58a426d828e19cc111826d0be23a74795888b095e18243278649000a0f5c0e18af30fbe42f44f281071ca10be600a81470c1218842e881d50a621edc30f8e3684db051c928826d0c1108f611e800485d3078c002423d83aa175403cc14705c1009611780690baa190c03c82e90fd21cac3d885d5004a082400281d504790ba60a385d50c8637bc3044025828e187c4e18025081d0b8624e861f0c56488a162c48f00390236046905e857b02348f742b5811a1b7a148c08d0d610a1e79e858c837f35e40df427da3aa03840a54265954a3c7c569425d8ed617a404842599eb22cfa120c5d902b9085634780b8841f17640ec91a926fd07be33c8e12837b)) (q (ReplayFast.packedGroup 6 0x46d44609105067e006c01883051a9501fe5948683005e01fc5ee8aa5175604d436a86450eca2f5c3d7858509320a844cf407f805e1a0c32380fd00fe039a07ec135195d039e2ea86470f621eac3b0802f0daa329c65489df0b0a044203fc02f088e2b92012c02500fe11f407e864304da1fa4012807f08fa039a07ec22301ab370c136407f804a0d2c347804104da1fc43d7802f00fe3bac5be407f8d1e0104333826d0fe21ebc3f786bf028e175403f8ca7097a035203fc26d0fde1afc0a39106804b09b43f587e90c862ca4341802500fe1a742038b7e80ff09b43f48b290d06009403f87f30c860a8c017869d08fe32a40d18d4c80ff1a74536402584da1fa432182a3004a080c03f80e788fe351203fc0250546080c594826d0fd2190c2a9847f1a490096594802516fa154c5b8402f81ce01fc0178b2704da002459486830fd6160c7628cf881cf01fc0738149005e2c9c0048b290d0609b43f485830f62154c2e48d2481cf039c03f802f164e0024594814701fa0ceca3b40fd805e2c9c0048b2901ef154c63940e7805e2c9c00480f7165100be2c68a2f00fe01c44488499005e2c7c09282a10f561ce48bc8ad0805f01fc0388f8505da28fc5d08aa517920afc594898106822364017824c80ff039c593807f00122ca43258683021203f2088c2a1093104262cb80f081fb00540ea82d50ba62ef48038c1881ef154c5e4407f80122ca4341813d01ce160c61a8bd7002a33ec0ea807e81e30e9424c40e796222c7c073801d095e1012073cabb154607c451740e5827a039400a8baf192e0754321937f23322ec4654407fa6fe1d0403f40e581ca03c40fd80e681e3039c2c382b91c720b6c46f40e7839e04f455340e5903204f43b386830c8601fc58440d38e6e1ce4888876106ba1a52063c64b1c7216a42c780c70c164f6413d8baf1812315440582990e9a0b043f182fe8193191c55640c78c1a183c42a40c5a7362b12061c29b0a5102fe64885e1191902d62ef86e6815326cc6b3409d84365264127409b863e1c62045d4eb28e5021632386ba80ff174c34640758c8e01d203cc2090bbe1dda03ac5d3134a0242035c39112822a6c2278a7c80cb1ec4345868500f22aaa024d0fd062e1aca01dc00320c9006631a8639003100ce00193f680331fdc34d8dca801b174c12e4003a2e6003419e81af1aed000632f8001117e256a000c01d098a50fc019907f0006448400e80011e82006445f865f093209cc70984930a6a250c06140338002197c0068367133100660018001003a00341798f412242034ca1f801903de02aa00cc65f003a38944388489032a1492001c001003a0b1400184c526320d9c83f801d0c024e1405f82fb01a5000e9c28001001a2134237931906ce10ec162907f003a180405f84a6800322fc32f801d001a3c0c00c9385117a4c642fd905106ce0f14001907f08ae226c07b80ff0aca034c2c68e131c4a124c41e8871025a09d40a58253000100668bb88bf0351000e07291fb0005003600686651e06146c6038df90be21a8c19e83670066034400c84570076268c9ab403b8796206c032401980321632019cc071e0610e200cc00d0cca17c43518367067a222c6038f030256135c6fc800900322a945e28ba30ba61a246d691b0803300640198cf48033174c377803b1e920064726403b98f206cc53440198c8e12d400c84ff17fd006625a864700322e4a019cc231a1607c4530401982763622006c009001a00ec024806b11da01d4117800d0076012403588ed00320cf41a0905104f200247478b3f06b22ab45868b3907fe3d740ea8253013a03c41cd921106ee28dc778812500fd0066004836d00ea00cc00c892c80eb079c0c2406b807600342d04049807600342d0803b0092260417a40498bee39242fc85f700760bd445e8197078a199c1b5800d0092079c8ff839f25664b6c10f803500be37ec06440498bf217dc01d82f5117a065c1e2800d11da0dac004825311d23c6c73d403b801a007432f88bf007601c419e93fd069a4fac167814d0d463b34675867901ee220c2c684c51e8205fc0c784931e16011e22c8e308077003401d81eb02dd00ee02385f9117e17dc1e2865f003a0034045892d1d9a33ac07b803b06ce19e498c88830092163412984c51e8205fc71284931cb20002024c5f9117e17dc1e281e7073e4acc10f812d055a01d4064403b803a003401d4047803a00348d383670077083483f400d801a00ec28a82f90cbe0074239848f0dae19e44718e13040100ee00684730a2a002459f85a524a614f403b880523a200a42fb803b141e0024247810b028900ee28a830b035a494a014c04700910036004800d1d3a10bc0148b31001216341f4868f0082031458d4029a34e0d9c21d400d801a03fc07880fd019a00a4507824f21c600ec22d85850b020bd201dc00906ce10ec1d881be80530034068851500520cf45f191cf087e3a5a014c5150052167c98c865f18b620bc9384029801a45dc0048d2f0b1a22f458d8b31155a28dc09281f1276e28f2006d097001a17dc2fc8f291a0604e445f88bd01521a92006c00d1d3a425c42880c70d4e45cc681400d9d3a01842bb80c726363aec5f1400980120214006806b0516026c084816718960d0c93581e303aa0da41b2827f005204bc0cd82230ce61fbc35f86150076) (ReplayFast.packedGroup 6 0x6d60028cb48367001461141af800a2dba0d6c005178906a60028cf4834b001464d41a3800a342a0cdc005146d065e0028a60832b001453a4193800a2e8a0c2c005166105fe0028b4682fb00145c3416f800a2e420b3c005188105960028cbc829b001468e4147800a32420a2c0051a7d05060028d64827b00146264139800a31ba09bc00517fd04c60028bee825f00145ab412d800a2942080c00515b503c60028a7a81d3001458640e7800a2de206ac005163502ee0028b4e816b001454940a9800a290a053c0051559026e0028aec811b0014562406b800a292a032c005296d01260028b42808b00145c685e1172100be00283e117dd005605a80a8801319042358393001d0016321812d002a002471c826d16da00143f481d500c9002600a86430012012413687eb1d7a02ea004c02f001201145638651002a04b40358ebf0cde1fa43f787890d7e2a5458784410bba3a74217844b147101ae1d8812c808b00540178009152a04b400281d501aa051c13681490fd21fbc1058aee801304b400281d5002a190c1d283d71d7a002413687eb0175002609680150012288c046810100d5005609680d5002a190c02281bb03aa0044343809b00da2ae40978ee1154101166258015008a0abc58c40459896190c111867308fe1fa2017c12d014e192c06a80150022136c07480e7008a1d2401740e98022136c28a88d508d6003c2ee932b0b0e03a2053c015014e17542a98a88814f04b400a864b0d060c7405380f0825b04f45b140d5827a09a400a8131025a0354024412d826204b400a83a5000a19cc0ea87e90fe21ce43d78011240e128c5674131825a005425e84b3093200141d281d505c204be2e98b02825b2a7c54c8689002a07dc5504015954a00540ea812d04da1fa439c87eb0c860ac43158ec5160d04b609e8aa51656040455e412b8a3a0c12091c9d90736094a088c49912e24484709410980ea14e2082c001260d008e24086f12016202c0b0879b0046281207ec7cf002103de32387f881cf312c99540e5a73a35c206bd11b054603f205dc0bb0021032e2de8894818f158c2138498815712642d188e3015502e6651864b0d062ea4321831d0ed6051c2f98c028143359424f8d6081370b0c8d080d681173ea47b884c91f4901fe0f3828f1b1e2f1c0c589d312be12d42ad4049811612642cb8049098612f44cf840d139d012624c808b013601242cb8e3903aa19cc3f487f10e721ebc03f90fd0d66481c1bf8bf280ff140c55240498092022c24c84c3097a267c03f89ce809311cc04d81d50cd612640248b4b0b2e4c5417a8dae81370014045408d9566113c53f408b827a022c24c80e71879022e072808b027a126400a81d5011a12f461e81c5200d023600a81d5001204f404690fd188d0236341801503aa04f43218e2b0fd20c6c3d8408b954a126425e813d00122fa45528bf1002101d61d783b719c1019e2c88498808312fc24c402fa9aa1262012c5dd0bc60962008c011005e2b92008caa300222c7c323802500ce010404585030f5611fc5688b21164a1a2403a8b04811712c458840678c8e1a0c09a8067011a022c04d408d81ee320a045c5d30b920a6c18f81370d7a0754045808d0f9a3402046c5871b8e494c6aa408b805e353c13680c724a1019e03385d318ca29e414d831f01161af40ea8d21105633f2033c6470d06019a012c6470ba2009410a80b9190a019e04d8ad0804b174432380250d061a3c042809b17ee08a464140258ba22ca40208595027a320c39780250cce30e2012c5d10d122234050871880232c7c0178ae50196004402083e901722ca4012802f00ce151c04685a328b1023608280cb15460424323847f164a04140088b290082032c05c802500ce2a8c084873926fe07542c8802f03763e240fa87da80cf2c8c590802f07e500465178105005e2a8c57282990cae0c949d9934309f2206427a88c105ba1af409481230ec61d7c2728067036a1d1c8888eb9269602342f3801082131d843d5835f06320c945948165263104160128aba8197032c0178583004a38e49fa8d55187232bc6a385c90d76010475784b11a4d032e012802f01962eac6578c0501ca0406084840c8197032c55d8b270b060c9434181050e31032e02080cb186630e4073c4bd0fb1032e0208b29005e040414c80e701ca353c2e885950fb609fc1418b8318a63e8c0658b3e82032f7455286510b2e1c7433740e780822c9c03fc5970819009651781cd16521a0c0178025054601fc551864701ce32bc4948b5f02020c641a38349022232b474f820314c64414654801b00621a74182880b264e32aa088c647005e17242f08a570caa3272080c2a3005e1564187812b195a082465485c90bc214246f340e781ce2c7a07ec1d30455039e5518647004a073403f8b290d0600bc15180e701fa080c088831906520c9c188830f02c20824095896d1aaa17242f0847f1bce1094080880b0c42143c288812902460a1427082bc82570a8c187821d0622066488d8663034a0b9425b882b1f324b7408d8bfc82231a0c1af87190ebe172488893b881fb1a0c07e83630ec207d43d840fd805e3e22073ca8b0c8e2ca434182a301ce2c842e88b53067e1c643df870f06320c441878161041205f411a8a0a81cf446c5948683054600bc2ac8e9f04420c641a3834906c2))) (q (q (ReplayFast.packedGroup 6 0x124104937d02c207bc3168204800f01b404282a31d3e001c0b58009021a016c04e400980da001c4be8221010a4e740b5855905463a7c9b0802d00120b44149910522ca02e2004c06d000e25f41108085273a444c053800924d20a1a004c06d000e05ac0ea808505461564016800505be07ec004851b0b4223b46d8815c800f01b400380af0455001e036808500ae0a8c74f8221273a026404e811b022604ac13b8006813b0a8c74f8221273a4d8404c8335000e4414095405780da0214110939d0132015c00d80310166034413c4057854608842ac82d100120cd402b80e4810b00b40368221010a0aac0518313013a08ac0668174813b18f4154816b12fa027414980b9819a162c0f440a38442021431e85c108d6519c6c980a3045649b44be408584420b343fb8315019e51940f2406d82fe00b4002804903d607c403682a30bc2142432287dd0ff21ec40b187c522221d841048241061e195418c835f15c501b601681eb0446029a016c023005a191c341806d0092019404287b10ff20a8c06b880b0f7e3e2c106406d84ce0f5c03682f1002213bc0f78473214100b605382b1009217240f880f102ca191c77980850d1a1f1415180d7041a00b41048360810b029c3238085017204f414c8145056201240f8847f0fba1dac157939b10161e2c0ea81a5002207fc24084350a0a20b42a1817b04590ac6323837f029a46645d880108173029c32386830ed646641bf86470d061ec4405804901720042157d27702790216078806b010a04b20d8c4931e16011c0d88ff0855b3e7c87b84c921d50a966eb8f0b04d23bf20c6c85b13a6062c40a818c8543389c2648e2e841f117443d86830c4e083c5f640158e2a0054860420f8716083c5c7429b83560a5e7f78fe309923de214ac99f054a26ec0ae42818712200a13dc311099e08ba048c6a10bf6243a01fc7dd01221e2c0ea844b1da200fa0ddc51500124dcc0dd41db8cce278a05cc0b91592076a05ccac9017109e621f882084e709348a040179f92005c2aa8fbe83271a1c0c942718d0a120413884350ed62fec2e784d902cd09c60d9865d0dd108160d4814d01ea402a0d2c14d01ea06949a581b283ff1a1c09387cb0902051457181dba83a07820ecc1ef028a049c28040b18162426a0ebce9d0091065e2ff83010da1055e2f1817e8027078407381450026074a07fc1ad024a065a07ac5e10299030e7ed8ff104d237d2058d0a109923e3203fc5e500fd01ee07f8b64804303b44b1848b01aa01ec076840107560ecc20980b1073200440028479211e07ec010815700920c1400285871cae03a409384810d0e03d432281d903f6001432280c303ae25f408041d9804602ec41280a882af03a43438645288101ee05885870732118403d86691bc2012400880e9089210d43c391a3030a440c06a407b88be01ec0088461092602c42c691350b0e11942bf80e301d207fc40f851f0b8e012421a82f502ad01ee89a858d01c207640a782f500f50766076841312c5075e07480b5014e20e40cd4159849a235a058c0b1041a019c05883b111d903b61d884728163161c05880d301da162434f8ac081db034c2c3847307622cd49608b2b0e362cec2f285e30a2e2c52069c4c508e502c623984f30b0e105c20983b1258203b42c48b410b120074069860d15d60c94058906d261d034e2c485872582007415c82111ba60d5446e80d315d64d2c40586830d522f0a069c6570ba21624322829903b20c948d793d101a60b0486290b91c3e075c0ed82811d46056474c41d9803a32cc28b8ae281db161c960801d057208446e9835515d2237415c8205166a161c07681d882af427470881571f824a147a341ef83de050426c814480df06b40d7814d0d0601ba137c3bf093109b61f7849884d30fd424c426587e21262131c39d093109761f6849884b30fec24c425789721262127c3c7093109362588498830714541c640a38146060a0f9c3af03e5092e29083968327191450a40c9886a13a414a4023826200440118aa4804b01240988aa5004a0042062c587000a031402480b526b6029a062c0050c8a16842c380b50402082c06281010d12146c8f290770f1a1774381819a818b07dc2d0824b02fe1a0c10080c5041607dc0a48101014e481c3a0868901921a32011c0a90046064c15f81c48047008c0248025a7c606b2011c221004a008c0e2424b8be2199496941038c8e023c6bf402b8c8e1ec440587611de61f1401581b5054646ac4ce862f0c4a075408180490482050466993c684831b747c38f308453065c66982a3278e399c74f81f1063208a211ec595093108d633182490cf508c67df86791fb908be5198aa713621d7456a410b82161262062c20b018a029a09bc29b053204da115cf37051908a638c81a48447023404d808502fd0876080875d0335086e046817f020211ec06a40ef81de01ca002c0051671028600280a0819300140644025800a0092062c005018902fe00280be842b001479d408f800a023a093c005024d00ae002802a832300140c84117800a045a106c005167d082e00288e88407001478d4201800a34ba0fdc0051d1d07e6002898283ef00144c741f5800a0f420f8c00527ad07be00293ae83d700146b641e3800a25e20f0c005185d074e0028c78839f001469841c5800a2f420dfc00518b1) (ReplayFast.packedGroup 6 0x1c0fd800d02020014322800303f21a34060817e801b0024001800715c604b40b281bf057e06d2005c0690013000c004800d0022002c10a81ce8017005c007801100160504139816901e1002e00b800f00220024005801302ce0cbc2b88194802709341a78049049a05649f085dd0025005e0078011001a002c56981d3028e09340ac93e10bba02fc009c42f0101003e004800b001e0f5c0fd800d17ce0062007c011001a0024005804900ca003c01194d5000a142409b8647009207bc0fc87b1002e202c21a80a111460762007c04903de07e401286470d1a1fe400b8751234610d42668012801b00bc006800b0a36003c21789210bba008c3238009024e00dc01581450066004201bc07103f6174ca6a81a902b20532017c06503e201240068023001200bc32381270bc200ae01586fc805f191c3fc91a3028a053400881ef104500361008009024e002c006864717ce144c01783d7016e11cc081402f954a04c40e284df009200bc56180370b0e49ca006c0e9007605fc00686830f62202c0c2819b007e03549798048801b02ec073817d02de04bc28b8683001a011201dc005041600ec8e587d300de079c1058a710406031473d921f202100ee074819b01aa05fc0c280b50a2e1a0c30682428013002c334803b00120b6201dc03b002207ec5f381f901aa061425d88b08077002ca6a8473002207bc277843c806f07140988159154900ce0f786b48033086c0c24017829a06a40d181b308f604e2005c00b0006005c00c83b10a3200ec0198dd311ba00dc28a90970dae3a74837841d120603741094037800600ec0198dd311ba083411b81f5006e00ec019800b01b207ca01dc00b0006005c00c83b1041a00ec0fa8051106e0ec401d80490a1601940f883bb046e161c2ab803d0f810146001800b00320ec401d81f50bfe083411b8037806e004201ed395004500ee0c186d6806700cc0058017000617fc28a906f00322f8c1d88519036e18ec42f86d1032e091412588cd22e60bd449783708067002c0018017004600641d885190076145484b8dcb20de00440198903043a0552019c0170016000c00c803b17c6018412280330762124406383c906e648b41b8403b800607d400881ef09de43e201bc065007900ce1d8820d0a8a1b5c21480370bfe041c9729037005707bc00840198b4a1cc40154017802e000c00580190762161c36b81f50bfe01e42a2401780160064001820d006600ec2ee81f50a2a2f8c03081831d3a01dc8e781c3087e038c112814922e60bd400b403b8032002c001803b0bfe2f8c8e780330306014494090df2549014600c800310be002c2ff8be31c060f048e785150762241c02890df095a27a41d388dd02920384063815101d202940aa403b8032080400583b1000600ec76181b900d6083201dc003001600ec03cc20d0006473c100806b846e004401ec049088607bc27790ed1b821bf421a814c8077473c74e801103de13bc10990f88067006400583b100061b5c2ff81f5006615148e7803b20f64af49318445007a03a201dc03b088a03a401e8cbb21f500ee07180d101c21dec83180371976358c01e8ea1046606ba01bd2a7085100ce1d886d703ea17fc09f91cf260a118487d40198006002c2d28019005615848e885408033473c1f180188057083403385a502ae0644873803721b5006610680670b4a11cc0c890da8017000c0bf820d11da2f9c00286830ba213b2001c0d5030a000c2c6800b015207f4008400b8b1a00640c284b50c8e002a00cc003013206b407f8eac80171f0c0084003801604040748019013200ac001803b067a050c95e80f3014e02d40cd82030c8e00cc11f820909e24bd2019d08f1b0100ae053801900d20a3c32380b50136080c09a86851afa02dc024401984fe00ec0fb400b803204040248099014e191c015803b051201ac005820d1aa218e403c89468017047c0cd8009006600ec145833d01f2000c332809125a6002c5cd908f033a0c4c123882680d700ac0248009014e1a1404c9277011900ae053864700921a1404c80af0056028c114402b814e1a1404c809d014e191c04c86850d1a1d0403587fb0f423a8c0d98011086a440c01540af809202bc05386470d0a02643fd868d0f1a1d9c3a080e901660784571937f002207541b1843504fe4dbc71440b3814e026434286470ff603a434687410ece1e8407e81e3036a06540b3835f06c604a414f832106460a14008864704e2208c287851109ce0af2057c0e90147026402493c504124f1c0b0861b0021027693b81e080d73a8c0354019802204040538c53041a191c00c868701320a340ea81930d1a00143a081ba8133174c07440718ba6068a036c4f1001613ba02bc01d0576167402b801d0cf201b403882c5094e42f40008111002223347a580b0810b37fc79781531da501c600e848f003a19e4330859d00ae129c1b790bd0abe15ac00884870ad20c2405888c50fc901b600e867900da033422d406d81a2167402b801d0cf2198403682cf00e24b9416284a7217a095400882a9023202c2036c59d00ae007433c8661091e034406684a7131242f48b889a3130200c497281790162004202bc01d0cf2107a016c1ab0b5d00260a4800926fa01c4254801101ae3dfc0f580490412058430d820480133dfc0088071067208640a481ed03ea)) (q (ReplayFast.packedGroup 6 0x2b2009c003003a13142398003003a1314011800300260074248867d098a095408a88fb0b19004e001801d092200447c284c501c2053c01183a908da003647d80090025002e302857f005200340058b1702763dac7a1860d1ed9008e011801921a1008e7ea802184b209747114019a1b609b47184015855a005400c8259054237a200cd0cb09923e4a00ace2f04b2433a009d0cf21ee0964717400f9c5e433c13690d8801b284c51084df162d0026004948114310026274800880172c5c61f84df1891002626d89f8800b000c00e863f000600142c2801d0356002433f86370cc6002c009841b0b1a23cc946814f2566033493682fc8017000c004867f0cc60044002858500060074147914d031a079c00590008013000c00280090736161400e800d143601cc0998f20801b000c0028009084200740d5858500220a3c7dd800b80062da400e895f112e1914001801d0f9e0df2004c003001200740d580050b0a0044343800b091a003c147800d018e08440b8858d178e257c44b83e706fa12d43228b92801b000c0048675000a1abc006811501060384a1e400d800600142c2800b091a003c5b4801d0cea047c00481ab0d5e004434388031bf601fc4cf81891339002e0018009003a06ac00286af004e002c98280e10031002e0018009003a06ac0638211003100260018675003a06ac00285850b0e004434383990916125420d8415001e47745b480090c821414005819924ce09ea005c003003a0a3c2de80cb0312400a004c003003a06ac0064005800600740d5800506f2005c00486750016122c24a94af0a6a1904006c1150129002e40183e3018e23242b782f88013000c002801d035619fc31b86350cc60be4004849724aa16ba004c003000a19fc31a82f90cc618e48a6801706f200740d5807d0b5e053c92d819f0dc6037c06680e1004221a41bd860704c100160018009001600740d580111006005424b8005227645c402580e10242441404185bd00190056001848d003a0024401801108e6168c46480c7227645c4025856901c2043c0ba829a800b000c0048803001600740d58011092e11cc063828f0736022406680d1220a13c421f800d1f76257c12b809f0009003600181e7003a06ac0c4808a8013000c0068009022a18f4005801d092a122c0d5858700221a1ca5782ef0b7a4e6400a400980061254245800d0cea0e242b98053001600740d5858708e60254001801d10e212540d580110d0e0664933928b0622002400ac295045d003600585870006389433f8639003a198c3308635229a21c41cc8b6908e600340298c8719ca033c066885f28ce16fc0ba825f041e0052006c003003a19fc331928d0059002e0058003003a06ac0098483091a00348b880e101b600660418094801b11cc06d80c68017122c712800d03d2000c00c848b001a002c00e81ab038216ba00cc48b001f000c009801d0e4600642c280ed295e003c1778a490a6a01d43204019800600741778003001a004c011858d0032045400883990cc619ec32085870a0a08ec343871b099d0066001801d0356125400c85bc8047000c0068013003a1c8c24a865f25820bbc0e881cd03d23a5413a80231b2a22841e540238006197c13a88070b460eac670803503b60bac2dc8177023a1a8a00cd151230e03ba009c003092e00740098e87002e3c7410f81dd04a5005e001858508e5004e24b8013002e006400185850ff90066001867f0cc2232400c40218006453400e8fcf0396085c1269092802f000c0098497001a005c010800f0cea071c46740218006125c2c2842d0cea232a00bc00307362764464858500e5004e0018497002619ec3308017024610b200bc8c90215004e0018013092e003400b86350cc2150c00c91430379006606380dd07c5005e00984971192031c00b8569040d005e24b800d0c7a233a009c003092e1abc00b921107360344009401780061abc0068e95092e0074129826b22262564009c0c701ba4c12006c003003a007c00686af0766125c027805b00aa094c128826b0bda256498280c6801b000c00f801d0026125c027805b00aa0034129825122e209ac95a401388e6000c02f805904a2094c1358053092a004400d801d001e004c936895924d205d427888270032005c51c401980064c646ca88eb060e157200bca3109b643c41268a2c8027014c2d5800f800619ec330810a801b017423980c68017000c1dc8871251a198c14082cb0cfd0026001931900b2209c0048257000b00145184009800613bc00e8ae3000e010404f8ff309b629aa003cad3154a29941ad8d32800b13647f94003801a0024002800300165354363820d0d1e001c2f18116801b002426383d308e606ac7f640038006002404d4003802208040078587000600140068647038a06b409880c9009202dc36b808f004235fa006c013001a0a0c00780030d0e00140a680f104860a9c4124013801a003c2c3868705061a4400285dd0bc2012492987a500c1003e00680030d0e0024002800f038a06b409884e905060324024808f016e3ba46bd8d83020647b4459400f801a035400181ef09021a1c32387dd0d7e03dc8d18bfb0dee10bc00180050bba3a74024882301e90036001800501ce02ec0d7816f0902191c27486550dfa2fec89485dd085e075a005c00302fd001600480030016) (q (ReplayFast.packedGroup 5 0x114055804705a61b6a022c0210056009ca1f8ff0805b00840158473002e047c021858d004e00cc20c8871005a395c0c781b10342052a021c021004e00cc36b9253212e0422014c0290041006601080c7004e006201dc06d00750086002802b0041008e2488004804311cc011400b89b213a40054017800a124400b40198086008400c40439c42434413490c8800708d400140018002286a020c8bf000500fe7278002807b4e14001403ba632000a01cd197000500de33d8002806b19dc00140338cc6000a017c661000500ae26280028053000417740278cf2000a00bc003002e000c0138f0b004619e400240278052009c772802b1df209644198dd6805700a4013802b1dc900b600091d504fa1634a3e88fa805700044ac91d48053161c77e82a504ca097478484191df1009e0138ef904b225246eb4027870a1834786402580022b8a011c00103563f0a005c00114ee32dc005858d1666008c09285030d8239b478987ab0f5a1ea412d81870e121ce437c81811d4e0a7c15b82b3053a45e4031815f02b603ac01c8337047218bc31887570eaa1d64900871305221bfc36982b5121a077c131826f070605cc21880428047008c501824d1431008e12b80411a65004e00081aa8017002c0098aae801700040018aa5004e06ac00591971382197c28186c10f560c6435185f1155611fc2398d968017000c552899f001613140128023096a2a82011c6451b322e4c54f400b954a27040058aa11552000c727824f0045009e0008a9a804b000c2c28aa6804708c47f0401380061a3c552802300260074341847300162a8426f824d02b245ac27d85dd07c20c643d7802727462d2c3fd80251b7636f422886790125009e15f8a988047000c000801d004619842cc8473154a144c55084df049a235c2ee81ab211215f47e18fef0d9e0bbc164838e804b2a942398aa1049a0722011c01d000217d45528473035627046cb9352803b000c00bc4c50009004e3298655162d003e23684f08017019c5544001800600742478003003a00040058de30cf2025a005c0030022000402b801d0cf2131400584ef001e129c85e83e507c6038401881750161003e00180d30039002e001801d098a000402b86791c9e168c00b84a68003000c00e84c50002021c04480cd1192004400d81750d0e05b4a1f88330492013425782530a8a2da42f2800b1d5e274a005c1a7202208f45194001800600747c280010c6a197c33b80bd0022124429e8cd109de079c2c680851c2e062c26d89d28003000c33e801d098a3e14243801100260dac03d917319c61bbc082800112d6008c005800e804742f48b880150062) (ReplayFast.packedGroup 4 0x2001401c80e1001245c4001800726ce00a2004c00b000203340028039011100060048019000a00bc01b8039000e000c247800d002e01340b68001001e190428f851b044e006c043400f803a000a006c00500722524008800f000a00e485e8019005e00dc24780090046004c00f8015007a0664006401f800a00e400c8009005e00dc2478017217a00449e9846f006213c40ba8014803b0a8c0144005803e0074002802101f611d2010c01d003e0f94002801300423f6c132825d1fda10647ea4021802600647f8401f803a00140688088800b00640018011003a001400f800b040e244c85e91d11e820f94155801501c205d2005c01d002600640618009803a11ca003c0190c6e121c01b400380060074239801100260084013800b0012001c012402789de3fba010c013002213bc2398fef0016136c0048c7b17a61d74535401980320012001c0030051007e01a80208033009c010401788520062001c0050042009c016802b0022005ca1f80030112021c06680d10036007c0ba84f1088a0a5a00bc021091e00ac2c680330086006401f804522e2095416b82c7007601044788016808b17ec236803c808700ac239402d8086179401584af002200b411e8b09162a1f0c595402d804200b40158473002e010c2c680270066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30888 : (runProg 6 (evenMask 217) (s30888,get4 s30888 0) p30888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h30 h40 h56 h64 h76 h84 h90 h106 h107 h110 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u106 Z2380 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2386 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2391 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2393 106) 110) 126)
  have good : Claims4 f s30888 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R Z7512 u28 28),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R (R Z4874 u76 76) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1845,Z5431,Z1845,Z1845⟩,⟨(R Z2873 u120 120),(R Z6808 u28 28),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7737 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R u56 Z1191 56),(R (R Z5059 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2095 57),(R Z5562 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3123 u122 122) u128 128),(R Z6972 u28 28),(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4343 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1470 u30 30),(R (R Z5137 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R Z5730 u102 102) u109 109),(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3445,Z7155,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4672 u112 112),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1678 1),(R Z5287 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2663,(R Z6083 u40 40),Z2663,Z2663⟩,⟨Z3663,(R Z7322 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z7591 u28 28),(R u65 Z24 65)⟩,⟨Z1058,(R Z4897 u76 76),Z1058,Z1058⟩,⟨Z1863,(R Z5460 u102 102),Z1863,Z1863⟩,⟨(R u57 Z2939 57),(R Z6858 u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z262,(R (R (R Z4162 u20 20) u84 84) u112 112),(R (R Z7760 u28 28) u40 40),Z262⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,(R Z5620 u107 107),Z2204,Z2204⟩,⟨(R (R Z3258 u125 125) u128 128),Z7036,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z443,(R Z4434 u107 107),Z443,Z443⟩,⟨Z1558,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1558,Z1558⟩,⟨(R u121 Z2550 121),(R (R Z5790 u107 107) u109 109),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3519,(R Z7196 u16 16),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,(R (R Z5332 u90 90) u109 109),Z1724,Z1724⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6409 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3739,Z7393,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4049 u20 20) u78 78) u84 84),Z7627,(R u1 Z40 1)⟩,⟨(R Z1101 u30 30),(R (R Z4947 u78 78) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z1921 u102 102) u109 109),(R Z5492 u112 112),(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6890,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4220 u107 107),(R Z7790 u40 40),(R u7 Z309 7)⟩,⟨(R Z1363 u28 28),(R (R Z5097 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2261,(R Z5657 u102 102),Z2261,Z2261⟩,⟨Z3337,(R Z7073 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z517,(R Z4548 u102 102),Z517,Z517⟩,⟨Z1586,(R (R Z5186 u20 20) u84 84),Z1586,Z1586⟩,⟨(R Z2610 u122 122),(R (R Z5817 u109 109) u112 112),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3570,Z7242,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4787 u76 76) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1768,(R (R Z5367 u90 90) u102 102),Z1768,Z1768⟩,⟨(R (R Z2767 u118 118) u125 125),Z6705,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3786,(R (R Z7447 u16 16) u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4091 u78 78) u109 109),Z7683,Z88⟩,⟨(R u7 Z1143 7),(R (R Z5010 u78 78) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),Z5531,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3046 121),(R Z6912 u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4279 u90 90) u107 107),Z7828,(R u71 Z331 71)⟩,⟨Z1388,(R (R (R Z5116 u20 20) u84 84) u102 102),Z1388,Z1388⟩,⟨Z2408,(R Z5691 u112 112),Z2408,Z2408⟩,⟨Z3388,Z7112,Z3388,Z3388⟩⟩,⟨⟨Z599,(R (R Z4623 u109 109) u112 112),Z599,Z599⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5247 u102 102),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2643,(R Z5848 u112 112),Z2643,Z2643⟩,⟨Z3615,Z7276,Z3615,Z3615⟩⟩,⟨⟨Z897,(R (R Z4840 u76 76) u107 107),Z897,Z897⟩,⟨Z1814,(R (R Z5397 u90 90) u112 112),Z1814,Z1814⟩,⟨(R u56 Z2827 56),Z6758,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3837,(R Z7472 u16 16),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R Z7529 u28 28),(R u1 Z12 1)⟩,⟨Z1023,(R (R Z4878 u76 76) u109 109),Z1023,Z1023⟩,⟨Z1849,Z5437,Z1849,Z1849⟩,⟨Z2877,Z6833,Z2877,Z2877⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4135 u20 20) u84 84),(R Z7741 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1210,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1210,Z1210⟩,⟨(R u106 Z2164 106),Z5576,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6990,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4352,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1485,(R (R (R Z5142 u20 20) u84 84) u102 102),Z1485,Z1485⟩,⟨(R u57 Z2512 57),(R (R Z5734 u102 102) u112 112),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3452,(R Z7163 u40 40),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z720 7),Z4688,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5301,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2667 56),(R Z6215 u40 40),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3672,Z7347,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4008 u76 76) u102 102),(R Z7595 u28 28),(R u65 Z28 65)⟩,⟨Z1073,(R (R (R Z4906 u20 20) u78 78) u84 84),Z1073,Z1073⟩,⟨Z1867,(R (R Z5474 u107 107) u112 112),Z1867,Z1867⟩,⟨(R u57 Z2943 57),Z6871,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z267,(R (R Z4170 u20 20) u84 84),(R Z7764 u28 28),Z267⟩,⟨(R u121 Z1279 121),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,(R Z5626 u109 109),Z2210,Z2210⟩,⟨(R Z3263 u125 125),(R Z7043 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z457,(R Z4440 u109 109),Z457,Z457⟩,⟨Z1563,(R (R (R Z5171 u20 20) u84 84) u109 109),Z1563,Z1563⟩,⟨Z2564,(R (R Z5795 u107 107) u109 109),Z2564,Z2564⟩,⟨Z3527,(R Z7200 u16 16),Z3527,Z3527⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R (R Z4757 u20 20) u76 76) u84 84) u102 102),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨(R Z1737 u42 42),(R (R Z5343 u90 90) u107 107),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2719,(R Z6545 u28 28),Z2719,Z2719⟩,⟨Z3758,(R Z7408 u16 16),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4056 u78 78),Z7641,(R u1 Z44 1)⟩,⟨Z1114,(R (R Z4958 u78 78) u109 109),Z1114,Z1114⟩,⟨(R (R Z1945 u40 40) u46 46),Z5502,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z3018,Z6894,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z318 71),Z4232,(R Z7798 u40 40),(R u71 Z318 71)⟩,⟨Z1369,(R (R Z5102 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2310,(R Z5662 u102 102),Z2310,Z2310⟩,⟨Z3352,(R Z7078 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4594 u107 107) u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1591,(R Z5194 u90 90),Z1591,Z1591⟩,⟨Z2617,(R (R Z5822 u109 109) u112 112),Z2617,Z2617⟩,⟨Z3579,(R (R Z7252 u28 28) u40 40),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z849 65),(R Z4801 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1776,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1776,Z1776⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6720,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3805,(R (R Z7452 u16 16) u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4100 u78 78),(R Z7695 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5027 u78 78) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),(R Z5536 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),(R Z6932 u16 16),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4306 u90 90),(R Z7834 u40 40),(R u7 Z335 7)⟩,⟨Z1392,(R (R Z5121 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2413,Z5698,Z2413,Z2413⟩,⟨Z3415,(R Z7131 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z609,(R Z4635 u109 109),Z609,Z609⟩,⟨Z1640,(R Z5262 u102 102),Z1640,Z1640⟩,⟨Z2647,Z5855,Z2647,Z2647⟩,⟨Z3620,(R Z7284 u40 40),Z3620,Z3620⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4847 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1818,(R Z5407 u90 90),Z1818,Z1818⟩,⟨Z2836,(R Z6774 u40 40),Z2836,Z2836⟩,⟨Z3859,(R Z7477 u16 16),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R Z7559 u40 40),(R u1 Z16 1)⟩,⟨Z1044,(R (R Z4883 u76 76) u112 112),Z1044,Z1044⟩,⟨Z1854,Z5448,Z1854,Z1854⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6842 u28 28),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4140 u20 20) u84 84),(R (R Z7749 u28 28) u40 40),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5068 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u110 (R u106 Z2175 106) 110),Z5586,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3231,(R Z6998 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z422 65),(R Z4380 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2525 57),(R Z5739 u102 102),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3489,(R Z7178 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z733 71),Z4719,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),Z5312,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2672 56),(R (R Z6309 u16 16) u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3718,Z7364,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4019 u76 76) u109 109),Z7603,(R u65 Z32 65)⟩,⟨Z1077,(R (R (R (R Z4914 u20 20) u78 78) u84 84) u112 112),Z1077,Z1077⟩,⟨Z1873,(R Z5480 u107 107),Z1873,Z1873⟩,⟨(R u57 Z2947 57),(R Z6876 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4184 u20 20) u84 84),(R Z7768 u28 28),(R Z294 u78 78)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5088 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2247,(R Z5632 u112 112),Z2247,Z2247⟩,⟨Z3321,Z7049,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4488 u112 112),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1574,(R (R (R Z5176 u20 20) u84 84) u112 112),Z1574,Z1574⟩,⟨Z2582,(R (R Z5800 u107 107) u112 112),Z2582,Z2582⟩,⟨Z3545,Z7209,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z4762 u20 20) u76 76) u84 84),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨(R u106 Z1752 106),(R (R Z5354 u90 90) u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2741,(R Z6563 u28 28),Z2741,Z2741⟩,⟨Z3763,(R Z7420 u16 16),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4064 u78 78),Z7654,(R u65 Z64 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4989 u78 78),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1977,(R Z5512 u107 107),Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z6898,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4255 u90 90),(R Z7810 u40 40),(R u71 Z322 71)⟩,⟨Z1374,(R (R (R Z5107 u20 20) u84 84) u109 109),Z1374,Z1374⟩,⟨(R Z2319 u46 46),(R Z5678 u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3359,Z7084,Z3359,Z3359⟩⟩,⟨⟨(R Z545 u107 107),(R Z4608 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1598,(R Z5211 u102 102),Z1598,Z1598⟩,⟨Z2629,(R Z5828 u109 109),Z2629,Z2629⟩,⟨Z3596,(R Z7256 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z856 65),(R Z4807 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,(R (R Z5388 u90 90) u107 107),Z1788,Z1788⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6738 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3826,(R Z7461 u16 16),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4114 u78 78),Z7719,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5035 u78 78) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),(R Z5541 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6941 u16 16) u40 40),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4316,(R Z7843 u40 40),(R u71 Z362 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5127 u20 20) u84 84) u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R Z5719 u102 102) u107 107),(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,⟨Z3427,(R Z7135 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z620,(R Z4644 u109 109),Z620,Z620⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5277 u107 107) u109 109),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2655,Z5864,Z2655,Z2655⟩,⟨Z3641,(R Z7293 u16 16),Z3641,Z3641⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z4855 u76 76) u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1826,Z5419,Z1826,Z1826⟩,⟨Z2862,(R Z6786 u16 16),Z2862,Z2862⟩,⟨Z3863,(R (R Z7481 u16 16) u40 40),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3966,Z7582,(R u65 Z20 65)⟩,⟨Z1051,(R (R Z4888 u76 76) u112 112),Z1051,Z1051⟩,⟨Z1859,(R (R Z5456 u102 102) u109 109),Z1859,Z1859⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z6846 u28 28),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7753 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,(R Z5604 u102 102),Z2194,Z2194⟩,⟨Z3254,Z7016,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z430 65),Z4408,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,(R (R (R Z5161 u20 20) u84 84) u107 107),Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z5748 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3501,(R Z7190 u16 16),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4739 u76 76) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,(R Z5326 u90 90),Z1712,Z1712⟩,⟨Z2694,(R Z6335 u16 16),Z2694,Z2694⟩,⟨Z3733,Z7384,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4028 u76 76),(R Z7618 u40 40),(R u1 Z36 1)⟩,⟨Z1088,(R (R (R Z4920 u20 20) u78 78) u84 84),Z1088,Z1088⟩,⟨Z1894,(R Z5486 u109 109),Z1894,Z1894⟩,⟨(R u121 Z2957 121),(R Z6886 u16 16),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4191 u90 90),Z7781,(R u7 Z302 7)⟩,⟨Z1341,(R (R (R Z5093 u20 20) u84 84) u107 107),Z1341,Z1341⟩,⟨Z2251,Z5642,Z2251,Z2251⟩,⟨Z3326,Z7062,Z3326,Z3326⟩⟩,⟨⟨Z500,(R Z4535 u102 102),Z500,Z500⟩,⟨Z1580,(R (R Z5181 u20 20) u84 84),Z1580,Z1580⟩,⟨Z2596,(R Z5809 u107 107),Z2596,Z2596⟩,⟨Z3564,Z7223,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1761 u102 102),(R Z5361 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2758,(R Z6673 u40 40),Z2758,Z2758⟩,⟨Z3780,(R Z7438 u16 16),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4079 u78 78) u102 102),Z7674,(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R Z5000 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z5519,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),Z6903,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4266 u90 90),(R Z7824 u40 40),(R u71 Z327 71)⟩,⟨Z1378,(R (R Z5111 u20 20) u84 84),Z1378,Z1378⟩,⟨Z2402,(R Z5686 u109 109),Z2402,Z2402⟩,⟨Z3382,(R Z7097 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z561,(R Z4617 u107 107),Z561,Z561⟩,⟨Z1606,(R Z5224 u102 102),Z1606,Z1606⟩,⟨Z2635,(R Z5838 u112 112),Z2635,Z2635⟩,⟨Z3610,(R Z7267 u40 40),Z3610,Z3610⟩⟩,⟨⟨Z882,(R Z4822 u76 76),Z882,Z882⟩,⟨Z1792,(R (R Z5392 u90 90) u109 109),Z1792,Z1792⟩,⟨(R u62 Z2790 62),Z6744,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3830,(R Z7468 u16 16),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4123 u20 20) u84 84),(R Z7723 u40 40),Z163⟩,⟨(R u71 Z1172 71),(R Z5053 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z5557 u107 107),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨Z3117,Z6955,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z366 71),(R Z4336 u107 107),(R Z7847 u40 40),(R u71 Z366 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5132 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2453 u107 107) u109 109),(R (R (R Z5725 u102 102) u109 109) u112 112),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3434,(R Z7147 u40 40),Z3434,Z3434⟩⟩,⟨⟨(R Z651 u109 109),(R Z4665 u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u1 Z1666 1),(R Z5283 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2659,Z6029,Z2659,Z2659⟩,⟨Z3647,(R (R Z7302 u16 16) u40 40),Z3647,Z3647⟩⟩,⟨⟨Z943,(R (R (R Z4869 u76 76) u107 107) u112 112),Z943,Z943⟩,⟨Z1833,(R Z5424 u112 112),Z1833,Z1833⟩,⟨Z2866,(R Z6790 u16 16),Z2866,Z2866⟩,⟨Z3873,Z7495,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R Z7517 u40 40),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R (R Z4875 u76 76) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1846,(R Z5434 u107 107),Z1846,Z1846⟩,⟨(R Z2874 u120 120),Z6812,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4130 u20 20) u84 84),(R Z7738 u28 28),(R Z189 u76 76)⟩,⟨(R u56 Z1197 56),(R (R Z5060 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5564 u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6976,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z387,(R Z4344 u112 112),Z387,Z387⟩,⟨(R Z1471 u30 30),(R (R (R (R Z5139 u20 20) u84 84) u102 102) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R Z5731 u102 102) u109 109),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3446,(R Z7158 u40 40),Z3446,Z3446⟩⟩,⟨⟨Z705,Z4676,Z705,Z705⟩,⟨Z1680,(R Z5290 u109 109),Z1680,Z1680⟩,⟨Z2664,Z6089,Z2664,Z2664⟩,⟨Z3665,Z7326,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3988 u76 76) u90 90),(R (R Z7592 u28 28) u40 40),(R u65 Z25 65)⟩,⟨Z1067,(R Z4900 u76 76),Z1067,Z1067⟩,⟨Z1864,(R Z5462 u102 102),Z1864,Z1864⟩,⟨(R u57 Z2940 57),(R Z6864 u40 40),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z263,(R (R (R Z4164 u20 20) u84 84) u112 112),(R (R Z7761 u28 28) u40 40),Z263⟩,⟨(R u121 Z1274 121),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2206,(R Z5623 u107 107),Z2206,Z2206⟩,⟨(R (R Z3259 u125 125) u128 128),Z7037,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z446,(R Z4435 u107 107),Z446,Z446⟩,⟨Z1559,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1559,Z1559⟩,⟨(R u121 Z2551 121),(R (R Z5791 u107 107) u109 109),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3521,(R (R Z7197 u16 16) u40 40),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1731,(R Z5338 u90 90),Z1731,Z1731⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6411 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3741,(R Z7404 u16 16),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4051 u20 20) u78 78) u84 84),Z7630,(R u1 Z41 1)⟩,⟨(R Z1102 u30 30),(R (R Z4950 u78 78) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z1922 u102 102) u109 109),(R Z5493 u112 112),(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4223 u109 109),Z7792,(R u7 Z315 7)⟩,⟨(R Z1364 u28 28),(R (R Z5098 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2262,(R Z5658 u102 102),Z2262,Z2262⟩,⟨Z3339,(R Z7075 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z518,(R (R Z4590 u107 107) u109 109),Z518,Z518⟩,⟨Z1588,(R (R Z5188 u20 20) u84 84),Z1588,Z1588⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z5818 u109 109) u112 112),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3572,(R Z7243 u40 40),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,(R (R Z5368 u90 90) u102 102),Z1770,Z1770⟩,⟨(R (R Z2769 u118 118) u125 125),Z6713,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3789,(R (R (R Z7448 u16 16) u28 28) u40 40),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4092 u78 78) u109 109),Z7687,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5011 u78 78) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),(R (R Z5533 u102 102) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),Z6913,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4282 u90 90) u109 109),Z7830,(R u71 Z332 71)⟩,⟨Z1389,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1389,Z1389⟩,⟨Z2409,(R Z5692 u112 112),Z2409,Z2409⟩,⟨Z3390,Z7122,Z3390,Z3390⟩⟩,⟨⟨Z602,(R (R Z4624 u109 109) u112 112),Z602,Z602⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5251 u112 112),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2644,(R Z5849 u112 112),Z2644,Z2644⟩,⟨Z3616,(R Z7278 u40 40),Z3616,Z3616⟩⟩,⟨⟨Z909,(R (R Z4841 u76 76) u109 109),Z909,Z909⟩,⟨(R Z1815 u107 107),(R (R Z5402 u90 90) u112 112),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2830 56),(R Z6759 u40 40),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3840,(R (R Z7474 u16 16) u40 40),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,Z7533,(R u1 Z13 1)⟩,⟨Z1025,(R (R Z4879 u76 76) u109 109),Z1025,Z1025⟩,⟨Z1850,Z5438,Z1850,Z1850⟩,⟨(R u56 Z2879 56),(R Z6839 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z194,(R (R Z4136 u20 20) u84 84),(R (R Z7743 u28 28) u40 40),Z194⟩,⟨Z1222,(R (R (R Z5065 u20 20) u84 84) u109 109),Z1222,Z1222⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5580,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u62 Z3181 62),(R Z6992 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4355,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1487,(R (R (R Z5143 u20 20) u84 84) u102 102),Z1487,Z1487⟩,⟨(R u57 Z2518 57),(R (R Z5736 u102 102) u112 112),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3454,(R Z7165 u40 40),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z722 7),Z4691,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5303,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2668,Z6219,Z2668,Z2668⟩,⟨Z3675,(R Z7356 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4014 u76 76) u107 107),(R Z7596 u28 28),(R u65 Z29 65)⟩,⟨Z1074,(R (R (R Z4909 u20 20) u78 78) u84 84),Z1074,Z1074⟩,⟨Z1869,(R Z5475 u107 107),Z1869,Z1869⟩,⟨(R u57 Z2944 57),Z6873,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z268,(R (R Z4172 u20 20) u84 84),(R Z7765 u28 28),Z268⟩,⟨(R u121 Z1280 121),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,(R Z5627 u109 109),Z2212,Z2212⟩,⟨Z3317,Z7044,Z3317,Z3317⟩⟩,⟨⟨(R Z462 u42 42),(R Z4443 u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1564,(R (R (R Z5172 u20 20) u84 84) u112 112),Z1564,Z1564⟩,⟨Z2570,(R (R Z5796 u107 107) u112 112),Z2570,Z2570⟩,⟨Z3528,Z7203,Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨(R u106 Z1740 106),(R (R Z5344 u90 90) u109 109),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2722,(R Z6547 u28 28),Z2722,Z2722⟩,⟨Z3759,(R (R Z7413 u16 16) u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4059 u78 78) u90 90),(R Z7646 u28 28),(R u1 Z45 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4964 u78 78),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5505,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u57 Z3019 57),Z6895,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4240,(R Z7803 u40 40),(R u71 Z319 71)⟩,⟨Z1370,(R (R Z5103 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2313,(R (R Z5672 u107 107) u109 109),Z2313,Z2313⟩,⟨Z3353,(R Z7079 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4595 u107 107) u112 112),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1592,(R (R Z5197 u90 90) u102 102),Z1592,Z1592⟩,⟨Z2619,(R Z5823 u109 109),Z2619,Z2619⟩,⟨Z3589,(R Z7253 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4802 u76 76) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1777,(R (R (R Z5383 u90 90) u107 107) u112 112),Z1777,Z1777⟩,⟨(R u62 Z2777 62),Z6725,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3806,(R Z7454 u16 16),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4103 u78 78),Z7699,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5028 u78 78) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),(R Z5537 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R (R Z6936 u16 16) u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),(R Z4308 u90 90),(R Z7835 u40 40),(R u7 Z337 7)⟩,⟨Z1393,(R (R Z5122 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2415,Z5700,Z2415,Z2415⟩,⟨Z3422,(R (R Z7132 u28 28) u40 40),Z3422,Z3422⟩⟩,⟨⟨Z611,(R Z4636 u109 109),Z611,Z611⟩,⟨Z1649,(R Z5263 u102 102),Z1649,Z1649⟩,⟨Z2649,Z5856,Z2649,Z2649⟩,⟨Z3621,(R Z7285 u40 40),Z3621,Z3621⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z4850 u76 76) u102 102) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1820,(R Z5411 u90 90),Z1820,Z1820⟩,⟨Z2838,(R Z6779 u16 16),Z2838,Z2838⟩,⟨Z3860,(R Z7478 u16 16),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R Z7568 u28 28),(R u1 Z17 1)⟩,⟨Z1046,(R (R Z4884 u76 76) u112 112),Z1046,Z1046⟩,⟨Z1855,Z5449,Z1855,Z1855⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R Z6843 u28 28) u40 40),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4142 u20 20) u84 84),(R Z7750 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5071 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u106 Z2177 106),(R Z5587 u102 102),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3232 u64 64),(R Z6999 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4386 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R (R Z5158 u20 20) u84 84) u107 107) u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),(R Z5741 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3491,Z7182,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z736 71),Z4730,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),(R Z5315 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2677 56),(R Z6325 u16 16),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3719,(R Z7372 u40 40),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4020 u76 76) u109 109),Z7604,(R u65 Z33 65)⟩,⟨Z1079,(R (R (R Z4915 u20 20) u78 78) u84 84),Z1079,Z1079⟩,⟨Z1876,(R (R Z5481 u109 109) u112 112),Z1876,Z1876⟩,⟨(R u57 Z2948 57),Z6878,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4186 u20 20) u84 84),Z7770,(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5089 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2248,(R Z5633 u112 112),Z2248,Z2248⟩,⟨Z3322,Z7050,Z3322,Z3322⟩⟩,⟨⟨Z493,(R (R Z4523 u102 102) u109 109),Z493,Z493⟩,⟨Z1577,(R (R (R Z5177 u20 20) u84 84) u112 112),Z1577,Z1577⟩,⟨Z2586,(R (R Z5801 u107 107) u112 112),Z2586,Z2586⟩,⟨Z3546,Z7211,Z3546,Z3546⟩⟩,⟨⟨Z811,(R (R (R Z4763 u20 20) u76 76) u84 84),Z811,Z811⟩,⟨(R u106 Z1753 106),(R (R Z5355 u90 90) u109 109),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2743,Z6589,Z2743,Z2743⟩,⟨Z3775,(R Z7427 u16 16),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4067 u78 78),Z7661,(R u65 Z65 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z4991 u78 78) u102 102),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),(R Z5514 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),Z6899,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4256 u90 90),Z7813,(R u71 Z324 71)⟩,⟨Z1375,(R (R (R Z5108 u20 20) u84 84) u112 112),Z1375,Z1375⟩,⟨(R Z2320 u46 46),(R Z5679 u107 107),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3373,(R Z7085 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z548,(R Z4614 u107 107),Z548,Z548⟩,⟨Z1600,(R Z5215 u112 112),Z1600,Z1600⟩,⟨Z2630,(R Z5831 u109 109),Z2630,Z2630⟩,⟨Z3606,Z7259,Z3606,Z3606⟩⟩,⟨⟨Z859,(R Z4814 u76 76),Z859,Z859⟩,⟨Z1789,(R (R Z5389 u90 90) u107 107),Z1789,Z1789⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6739,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3827,(R Z7462 u16 16),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z152,(R Z4115 u78 78),Z7720,Z152⟩,⟨(R u71 Z1167 71),(R (R Z5037 u78 78) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R Z5551 u107 107) u109 109),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6942 u16 16),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4328 u102 102),(R Z7844 u40 40),(R u71 Z363 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5129 u20 20) u84 84) u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R Z5720 u102 102) u107 107),(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,⟨Z3428,Z7139,Z3428,Z3428⟩⟩,⟨⟨Z625,(R Z4647 u109 109),Z625,Z625⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5278 u107 107) u112 112),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2656,Z5865,Z2656,Z2656⟩,⟨Z3642,(R (R Z7297 u16 16) u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4857 u76 76) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1827,(R Z5420 u102 102),Z1827,Z1827⟩,⟨Z2863,(R Z6787 u16 16),Z2863,Z2863⟩,⟨Z3864,(R Z7483 u16 16),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3967,(R Z7588 u28 28),(R u65 Z21 65)⟩,⟨Z1053,(R Z4889 u76 76),Z1053,Z1053⟩,⟨Z1860,(R (R Z5457 u102 102) u112 112),Z1860,Z1860⟩,⟨(R u57 Z2935 57),Z6850,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4156 u20 20) u84 84) u107 107),(R (R Z7754 u28 28) u40 40),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,(R Z5606 u102 102),Z2196,Z2196⟩,⟨Z3255,Z7018,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z431 65),Z4414,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1554,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1554,Z1554⟩,⟨(R u121 Z2544 121),(R Z5749 u102 102),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3503,(R Z7191 u16 16),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4746 u76 76) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1713,(R Z5328 u90 90),Z1713,Z1713⟩,⟨Z2695,(R Z6337 u16 16),Z2695,Z2695⟩,⟨Z3735,Z7385,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4036 u76 76),Z7620,(R u1 Z37 1)⟩,⟨Z1092,(R (R (R Z4941 u78 78) u90 90) u102 102),Z1092,Z1092⟩,⟨Z1897,(R Z5487 u109 109),Z1897,Z1897⟩,⟨(R u121 Z2961 121),Z6887,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4195,(R Z7782 u40 40),(R u7 Z304 7)⟩,⟨Z1352,(R (R (R Z5094 u20 20) u84 84) u109 109),Z1352,Z1352⟩,⟨Z2252,Z5646,Z2252,Z2252⟩,⟨Z3327,(R Z7068 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z503,(R Z4539 u102 102),Z503,Z503⟩,⟨Z1582,(R (R Z5182 u20 20) u84 84),Z1582,Z1582⟩,⟨Z2602,(R Z5810 u107 107),Z2602,Z2602⟩,⟨Z3566,Z7227,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z823 1),(R Z4778 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R (R (R Z5364 u90 90) u102 102) u107 107),Z1765,Z1765⟩,⟨Z2761,(R Z6677 u40 40),Z2761,Z2761⟩,⟨Z3782,(R (R Z7439 u16 16) u40 40),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4080 u78 78) u102 102),Z7675,(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),(R (R Z5006 u78 78) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R Z5523 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z6905,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4271 u90 90) u102 102),(R Z7825 u40 40),(R u71 Z328 71)⟩,⟨Z1384,(R (R Z5113 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2404,(R Z5687 u112 112),Z2404,Z2404⟩,⟨Z3384,Z7101,Z3384,Z3384⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4618 u107 107),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5227 u109 109),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2637,(R Z5842 u112 112),Z2637,Z2637⟩,⟨Z3611,Z7272,Z3611,Z3611⟩⟩,⟨⟨Z884,(R Z4825 u76 76),Z884,Z884⟩,⟨Z1794,(R (R Z5393 u90 90) u109 109),Z1794,Z1794⟩,⟨(R u62 Z2792 62),(R Z6749 u16 16),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3832,(R (R Z7469 u16 16) u40 40),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4124 u20 20) u84 84),Z7732,(R Z164 u20 20)⟩,⟨(R u71 Z1174 71),(R Z5056 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5558 u107 107),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R (R Z3118 u122 122) u128 128),Z6957,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4338 u109 109),(R Z7848 u40 40),(R u71 Z367 71)⟩,⟨Z1447,(R (R Z5133 u20 20) u84 84),Z1447,Z1447⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z5726 u102 102) u109 109),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3439,Z7148,Z3439,Z3439⟩⟩,⟨⟨Z657,(R Z4667 u112 112),Z657,Z657⟩,⟨(R u1 Z1668 1),(R Z5284 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2660,Z6057,Z2660,Z2660⟩,⟨Z3649,(R Z7303 u16 16),Z3649,Z3649⟩⟩,⟨⟨Z958,(R (R Z4870 u76 76) u107 107),Z958,Z958⟩,⟨Z1834,Z5425,Z1834,Z1834⟩,⟨Z2868,Z6794,Z2868,Z2868⟩,⟨Z3874,(R Z7502 u28 28),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,Z7520,(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R (R (R Z4876 u76 76) u109 109) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1847,(R Z5435 u109 109),Z1847,Z1847⟩,⟨(R Z2875 u120 120),Z6818,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4131 u20 20) u84 84),(R Z7739 u28 28),(R Z190 u84 84)⟩,⟨(R u56 Z1202 56),(R (R Z5061 u20 20) u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5565 u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6980,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4347,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1472 u30 30),(R (R (R (R Z5140 u20 20) u84 84) u102 102) u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2507,(R (R Z5732 u102 102) u112 112),Z2507,Z2507⟩,⟨Z3447,Z7160,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),Z4679,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R Z5291 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R Z6173 u16 16),Z2665,Z2665⟩,⟨Z3670,(R Z7333 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3996 u76 76),(R Z7593 u28 28),(R u65 Z26 65)⟩,⟨Z1070,(R (R (R Z4904 u20 20) u78 78) u84 84),Z1070,Z1070⟩,⟨Z1865,(R Z5463 u102 102),Z1865,Z1865⟩,⟨(R u57 Z2941 57),Z6866,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z264,(R (R Z4167 u20 20) u84 84),(R (R Z7762 u28 28) u40 40),Z264⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5081 u20 20) u84 84) u90 90) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R Z5624 u107 107),Z2207,Z2207⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7038 u16 16),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z452,(R Z4438 u109 109),Z452,Z452⟩,⟨Z1560,(R (R (R Z5168 u20 20) u84 84) u109 109),Z1560,Z1560⟩,⟨Z2556,(R (R Z5792 u107 107) u109 109),Z2556,Z2556⟩,⟨Z3522,(R Z7198 u16 16),Z3522,Z3522⟩⟩,⟨⟨Z754,(R (R (R Z4755 u20 20) u76 76) u84 84),Z754,Z754⟩,⟨(R Z1734 u42 42),(R Z5339 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6469,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3756,(R Z7405 u16 16),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4052 u20 20) u78 78) u84 84),Z7631,(R u1 Z42 1)⟩,⟨Z1103,(R Z4954 u78 78),Z1103,Z1103⟩,⟨(R Z1923 u109 109),Z5494,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6892,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4224 u109 109),Z7793,(R u7 Z316 7)⟩,⟨(R Z1365 u28 28),(R (R Z5100 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u106 Z2282 106),(R Z5659 u102 102),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3341,(R Z7076 u16 16),Z3341,Z3341⟩⟩,⟨⟨Z519,(R (R Z4591 u107 107) u109 109),Z519,Z519⟩,⟨Z1589,(R (R Z5189 u20 20) u84 84),Z1589,Z1589⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z5819 u109 109) u112 112),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3574,Z7244,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4792 u76 76) u90 90) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,(R (R Z5371 u90 90) u102 102),Z1771,Z1771⟩,⟨(R (R Z2770 u118 118) u125 125),Z6717,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3801,(R (R Z7449 u16 16) u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4095 u78 78) u112 112),(R Z7691 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5022 u78 78) u107 107) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),(R (R Z5534 u102 102) u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3055 121),(R Z6922 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4283 u90 90) u109 109),Z7831,(R u71 Z333 71)⟩,⟨Z1390,(R (R (R Z5119 u20 20) u84 84) u109 109),Z1390,Z1390⟩,⟨Z2411,Z5693,Z2411,Z2411⟩,⟨Z3412,(R Z7123 u40 40),Z3412,Z3412⟩⟩,⟨⟨Z605,(R Z4627 u109 109),Z605,Z605⟩,⟨Z1637,(R (R Z5259 u102 102) u107 107),Z1637,Z1637⟩,⟨Z2645,(R Z5852 u112 112),Z2645,Z2645⟩,⟨Z3618,Z7280,Z3618,Z3618⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4842 u76 76) u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1816 u107 107),(R Z5403 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2833 56),Z6761,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3854,(R Z7475 u16 16),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,Z7540,(R u1 Z14 1)⟩,⟨Z1028,(R (R Z4881 u76 76) u109 109),Z1028,Z1028⟩,⟨Z1851,(R Z5445 u107 107),Z1851,Z1851⟩,⟨(R u56 Z2885 56),(R Z6840 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4138 u20 20) u84 84),(R Z7744 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5066 u20 20) u84 84) u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5582,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6995 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4356,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1490,(R (R (R Z5146 u20 20) u84 84) u102 102),Z1490,Z1490⟩,⟨(R u57 Z2521 57),(R (R Z5737 u102 102) u112 112),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3456,(R Z7166 u40 40),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z723 7),Z4704,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),Z5308,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,Z6245,Z2669,Z2669⟩,⟨Z3677,(R (R Z7357 u28 28) u40 40),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4016 u76 76) u107 107),Z7598,(R u65 Z30 65)⟩,⟨Z1075,(R (R (R (R Z4912 u20 20) u78 78) u84 84) u107 107),Z1075,Z1075⟩,⟨Z1870,(R Z5476 u107 107),Z1870,Z1870⟩,⟨(R u57 Z2945 57),(R Z6874 u40 40),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z270,(R (R Z4176 u20 20) u84 84),(R Z7766 u28 28),Z270⟩,⟨(R Z1282 u90 90),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2213,(R Z5628 u109 109),Z2213,Z2213⟩,⟨Z3318,Z7047,Z3318,Z3318⟩⟩,⟨⟨(R Z464 u42 42),Z4462,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1565,(R (R (R Z5173 u20 20) u84 84) u112 112),Z1565,Z1565⟩,⟨Z2576,(R (R Z5797 u107 107) u112 112),Z2576,Z2576⟩,⟨Z3530,Z7204,Z3530,Z3530⟩⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1741,(R (R Z5345 u90 90) u112 112),Z1741,Z1741⟩,⟨Z2735,(R (R Z6549 u28 28) u40 40),Z2735,Z2735⟩,⟨Z3760,(R Z7416 u16 16),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4060 u78 78) u90 90),(R Z7649 u28 28),(R u65 Z62 65)⟩,⟨(R Z1125 u118 118),(R Z4967 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1949 u46 46),Z5508,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3020 57),(R Z6896 u40 40),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4248,(R Z7808 u40 40),(R u71 Z320 71)⟩,⟨Z1372,(R (R (R Z5104 u20 20) u84 84) u102 102),Z1372,Z1372⟩,⟨(R Z2316 u46 46),(R (R Z5673 u107 107) u112 112),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3355,(R Z7081 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4599 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1594,(R (R Z5200 u90 90) u109 109),Z1594,Z1594⟩,⟨Z2620,(R Z5824 u109 109),Z2620,Z2620⟩,⟨Z3591,(R Z7254 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4804 u76 76) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,(R (R Z5384 u90 90) u107 107),Z1779,Z1779⟩,⟨(R u62 Z2780 62),(R Z6726 u40 40),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3823,(R Z7455 u16 16),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4107 u78 78),Z7706,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5030 u78 78) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),(R Z5538 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3092 u64 64),(R Z6939 u16 16),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4314,Z7841,(R u7 Z340 7)⟩,⟨Z1427,(R (R Z5125 u20 20) u84 84),Z1427,Z1427⟩,⟨Z2427,Z5701,Z2427,Z2427⟩,⟨Z3424,(R Z7133 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z615,(R Z4641 u109 109),Z615,Z615⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5264 u102 102),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2651,Z5858,Z2651,Z2651⟩,⟨Z3632,(R Z7286 u40 40),Z3632,Z3632⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4853 u76 76) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1821,(R Z5414 u90 90),Z1821,Z1821⟩,⟨Z2842,(R Z6782 u16 16),Z2842,Z2842⟩,⟨Z3861,(R (R Z7479 u16 16) u40 40),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3911 u90 90),Z7572,(R u1 Z18 1)⟩,⟨Z1047,(R (R Z4885 u76 76) u112 112),Z1047,Z1047⟩,⟨Z1856,Z5453,Z1856,Z1856⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z6844 u28 28),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4144 u20 20) u84 84),(R Z7751 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5072 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z5597,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R Z3233 u64 64),Z7003,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4391 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5159 u20 20) u84 84) u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),(R Z5742 u102 102),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3498,(R Z7188 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z739 71),Z4732,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),(R (R Z5316 u90 90) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2678 56),(R Z6327 u16 16),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3722,Z7377,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4023 u76 76) u112 112),(R Z7613 u40 40),(R u65 Z34 65)⟩,⟨Z1082,(R (R (R Z4917 u20 20) u78 78) u84 84),Z1082,Z1082⟩,⟨Z1879,(R Z5482 u109 109),Z1879,Z1879⟩,⟨(R u121 Z2955 121),Z6884,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4187 u20 20) u84 84),Z7776,(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1312 u28 28),(R (R Z5090 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2249,(R Z5636 u112 112),Z2249,Z2249⟩,⟨Z3323,(R Z7053 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z497,(R (R Z4527 u102 102) u112 112),Z497,Z497⟩,⟨Z1578,(R (R Z5178 u20 20) u84 84),Z1578,Z1578⟩,⟨Z2589,(R Z5802 u107 107),Z2589,Z2589⟩,⟨Z3547,(R Z7217 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1754,(R (R Z5356 u90 90) u112 112),Z1754,Z1754⟩,⟨Z2744,Z6641,Z2744,Z2744⟩,⟨Z3776,(R Z7428 u16 16),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4068 u78 78),Z7667,(R u65 Z66 65)⟩,⟨Z1129,(R (R Z4993 u78 78) u107 107),Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z5515,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),Z6900,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4258 u90 90),Z7817,(R u71 Z325 71)⟩,⟨Z1376,(R (R Z5109 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2321,(R (R Z5680 u109 109) u112 112),Z2321,Z2321⟩,⟨Z3375,Z7089,Z3375,Z3375⟩⟩,⟨⟨Z550,(R Z4615 u107 107),Z550,Z550⟩,⟨Z1604,Z5218,Z1604,Z1604⟩,⟨Z2632,(R Z5833 u109 109),Z2632,Z2632⟩,⟨Z3608,Z7261,Z3608,Z3608⟩⟩,⟨⟨Z864,(R Z4820 u76 76),Z864,Z864⟩,⟨Z1790,(R (R (R Z5390 u90 90) u109 109) u112 112),Z1790,Z1790⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6742,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3828,(R (R Z7463 u16 16) u40 40),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z159,(R Z4119 u78 78),Z7721,Z159⟩,⟨(R u71 Z1169 71),(R (R Z5040 u78 78) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5553 u107 107),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3106,(R Z6949 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z364 71),(R Z4334 u107 107),(R Z7845 u40 40),(R u71 Z364 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5130 u20 20) u84 84) u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2451 u109 109) u112 112),(R (R Z5723 u102 102) u107 107),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3430,Z7141,Z3430,Z3430⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4648 u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1659,(R Z5279 u107 107),Z1659,Z1659⟩,⟨Z2657,Z5868,Z2657,Z2657⟩,⟨Z3644,(R Z7300 u16 16),Z3644,Z3644⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z4858 u76 76) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1828,(R Z5422 u107 107),Z1828,Z1828⟩,⟨Z2864,(R (R Z6788 u16 16) u40 40),Z2864,Z2864⟩,⟨Z3866,(R Z7486 u16 16),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3976 u76 76) u78 78),(R Z7589 u28 28),(R u65 Z22 65)⟩,⟨Z1054,(R Z4893 u76 76),Z1054,Z1054⟩,⟨Z1861,(R Z5458 u102 102),Z1861,Z1861⟩,⟨(R u57 Z2936 57),Z6852,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z247,(R (R (R Z4158 u20 20) u84 84) u109 109),(R Z7755 u28 28),Z247⟩,⟨(R u57 Z1244 57),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,(R (R Z5617 u107 107) u109 109),Z2198,Z2198⟩,⟨Z3256,(R Z7022 u40 40),Z3256,Z3256⟩⟩,⟨⟨Z436,Z4419,Z436,Z436⟩,⟨Z1555,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1555,Z1555⟩,⟨(R u121 Z2547 121),(R Z5752 u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3505,(R (R Z7192 u16 16) u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1715,(R (R Z5329 u90 90) u102 102),Z1715,Z1715⟩,⟨Z2700,Z6359,Z2700,Z2700⟩,⟨Z3737,Z7386,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4042 u76 76),(R Z7625 u40 40),(R u1 Z38 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z4943 u78 78) u90 90) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1909,(R Z5488 u112 112),Z1909,Z1909⟩,⟨(R u121 Z2962 121),Z6888,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4196,Z7785,(R u7 Z305 7)⟩,⟨Z1358,(R (R (R Z5095 u20 20) u84 84) u112 112),Z1358,Z1358⟩,⟨Z2259,Z5652,Z2259,Z2259⟩,⟨Z3333,(R Z7070 u16 16),Z3333,Z3333⟩⟩,⟨⟨Z514,(R Z4540 u102 102),Z514,Z514⟩,⟨Z1583,(R (R Z5183 u20 20) u84 84),Z1583,Z1583⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z5813 u107 107),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3568,(R Z7228 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z825 1),(R Z4779 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1766,(R (R (R Z5365 u90 90) u102 102) u109 109),Z1766,Z1766⟩,⟨Z2764,(R Z6681 u40 40),Z2764,Z2764⟩,⟨Z3783,(R Z7440 u16 16),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4087 u78 78) u107 107),Z7676,(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),(R (R Z5007 u78 78) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z5527,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z6906,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4277 u90 90) u107 107),(R Z7826 u40 40),(R u71 Z329 71)⟩,⟨Z1385,(R (R Z5114 u20 20) u84 84),Z1385,Z1385⟩,⟨Z2406,(R Z5688 u112 112),Z2406,Z2406⟩,⟨Z3385,Z7103,Z3385,Z3385⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4619 u107 107),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5234,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2640,(R Z5843 u112 112),Z2640,Z2640⟩,⟨Z3613,(R Z7273 u40 40),Z3613,Z3613⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4827 u76 76) u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1797,(R (R Z5395 u90 90) u109 109),Z1797,Z1797⟩,⟨Z2825,(R Z6754 u28 28),Z2825,Z2825⟩,⟨Z3833,(R Z7470 u16 16),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7734 u28 28),(R Z165 u20 20)⟩,⟨(R u71 Z1175 71),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R Z5559 u109 109) u112 112),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z6961 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4339 u109 109),Z7852,(R u71 Z368 71)⟩,⟨Z1461,(R (R Z5134 u20 20) u84 84),Z1461,Z1461⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z5727 u102 102) u109 109),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3441,(R Z7153 u40 40),Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4668 u112 112),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R (R Z5285 u109 109) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2661,Z6059,Z2661,Z2661⟩,⟨Z3651,(R Z7310 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z961,(R (R Z4871 u76 76) u107 107),Z961,Z961⟩,⟨Z1838,Z5426,Z1838,Z1838⟩,⟨Z2869,Z6795,Z2869,Z2869⟩,⟨Z3875,Z7506,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R Z7525 u28 28),(R u1 Z7 1)⟩,⟨Z969,(R (R Z4877 u76 76) u109 109),Z969,Z969⟩,⟨Z1848,(R Z5436 u112 112),Z1848,Z1848⟩,⟨(R Z2876 u120 120),Z6823,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4132 u20 20) u84 84),(R Z7740 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1203 u20 20),(R (R (R Z5062 u20 20) u84 84) u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z5571 u112 112),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6986,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4348,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1484,(R (R (R (R Z5141 u20 20) u84 84) u102 102) u112 112),Z1484,Z1484⟩,⟨(R u57 Z2509 57),(R (R Z5733 u102 102) u112 112),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3451,Z7162,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z719 7),Z4680,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R Z5296 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,(R Z6175 u16 16),Z2666,Z2666⟩,⟨Z3671,Z7337,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4004 u76 76),(R Z7594 u28 28),(R u65 Z27 65)⟩,⟨Z1072,(R (R (R (R Z4905 u20 20) u78 78) u84 84) u90 90),Z1072,Z1072⟩,⟨Z1866,(R (R Z5473 u107 107) u109 109),Z1866,Z1866⟩,⟨(R u57 Z2942 57),(R Z6869 u40 40),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z266,(R (R Z4168 u20 20) u84 84),(R Z7763 u28 28),Z266⟩,⟨(R u121 Z1277 121),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2209,(R (R Z5625 u109 109) u112 112),Z2209,Z2209⟩,⟨(R (R Z3261 u125 125) u128 128),Z7041,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z454,(R Z4439 u109 109),Z454,Z454⟩,⟨Z1562,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1562,Z1562⟩,⟨Z2560,(R (R Z5794 u107 107) u109 109),Z2560,Z2560⟩,⟨Z3524,(R Z7199 u16 16),Z3524,Z3524⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R (R Z4756 u20 20) u76 76) u84 84),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R Z1736 u42 42),(R (R Z5341 u90 90) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6471,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3757,(R Z7407 u16 16),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4055 u78 78),Z7637,(R u1 Z43 1)⟩,⟨Z1105,(R (R Z4955 u78 78) u102 102),Z1105,Z1105⟩,⟨Z1931,Z5498,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6893,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4231,Z7796,(R u7 Z317 7)⟩,⟨Z1368,(R (R Z5101 u20 20) u84 84),Z1368,Z1368⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z5661 u102 102),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3351,(R (R Z7077 u16 16) u40 40),Z3351,Z3351⟩⟩,⟨⟨Z531,(R (R Z4592 u107 107) u109 109),Z531,Z531⟩,⟨Z1590,(R (R Z5192 u20 20) u84 84),Z1590,Z1590⟩,⟨Z2613,(R (R Z5821 u109 109) u112 112),Z2613,Z2613⟩,⟨Z3575,(R Z7251 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z847 65),(R Z4799 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,(R (R Z5372 u90 90) u102 102),Z1773,Z1773⟩,⟨(R Z2771 u125 125),Z6719,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3803,(R (R Z7451 u16 16) u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4096 u78 78) u112 112),(R (R Z7692 u28 28) u40 40),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5024 u78 78) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),(R (R Z5535 u102 102) u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3057 121),Z6926,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z334,(R Z4291 u90 90),Z7832,Z334⟩,⟨Z1391,(R (R (R Z5120 u20 20) u84 84) u112 112),Z1391,Z1391⟩,⟨Z2412,Z5696,Z2412,Z2412⟩,⟨Z3413,Z7124,Z3413,Z3413⟩⟩,⟨⟨Z606,(R Z4631 u109 109),Z606,Z606⟩,⟨Z1638,(R (R Z5260 u102 102) u109 109),Z1638,Z1638⟩,⟨Z2646,Z5853,Z2646,Z2646⟩,⟨Z3619,(R Z7283 u40 40),Z3619,Z3619⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4843 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),(R Z5406 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2834 56),Z6773,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3858,(R Z7476 u16 16),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,Z7546,(R u1 Z15 1)⟩,⟨Z1032,(R (R Z4882 u76 76) u109 109),Z1032,Z1032⟩,⟨Z1852,(R Z5447 u112 112),Z1852,Z1852⟩,⟨(R u56 Z2891 56),(R Z6841 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4139 u20 20) u84 84),(R Z7748 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5067 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u110 (R u106 Z2173 106) 110),Z5583,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3211,(R (R Z6996 u28 28) u40 40),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z421 65),Z4362,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5147 u20 20) u84 84) u102 102),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2524 57),(R Z5738 u102 102),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3458,Z7167,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z725 7),Z4716,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),Z5309,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2671 56),Z6281,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3716,(R Z7359 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4018 u76 76) u109 109),Z7599,(R u65 Z31 65)⟩,⟨Z1076,(R (R (R (R Z4913 u20 20) u78 78) u84 84) u109 109),Z1076,Z1076⟩,⟨Z1871,(R Z5479 u107 107),Z1871,Z1871⟩,⟨(R u57 Z2946 57),(R Z6875 u40 40),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z285,(R (R Z4182 u20 20) u84 84),(R Z7767 u28 28),Z285⟩,⟨Z1296,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1296,Z1296⟩,⟨Z2242,(R Z5630 u109 109),Z2242,Z2242⟩,⟨Z3319,(R Z7048 u40 40),Z3319,Z3319⟩⟩,⟨⟨(R Z465 u42 42),(R Z4482 u109 109),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1566,(R (R (R Z5174 u20 20) u84 84) u112 112),Z1566,Z1566⟩,⟨Z2581,(R (R Z5798 u107 107) u112 112),Z2581,Z2581⟩,⟨Z3531,(R Z7205 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u106 Z1746 106),(R Z5346 u90 90),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2740,(R (R Z6551 u28 28) u40 40),Z2740,Z2740⟩,⟨Z3762,(R Z7417 u16 16),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4063 u78 78),(R Z7650 u28 28),(R u65 Z63 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z4968 u78 78) u102 102),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5509,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u57 Z3021 57),Z6897,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4254 u90 90),(R Z7809 u40 40),(R u71 Z321 71)⟩,⟨Z1373,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1373,Z1373⟩,⟨(R Z2318 u46 46),(R Z5674 u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3357,Z7083,Z3357,Z3357⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4600 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1597,(R Z5206 u90 90),Z1597,Z1597⟩,⟨Z2623,(R Z5826 u109 109),Z2623,Z2623⟩,⟨Z3595,(R Z7255 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4806 u76 76) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,(R (R Z5385 u90 90) u107 107),Z1787,Z1787⟩,⟨(R u62 Z2781 62),(R Z6733 u16 16),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3824,(R (R Z7456 u16 16) u40 40),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4108 u78 78),Z7712,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5031 u78 78) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),(R Z5540 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6940 u16 16),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4315,Z7842,(R u71 Z361 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5126 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),Z5704,(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,⟨Z3425,(R Z7134 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z618,(R Z4643 u109 109),Z618,Z618⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5266 u102 102),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2652,Z5859,Z2652,Z2652⟩,⟨Z3633,Z7287,Z3633,Z3633⟩⟩,⟨⟨Z917,(R (R Z4854 u76 76) u102 102),Z917,Z917⟩,⟨Z1822,(R Z5417 u90 90),Z1822,Z1822⟩,⟨Z2851,(R (R Z6783 u16 16) u28 28),Z2851,Z2851⟩,⟨Z3862,(R (R Z7480 u16 16) u40 40),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3942 u109 109),(R Z7578 u28 28),(R u65 Z19 65)⟩,⟨Z1049,(R (R Z4887 u76 76) u112 112),Z1049,Z1049⟩,⟨Z1857,(R (R Z5455 u102 102) u107 107),Z1857,Z1857⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z6845 u28 28),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7752 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1235,Z1235⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5602 u102 102),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R Z3234 u64 64),Z7010,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4399,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1499 u125 125),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2541 121),(R Z5743 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3500,(R Z7189 u16 16),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z4733 u20 20) u76 76) u78 78) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1706,(R Z5322 u90 90),Z1706,Z1706⟩,⟨(R u56 Z2683 56),(R (R Z6329 u16 16) u40 40),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3724,(R Z7383 u40 40),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4024 u76 76) u112 112),Z7615,Z35⟩,⟨Z1086,(R (R (R Z4919 u20 20) u78 78) u84 84),Z1086,Z1086⟩,⟨Z1893,(R Z5483 u109 109),Z1893,Z1893⟩,⟨(R u121 Z2956 121),Z6885,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4188 u20 20) u84 84),Z7780,(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5091 u20 20) u84 84) u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2250,(R Z5637 u112 112),Z2250,Z2250⟩,⟨Z3325,Z7055,Z3325,Z3325⟩⟩,⟨⟨Z499,(R Z4532 u102 102),Z499,Z499⟩,⟨Z1579,(R (R Z5179 u20 20) u84 84),Z1579,Z1579⟩,⟨Z2590,(R Z5806 u107 107),Z2590,Z2590⟩,⟨Z3563,Z7221,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1758 106),(R Z5357 u90 90),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2757,Z6661,Z2757,Z2757⟩,⟨Z3778,(R Z7437 u16 16),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4071 u78 78),(R Z7673 u40 40),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R (R Z4995 u78 78) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z5516,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),(R Z6902 u16 16),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4262 u90 90),(R Z7823 u40 40),(R u71 Z326 71)⟩,⟨Z1377,(R (R Z5110 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2401,(R Z5685 u109 109),Z2401,Z2401⟩,⟨Z3378,Z7091,Z3378,Z3378⟩⟩,⟨⟨Z555,(R Z4616 u107 107),Z555,Z555⟩,⟨Z1605,Z5220,Z1605,Z1605⟩,⟨Z2634,(R Z5834 u109 109),Z2634,Z2634⟩,⟨Z3609,Z7266,Z3609,Z3609⟩⟩,⟨⟨Z873,(R Z4821 u76 76),Z873,Z873⟩,⟨Z1791,(R (R Z5391 u90 90) u109 109),Z1791,Z1791⟩,⟨(R u62 Z2789 62),(R Z6743 u40 40),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3829,(R Z7465 u16 16),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4120 u78 78),Z7722,(R Z162 u20 20)⟩,⟨(R u71 Z1171 71),(R (R Z5041 u78 78) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5554 u107 107),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3107,Z6953,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z365 71),(R Z4335 u107 107),(R Z7846 u40 40),(R u71 Z365 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5131 u20 20) u84 84) u112 112),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2452 u107 107) u112 112),(R (R Z5724 u102 102) u107 107),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3433,Z7146,Z3433,Z3433⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4651 u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u1 Z1663 1),(R Z5280 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z5871,Z2658,Z2658⟩,⟨Z3645,(R Z7301 u16 16),Z3645,Z3645⟩⟩,⟨⟨(R Z942 u20 20),(R (R (R Z4868 u76 76) u107 107) u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1832,(R Z5423 u109 109),Z1832,Z1832⟩,⟨Z2865,(R Z6789 u16 16),Z2865,Z2865⟩,⟨Z3868,(R Z7491 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7590 u28 28),(R u65 Z23 65)⟩,⟨Z1056,(R Z4894 u76 76),Z1056,Z1056⟩,⟨Z1862,(R Z5459 u102 102),Z1862,Z1862⟩,⟨(R u57 Z2938 57),Z6855,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z261,(R (R (R Z4160 u20 20) u84 84) u109 109),(R (R Z7759 u28 28) u40 40),Z261⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5077 u20 20) u84 84) u90 90) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2200,(R Z5619 u107 107),Z2200,Z2200⟩,⟨Z3257,Z7026,Z3257,Z3257⟩⟩,⟨⟨Z440,(R Z4427 u102 102),Z440,Z440⟩,⟨Z1557,(R (R (R (R Z5165 u20 20) u84 84) u109 109) u112 112),Z1557,Z1557⟩,⟨(R u121 Z2548 121),(R (R (R Z5789 u107 107) u109 109) u112 112),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3517,(R Z7195 u16 16),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1718,(R (R Z5331 u90 90) u107 107),Z1718,Z1718⟩,⟨Z2706,(R Z6363 u28 28),Z2706,Z2706⟩,⟨Z3738,(R Z7390 u40 40),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4046 u76 76),(R Z7626 u40 40),(R u1 Z39 1)⟩,⟨(R Z1100 u30 30),(R (R (R Z4944 u78 78) u90 90) u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5489 u112 112),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z2963 121),Z6889,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4212 u102 102),Z7786,(R u7 Z306 7)⟩,⟨Z1359,(R (R Z5096 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2260,(R (R Z5655 u102 102) u109 109),Z2260,Z2260⟩,⟨Z3335,(R (R Z7072 u16 16) u28 28),Z3335,Z3335⟩⟩,⟨⟨Z515,(R Z4547 u102 102),Z515,Z515⟩,⟨Z1584,(R (R Z5185 u20 20) u84 84),Z1584,Z1584⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5816 u107 107),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3569,Z7232,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z827 1),(R Z4783 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1767,(R (R (R Z5366 u90 90) u102 102) u112 112),Z1767,Z1767⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6685 u40 40),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3784,(R (R Z7446 u16 16) u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4088 u78 78) u107 107),Z7677,(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R (R Z5008 u78 78) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z5530,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3045 121),Z6911,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4278 u90 90) u107 107),Z7827,(R u71 Z330 71)⟩,⟨Z1386,(R (R Z5115 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2407,(R Z5689 u112 112),Z2407,Z2407⟩,⟨Z3386,Z7107,Z3386,Z3386⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4620 u107 107),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5239 u109 109),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2642,(R Z5846 u112 112),Z2642,Z2642⟩,⟨Z3614,Z7274,Z3614,Z3614⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4830 u76 76) u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1813 u107 107),(R (R Z5396 u90 90) u109 109),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2826 56),Z6755,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3835,(R Z7471 u16 16),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7735 u28 28),(R Z166 u20 20)⟩,⟨Z1182,(R (R Z5058 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2083,(R Z5560 u109 109),Z2083,Z2083⟩,⟨(R (R Z3120 u122 122) u128 128),Z6965,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4340 u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1469 u30 30),(R (R Z5136 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),(R (R Z5728 u102 102) u109 109),(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3443,Z7154,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4671 u112 112),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1675 1),(R Z5286 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2662,(R Z6081 u40 40),Z2662,Z2662⟩,⟨Z3656,Z7314,Z3656,Z3656⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4872 u76 76) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1843 u40 40),Z5429,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2872 u120 120),(R Z6796 u28 28),(R Z2872 u120 120),(R Z2872 u120 120)⟩,⟨Z3876,Z7510,Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30888 ok30888)
