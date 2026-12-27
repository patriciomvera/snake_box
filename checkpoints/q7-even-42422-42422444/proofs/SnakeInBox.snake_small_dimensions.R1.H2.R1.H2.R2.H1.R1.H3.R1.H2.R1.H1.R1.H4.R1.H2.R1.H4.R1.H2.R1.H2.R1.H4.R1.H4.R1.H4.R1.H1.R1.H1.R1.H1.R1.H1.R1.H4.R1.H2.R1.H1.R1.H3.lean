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
private def s29539 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112159246352395) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 954857684640202796) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 5903588682303826657288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315497005) (lf 118759604551722) (lf 7315497005) (lf 7315497005))) (node (node (lf 900803498022609030) (lf 1026937269984591883) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 88858040197222780681601030) (lf 1035927976698970166) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6376005711) (lf 7969885227341442498568) (lf 6376005711) (lf 6376005711)) (node (lf 1040507) (lf 1044957172897398858) (lf 1040507) (lf 1040507))) (node (node (lf 11879456905) (lf 837755296490520604) (lf 11879456905) (lf 11879456905)) (node (lf 3691405331) (lf 1053954470104891456) (lf 3691405331) (lf 3691405331)) (node (lf 103367511405016791359471638) (lf 8781325800401094754324) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326241)) (node (node (lf 18143619768329) (lf 837764092583575592) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576148527) (lf 1053954471447314508) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789635) (lf 7305631313796454940698) (lf 15369789635) (lf 15369789635)) (lf 3342673))) (node (node (node (lf 1597573) (lf 1035913685262712860) (lf 1597573) (lf 1597573)) (node (lf 12819095707) (lf 7822338316140471222316) (lf 12819095707) (lf 12819095707)) (node (lf 128107132035271) (lf 7453151213295266594824) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407411994831) (lf 7969849220534656024624) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 95118293082253) (lf 15704580202) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831877675) (lf 126456051843126) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 6493920523659648335884) (lf 16040714439) (lf 16040714439)) (lf 3260675)) (node (node (lf 12013707411) (lf 774704906270769180) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 15301640256) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564360344) (lf 127555698065428) (lf 14564360344) (lf 14564360344)) (lf 3326251)) (node (node (lf 119309428007063) (lf 116553870213160) (lf 119309428007063) (lf 119309428007063)) (node (lf 1597507) (lf 1035944470984310868) (lf 1597507) (lf 1597507)) (node (lf 65428391780423) (lf 891800691847544864) (lf 65428391780423) (lf 65428391780423)) (lf 3318163))) (node (node (node (lf 106501) (lf 11543085067) (lf 106501) (lf 106501)) (node (lf 725166411895472272) (lf 1026915279752052780) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 58829979623499) (lf 720650709988802568) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 999910180299456586) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 10200875032) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 8486403096093294919738) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 6493974566855176880140) (lf 5839167571) (lf 5839167571)) (lf 3260685)) (node (node (lf 117108257235091) (lf 85769960554524) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505322647) (lf 8634031099575349706824) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 7010456384819777716246) (lf 122610245066955) (lf 122610245066955)) (lf 3440955)) (node (node (lf 1269787) (lf 14227767336) (lf 1269787) (lf 1269787)) (node (lf 15369576643) (lf 126452293746774) (lf 15369576643) (lf 15369576643)) (node (lf 127008828350631) (lf 1071984265401319456) (lf 127008828350631) (lf 127008828350631)) (lf 3342703))) (node (node (node (lf 1630343) (lf 954873077803057163) (lf 1630343) (lf 1630343)) (node (lf 335907) (lf 1035922480349102124) (lf 335907) (lf 335907)) (node (lf 8634058124478226456714) (lf 1044926382142177288) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8523817079) (lf 7969903275824812474438) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187857) (lf 109961363914776) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 126456320278586) (lf 1450033) (lf 1450033)) (node (lf 1531272257522515988) (lf 972878683977744396) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3277079)) (node (node (lf 47832447049751) (lf 1053928081825906716) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104751532957843482) (lf 8486457149184428113996) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364451415) (lf 936849887629803542) (lf 69825364451415) (lf 69825364451415)) (lf 3408201)) (node (node (lf 1286173) (lf 128650914381864) (lf 1286173) (lf 1286173)) (node (lf 1026937276696379524) (lf 128658296356966) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 61030076604459) (lf 1044943976341749798) (lf 61030076604459) (lf 61030076604459)) (lf 3187075)))) (node (node (node (node (lf 548869) (lf 900803497418096664) (lf 548869) (lf 548869)) (node (lf 6375612447) (lf 1053936877918748716) (lf 6375612447) (lf 6375612447)) (node (lf 1646665) (lf 7305541231908302716936) (lf 1646665) (lf 1646665)) (node (lf 61030076833839) (lf 972881979022753834) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 352267) (lf 9060679766) (lf 352267) (lf 352267)) (node (lf 100617059360931) (lf 7822338321638029361206) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449731147) (lf 8191291192222633558024) (lf 7449731147) (lf 7449731147)) (node (lf 1007725) (lf 8781623070961850581072) (lf 1007725) (lf 1007725))) (node (node (lf 14027202705) (lf 1026906483658653724) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 1035944469373550656) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603545) (lf 828753600833699860) (lf 48934106603545) (lf 48934106603545)) (lf 3309861)) (node (node (lf 48930482233365) (lf 1053936877918584872) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911309487) (lf 1053958868151484500) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007331) (lf 972878684917268506) (lf 15504007331) (lf 15504007331)) (lf 3359063))) (node (node (node (lf 1204363) (lf 116553870016523) (lf 1204363) (lf 1204363)) (node (lf 14966841503) (lf 8412634126500250615852) (lf 14966841503) (lf 14966841503)) (node (lf 128106595147913) (lf 1044916486537379848) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927409) (lf 7674755358550294872112) (lf 16040927409) (lf 16040927409))) (node (node (lf 112710479093893) (lf 1138808) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 1026920779055136822) (lf 1417261) (lf 1417261)) (node (lf 12396576851988690042896) (lf 7453151215494289850380) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3514795)) (node (node (lf 14161207443) (lf 819740902544556060) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 1032256) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 8191246162823429537812) (lf 1794139) (lf 1794139)) (lf 3260721)) (node (node (lf 119307280490633) (lf 8053588008) (lf 119307280490633) (lf 119307280490633)) (node (lf 11880144581317376917571) (lf 14630469718) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 13208400242012121219110) (lf 936849888300892192) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424613))) (node (node (node (lf 1122437) (lf 954865381221548043) (lf 1122437) (lf 1122437)) (node (lf 88521156264080) (lf 8412697176895033917484) (lf 88521156264080) (lf 88521156264080)) (node (lf 99740291233317385855918090) (lf 7453205256490795139080) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811091) (lf 999917876880851032) (lf 811091) (lf 811091))) (node (node (lf 1433745) (lf 7822194189957278826520) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 918836587021303866) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 828753600296828940) (lf 5839151123) (lf 5839151123)) (lf 3211535)) (node (node (lf 117108257235077) (lf 8633977032190565351452) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076626847213796245654) (lf 119860189937736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489244874) (lf 7305631311597431685142) (lf 122060489244874) (lf 122060489244874)) (lf 3375425)) (node (node (lf 85232590957989897410068490) (lf 125351037157416) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295867593) (lf 14630715482) (lf 14295867593) (lf 14295867593)) (node (lf 9076870068535266394278) (lf 7674638259462424887334) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424627))) (node (node (node (lf 22541666230281) (lf 109960223457352) (lf 22541666230281) (lf 22541666230281)) (node (lf 6778363945) (lf 94566456688684) (lf 6778363945) (lf 6778363945)) (node (lf 44535388921869) (lf 7305703361494888349704) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800679) (lf 7969930297422576746566) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957261) (lf 8486457120597125791768) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605713) (lf 1026922978078392378) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916693) (lf 7969885229540465754124) (lf 14295916693) (lf 14295916693)) (lf 3162395)) (node (node (lf 84023517546408279781031942) (lf 125354795368476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155454618) (lf 112158642454604) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610177917086) (lf 8191210135125922136086) (lf 122610177917086) (lf 122610177917086)) (lf 3195211)) (node (node (lf 18143888187405) (lf 100067101294636) (lf 18143888187405) (lf 18143888187405)) (node (lf 56629748359235) (lf 15704506474) (lf 56629748359235) (lf 56629748359235)) (node (lf 109412288176132714901618730) (lf 8191291208715307974694) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 83571944390680) (lf 286739) (lf 286739)) (node (lf 4228112407) (lf 7822320301741961707564) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852041) (lf 1044912088490803208) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503516619794991923246) (lf 999917870841004074) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1663115) (lf 14630469643) (lf 1663115) (lf 1663115)) (node (lf 1035927981061849222) (lf 918834387998048310) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448523) (lf 8781623031379431981064) (lf 14027448523) (lf 14027448523)) (node (lf 69826438225983) (lf 8781650096957661364312) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812111379) (lf 774704902110019612) (lf 1812111379) (lf 1812111379)) (node (lf 417813) (lf 704576) (lf 417813) (lf 417813)) (node (lf 66526426865737) (lf 127553281277972) (lf 66526426865737) (lf 66526426865737)) (lf 3260711)) (node (node (lf 88520954929301) (lf 12214255656) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015844192414) (lf 125358553464916) (lf 105015844192414) (lf 105015844192414)) (node (lf 7315693667) (lf 7674737332057157451802) (lf 7315693667) (lf 7315693667)) (lf 3277145))) (node (node (node (lf 1597587) (lf 128652189450280) (lf 1597587) (lf 1597587)) (node (lf 35736342732817) (lf 954857684774584364) (lf 35736342732817) (lf 35736342732817)) (node (lf 15638143177) (lf 6493929528659879837704) (lf 15638143177) (lf 15638143177)) (node (lf 1908945) (lf 8781623053369664536624) (lf 1908945) (lf 1908945))) (node (node (lf 7526974222789667537028) (lf 125352782102539) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 59926403964941) (lf 918836583665762362) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858317001) (lf 1044916486805815308) (lf 114912858317001) (lf 114912858317001)) (lf 3211529)) (node (node (lf 1220629) (lf 837755301054070812) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 126451891093568) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909905995) (lf 1044946174157078548) (lf 52232909905995) (lf 52232909905995)) (lf 3506485)) (node (node (lf 119309428072601) (lf 109959216431144) (lf 119309428072601) (lf 119309428072601)) (node (lf 1859779) (lf 15435874390) (lf 1859779) (lf 1859779)) (node (lf 128108608643239) (lf 7969885240535582031904) (lf 128108608643239) (lf 128108608643239)) (lf 3457383))) (node (node (node (lf 1105927) (lf 1026922976333217803) (lf 1105927) (lf 1105927)) (node (lf 417827) (lf 125355869110316) (lf 417827) (lf 417827)) (node (lf 129206509478091) (lf 8781370829800298774536) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023651) (lf 1071978769453793374) (lf 2023651) (lf 2023651))) (node (node (lf 1695883) (lf 774702706844860440) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 954865384040333370) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 101164465340428) (lf 14698569923) (lf 14698569923)) (lf 3326223)) (node (node (lf 954848893111279762) (lf 8633995046589074866204) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1515702) (lf 13422755912) (lf 1515702) (lf 1515702)) (node (lf 999919527894007962) (lf 7305658333195195957270) (lf 999919527894007962) (lf 999919527894007962)) (lf 3547567)) (node (node (lf 102814874558611) (lf 119855223881768) (lf 102814874558611) (lf 102814874558611)) (node (lf 14295834757) (lf 1026940570264436826) (lf 14295834757) (lf 14295834757)) (node (lf 9076870067985174806694) (lf 909828290939273254) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 13691314252) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 827437) (lf 102266795671606) (lf 827437) (lf 827437)) (node (lf 14027432139) (lf 936849886690279432) (lf 14027432139) (lf 14027432139)) (node (lf 7986798647) (lf 8781623065464292442182) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 119856968712216) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681310224) (lf 954873077803057216) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232775720983) (lf 8191327223218675843084) (lf 52232775720983) (lf 52232775720983)) (lf 3293467)) (node (node (lf 711652314142883974) (lf 10470015004) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564735) (lf 125358016593996) (lf 1564735) (lf 1564735)) (node (lf 122610177917086) (lf 1044943975268007958) (lf 122610177917086) (lf 122610177917086)) (lf 3342667)) (node (node (lf 88521223397525) (lf 7822257251347178405932) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630687883331) (lf 125352782266468) (lf 56630687883331) (lf 56630687883331)) (node (lf 15973834954) (lf 8781623047872106397734) (lf 15973834954) (lf 15973834954)) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 85770967367708) (lf 1106053) (lf 1106053)) (node (lf 10805829783) (lf 8486403088396713525292) (lf 10805829783) (lf 10805829783)) (node (lf 14564270279) (lf 6124985639985762959368) (lf 14564270279) (lf 14564270279)) (node (lf 16040943847) (lf 855785096081817648) (lf 16040943847) (lf 16040943847))) (node (node (lf 81000833945388945089052676) (lf 15301640203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 2751782921) (lf 100064014549046) (lf 2751782921) (lf 2751782921)) (node (lf 13893198023) (lf 5682263784414951669772) (lf 13893198023) (lf 13893198023)) (lf 3162371)) (node (node (lf 3422740499) (lf 8412490002516081475612) (lf 3422740499) (lf 3422740499)) (node (lf 34638307581975) (lf 1026940568519524416) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691760790363645214744) (lf 1044931880505704468) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3195179)) (node (node (lf 101715631349911) (lf 102260353220648) (lf 101715631349911) (lf 101715631349911)) (node (lf 175926223028272) (lf 14228111444) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 828753601639006240) (lf 1892455) (lf 1892455)) (lf 3490139))) (node (node (node (lf 872488965) (lf 954857684640038923) (lf 872488965) (lf 872488965)) (node (lf 10625612834976808763408) (lf 954857687056285740) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 128107132035209) (lf 1044917586049024008) (lf 128107132035209) (lf 128107132035209)) (node (lf 130857454665904) (lf 972886383511928902) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 647185) (lf 8486204919017992585240) (lf 647185) (lf 647185)) (node (lf 11812577420) (lf 1035930175722225722) (lf 11812577420) (lf 11812577420)) (node (lf 114912724066449) (lf 7969669056758351577100) (lf 114912724066449) (lf 114912724066449)) (lf 3326217)) (node (node (lf 5704458261) (lf 85767678853148) (lf 5704458261) (lf 5704458261)) (node (lf 105015642841255) (lf 8456699968) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961290) (lf 1044953870738587668) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3424567)) (node (node (lf 7969822190145161576596) (lf 1053954470104891432) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14161633475) (lf 1035953265466703958) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 1044949473497317408) (lf 135805324288199) (lf 135805324288199)) (lf 3457387))) (node (node (node (lf 581639) (lf 1105984) (lf 581639) (lf 581639)) (node (lf 3422904355) (lf 11543756844) (lf 3422904355) (lf 3422904355)) (node (lf 129207314800843) (lf 7305658325498614562824) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859763) (lf 7969930293024530235454) (lf 1859763) (lf 1859763))) (node (node (lf 1433759) (lf 83568655597592) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 8412697184591615311930) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369429) (lf 7969786150348663422988) (lf 48933972369429) (lf 48933972369429)) (lf 3293461)) (node (node (lf 1237015) (lf 8634031075386093895708) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1053952272021405768) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 7305703369191469744150) (lf 6241820749) (lf 6241820749)) (lf 3227975)) (node (node (lf 120409073868947) (lf 983080) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369609349) (lf 126459138850916) (lf 15369609349) (lf 15369609349)) (node (lf 128108541542600) (lf 127555698212902) (lf 128108541542600) (lf 128108541542600)) (lf 3449251))) (node (node (node (lf 684626317392527492) (lf 14227767303) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540153895) (lf 918834384642506806) (lf 56628540153895) (lf 56628540153895)) (node (lf 114362968260748) (lf 1071957875511640072) (lf 114362968260748) (lf 114362968260748)) (node (lf 206716307161176) (lf 1044949476315889738) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805715085) (lf 10201530392) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 112155958018112) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 828744804740546580) (lf 52232641372183) (lf 52232641372183)) (lf 3178785)) (node (node (lf 1253401) (lf 1035913684658733084) (lf 1253401) (lf 1253401)) (node (lf 35738356211743) (lf 13691240524) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181492323) (lf 1044949472826228758) (lf 7181492323) (lf 7181492323)) (lf 3178833)) (node (node (lf 87971467575444) (lf 8633913990591875072044) (lf 87971467575444) (lf 87971467575444)) (node (lf 98531217821735768226848774) (lf 936830094608564244) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315742797) (lf 891809487940616234) (lf 7315742797) (lf 7315742797)) (lf 3441023))))) (node (node (node (node (node (lf 90117) (lf 9060401163) (lf 90117) (lf 90117)) (node (lf 2214846491) (lf 981879282807078956) (lf 2214846491) (lf 2214846491)) (node (lf 1035937878814244998) (lf 6124949611188743929864) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 122058139484202) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 116556688949259) (lf 1138699) (lf 1138699)) (node (lf 88859811084653856798556166) (lf 1053942375476887606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 8191246156226359771144) (lf 7449747535) (lf 7449747535)) (node (lf 1007723) (lf 1071984268219891786) (lf 1007723) (lf 1007723))) (node (node (lf 14026940553) (lf 85766202261532) (lf 14026940553) (lf 14026940553)) (node (lf 3959840803) (lf 112158239719488) (lf 3959840803) (lf 3959840803)) (node (lf 1777753) (lf 828750302298767380) (lf 1777753) (lf 1777753)) (lf 3178789)) (node (node (lf 48930482233367) (lf 900814488306286632) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823216705591) (lf 112158642733132) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 828753601236353050) (lf 15369789603) (lf 15369789603)) (lf 3391829))) (node (node (node (lf 1204359) (lf 94567328481320) (lf 1204359) (lf 1204359)) (node (lf 14966579355) (lf 918828887755554860) (lf 14966579355) (lf 14966579355)) (node (lf 114912455614601) (lf 7674512142180183867400) (lf 114912455614601) (lf 114912455614601)) (node (lf 1076488969238724782) (lf 7674737344151785357360) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 112710479126669) (lf 15704342539) (lf 112710479126669) (lf 112710479126669)) (node (lf 90067113590792198824411146) (lf 128655075131446) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 828743704692031500) (lf 16040845519) (lf 16040845519)) (lf 3318163)) (node (node (lf 14161191059) (lf 6863008536317934354460) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 15435874368) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311240331416) (lf 7969849205141493235732) (lf 119311240331416) (lf 119311240331416)) (lf 3178801)) (node (node (lf 88520954912905) (lf 524328) (lf 88520954912905) (lf 88520954912905)) (node (lf 5033746499) (lf 1053958869091172436) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 7305703374689027883040) (lf 61029808136231) (lf 61029808136231)) (lf 3342687))) (node (node (node (lf 172037) (lf 12214919222) (lf 172037) (lf 172037)) (node (lf 88521290514584) (lf 94566053756972) (lf 88521290514584) (lf 88521290514584)) (node (lf 58829174300739) (lf 6493974564656153624584) (lf 58829174300739) (lf 58829174300739)) (node (lf 1007715) (lf 127556906319946) (lf 1007715) (lf 1007715))) (node (node (lf 1187979) (lf 1026904284635398168) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 8633977048683239768122) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 7305631306099873546252) (lf 6107603027) (lf 6107603027)) (lf 3293453)) (node (node (lf 117108525670547) (lf 85770363207708) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 954873080219074632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 7305604289999667413014) (lf 122610245066907) (lf 122610245066907)) (lf 3162431)) (node (node (lf 50031738724379) (lf 1053958868151468072) (lf 50031738724379) (lf 50031738724379)) (node (lf 14295867587) (lf 125358956118106) (lf 14295867587) (lf 14295867587)) (node (lf 135805726941383) (lf 101166210170918) (lf 135805726941383) (lf 135805726941383)) (lf 3482023))) (node (node (node (lf 1122313) (lf 13422878792) (lf 1122313) (lf 1122313)) (node (lf 368675) (lf 1035922480751755308) (lf 368675) (lf 368675)) (node (lf 8634058123378647646346) (lf 101164196904968) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147495) (lf 8191264204709729747014) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957193) (lf 900803496411463704) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622121) (lf 128655343566906) (lf 35737416622121) (lf 35737416622121)) (node (lf 1531274456545771540) (lf 127555697999884) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 3293463)) (node (node (lf 84022336846697872777953286) (lf 85769960734748) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104749883086422042) (lf 8634031101774372962380) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913148743045081579550) (lf 972878684648833046) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3457353)) (node (node (lf 18143888236565) (lf 128651317035048) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276964814980) (lf 15436021862) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 109412288176133265261609034) (lf 7674755353052736733222) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 83571944112152) (lf 155659) (lf 155659)) (node (lf 2080595991) (lf 94566053576748) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 7453115184498247565320) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324303) (lf 909835981346619434) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 614411) (lf 8456421387) (lf 614411) (lf 614411)) (node (lf 127005875298467) (lf 918834385313693750) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 1044949471886704648) (lf 6375989319) (lf 6375989319)) (node (lf 893021) (lf 1044957173300052048) (lf 893021) (lf 893021))) (node (node (lf 7674638256168252833928) (lf 1053928081825529884) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388627) (lf 1053958868151468096) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 7305658332095684329492) (lf 66526426882121) (lf 66526426882121)) (lf 3162407)) (node (node (lf 48929945329673) (lf 94566053412904) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911309471) (lf 116556286312532) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772442819) (lf 7969849208440028119066) (lf 15772442819) (lf 15772442819)) (lf 3408215))) (node (node (node (lf 1335435) (lf 9060401192) (lf 1335435) (lf 1335435)) (node (lf 1318945) (lf 8633995055385167888428) (lf 1318945) (lf 1318945)) (node (lf 14564335817) (lf 8781316786604770230280) (lf 14564335817) (lf 14564335817)) (node (lf 1958097) (lf 7969930285327948841008) (lf 1958097) (lf 1958097))) (node (node (lf 112711552835717) (lf 1032199) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288703019) (lf 1035927978309894198) (lf 3288703019) (lf 3288703019)) (node (lf 12396576851988690042896) (lf 7674512144379207122956) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3547567)) (node (node (lf 12013756563) (lf 837755296893321244) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 1035953265466703936) (lf 101717107957911) (lf 101717107957911)) (node (lf 52233044189259) (lf 1044943975133790228) (lf 52233044189259) (lf 52233044189259)) (lf 3309873)) (node (node (lf 119309428007061) (lf 8456241192) (lf 119309428007061) (lf 119309428007061)) (node (lf 1630403) (lf 1026940568519524438) (lf 1630403) (lf 1630403)) (node (lf 13208400238163494748198) (lf 972878685319921696) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457381))) (node (node (node (lf 10000375941) (lf 981886979388424203) (lf 10000375941) (lf 10000375941)) (node (lf 1335331) (lf 8486484153190006341676) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 7674566185375712411656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 127557845844056) (lf 811059) (lf 811059))) (node (node (lf 1695889) (lf 774702704563159064) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 116560715481146) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 7305658327697637818380) (lf 14698586323) (lf 14698586323)) (lf 3244303)) (node (node (lf 117108525670533) (lf 900805695434719260) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 125357748158536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489244826) (lf 7674566193072293806102) (lf 122060489244826) (lf 122060489244826)) (lf 3408193)) (node (node (lf 87421711769747) (lf 14630469672) (lf 87421711769747) (lf 87421711769747)) (node (lf 15369609417) (lf 14630764634) (lf 15369609417) (lf 15369609417)) (node (lf 8781695141208057757862) (lf 7969786164642314584102) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473779))) (node (node (node (lf 40134926016521) (lf 109960223506504) (lf 40134926016521) (lf 40134926016521)) (node (lf 335877) (lf 7527109351664846848054) (lf 335877) (lf 335877)) (node (lf 51132727140365) (lf 7674638242969750470664) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523800663) (lf 1044949476047454278) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731785) (lf 954846691940007960) (lf 2214731785) (lf 2214731785)) (node (lf 91880723694654925561987088) (lf 1053944575842664506) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564368533) (lf 1044943974596919308) (lf 14564368533) (lf 14564368533)) (lf 3195163)) (node (node (lf 100615582834835) (lf 126454307012636) (lf 100615582834835) (lf 100615582834835)) (node (lf 12752216218) (lf 119860458373196) (lf 12752216218) (lf 12752216218)) (node (lf 14967062686) (lf 7453376400973216923670) (lf 14967062686) (lf 14967062686)) (lf 3244363)) (node (node (lf 51129505521685) (lf 819749698637578284) (lf 51129505521685) (lf 51129505521685)) (node (lf 47834058006599) (lf 1032312) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411962059) (lf 1044949473899970598) (lf 131407411962059) (lf 131407411962059)) (lf 3441021)))) (node (node (node (node (lf 548883) (lf 774704900767711243) (lf 548883) (lf 548883)) (node (lf 6375596055) (lf 900814489246040108) (lf 6375596055) (lf 6375596055)) (node (lf 1477229061658452038) (lf 8781280757807751200776) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 13503584176538449985582) (lf 127557845057578) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1155085) (lf 1026940568519524363) (lf 1155085) (lf 1155085)) (node (lf 1035927981531652230) (lf 116560447045686) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448519) (lf 1044957168468213768) (lf 14027448519) (lf 14027448519)) (node (lf 14093884496544902529118) (lf 1071984269159415896) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3422724115) (lf 7822194192156302082076) (lf 3422724115) (lf 3422724115)) (node (lf 20669939732) (lf 125351037157440) (lf 20669939732) (lf 20669939732)) (node (lf 48933972287513) (lf 828759098391920660) (lf 48933972287513) (lf 48933972287513)) (lf 3309863)) (node (node (lf 84122774184073) (lf 102258876825640) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015844126878) (lf 126458065109076) (lf 105015844126878) (lf 105015844126878)) (node (lf 195720318328930) (lf 1044943975536443418) (lf 195720318328930) (lf 195720318328930)) (lf 3359067))) (node (node (node (lf 1597603) (lf 837764092583575563) (lf 1597603) (lf 1597603)) (node (lf 35736342700049) (lf 116559775957036) (lf 35736342700049) (lf 35736342700049)) (node (lf 14564270217) (lf 828744803935240200) (lf 14564270217) (lf 14564270217)) (node (lf 1908913) (lf 972881985465417790) (lf 1908913) (lf 1908913))) (node (node (lf 7527046280383705464964) (lf 9329164408) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288702989) (lf 954865381221597242) (lf 3288702989) (lf 3288702989)) (node (lf 14027448525) (lf 8781316788803793485836) (lf 14027448525) (lf 14027448525)) (lf 3227913)) (node (node (lf 1946329107) (lf 900805692213428252) (lf 1946329107) (lf 1946329107)) (node (lf 101717107859607) (lf 126452293746752) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905947) (lf 7969930269934786052116) (lf 52232909905947) (lf 52232909905947)) (lf 3522869)) (node (node (lf 119309428007049) (lf 109959619084328) (lf 119309428007049) (lf 119309428007049)) (node (lf 13624729795) (lf 15704342614) (lf 13624729795) (lf 13624729795)) (node (lf 135805726957799) (lf 1044943975939096608) (lf 135805726957799) (lf 135805726957799)) (lf 3359083))) (node (node (node (lf 73735) (lf 109960223064128) (lf 73735) (lf 73735)) (node (lf 2886000675) (lf 126455380754476) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 747672307753074696) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 130857454469230) (lf 2023635) (lf 2023635))) (node (node (lf 1302663) (lf 100065759117336) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 12482953274) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 891789696731267084) (lf 14698569875) (lf 14698569875)) (lf 3178773)) (node (node (lf 954846693886673028) (lf 116558702215196) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416630936) (lf 13422805064) (lf 12416630936) (lf 12416630936)) (node (lf 6241869909) (lf 7674593214670058078230) (lf 6241869909) (lf 6241869909)) (lf 3457347)) (node (node (lf 120407060603027) (lf 15301640232) (lf 120407060603027) (lf 120407060603027)) (node (lf 15369576581) (lf 1035947769519194202) (lf 15369576581) (lf 15369576581)) (node (lf 15638257893) (lf 936849888703545382) (lf 15638257893) (lf 15638257893)) (lf 3375481))) (node (node (node (lf 79791760605869320014209030) (lf 1026932871938015243) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10773348923201055637508) (lf 8486340043499488362550) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 114912724082829) (lf 972878683709308936) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986667575) (lf 1044957172628963398) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436088337) (lf 125354526933016) (lf 5436088337) (lf 5436088337)) (node (lf 11879702701) (lf 13422362688) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 1044953870201716748) (lf 48934106488855) (lf 48934106488855)) (lf 3391773)) (node (node (lf 819738705199775878) (lf 8634103132980131954716) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 35738356244535) (lf 126457528238156) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 7674755344256643710998) (lf 1859683) (lf 1859683)) (lf 3391821)) (node (node (lf 88521223397517) (lf 8043618180232095678508) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630687948871) (lf 126452293894246) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772434634) (lf 1044957170481479718) (lf 15772434634) (lf 15772434634)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 981870486713761803) (lf 1138821) (lf 1138821)) (node (lf 12819112095) (lf 8633977040986658373676) (lf 12819112095) (lf 12819112095)) (node (lf 15638012103) (lf 6493920521460625080328) (lf 15638012103) (lf 15638012103)) (node (lf 16040943823) (lf 936849889374634032) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017446539126980612) (lf 15301959780) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786663433) (lf 119858981978166) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972619) (lf 5903624713299868942348) (lf 14966972619) (lf 14966972619)) (lf 3187075)) (node (node (lf 5570224147) (lf 8486276978811053899804) (lf 5570224147) (lf 5570224147)) (node (lf 65424633159703) (lf 1053962166686400576) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307448473) (lf 891813891221798932) (lf 119311307448473) (lf 119311307448473)) (lf 3244331)) (node (node (lf 119307817394327) (lf 981886979388424232) (lf 119307817394327) (lf 119307817394327)) (node (lf 175926223028256) (lf 8634103163766457532500) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808365639) (lf 7305658338692754096160) (lf 61029808365639) (lf 61029808365639)) (lf 3162463))) (node (node (node (lf 1409359877) (lf 981879282806915079) (lf 1409359877) (lf 1409359877)) (node (lf 88521357631641) (lf 954857687458938924) (lf 88521357631641) (lf 88521357631641)) (node (lf 128107668906121) (lf 5903651732698609958920) (lf 128107668906121) (lf 128107668906121)) (node (lf 1007735) (lf 127556637884486) (lf 1007735) (lf 1007735))) (node (node (lf 385055) (lf 819738698689347608) (lf 385055) (lf 385055)) (node (lf 1417356) (lf 1053944574500143162) (lf 1417356) (lf 1417356)) (node (lf 14027432081) (lf 1044917586317459468) (lf 14027432081) (lf 14027432081)) (lf 3178765)) (node (node (lf 5704491029) (lf 10469507100) (lf 5704491029) (lf 5704491029)) (node (lf 105015642841239) (lf 112163608428616) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357961242) (lf 1044957169273520148) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522871)) (node (node (lf 7969822186296669536392) (lf 112158239719464) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 15235375299) (lf 1053967664244621398) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288167) (lf 8191327234213792120864) (lf 135805324288167) (lf 135805324288167)) (lf 3162479))) (node (node (node (lf 1122439) (lf 524299) (lf 1122439) (lf 1122439)) (node (lf 12013854883) (lf 8634103141776224976940) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 7453232278088559411208) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 8191327250706466537534) (lf 1728691) (lf 1728691))) (node (node (lf 1695903) (lf 10201071640) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 8634058113476532584506) (lf 12819226791) (lf 12819226791)) (node (lf 51133264076821) (lf 8191147079233580695564) (lf 51133264076821) (lf 51133264076821)) (lf 3162391)) (node (node (lf 30238247673875) (lf 954848891365916700) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638576050203) (lf 109959619477576) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820701) (lf 7674638250666331865110) (lf 6241820701) (lf 6241820701)) (lf 3260743)) (node (node (lf 6862900449933387776138) (lf 1032232) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15369674885) (lf 128658162139236) (lf 15369674885) (lf 15369674885)) (node (lf 1925227) (lf 1071957877524906022) (lf 1925227) (lf 1925227)) (lf 3473785))) (node (node (node (lf 7379382255801213173892) (lf 14228185172) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 30239724199971) (lf 954863182198341686) (lf 30239724199971) (lf 30239724199971)) (node (lf 1695823) (lf 7969849198544423469064) (lf 1695823) (lf 1695823)) (node (lf 25233924214) (lf 8191327257303536304202) (lf 25233924214) (lf 25233924214))) (node (node (lf 11879456909) (lf 10201579544) (lf 11879456909) (lf 11879456909)) (node (lf 450611) (lf 981896874993221696) (lf 450611) (lf 450611)) (node (lf 65427317907479) (lf 7305586274501646270484) (lf 65427317907479) (lf 65427317907479)) (lf 3211553)) (node (node (lf 18143619768341) (lf 1053928082765594652) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956087) (lf 8634103159368411021388) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181459523) (lf 1044953870872805398) (lf 7181459523) (lf 7181459523)) (lf 3211601)) (node (node (lf 87971467575436) (lf 837764096744439852) (lf 87971467575436) (lf 87971467575436)) (node (lf 98531217821735768159698950) (lf 101166210834470) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742765) (lf 972874282441244714) (lf 7315742765) (lf 7315742765)) (lf 3539327))))) (node (node (node (node (node (lf 155653) (lf 1105931) (lf 155653) (lf 155653)) (node (lf 2214846487) (lf 11543248940) (lf 2214846487) (lf 2214846487)) (node (lf 1035941177416278150) (lf 6493884492663606050824) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69826438324327) (lf 15570763818) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 106507) (lf 119855827861590) (lf 106507) (lf 106507)) (node (lf 88859811120685952419553286) (lf 100063611715638) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302214727) (lf 1044943974328483848) (lf 5302214727) (lf 5302214727)) (node (lf 1007707) (lf 8191327260602071187536) (lf 1007707) (lf 1007707))) (node (node (lf 11879587985) (lf 85767678656540) (lf 11879587985) (lf 11879587985)) (node (lf 3959840787) (lf 116554004594752) (lf 3959840787) (lf 3959840787)) (node (lf 48934106603593) (lf 7305631310497920057364) (lf 48934106603593) (lf 48934106603593)) (lf 3195173)) (node (node (lf 48929945346057) (lf 954857684640038952) (lf 48929945346057) (lf 48929945346057)) (node (lf 96111964126363120197550110) (lf 14227783764) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772475619) (lf 7305658335394219212826) (lf 15772475619) (lf 15772475619)) (lf 3490133))) (node (node (node (lf 1335431) (lf 102258474024971) (lf 1335431) (lf 1335431)) (node (lf 12819095703) (lf 8043699245025388494892) (lf 12819095703) (lf 12819095703)) (node (lf 128107668906183) (lf 7969660047360073564168) (lf 128107668906183) (lf 128107668906183)) (node (lf 1958121) (lf 7969885249331675054128) (lf 1958121) (lf 1958121))) (node (node (lf 112711552868493) (lf 1106040) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 12214796342) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 7010429357724455305228) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3350935)) (node (node (lf 10403111059) (lf 819740898383806492) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503480342) (lf 15704342592) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564262040) (lf 7674737328758622568468) (lf 14564262040) (lf 14564262040)) (lf 3211569)) (node (node (lf 101715631349909) (lf 125351036977192) (lf 101715631349909) (lf 101715631349909)) (node (lf 5570617411) (lf 1053958869493825620) (lf 5570617411) (lf 5570617411)) (node (lf 65427854647335) (lf 7674638256163890004000) (lf 65427854647335) (lf 65427854647335)) (lf 3514795))) (node (node (node (lf 9463472261) (lf 900822189115768890) (lf 9463472261) (lf 9463472261)) (node (lf 88521290514576) (lf 94566456410156) (lf 88521290514576) (lf 88521290514576)) (node (lf 99739700883462732043010058) (lf 828750301493461000) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007699) (lf 972891881070067792) (lf 1007699) (lf 1007699))) (node (node (lf 1187975) (lf 1053925882802274328) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 900822188511789114) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 7453205258689818394636) (lf 6107619411) (lf 6107619411)) (lf 3326221)) (node (node (lf 86321931657349) (lf 109961632350236) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 13422477384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 8191048005539336503318) (lf 122610245001371) (lf 122610245001371)) (lf 3309887)) (node (node (lf 85231410240267290920763402) (lf 116556688949288) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15369609411) (lf 126458467762266) (lf 15369609411) (lf 15369609411)) (node (lf 131407143297191) (lf 828759099599880230) (lf 131407143297191) (lf 131407143297191)) (lf 3359091))) (node (node (node (lf 22541666164741) (lf 13422911560) (lf 22541666164741) (lf 22541666164741)) (node (lf 827427) (lf 1053936878858616876) (lf 827427) (lf 827427)) (node (lf 8634058124478159274122) (lf 891787497708011528) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147479) (lf 1044946177512521798) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731789) (lf 112160387203096) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605737) (lf 12483231802) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531274456747122708) (lf 1071957875780075532) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 3326231)) (node (node (lf 84023517438318590189256710) (lf 85770363387932) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911276699) (lf 13690912844) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913288357382577569822) (lf 127555698081814) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3490121)) (node (node (lf 18143888236557) (lf 8456699944) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630279) (lf 15436071014) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261412394) (lf 1044946175365038118) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3375485)))) (node (node (node (node (lf 286731) (lf 83568655269899) (lf 286731) (lf 286731)) (node (lf 4228112411) (lf 94566456229932) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 7674476113383164837896) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291535) (lf 936857579513495594) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155211) (lf 14630469639) (lf 1155211) (lf 1155211)) (node (lf 819750800901554310) (lf 112162400469046) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 8191327221019652587528) (lf 7449731143) (lf 7449731143)) (node (lf 208915397443676) (lf 1071984268622544976) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1204243) (lf 85770363011100) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 116556286296128) (lf 12550824099) (lf 12550824099)) (node (lf 48934106505241) (lf 7674593213570546450452) (lf 48934106505241) (lf 48934106505241)) (lf 3211559)) (node (node (lf 48930482233353) (lf 837769590141796392) (lf 48930482233353) (lf 48930482233353)) (node (lf 860289795624386718) (lf 119860995244116) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772442787) (lf 8191210137324945391642) (lf 15772442787) (lf 15772442787)) (lf 3424599))) (node (node (node (lf 1597579) (lf 1105960) (lf 1597579) (lf 1597579)) (node (lf 35736342749213) (lf 918828890037256236) (lf 35736342749213) (lf 35736342749213)) (node (lf 15638077641) (lf 5903633718300100444168) (lf 15638077641) (lf 15638077641)) (node (lf 1958065) (lf 8191327243009885143088) (lf 1958065) (lf 1958065))) (node (node (lf 112711552966797) (lf 1106046) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131661) (lf 1053942376819408950) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513254010252525584) (lf 7969660049559096819724) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3383707)) (node (node (lf 14161240211) (lf 102265050841116) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 1053967664244621376) (lf 105015777091751) (lf 105015777091751)) (node (lf 52233044189211) (lf 8781541973183208931348) (lf 52233044189211) (lf 52233044189211)) (lf 3391797)) (node (node (lf 101715631349897) (lf 13422362664) (lf 101715631349897) (lf 101715631349897)) (node (lf 1663171) (lf 119855223881814) (lf 1663171) (lf 1663171)) (node (lf 131407277777123) (lf 127555698163744) (lf 131407277777123) (lf 131407277777123)) (lf 3539301))) (node (node (node (lf 1155205) (lf 12482723847) (lf 1155205) (lf 1155205)) (node (lf 319523) (lf 8634058105779951190060) (lf 319523) (lf 319523)) (node (lf 113813212455107) (lf 8191075019440519381000) (lf 113813212455107) (lf 113813212455107)) (node (lf 679987) (lf 1071975470918910040) (lf 679987) (lf 679987))) (node (node (lf 1302667) (lf 8043555118842196099096) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 8634031091878768312378) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 7674593209172499939340) (lf 14295916739) (lf 14295916739)) (lf 3260687)) (node (node (lf 702645114753925252) (lf 918820091662532636) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 126457259802696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489179290) (lf 1044923084546768918) (lf 122060489179290) (lf 122060489179290)) (lf 3440961)) (node (node (lf 102815008792731) (lf 1053962166686400552) (lf 102815008792731) (lf 102815008792731)) (node (lf 13758963845) (lf 8486529214475047567450) (lf 13758963845) (lf 13758963845)) (node (lf 9076843046387410583718) (lf 855785095410728998) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506547))) (node (node (node (lf 79790579942186610048679940) (lf 954875276826345483) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 827433) (lf 7822257256844736544822) (lf 827433) (lf 827433)) (node (lf 59928820162573) (lf 891813890416492552) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523800631) (lf 8191327255104513048646) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473609) (lf 10201251864) (lf 3288473609) (lf 3288473609)) (node (lf 11215841098488869093392) (lf 102263038083130) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118761551708308) (lf 1044946173620207628) (lf 118761551708308) (lf 118761551708308)) (lf 3244315)) (node (node (lf 100615985504407) (lf 128653330300956) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550815898) (lf 8412697194487219961932) (lf 12550815898) (lf 12550815898)) (node (lf 122610177917086) (lf 7674737329858134196246) (lf 122610177917086) (lf 122610177917086)) (lf 3260747)) (node (node (lf 10478164982626875818004) (lf 837764092986343468) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 56630151028807) (lf 1053967665184194660) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857656139978) (lf 8191327237512327004198) (lf 130857656139978) (lf 130857656139978)) (lf 3473789)))) (node (node (node (node (lf 548899) (lf 837755296490422283) (lf 548899) (lf 548899)) (node (lf 6375858207) (lf 8043681230626878980140) (lf 6375858207) (lf 6375858207)) (node (lf 1477229061188665352) (lf 5534689829625983565832) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 13503584176538181550126) (lf 1071975465952673834) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 42334217805837) (lf 15301640199) (lf 42334217805837) (lf 42334217805837)) (node (lf 8486322024707295297670) (lf 954863185017077814) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966989007) (lf 1071984263790706696) (lf 14966989007) (lf 14966989007)) (node (lf 14093884496544902529086) (lf 1071984269562069086) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5570207763) (lf 774704903586414620) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 8456421440) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 7305703368091958116372) (lf 66526426865689) (lf 66526426865689)) (lf 3326247)) (node (node (lf 101715094462613) (lf 918836583665713192) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015575691422) (lf 128657088397396) (lf 105015575691422) (lf 105015575691422)) (node (lf 15638241507) (lf 8781623041275036631066) (lf 15638241507) (lf 15638241507)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 900814492534374444) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 87045020344130017658339344) (lf 8486457131592242069548) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15638012041) (lf 7305586267904576503816) (lf 15638012041) (lf 15638012041)) (node (lf 15638077617) (lf 127556101013566) (lf 15638077617) (lf 15638077617))) (node (node (lf 253969) (lf 702645109048705048) (lf 253969) (lf 253969)) (node (lf 1441965) (lf 102260353269818) (lf 1441965) (lf 1441965)) (node (lf 14027448521) (lf 7305586270103599759372) (lf 14027448521) (lf 14027448521)) (lf 3260681)) (node (node (lf 5704425491) (lf 918820090991345692) (lf 5704425491) (lf 5704425491)) (node (lf 135802102669479) (lf 128650914381888) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 1044949472692011028) (lf 52232909840411) (lf 52232909840411)) (lf 3359031)) (node (node (lf 6789122479188201341064) (lf 954875276826345512) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14161600707) (lf 983126) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 7674755349754201849888) (lf 131407277777095) (lf 131407277777095)) (lf 3391851))) (node (node (node (lf 188423) (lf 112155286831115) (lf 188423) (lf 188423)) (node (lf 3422871587) (lf 128654404042796) (lf 3422871587) (lf 3422871587)) (node (lf 129206375243971) (lf 6494001586253917896712) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023603) (lf 7969885257028256448574) (lf 2023603) (lf 2023603))) (node (node (lf 1433735) (lf 8486340027006813945880) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 102263037804602) (lf 11879702695) (lf 11879702695)) (node (lf 981901281160872082) (lf 972854491231895564) (lf 981901281160872082) (lf 981901281160872082)) (lf 3195157)) (node (node (lf 954848892909928580) (lf 8412670146501176623132) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416630936) (lf 8634112164368642523208) (lf 12416630936) (lf 12416630936)) (node (lf 6241869901) (lf 7969741119849947774998) (lf 6241869901) (lf 6241869901)) (lf 3162439)) (node (node (lf 120409073885339) (lf 15435874344) (lf 120409073885339) (lf 120409073885339)) (node (lf 15369674957) (lf 1053962168028708954) (lf 15369674957) (lf 15369674957)) (node (lf 15638257865) (lf 972878685722574886) (lf 15638257865) (lf 15638257865)) (lf 3408249))) (node (node (node (lf 110511187370117) (lf 116557292945492) (lf 110511187370117) (lf 110511187370117)) (node (lf 30239321546787) (lf 8633913996089433210934) (lf 30239321546787) (lf 30239321546787)) (node (lf 13758980237) (lf 999900281473581064) (lf 13758980237) (lf 13758980237)) (node (lf 16577781943) (lf 1071984267951456326) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436219409) (lf 126454038577176) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 1035937872303685696) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470487) (lf 8781623033578455236620) (lf 52232641470487) (lf 52232641470487)) (lf 3490077)) (node (node (lf 819742003801809030) (lf 1026906485403975708) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 69823350956091) (lf 128656551526476) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 7969930271034297679894) (lf 6913040483) (lf 6913040483)) (lf 3457357)) (node (node (lf 86322065875085) (lf 102266124582956) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 128651317149802) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857656139978) (lf 1071984265803972646) (lf 130857656139978) (lf 130857656139978)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 10470088732) (lf 1204357) (lf 1204357)) (node (lf 14966595743) (lf 900814491527741484) (lf 14966595743) (lf 14966595743)) (node (lf 13490512009) (lf 828743704423596040) (lf 13490512009) (lf 13490512009)) (node (lf 16040943791) (lf 972878686393663536) (lf 16040943791) (lf 16040943791))) (node (node (lf 81000834017453136196747268) (lf 15436144742) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288670217) (lf 8412697182392592056374) (lf 3288670217) (lf 3288670217)) (node (lf 16040714443) (lf 6124985642184786214924) (lf 16040714443) (lf 16040714443)) (lf 3195139)) (node (node (lf 10134659219) (lf 8633850931400998748188) (lf 10134659219) (lf 10134659219)) (node (lf 11437260579116744491030) (lf 119854821228608) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564360392) (lf 936849887495585812) (lf 14564360392) (lf 14564360392)) (lf 3260715)) (node (node (lf 101715094462601) (lf 12482723880) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441187619047604256) (lf 1026937271326900308) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808365607) (lf 7674593220167616217120) (lf 61029808365607) (lf 61029808365607)) (lf 3244383))) (node (node (node (lf 73733) (lf 981879282806915083) (lf 73733) (lf 73733)) (node (lf 88521223381137) (lf 981879282807259180) (lf 88521223381137) (lf 88521223381137)) (node (lf 8560262142083443769480) (lf 7305604282303086018568) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 974947) (lf 936859785516154954) (lf 974947) (lf 974947))) (node (node (lf 647199) (lf 837753097467265048) (lf 647199) (lf 647199)) (node (lf 11812577420) (lf 102262634971194) (lf 11812577420) (lf 11812577420)) (node (lf 941365585509941392) (lf 7305604284502109274124) (lf 941365585509941392) (lf 941365585509941392)) (lf 3195149)) (node (node (lf 83418980732527781374738436) (lf 1026906483658850332) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015642742935) (lf 8633995070778330677320) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357895706) (lf 8781650059574266019860) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3359035)) (node (node (lf 7969822190145161576584) (lf 112158642372648) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 13758963907) (lf 125352782102614) (lf 13758963907) (lf 13758963907)) (node (lf 128108608413863) (lf 1044953871543894048) (lf 128108608413863) (lf 128108608413863)) (lf 3285391))) (node (node (node (lf 1237127) (lf 1138752) (lf 1237127) (lf 1237127)) (node (lf 15235080355) (lf 1026915281094344748) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 7674593206973476683784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135255098540210) (lf 1044953873557159998) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1695919) (lf 1026904284635594776) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 981886981804605498) (lf 16040452263) (lf 16040452263)) (node (lf 1531274456747122770) (lf 855785093665898508) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 3211543)) (node (node (lf 30238650343447) (lf 10469687324) (lf 30238650343447) (lf 30238650343447)) (node (lf 11585104751532957909034) (lf 116561923440716) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241755165) (lf 7969786155846221561878) (lf 6241755165) (lf 6241755165)) (lf 3293511)) (node (node (lf 8043492070650799079562) (lf 125352782102568) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 954875284611940484) (lf 15301804132) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 61030211084363) (lf 7674737338654227218470) (lf 61030211084363) (lf 61030211084363)) (lf 3506553))) (node (node (node (lf 900799099506311300) (lf 14227767307) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 56628540137507) (lf 100061330014262) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465227) (lf 7453376393276635529224) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161176) (lf 1044953874362466378) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14026940557) (lf 1053925884144992280) (lf 14026940557) (lf 14026940557)) (node (lf 483379) (lf 13690830912) (lf 483379) (lf 483379)) (node (lf 103367511432038939215151174) (lf 7674521155976508391444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244321)) (node (node (lf 13745439023113) (lf 1053928083168247836) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956079) (lf 1035940072937799756) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504023779) (lf 8781623039076013375510) (lf 15504023779) (lf 15504023779)) (lf 3244369)) (node (node (lf 86321998758028) (lf 837764097147093036) (lf 86321998758028) (lf 86321998758028)) (node (lf 127007486189767) (lf 5460866824533992112136) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693645) (lf 104465953177642) (lf 7315693645) (lf 7315693645)) (lf 83571943604235))))) (node (node (node (node (node (lf 286725) (lf 702645113813434392) (lf 286725) (lf 286725)) (node (lf 4228128799) (lf 1035922479140831276) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177349128326) (lf 828739306377019400) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076833871) (lf 130854232637482) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 221195) (lf 1106006) (lf 221195) (lf 221195)) (node (lf 88859811120685952352403462) (lf 109963377180726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 7674755336560062316552) (lf 6375989323) (lf 6375989323)) (node (lf 1007675) (lf 1044953874765119568) (lf 1007675) (lf 1007675))) (node (node (lf 14027071633) (lf 10469310492) (lf 14027071633) (lf 14027071633)) (node (lf 12550856883) (lf 14227767360) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882133) (lf 1044923084412551188) (lf 66526426882133) (lf 66526426882133)) (lf 3227941)) (node (node (lf 18143619751945) (lf 11543085096) (lf 18143619751945) (lf 18143619751945)) (node (lf 96114251527134608588390430) (lf 1026937269984608340) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504007363) (lf 7305703371390492999706) (lf 15504007363) (lf 15504007363)) (lf 3539285))) (node (node (node (lf 1597575) (lf 109960223064104) (lf 1597575) (lf 1597575)) (node (lf 14966579351) (lf 112161729380396) (lf 14966579351) (lf 14966579351)) (node (lf 119310502125705) (lf 8191020976244990836744) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040927441) (lf 1044943977012838448) (lf 16040927441) (lf 16040927441))) (node (node (lf 95118293049477) (lf 983051) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884532267569981440010) (lf 12214845494) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 7305577262904345001996) (lf 1712209) (lf 1712209)) (lf 3449251)) (node (node (lf 12013723795) (lf 100066027552796) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091763) (lf 983104) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311240331416) (lf 7969885233938512265236) (lf 119311240331416) (lf 119311240331416)) (lf 3244337)) (node (node (lf 119307817394325) (lf 128649974513704) (lf 119307817394325) (lf 119307817394325)) (node (lf 5570650179) (lf 116556689244244) (lf 5570650179) (lf 5570650179)) (node (lf 13208400242012121219142) (lf 891813892027105312) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391845))) (node (node (node (lf 10000343173) (lf 918836583665713163) (lf 10000343173) (lf 10000343173)) (node (lf 88521290481808) (lf 119858310889516) (lf 88521290481808) (lf 88521290481808)) (node (lf 99740291179273090748661770) (lf 7305631303900850290696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007667) (lf 127557308973136) (lf 1007667) (lf 1007667))) (node (node (lf 1302673) (lf 7379472332187444281368) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 112162668904506) (lf 7449485359) (lf 7449485359)) (node (lf 5839151171) (lf 7674566187574735667212) (lf 5839151171) (lf 5839151171)) (lf 3162383)) (node (node (lf 117108525703317) (lf 8486403079600620503068) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 1035937872303800392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 828750302432985110) (lf 120410684874907) (lf 120410684874907)) (lf 3350935)) (node (node (lf 85232590831888008332066826) (lf 704552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369674947) (lf 128657491050586) (lf 15369674947) (lf 15369674947)) (node (lf 9076870068535266394310) (lf 7305703377987562766374) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391859))) (node (node (node (lf 40133852209157) (lf 1053952273028038728) (lf 40133852209157) (lf 40133852209157)) (node (lf 368681) (lf 1053936879261270060) (lf 368681) (lf 368681)) (node (lf 1679437) (lf 828759097586614280) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 8781560015069509140550) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473613) (lf 116558433779736) (lf 3288473613) (lf 3288473613)) (node (lf 26941055115281) (lf 12483280954) (lf 26941055115281) (lf 26941055115281)) (node (lf 14564368595) (lf 7674737324360576057356) (lf 14564368595) (lf 14564368595)) (lf 3522841)) (node (node (lf 84023517546408279848181766) (lf 119857237147676) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12752216242) (lf 1026932871938097228) (lf 12752216242) (lf 12752216242)) (node (lf 14967062734) (lf 7969849206241004863510) (lf 14967062734) (lf 14967062734)) (lf 3162443)) (node (node (lf 15944730714125) (lf 6863008545114027376684) (lf 15944730714125) (lf 15944730714125)) (node (lf 47833655337027) (lf 15704457322) (lf 47833655337027) (lf 47833655337027)) (node (lf 109412288167125515646877738) (lf 7969930279830390702118) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391869)))) (node (node (node (node (lf 548875) (lf 10201653272) (lf 548875) (lf 548875)) (node (lf 6375596059) (lf 7527172396562072010796) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 8190984947447971807240) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438291503) (lf 127556636950570) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269899) (lf 14630838362) (lf 1269899) (lf 1269899)) (node (lf 1035923583015338118) (lf 8412634131997808754742) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 1044953869933281288) (lf 7449862223) (lf 7449862223)) (node (lf 69826975227999) (lf 1044957173836922968) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1543675923) (lf 6862963500321660567580) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 116556688949312) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882073) (lf 1044926382947483668) (lf 66526426882073) (lf 66526426882073)) (lf 3227943)) (node (node (lf 10330573015638421438472) (lf 100059853537320) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015844192430) (lf 8412697198885266473044) (lf 105015844192430) (lf 105015844192430)) (node (lf 1876069) (lf 7453376403172240179226) (lf 1876069) (lf 1876069)) (lf 3490135))) (node (node (node (lf 1335443) (lf 327691) (lf 1335443) (lf 1335443)) (node (lf 35736342732825) (lf 918828890439909420) (lf 35736342732825) (lf 35736342732825)) (node (lf 14027399305) (lf 6124994647185017716744) (lf 14027399305) (lf 14027399305)) (node (lf 16040730801) (lf 1044953872617635888) (lf 16040730801) (lf 16040730801))) (node (node (lf 6346382602072256233604) (lf 1032203) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3020251149) (lf 100064014827574) (lf 3020251149) (lf 3020251149)) (node (lf 1513254010252492816) (lf 8191020978444014092300) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3178761)) (node (node (lf 7748434236364146507923) (lf 8633913981795782049820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 125352782102592) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133398212635) (lf 7674755343157132083220) (lf 51133398212635) (lf 51133398212635)) (lf 3424565)) (node (node (lf 119307817394313) (lf 1053952271081603112) (lf 119307817394313) (lf 119307817394313)) (node (lf 1728707) (lf 15301640278) (lf 1728707) (lf 1728707)) (node (lf 128108608643271) (lf 7969849211738563002400) (lf 128108608643271) (lf 128108608643271)) (lf 3424615))) (node (node (node (lf 1220741) (lf 12482723851) (lf 1220741) (lf 1220741)) (node (lf 352291) (lf 981879285223211052) (lf 352291) (lf 352291)) (node (lf 120410416455883) (lf 1044923083607244808) (lf 120410416455883) (lf 120410416455883)) (node (lf 13651140118577370775602) (lf 127558248497246) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1433739) (lf 8412490000317058220056) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 954865383637680186) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 1044926382410612748) (lf 14295916691) (lf 14295916691)) (lf 3293455)) (node (node (lf 7822122132367603810436) (lf 112160655638556) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416630936) (lf 128656283091016) (lf 12416630936) (lf 12416630936)) (node (lf 120410617757850) (lf 828753600967917590) (lf 120410617757850) (lf 120410617757850)) (lf 3522881)) (node (node (lf 120407194837147) (lf 119854821228584) (lf 120407194837147) (lf 120407194837147)) (node (lf 15369674953) (lf 8634103167064992415834) (lf 15369674953) (lf 15369674953)) (node (lf 9076870068535266164902) (lf 891813892429758502) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539315))) (node (node (node (lf 79791760533807327459983364) (lf 981896874993221643) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 368645) (lf 837769592020877366) (lf 368645) (lf 368645)) (node (lf 12249124504285601153036) (lf 909828288926007304) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986798679) (lf 1044953874094030918) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957257) (lf 83570937479192) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 918844280247222336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775721031) (lf 8191291194421656813580) (lf 52232775721031) (lf 52232775721031)) (lf 3277083)) (node (node (lf 6715326495144419672198) (lf 10469965852) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 104466155454618) (lf 8634058123372137234508) (lf 104466155454618) (lf 104466155454618)) (node (lf 14966964382) (lf 7969885235038023893014) (lf 14966964382) (lf 14966964382)) (lf 3293515)) (node (node (lf 10478164980977407000588) (lf 7379535393577343860780) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 56630687899719) (lf 1053967665586847844) (lf 56630687899719) (lf 56630687899719)) (node (lf 15973834978) (lf 1044953871946547238) (lf 15973834978) (lf 15973834978)) (lf 3506557)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848888546885643) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829787) (lf 109962706092076) (lf 10805829787) (lf 10805829787)) (node (lf 14027399367) (lf 5903624711100845686792) (lf 14027399367) (lf 14027399367)) (node (lf 110621361574202983892762670) (lf 127558247759914) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 80999653353768227677749252) (lf 15301927012) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288670247) (lf 12214517814) (lf 3288670247) (lf 3288670247)) (node (lf 16040730831) (lf 5534689831825006821388) (lf 16040730831) (lf 16040730831)) (lf 14093884496544902398014)) (node (node (lf 1812127763) (lf 94568469331996) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 14630469696) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426767385) (lf 7674638249566820237332) (lf 66526426767385) (lf 66526426767385)) (lf 3162411)) (node (node (lf 88520954929289) (lf 954865381221548072) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356162593) (lf 14228062292) (lf 35738356162593) (lf 35738356162593)) (node (lf 15571132642) (lf 6494001599448057430048) (lf 15571132642) (lf 15571132642)) (lf 3440987))) (node (node (node (lf 1089541) (lf 918828887084204043) (lf 1089541) (lf 1089541)) (node (lf 10625473221738958618640) (lf 8634031084182186917932) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 119311039013001) (lf 7969669054559328321544) (lf 119311039013001) (lf 119311039013001)) (node (lf 1712305) (lf 936857586492899398) (lf 1712305) (lf 1712305))) (node (node (lf 385041) (lf 85772107743256) (lf 385041) (lf 385041)) (node (lf 11812577420) (lf 12482773050) (lf 11812577420) (lf 11812577420)) (node (lf 14027432137) (lf 7674521151578461880332) (lf 14027432137) (lf 14027432137)) (lf 3293449)) (node (node (lf 1946361877) (lf 954848888547180572) (lf 1946361877) (lf 1946361877)) (node (lf 135802102669463) (lf 128651317035072) (lf 135802102669463) (lf 135802102669463)) (node (lf 50033349713947) (lf 8781587009179482718228) (lf 50033349713947) (lf 50033349713947)) (lf 3408183)) (node (node (lf 7969714099905612644488) (lf 13690830888) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15235342531) (lf 1032278) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777063) (lf 7969930276531855818784) (lf 131407277777063) (lf 131407277777063)) (lf 3441003))) (node (node (node (lf 319495) (lf 116553870213131) (lf 319495) (lf 319495)) (node (lf 6644097059) (lf 11543707692) (lf 6644097059) (lf 6644097059)) (node (lf 129207314784459) (lf 828753600028393480) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859795) (lf 7969903271426765963326) (lf 1859795) (lf 1859795))) (node (node (lf 1695879) (lf 918817891968090136) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 119859250413626) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 7305703363693911605260) (lf 1744981) (lf 1744981)) (lf 3227925)) (node (node (lf 954848893111279748) (lf 8486457122796149047324) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1515672) (lf 1035937873511891016) (lf 1515672) (lf 1515672)) (node (lf 6241869853) (lf 1044926383081701398) (lf 6241869853) (lf 6241869853)) (lf 3211591)) (node (node (lf 120409073901723) (lf 15704342568) (lf 120409073901723) (lf 120409073901723)) (node (lf 14295867525) (lf 119855224127578) (lf 14295867525) (lf 14295867525)) (node (lf 15638241481) (lf 999900283486847014) (lf 15638241481) (lf 15638241481)) (lf 3424633))) (node (node (node (lf 110511187435657) (lf 981901273039798283) (lf 110511187435657) (lf 110511187435657)) (node (lf 56627600613411) (lf 837769594302578742) (lf 56627600613411) (lf 56627600613411)) (node (lf 14027432077) (lf 127555697967112) (lf 14027432077) (lf 14027432077)) (node (lf 16577773750) (lf 8191291228506517274698) (lf 16577773750) (lf 16577773750))) (node (node (lf 9731940489) (lf 128653061865496) (lf 9731940489) (lf 9731940489)) (node (lf 97318457409680) (lf 954875276826345536) (lf 97318457409680) (lf 97318457409680)) (node (lf 47834326425623) (lf 1044957168736649228) (lf 47834326425623) (lf 47834326425623)) (lf 3522845)) (node (node (lf 819742003734659206) (lf 8634112140179386712092) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356211759) (lf 13691191372) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181475939) (lf 8191291199919214952470) (lf 7181475939) (lf 7181475939)) (lf 3490125)) (node (node (lf 88521223348365) (lf 8486340038001930223660) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 891789700288266252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742821) (lf 101166881308714) (lf 7315742821) (lf 7315742821)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 10470121500) (lf 1335429) (lf 1335429)) (node (lf 10671579287) (lf 900814491930394668) (lf 10671579287) (lf 10671579287)) (node (lf 119311039013063) (lf 7305577260705321746440) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911023) (lf 127555698294832) (lf 16040911023) (lf 16040911023))) (node (node (lf 112709673787525) (lf 15435874315) (lf 112709673787525) (lf 112709673787525)) (node (lf 58826892337187) (lf 125356540198966) (lf 58826892337187) (lf 58826892337187)) (node (lf 14966972615) (lf 666609713483513868) (lf 14966972615) (lf 14966972615)) (lf 3227907)) (node (node (lf 10403094675) (lf 774704905868115996) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 119855223881792) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311240331416) (lf 972878684514615316) (lf 119311240331416) (lf 119311240331416)) (lf 3309867)) (node (node (lf 119307280507017) (lf 102262634922024) (lf 119307280507017) (lf 119307280507017)) (node (lf 175926222913568) (lf 1026937271729553492) (lf 175926222913568) (lf 175926222913568)) (node (lf 56631493189671) (lf 1044926383752790048) (lf 56631493189671) (lf 56631493189671)) (lf 3277151))) (node (node (node (lf 1409392645) (lf 11543085063) (lf 1409392645) (lf 1409392645)) (node (lf 725166411895472272) (lf 11543429164) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1663051) (lf 6125039683181291503624) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 972888582535184458) (lf 974931) (lf 974931))) (node (node (lf 647215) (lf 954846689523728408) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 109963645616186) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 6125039685380314759180) (lf 1728595) (lf 1728595)) (lf 3244301)) (node (node (lf 86321931657363) (lf 1035913683047809052) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802505322663) (lf 116561655005256) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584816600607743361050) (lf 1071984264596013076) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3391803)) (node (node (lf 7969822190145161560200) (lf 116554004594728) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 14295834819) (lf 126451891093590) (lf 14295834819) (lf 14295834819)) (node (lf 131407143526599) (lf 8781623044573571514400) (lf 131407143526599) (lf 131407143526599)) (lf 3309935))) (node (node (node (lf 1368199) (lf 954873081225707592) (lf 1368199) (lf 1368199)) (node (lf 124256760676515) (lf 1026915281496997932) (lf 124256760676515) (lf 124256760676515)) (node (lf 8634004080183119200394) (lf 8191102041038283653128) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023543) (lf 7674755370644922777670) (lf 2023543) (lf 2023543))) (node (node (lf 7600842271574581133446) (lf 1053925882802470936) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 125356808634426) (lf 16040583343) (lf 16040583343)) (node (lf 12544200349672429731860) (lf 936849886958714892) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3227927)) (node (node (lf 47832447000599) (lf 1035913683047989276) (lf 47832447000599) (lf 47832447000599)) (node (lf 11585104751532957909018) (lf 8412670172889455689804) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 891813891356016662) (lf 1826911) (lf 1826911)) (lf 3342663)) (node (node (lf 8043618172539877081226) (lf 126451891093544) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1026932878649868420) (lf 15301853284) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 61030211084331) (lf 7969885243834116915238) (lf 61030211084331) (lf 61030211084331)) (lf 3539321))) (node (node (node (lf 900803497552822404) (lf 14228217940) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 56628540203047) (lf 12214337590) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465223) (lf 7674737322161552801800) (lf 5436465223) (lf 5436465223)) (node (lf 25233924184) (lf 8781623067663315697738) (lf 25233924184) (lf 25233924184))) (node (node (lf 10805715081) (lf 774704900767809564) (lf 10805715081) (lf 10805715081)) (node (lf 3959873587) (lf 1035940071326974016) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 1044917586854330388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277089)) (node (node (lf 48929945346069) (lf 85770363666460) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823350956063) (lf 1053954471044661324) (lf 69823350956063) (lf 69823350956063)) (node (lf 15772459235) (lf 1071984264730230806) (lf 15772459235) (lf 15772459235)) (lf 3260753)) (node (node (lf 87971467526284) (lf 900814488306450476) (lf 87971467526284) (lf 87971467526284)) (node (lf 927851487757353094) (lf 5682227753418909384712) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315693613) (lf 114361557975082) (lf 7315693613) (lf 7315693613)) (lf 9060024331))))))
set_option maxRecDepth 524288 in
private def p29539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x88c7eb4eaf8432037a38cc16b025d1b3638c82a68a6f0124757452f8a6e14bc35640c18d9a03027b2c47d1ec93f6e214807c9fb3042424980de9faf0424495c49501bd1c2e385809a9247248c1bd892a9fab065c02e8171003a3dd203cc19300f13f4e15482ec9fa30e5c11a4fcf81123d9a7dbc7550d5d1a8e029808b0d463eda7e6c6eb0ead3f2e02f84210b7a10127d9c3a31f653d367a680c09e3f0b2478f4fc98ef212ba7e3c7570ed31f8c3b4446181221182363c05301821b1c3f086af00e2001c3e34fc585ea037a7a7c0c11e9e0592232c09108c93f0e02f82d501bd3f0610680871f813cb618c8f2c9f83045c7dfc3191ecd3ef601c809a8d9f030436787a10f7e18527ddcf6b0e353ede23e805307463eda7dcc0531f6f10341fb46cb81821b2c7b580708da31b44060451f89d6147a7dac053030205927d9c5e108953ec67b5877c9f5f1b1c06049ed86b627b23e3cf2105051c4e3f487c70c9d1b0e3618712931b0dd44c64fad80a60a6401e806c9f573dac3934fa988ee12f27d3c18101d60a6c1618f2c85e30e5c1784f578d221852796c0531eae1e8438982810022001c7964f5780a61adc3718f569e9b3d341424fa58dbe1bb279bc01701823cdc34e471f8f421c7a7d1c11d1f4505ce02e81729f47017411381708ebf1d1c3af470b8e160302364c6c901813ad606084af1d6a1b1a7d0c74d073d3e7e07d82f69f3b06941ab4f9b9ed61afa151c35b05453e6611082d707253e5e04482a29f2b0b941cf4f9386ea0e6239fc7e90e7d3e4636f86fc9f1f1ef438e4f8d8f021d1c36243ff80c2124c1d583fe8d871e84361474d8fae1d327c5c2d505193e2633d8f878d1a1f543f487e69f0b017408e81729f07130c28a85531e1d1aa635487849f03198433d4f7f8fee1e563f487948faf1f643eb4f7d8d9e03023c1c7e90f053dee0bd83129e030bf4189473d87323c0439e4f7985fe0e0c1af47f38fea1fcc7854f7785fa0d7c39e87f50fa619ea7bac0ff032e01e27b9c4a30ad91a9607b86a48e23015c3668711018218341434f71854a1c660608f370e311c5e3f087169edf094c2d182868e1f1f443874f6d8dfa3dae3e886b29ebf015c14d8f5e9ed3060411a4f6780aa03047a781689ecb03d40604f638fea1cf27aac107048d1af67aa86bc9ec31c647aacf5505d93b760238edc9ebf00ec0364f1d8fc61af2753cf1d05d91ab6327868d1d4e1f1234bc6ad0d2d3d6e3f187189e9b3d343874f4980ae3d6a385c6c70fc21aea352c08d008a02ba351c75f01821a94368469b8e161c4c34d86a30d5e1d747a44f5d8d9603027a4cf4900e11d663e887589eb7094c1414f59874613e41fd4f5780da00140b14f558fc61c927a9c0910922037a7a8cf4f01813d2e7a580c08dbf1f4436f4f4f8dbe3d363e886ca9e971b3476b81628e571a8c3954f4980120fda36dc7e10db53d1e0bc80789e8b015401e80eb03023d0e0368f1b81823c6c3574f418f7a1bba79fc26d175d3ca6794870a9e7b082c0b14f3b8fc21c2a79cc05b00f11bae3f186ea8eab1f843aa4f378fc61b2279ac0c705ed3cce0608f318d8e1a6c797c6f9046d1b8637087bd0e213cb60b1806d1e571b6c794c7e10d5d3c9e37d86d58fc61b52765c0911d953c9635187129e471fdc3dac7e90f693c8638980c10d461b3a0efc08f03bd3c7e129828083bf04940ef4f1d81821c8c78dc7e10d8d01fe02d807e9e33198434a8f179d3e19e278ac0610756100a758c0491d613c4e34a86ad8fe61ab43f2c7e50d193a8604781de8e77142c52243918cc23a821c7c39101b20e3a355c6ab0e753c4612d825d0cb93c3e26f867d8f0a19f4354c6a90fb93c3633186789e17198477d4ef59dea1cf2784c7d50e5b1fa439646a78fae1a9c3a683989e0f0b841cc4f05820e0912781c229072603742b74f018d5a1d2277fc66d0d2d1cd63fa87349dfb08f40a381f89df71a0434b472f8e5e0e6c353874c9df30c4c767c68d1d9e1cba77bc15f06411f263e4864e8f271fd43c94ef58fea1f4a779c10505ed1e263fa87889de31f643974eef8cda0dec18f4eed8a0a3bae26084dc9dd3007401883dc9d670ecc7594ee7812212641d984649dcb1c2c3f087229dc7031c06585688e871f843a14ee18816321276fc06107fd3b7602d80ff034601ea76dc009000a000423f840b09e60fd40b28ed98eb63b5e3de86e09dab16bc2dc865c9da7034406b80349da31a343d48ecf8fb21faa766c06109320ffa765c49b08c93b2625180de8247048c26a4ec7843a15a2762c47d09593b0e01881549d8303fc10c8197048106b607f805b035a01e275fc0ff00b606bc219807a9d7b069c293479b8fc21e6a75dc191023a053a124c0c501a60912121c249018e090a21cc05b087201f275cc0d904893ade02d843500f93ad63f087789d67024424c845c847f087411f4ead81220eb4756456b8926018420b83ab0801159e2b580db0acd3ac602d8103085e01f2757c05b020610bc03d4ead88e2124422e44238926108c1ff4eab8d1a0e643f387e90e953aa62aa8685088217e429c868d0f263a9e3fa87e49d4b1f543d3c7e90f4d3a8e3428555088214fa750c67b0d2a3a7e3e98e9d8fea1fca74dc12d03b93a66333867c899b133426780349d2f1a1c17f837306b92bce588850b15e52a1e54b850b150d) (ReplayFast.packedGroup 6 0x141c83a507b8f721f3283cc1ab03f141de17e8362a0e3022c0449070a0eb3e1c33c50738fae19e2838c5770bcd41be261853ea0db015c3ae87591e4a41ae7ae800d050541a604584890f49408604680f901bd36361d584191dbd35a611a9021012d351602680b09a8335041058d689a8335146a082131b193516108820d042a35126b4c20f041a35a2833c3f71f6e01c2832c21d020e24aa76cc05509f21fb476c8168a0c700fc02a80e520c21fac36d86baa0c307a404b43858b0a17b2162c2c5072e3df43a28384a0bf3edc037505d808a02c282dc21f024a076a74dc5431d35416616b82f6a0af040475bc0491d6d4156108831902c53f0614d8fc09fd707dc1214e77886e0202731c58d1fd5397e29485688b8712542b745bf8b7e12042458e5e8b7f39dc23f8e62876f16fc2e1865c876b0edc1da865c8d9b0224165835b0d99414e7ad82a6a0a33ca41414ced8c6a33b2827c4930801413620f8edea09709347d690499e520a02823c41b0801411624087a4a087017411280dea0833e6c04c503f882201bc81ec6b90f0212ba797c6db1e5d40ee8178392a0730b6417b4eaf80ba3aba81bc467013140d61668f5ca0670bdc06e84bca0630d6c10681c4a05f0e54816c30706d940ae16b82291fad3b261148ec88e0f093c152870704e540a62c285f2a04f186c06f5025823a05da811c2370132408678e86fa8ea7127c20343a987521d4a764c2df1d91407e2bf85f2a03b1b5c35f501b9eda08da80cc3ab202f127c76f4fbd9ed61b5c36f8fbd00dd405617e835ca02710cc03f4439820610e2808c4931dbd403e20d8edea01b16d4203500b82ca402676b8016a00f0eac76f5005862a0d42801c7a50da21abc3af807100120fd27c8c4f1046e3e440b2500182ca1b6c3694fff89f205a27fec0f11ec13fee0f081549ff30eac2034ff7855202ca7fac4a108093f0607682c105563f027efc2df07253d861608f608f8b1e3c3e24fdb86b20e327ecc0fd08ee02ca7e0c24f007a0a947dd806c9f7b04f428281649f731a343a7839a9f6b0ec41d7865c9f67083c3d24faf80da3cac79e4fa785be0e527bcc2c10556093c7b0cf6105491c1e383871a9eef03fc0d18f6f808e3ce27acc11d02e13d5e0c08f3c869710242924343868619541a54f4d891e3d5a385c0850e151f1e02b87c69e8b015c7a646978d021a5a78cc6671eed1c4616887109d87013c76146a3890a1a8a34dc0590d353bfe1028f44854702241514ee1890212ba178c2c505e11fd60458fb28fe30b3c7e047ef80b23dba3f6c4871eb10e4634083908fd708147ef47e980c23f6a3f1c0611fb11f861028fb48fb308147d347d188fe3ee23e7c0851f791f263438f788f871a0478c47c18d023bfa3dfc4111dc101c6029807080db014c036406f80a601ba039c05300e517a634185e88bcb1a0c2f245e78d06179a2f1c6830bc514f6342853c8a731a1429c41c5810e0712140c0570501026e042809a813b021404e42a581120a920e3c087038d072604381c887ef01641fb4097810a025a223c08b088d0fd602c83f487f701641fd43f980b20fe2143c057050d0a0e02b8282850b015c142416980aa05a20b2c05502c9059e02a816682c701540b1444581161112224c08b089102660428098854f0224153444b8116112a349c6810d250d76343835c8a7f1a1429f453b8d0a14ea1b1c68706c50d86343836086bf1a1c1af46958d021a5203cc05d00f11ef63ec87c88f5f1f643d7478d8fb21e3239cc7d90e711ea63ec87a88f771fa43e747738fd21dca379c7e90de51a7e3e8869e8e0f1f4438346d78fa21b5a3d2c7e11f5d1a663f086988ecf1f843dd47518fc21d9a3a7c7510e9d1cce3a887328def1d4437b46e78ea21b9a3ccc7a50f311e3e3d2878e8f0b1e943c247778f4a1dda3b2c7a50ec91bd63d286f487531f0c1d447b98f861ee23d8c7c30f611dd63e187748ec71f0c3b147ab8f861eaa350c7f50d411ece3fa87b28e8f1d1c3e047a38e8e1e8a3c0c7470f011e863d087be8e131e84384479f8f7a1e7a3c8c7bd0f211bfe3de86fe8d3b1f8c34e47058fc61c12346c7f10d191f9e3f7868c8f9f1f9c34647cd8fda1a323e5c7eb0d19193e3e7864e8f8b1f3432747538f96193a350c7c50c9d0ea63a983a8802f1a8400b469f8d3e005a34ec69d002d1a6634c80169fe70d6c10682cb07093c7e02b8f1e9e7b045c02a8f3c9fdb080c7f64ff181ee011479c4fcb89263f2a7c5c05f1f15108e030842288bb024422e40b3811a02ca146c05f0519117e048845e88c70244231429580be0a52148c05f05210a3e02f828e8527017c149440180c210020b7c05d02dd05de02e817680f7016c03d408180b60202058c08d016102be04680ae82e301740b8407d80b601f274dc08f1d35077604781dc83b7023c0ed440380c2100a202c06108093b361d98ecc9d7f012475f4f7580ba01147ba4fef831a08da7f6c0870222078c0e24feb8b1600d2359c6b30fa21c9c1784fe985360bc27afc0ed1ebd05d602e81749fcf0b14078839705d53f9614b82ec9e8f011407b805b1e8d3f8e1cb82ee9fc31de4256440780c2101a7c7c21d0add1bbe7c786ee8e8b1e843a247718e8e1dc203cc04700f11ba63f086e89ecb021407382b30082025a798c0f101163cc47b24fdf821e05ec0b14fdd811e)) (q (ReplayFast.packedGroup 6 0x1024030805f0a3e373c8b3882c8ec3017c6e5882c8827229469d84130ec21d8c39687db0cf246ce32083129a7734ec452518d8faa1cb488c4d3b8a16221a63cc7ff1901309e030805f1bbe46346ee48119cd6104473747658faa1e0c27245cf8b9e34ec3b286311021309614d882c9023103402f8d0d0fff0a64416425780b6017c60c82d1058630ac3148c1a84ab095c12a86a08fbb30942058c228ecb016c8c48c268b4b1d6c3ac8ed71eba002c0b2459f80be017402d8c57186631e4633824d040a12342d1829701e21ffc8b1415b8eca1f7208cc2c300a21b247be91630d3a3c942d2859f0232046c14086a102b61f4c33c8810a3631da438651af8aea164a8c3c2cf1e5936de02e8d7501a603140bc8181048e36da6e5c299053a379c31a8dcaa2eb103c06b91871d1d34ee8c48d3a9a5301448ba82051e85173e06b80d300c234a22e5c5cf0ca2172a8cdc0d3018a466a8d6c40f1c7545be14c916ea35713ac28e501d827a135c28e4d298ade34a26c0c1e9203932f665e8d8103ce330a65ec1e903c632f20d2c1a5048d46a6030805d1a9205f468251a7a27219fa8d2c6610d25468e22b85eca343016c03091891905467e2a2856ca33b102428e451f8356147a8cdc1b1048d46661ba8f0aa32f0e8c22250eb841643aa5ffcbff1802079c61d4bff83d2078c5ff4f3781a603140bc82471e6d407604c901d0279200602d808501162004603847518dd465616882c318f218a4633519380b631da833c015000e419a61cc05d00b630e28bfc05b189d3cde02e805b22fd056e0ae815b1e6d4646030805b1ce6324e2068c92a31f3eb4357827f0f49371e030805f00b6316414e8dc6a31b018402f805b0816104462c4dc980be016c62e829d1b91462e4318505110d3eae7d582eca313035c8c3c0d30add461640788870a1a218a8c1cc73030630ca8bfd17d22fe307402e805b230305ec619517f80ba45f402d8c44a2fb45f40c0818719f145f6681817d1a8d45ee14386e102d145e6011801902a545de06980c5048d37ce6f98e730b463a528bac05d0302061c67f47878f0e3c028b9c05f00b6322c14c8deaa2e3018402e805b1abe31b40c08da6a2df017c02d8c57053a37128b6c05d00b6358463881811b5145ae030805f22d315f42e6516780c2016c14c8c6ca2cb1ad43ad840d07ea0024037516385861f1a34dc69b050504ae32b865b04bd0486095812103f145861838368a2bf09348aec2d10505456e02280f700f545660249012a2af3b4c2005155894210028a9c0cb0192188a8a8c475229f0eb422e514d858e039c7ae45438a863a828a5cf1105191dbe22386110f421dba8a4c5350391451e105811702d1451602a82131ef9450e0c88170a2830b24143513f825205da88bc0f700f90b9e02c85a30116178412982e70506445c38a42e785ce44f61528721222f1d1c30842e785ce445c30845eb893a17ac1dd845ea2771f343dc85e2a2731f543d38592a26f17f42c951358aee164a887c63f0c82443a899c57f0bdd44c62288478a25f02b415c43c187820f4c01a512d86f60e6a895cdc31ba217846ed512984f23762828d05100e1449e7028ce3055a387a668c2b319a14496048808f0a99448e2ac9074a24304e488fc3130e661f7c33c511d811a0aea88dc2fb026e0c4a88cc2fb0625445e3d08f7ca22b0e0c1c850afa15e1a32889c4410a71137e26184de9def19cc77b51118982142426f510f89be443618987878e661e1a885c08d011e07ea2d6c5ad0cb944263e687ab0b2543fe19090ff0cf5441e34387baa1eb1a1c87a51038cce440a882d0ff0641440e19091018cf243fe35587dea1fb0bf477c50fb8f7a1fe287ccf2b02c543de02680b28c9318f432484fca1eb17ec15087e51ec60d72879c08905823df27e3c48507460fec7e3844aa1e3015c1268698a08f0eac82350ef89120e8c2d183faa1db168c1fc50eb822e3d3a874c08b090e1e92873c2cf042a3d72872c0e701e23002871c18502cd43863348694a1bf041486ec21b01bd436e082821d01bd4366671803f1a411fce3f987d2a1af3a9433d50d5811e0db282fd05f07e9434e6568185192d3dfe7bf853a864b041c07c8caa863b0c743208324a1a300e42348098a19f171414a50cd8416045c0e24fb19f6212aa81bcf9b012d3c1607180391e0a12f40f09036a19703bc23e8f4e8c27178430950c99d5a32a2863c10f022e3262862c69d0d613d3e02a8f4e9f4b082c0e28fa502c93eee7dd8f96a1870ab41298f96a18303fc0d7807aa17f029415c50bd8582093c15582a48d7b11a415986bd013542ee06e80cb051e007c03e50b9843e04940bb50b1893242c27a8c2051ea2059a85bc37106cd42d61838366a16702b40ff4157823e076a0a8c157003a0542858c3b3080142be37b81eea15b013423a83ad07b942ae3c287e6a153132c27650718bee41c2853c7830f4e164c32484dca14b156423750a386ea0d822f2c5fb0fca1ecc2f250a185f60dec19045e78f9a1ee42f3509f8cae165a84ec1d52137115c2a750998e823bc47804f0f8a0e3c3a84bc57f0bd942561b88368a127115c2a4509183aa152a847c583006942363ee8678a117198433c50898faa19e2843c5830b0200d2842c4cb0a913f161798fc4a0df154c83750838e9a0e6a840c14709d941fe09d81eea0fb) (ReplayFast.packedGroup 6 0x119c78e805b00c2173c209c1e90825173e23b8c088b3f0224129869c89f700fc209c0e501310356030805b01aa466c64040d58812462c02d806100ba30d40bf85030262034c01184fb01aa30242098c3d03ba07cc2cf441380b6018402e8c3502fe04c427d80d51812043c06b820b02ca1b7437584130b9e206444281c322a231f48a48ec71905173e02d806100ba30d40bf85030262311c0db81e3100d104e02d806100ba30d40bf810f0416059436e86eb01aa302406b81e1038e454463e85350826320a2cfc1b71015104e06b80d30ad1035602d806100ba30d408780d5187a082c800841281ab00fc02d806100ba30d408780d501a6008c0ee81e1027a1b4c36b86db0d7e059405a8205012e311c63282a9055a3bcc63444fb8a0642a443a4413807e079c09e43ed83d2408a12bc0e51b01056e02d806100ba30d412b91a109f6229433c815b0829095e28588a4834f0c643ec41a58566026a0a6c7db0cfd04660a68409004e006408c83dd09d6167c20980d7018a017402d84bd1a66017c02e840d19fa343427c81a48233069c0a6802300321d8408c418f80be016c62e80f3187d04660c7859f0826017408c84f919fa18c467f4119831e104c2cf848b034e0534281805f00ba095c2e7863119fa34345fc821307da32ac23a8d2f074618cc68b808b05860a6c07680511a4e3d740bc80670eb204641fd801104fa3d9a1f6c63108ce00e407183ed1a2e017c68680d5018a014417b8629055234dc168870a87db038c01c805f1a1a014414d83ec8b9f095c245805f00ba34d46878cff08e211dc1098d311962022c01c80e30b9e43bc69f862f1a320a6c1618d292336341a2e7c0e30116017c68780510eb23d741648d1084af016c245805d1846305412b847108ee084c6108bfd1852016c02f8c1900a2189c31a8c2b183643bc3ac914c84af02140458bfd08ea30820c7c59f081a069c02d814d0826017460a84f908ce122c02d8c2904ae017460a821301ae01440c78c1701e612b43bc879b21d21e942b18c21010a14a48a88bfc831f140c11581b1101622240c786e70fbe19fa2cfc1a7029a104c030859f0b9e223c6924c7988ce12b260fc179062a0d4a447c06100b6307c695888f0902017467d805f1a1631e4682880505323bfa63cc40903621492447c05f00c2342c16182d11a2a18a469645cf834e173c0a6482b85423a5a401c6a90cfd167e204814d0826157c06b80c5097a11c428e84e70a92221c44785611159069e030882b034e18c471d41a79056016c0a68803183a016c63b81a70c4e18d42cf8c449007104c245882b0812009c00c880307ba11dc238814d00be01740288c8519f2390c6b28dd919c6022c10984f901c6340c70f8d2702f231e2681c05f1bb201746b2802700320f742388e4300a218bc729917905a243bc0bc85a499f320ac31a916f105932164158409004e006440183dd08ee119c209805f00ba014467c8d0919463484109803901c60a641f686351a25200e415805b029a104c030805f00ba13ac60e8d1b19f2342427c8d21190a340c8bb863502f2200c6894c8580ba33e402d8c1d045606040da880a90570534030805b105613ac60e8d1b081a3472415c05b029a104c02f805d00a220ac2458c851a3a31c46b08dd3042613e40d3916d1b5200f414c80eb00da1abc3aa86db02ce1f840058013231e0fea642c4131056103402d805d237a30ca415c14d00c2346c71b882b034f069c63c482b80b6018463691711b96369a3eec6650cf1069614c882a829b104c642814d0fba06946d891bf239236c6030805b00ba470464041a5a2c6018402e8db7184e06942088d6d1c4613c48e341a580c2309c02e8e691c4a35bc240829b058606946d888051dfd36de02f805d081e10346f38d751c5636dc401414d990a104c0a691c49cc319ec7848312829b18c40a648038916014410984f91006349e076829b05861e947a786af000a01b20a6d1cd00be01740a68e2f1bde472c6bd414da39a102406b80c5097a119c030805f00ba014401180191a4e38946b78ddf01da084c14d82c308e211dc7308ce921d200e435d86af013201b40f0817902994736443840f00c2017c02e84f11ab230946a851cb89f2471e14d882aa38b104c8e291c7239313bc44351c780c2017402d91c0a38b016c3188c8e9a6746f460a47dd80c21f746998d2708223492699c40f081a34ca3eec06100b61f7460f51c1986a13c4443516380c2458c8e0840f2387103472251c19c7246ee2088e36990b018402d86370c6646ec4088c84a377016c74391bb0816322a743c40f1d0d46fe02e805b186e46f627c8886a377016c6474e87881a3a1a8dcc2530f8d3d261648f48a36f0a6482551b585661f3c7cd806ca3570c541ca51678fe63e028b1c06100b631b4639840b18e10fb6161824d05661c2c04d83ed0d7e1c3c1414ffb852e458a629c05f00b60b0c1608c529fc31e947f044df8aa6137a6e5c01901d6018402f805d004610346af8dcf040a3eb435a86ff1ff608da63cc4eb22f1173e27585ce8ec313ac0d581528b9f06ac8bc44138826173c20491aa8827104c63c840d081e1d848ba4c7981ae034c02d8d3b0a3f15bc64644138b9e018402d8413094e147c2758c271a7631e20d2c0d3018a069228fc4a7114a018402d887b0a22147c63c8c268a3f))) (q (q (ReplayFast.packedGroup 6 0x2140018801180e119c2e748858492017c02e88a5110a210c1a1837110152216452805b00ba30cc02f8c570632202a40cc24900b6035408c805d1866043c02f8c5720aa110c452880ba2ce22b2403c05b0232017409888068ec3046402d805d049230cc08780d508121b64603803f0ec211c463783a310321b744058213231231d240cc05f00b6315c028859f18c5202e124805b0232017461980d5021e035c069816509f215bc63a47fd807e021408782050826039435f86bb0dbe1a7c3d2827b02c51d86204870981ae031425e46d981ae03147d4424981aa102406b80c5081a092407186d91c8e3ea467146d9849203b406a840d0c6618c470d4275818a009c00c83df0166173c2c782a90db21c24139424981aa103402f824904ea3eb46e94275823200ec124806d04ea18d48b742758492046402f8dd91ebe18dc70f424981aa103408c803b0812035c062805f00ba014435882491bb23594723810f097a11c472183a30b3e3812124c6b104ea18c43b0811901aa103402e8d61021e102436a8f1d0076009c00c824907ba135c0adc15b0279092623384750492337a3b0c11901aa103402e8d61021e017c6e986b10076014471e83a30b3e37fa1a5ce511c82178470142758d5e1b6c35881190076035420781310812017c02e805b00a206d43fe8761069636ac6b18dd517ee1fac102810f1c7e12141d182748ec3016c08c813100ba06d43fe86af0db61ac406a840d0076017c0288da91ac2374c3f58205021e05941f383eb04eb09d434e434b80b60464098805d036a0d2a221c213073b13e40b2427584f61e92124c09902b7078412440d584ea01840ad805d1abe110c281805f1b9e229406a839d06e20c641a18842873b08ac42c839d0e9a19fa06ac0d500c209d402f8c251b9d110e08c805d04ea056c02d8131037645da13ac15b01aa0184221881904ea38942088e230c62389a13ac81902b6046406a80ed0ec205f444282750c62309c14d82c3200a412a2e7c0c5004e006405883dd03c2202a13ac0610812035c06282750b9d22163b0817d0812035c06980c500c2017c442881119d637847af86b11e3a3c125fbc0270032223e2388ead111342a41ee48858ec205f4076803b081201843188c2705363d7c3588f1d0e0a2214673841119d12216126802700320694159846704e6163c1ef476180c201746b784110ec235b243ac2b3012d20668cd815a8b9f12f440844438c6601848cd8637102109d623b881082b701840ad82751b4618cc6d94275823201840ad805f1b3604c406a91a901a6008c7af82c30d5e1c5c13a81e10886330c65e81db1b420d648614443823203540ad806104ea078409891a900be366c7af86b70e560b0c14d80ed018a00647e980ae84eb018402e8d49021e04c48d4805f1b363d7c35887050daa00ec09e84d700be01846cd829b0812009c00c83e10b1e093413982ab1b41056e08c80d500761024030805f00ba03ac0c385cf04ea110c0ad80bb017a08141038d511ada35642088f5f05361abc35886b91e761b543c0881909ae04f400881130502440c4524819804e006463c83dc82b7035408c818701d600ec11b86fd1ed6056c036480b89ae04f2221c80b01aa09d408c818701d601442218205046e1bf436f90050fd5110e030805d0c6635c21d4c6b10daa407213ac5cf01aa04640c380eb01a60314030805f004600640f081e903c609d46ee8ce71b2202bc0ed82a906b238347d6824d05923eea13ac11903d2078406a818701d60184062805f00ba014400c82751aa232d46b880b1015e11d415486331ad63564442808b08fa3d7c14d86af0d6e1e94395822d05d509d60f0811903d20184062805f003209d46658de1015e0c6e31982b484eb081408c810f03c2035443a81e9030e03ac01d806100a209d45fb8ceb0c66335c4428f5f0fb21abc358831b062e1b6c3f08cd301123f042cf87a5098e110c2bd83a884eb035408c80c5003202c413a8061111e11d431988891c1e022c14c8818911f11f423a888980c218cc73242758046034c0ed835900c222145fc8889111e09d423e8e6497f3031400c84750161223e44280d30046076c1ac8061111209d4241847d0c4a399a444c0890116382a442c06105860b246fc4275818a006405782a9040a043c0c380eb0076018402887a50d923d2c3578f5b00da3d7c13a8f971bf121d60f181e1030e03ac03080c500be01740288019197a36146a18d930162081423a8d8f0c66022c23e8d871ebe0b0c78d481985923bfa407c37522cd1e3e27e878f2119202e06a8119030e04c402e805b100f06d440745cf8b9e081402e80610ec318c46b845cf81aa046420480d7018a12f42e786d708ce01843188637030e00ec6758e2708261b9e7cd8f5e8daf035c06284091f51173e06b80c5081212f406a80610232017c2e784771995173e02e806100be354408780d7018a12f4233818701d600ec0f484131b021afc26b8fbd0a3a377a0adc2991b8d035602d806100ba30d408c8c6d02b603546238205021e05ec0b286df0dfa1b7420485cf18fe03cc11b81e103d2302402d8061018a006405782a918ca03cc02d806100ba30d4102810f02f6059436f86fd0dba3d6c02f8c5901a6008c16482531f2e0d6411b81db03c630f22e7c05b00c2311c06b80c5097a1b5c01f85ce8daf) (ReplayFast.packedGroup 6 0x172c0f485a31041014600c84090db2119c0c380eb081a017406b80d300be01446a98d7908ea18cc6b98d5b011612141d182c31ebe1abc3a887a5088a0824294856d1aed0066204818701d6103401d805d01ae031402f8027003212f46a98d7907be163c3198d5b053209347d686b11e3a1c141f582731fee32da1f6c05b031e017461c86331862016c02e805f185e0a5c41643eb83d221d21f4c1f3016109ee2a984c309b909d63ea85530986147a12bcf170d2509261268ffa831f056c1ab80d50232056c124827507d6095c23f84a70362017c02d827b031e316c630808b07d218cc62a43e980b6017c0d88c3f040a05e408783e918a63d3a1f4c05b00be035c06984f90ade317a1f3c6a70cfd09ee13d824902b606c413a80d500b6035c069888709f21b4a13dc11901aa056c124827507d6095c20480d701a6009c00c888707de13e444e827b08ce0f7c2e9856f232109ee06a811902b6092413a83eb04ae2014079820508fe01447f088a5059e202a12bc409036205e402d8027003209ec1ef846704ae0f9c1f68c8718960fa407884fa87d3043c02d84fb040a0e8c242808b01ae034c02d805105861b5c1f484f90ed21afc64443ed881205e40d8827b004e006412b83e707be119c08780d701a6016c02886d918161c2c60043e780be016c62e86d91805095e00c8409004e0f7c23383e109ae043c02f805b007e0f9c12b8c3e87cf024c00c8409004e0f7c23380d701a6016c02883e7189631241d183ed0b9e310c872859f04261b4e2b78c4c8b9f016c31a8c4e87db0b0c1688c430c5e314213dc1b102f2043c204805f00b60144013801907da021401f8709190e31746258485074608140f480e507ce119c1ee84d7027a173c36986db0d3209ec3f5470988121c241ea919c8b3f01441f3803f010a043c02d83e90b3e31021f3c03f010a043c10280e507ce104a1f6c1b102f2043c20480d701a6017c02d805107da1b643848c0b1802300c233870b811612141d182050c6e301407882c30dae0fa427c8769181e1afe72f844487db06c402d8c4b07da13ee635863319150fb602d8c87090a022c02f8c5d02f2043c16186d709f2462464443eb8032102401383eb07be035c22f80d500c2017c44383ef113a174c30c85ca87d71024124876104ea056c0d881790232043c06a805f00b60144233847507d61c2c40083ed18ba312c10281e901ca13ec1f3c6bf1e3a1b7c1f48165017e0f9c3fe43ed823200fc13a824902b606c40bc80e90c6645fc10283ec900309d4124815b0362035402f805b00a230346008c0308fe03cc1028c110c523f841688c128e17016c042863318210fae402847508ce1024124876104ea056c0d880d5023204c4069805b00460fac6258c43180211fc07a870b0426082c6268c3b0a8a07fc0ee470b807e016c02f8c3f05860144159870a87d711d4233840904921d8413a815b036205e408c810f01aa034c02f805b00a2008c1028801181a300c602847f01e60b0c36b83eb09f208dc60781e117fe201e2a281dc900308140bc81190fff00fc07283ec8ec311c438446d7840a03c47a743e98dba0fa436445cf821e1e94369901c87d71bf437c86df0f4a0fa61f58164875307a40728d6884eb102413a86d9075209d408c803b0492056c0d881790812017c1f48d9f197e1c2407184670c6a365c14e91b487d309d431b83a904ea09240ad81b101aa04641f480e301da33021f4c4090e1211c40d881790b9e00ec087805107d233022e7c03b021e3d7c35787ff198a022c1d190f0875309d406a811902f20ea436b80eb0b9e3b5c35a8fac8b9f102406b80c5097a119c0288801021e034c22187e107ce0fac3fe856f19ee18d466d43a984ea04640bc8409040a03ac01d80d7018a017c25e84670db218c41f68cce84eb03542068119007609240ad81b102f2017c3b080eb075209d46f585cf100e01b22e7c40d00be00ec087840901ae034c35786b10db61d4436a84430fc2173c6f483e707d6119c23a85691bc614a4222427581d63eb413a805110021024206803b021e1abc35886db0daa1f842e783e708ea18cc714808b21e109d6075840d0076043c204805122e601b412686af0d6209d436d84750fc239e41f3808b0d39200610280eb021e3d7c14d82c30d5e3dac36d8f3b0fc20fbc1f5906a875303ac206803b021e017c028880107520fa46f5480181d6103406b80d300be33347d686af0db6110c2b78cee875303ac204840d0076043c0f48801100e0ea403648078c663722400c0eb0fff00ec087805107d302141f447618812103401d810f00be01446ce8db90ec2331c04280e307d309341f48fad07ce43123b0c05f1b3a00ec0288299049a09d423a86331b6a369404583a3218a3d7a1f4c24d053202140718fad0d5e1b6c79d90f102ca0fa405d82828a3f1e0c26e42498a3e18c406a91bd22ea092228fc0d504921034207805f0ffe379a124c24901aa13cc443424980b6034c06b851f237a03520adc15b023204c479b415b8232010c0ad880100b6092408c805d1866043c3b08c7101aa11fc442821309f2206436e919300be315c028824d0d3a0e8c6378475180e03a48ca8f4e82b7016c124840902320174619810f10321b7436a8807004e00641ee84d70086056a400c8190dba1b54124805b02320174619810f0812)) (q (ReplayFast.packedGroup 6 0x1f343dc8a5a9a2334ec3418d110bf61f343dc8d4d012a30f40e08c029a9b10fc5bc8a5b16e53446341843f14b2289c2fc87cd0f72296c69d8a529a1b167c3418a291a992dee09d8c40945317dc5144a5b8af218142f14a2b94b617fc2fe8a2a94b7296c3008b7a945317ec2fc8a288eef1f9c3bb846e903b165c2eb83dc8b3f3544227859f1806075c0ea881d0122344240ec55b012220746864d51980a167c6a4cc6312a634fe2ae8b5c98c715642ad894e8b3f167c5ca8d250b3e2e5c3418b5d0bf21eec3ea8f811731315617082b48b3f30142cf896d1a7e2f9a3b2ccb51a51167e6928c050b3e1a0c4b78971129e19842fc8d1720e9167e3b28b27027634a42cf8b108ecb1a0c692843f1a9204ec3b28b7717d617e434687cd0e661ee4189864b0bc634ec3028be28ecb04ec3418c630cc21d942838d5116ca2a5c2fc8c549aa31a0c183836d06ce2d940e083710bf230f46a88eaa98c704ec3418b790bf21a3439983130c9a318c5db4d53852e0e62397c37b0e5d354604982e1057135266928c05087e35245ed8be912da2dd42fe86811a9b04ec271c7e70e620c4c3c2864d09c535263418d4b1a9a35245bb4d4d9a961a0c6a68d170c7d35366a586830d1a04ec399831305f20aec1b68093038230f26a5c5f90bee2dc26a4c7e70eee3524237463f8fce41d43c2863f09b9352604982ba9a8714746ea4d3f97d2198465a813b0ec934ee2be85d30b2d34de26981d90a9534ce248845e8e631cc439987850d1a19142714d318bfa063a620cc4109c534be85584e49a53443c3b24d2588ea0aea68ec1dd205d346e2fb87ba9a3319843368aa49a2f141c4ae4d15860e0e2c1b34d13872a0bcc15a4d1190f634367e282b49a1702ac15c4d078d0615dc2fb913a9a0b08bc4794d039a06024426684ed075a050c01a4d0381220eb4275803503a207f234bc66b0ac21a5a67bc09119ed33fe5a5851711e533f606d839499f72f9c67ccceb169d33de1d6803499df1d04330907299d7142c5d9486b803221aa674c01910c521a600c886899cf00644294cdf86f63172433c01910cd336e110839299af00c40108152897312e406f4ccd82720c4a660c6611999009e0138cc099a73e8433c4ccf8a0e2eba666c1391f05332e0e0906e998f19b41bd8694998b08ec06f4cc3826207040fe4cc181ae119265fc6830af2198c3898c86997b1a1c87e4c598d0615e43348c5899770dd47c08ef5202932e67808f091f01316e62d87f8996f14445a74cb58a0e2eca645c21f024a07723b2c7650cf11cbe397911899131a0462949618a0e2582643c7d50cf52fde3308bf70f6d32163dd87cb0faa3bc4641d1b30cf532060e0836898ff42ac2714c7d84f20c8a63ccbc518eb15845d84c6fa14e1f52635c3ad08c931a68378bc298b331642f447f38fe619e2632c3ef0b4d17a62bc86050bd1318e3328f0e98c31ccc1894c5fa31a3a6262ed0831d31316e3eb8f8098b31ef43db4c558f963bc488c4c538f7631463ea8f80989f01547a84c4d827204ec45b45e78d06179a625c6330b2d312628e87be988f06e421981b490bf006442f4155823e0552621cae10c0a2b9a61fc6830bee30fa620c64d062530fe2bb85e6987b04ec8574c3b8d02198483a4c399f0e19fa61bc21704891dbe244876e85cf0b041734c3584123e42366c20d0d9930ce3438f188da703ac36943eb81e20faa618c0ef22c930be02b90e6985b03ac7f746a384263b62280c0ef0d4506963328500808301040d24c2b841e4522613c5f72269309624690ec98470b5c86f4c21822e3e9260dc03f20c10a8e16582a2983303cc77042f181e20bc23fac4850fe91fbe16687ee8fdb01643f648ff84b623fa361c2230d85104e01f8412982f08648a14c1585ba433a3e0c37b0f81304e1148fa68fd701543f547e982021fa23e7c0e30f9d150e11185429823011488b4c0f84463a6a606c3ad08bd302e4208271113130262d1869a980f07542a64c0583aa300e2a58c018cb60db25ffc087011241da5fcc49f1b192fde3eb867a97e707543a8491982724442484c2d5052523fe1948290910b19642e648758afe165a416c0ed0d352086795806e90330aac7f3469ba0ce1a6a408c2532281202e7218e530bc23812280c50709821402402d17d18e5200633786650cd62fca3dfc80119161efc64748019d0e2042373c0390dcd150e09685428ffb093416782808ec303dc82e47518996152a385c65d1f6a1c262c4803484af198412b47058b6a4552373c0e3206e01b236cc12d0a8e3a82369c20b03023cbc7ab46c38936467a35fc6bf04ce09b448c46bf91fe09c448445cf820a091a2cfcb070a0e2c9a28fc2d5051d13ee02680ae888b14242878b9687db012421a807a831f198c2ba91390cf5056e43d8507110d046617d86ac81ab15d433d87d50f4e1c4c344859280a3168c8ae401981ae031402f805d0812046406a818f00320144207803b081a35546ba8d7b0db218d465c8d5d01c60a6c25e862708ce35f42d181a50d86457a028c05d00b634ec61b401980ba016c0c7815b01aa0064028919b1859014602e8051233618c46a64051881a01748cd8d4a803301740c780d5023204c402f822b07da00ec20681870032119c02881ff088a354c6bc8cb70c66104c3738d5a888b0174030805f0c6218ac65d8d571afe) (ReplayFast.packedGroup 6 0x1bd41e482711ad6285c2858a3e9ad715dc8d34d69907e1ea63d48a509ac3142c5d747a984ce274a37ac6bf1a7a15741388a268bcf20fc04a85e7012a2fcc35f45e78d0610fc6b087cb0f5244d4265854b0382179c09884ed0a0635a22f3c6830fce1bd43e58ef103de0c4c528864b055e179a6b4cc3b17bd35862fb8d5f8bf629426adc27114b120fe41f8d5b01293576183838906cd356e22784cb0a96075c04883c908ea33a47e282b89ab325bc2ae8b769aab31547554d019a022faa41fc83f0129354628d84ec8e5f132c3978d0719bd353657e855d127534fe4db855d120d34f65b8855d12d120fe5f983ad107d343633a870a9a0f04c428184ec98eb2de42ae8970907f117c0658d45057504d641f8f0a812b04d404a8b9498cb0dec7554c6385ca3aaa628c60514b63c8c8704b9d898a28c2529cb8d0aae254a353c6a70cf5025604a813514a6252c69d8b9718a204d421f8b9d0d1625645c94b9d8d0604d421f8d25173a28ca628c1351731293e2fc8a4e94a704d45298b9717322fc63308bd38bee435c89a4a53826a2e424aac2e112a9293e52d8f230d1d14e62ad85388d27154c2ac8b6c826b04d46328a5504ce275a29cc55312cd04d604a813518ca34ec21f86930a721a2c2a98bc5179225665fb8a5a8a7310fc3418d0d087e1a0c4ac84c3149e17ec3e687e70f721e6452d8c750a71293e3308a5318a215e426186830f2a2fc438949598d06291c6a88bc48f270dc485a4693875a11942318d3b01b60374341843f1a5a1a4c5348bd70bf61f9c3cc8d3c8d2734b4349851107962d4a349c43f0d261e4c34190750fce198c3338799155634fc837479389861a0c2fd8a630af2198c69486790faa0c4438946938d06293c5e985fb0cc641d2347c6050cd21a4a305c2fb0e264222271c561175d04d6632860b012a10fc09a8c3f0986154c34184e317ba17dc2bb8d070fca1e4c29c906f0d1e07044ac44e38986154c341866118c617dc2bb84e306221ab2631ca510bf6333c61d4c3f948e09c45e14bf185f2318a09ac43f179604d45f8827114d104d62618d2d0d060d645ef85f71a0e30fc27187cb0fca0b3409a87d70f2614e4837848f041e071437887a10eee185269fc1c1205925664ac86ac9a7b41bc0e0903b06d534be2a9855916d534b62a98bca9a3b02b415d4d11827234a2305c0950c1634441d6846317ce04ec2ad8d29079632da688c60b18ca332e5ed827114a9319604a8d251295182e2ad8c651a4a1a0c21f860b199634ec5f58d0d94ae17ec3f287b31a03296c5f14ccb8c1631946928b9e8c170254305849d18d531a607c80ae8c1702542ad813b18ca34942718683087e182c1d6846501ba036c69d8c69199617ec3f28d0d0f66144452d83cb1699332e0f0813b1dce294c302885f061e0db408f81251a5a34f468084f9147d31a6341855b03c229642fd87e50f26217c187836d038241bc5e544e38d06138a305c43f0d06156c305830714a217ec3f2879306da07046344c65812a252a631cccb06d9256617c836c92a317dc341895090bf077442f494b875a118a42fcd1d06d519c688684e48b3f0bec33886a083db15e43028c64812b252c0f68b99172e167c5198b950122025469b83cb10be114c21f85fb12b228d62cb83d9211d258e1b88f0692b319842e9867b0faa1ed451a494b8b3e07b45c882711465247e30189608f0b1a042fd8c5283db167c04a81ed180a0f2c4ac843f12e21e14345894512de25b428886610cf21f543da8a5b1a7625aa3c2c78518c614444a247858d0225ec4a5891f0bf61f9c3c28eed12c5318e330868120ea2e9648b85fb12d925666318b270276167c63181ed0ab610fc4ac8a570d0210fc5f385fb0d1a1f3439987b92232296c5528ba517c5256609d855b17d2296434185fb0d1a1ccc88c8aa7060e2562686c6811a5d318e09d809503da0f2c2ad8d29187b141c2888b44974b15f433a83070ecb0db42a3865c83db07b42cf8d1083db167c0f6876517da09c453247658276156c3b241ed8b3e07b45cfcbdd12fb09c452b49598d06156c2fd868d0dee1f2c778813b0626192c2f382af055641fc755883f83824252271c5f709c507b621f859f0d0604ec2ad81ed0c1617dc3e58ef1223209c44f4460b8d0604ec2ad8a9f14a244642fd8ece83db1a0c09d855b060e25642fb8c3f1a0e1a3404482cd0dee300c1b3827103820dc461e81ed01ca28142ad86830bee09c41168a59107e3aac305897784da3a9a4acc13b0ab6333c694495584560e7a4a8c7cb0f52309a489c6711f111dde331867a812b301404a877712a6025469f8777980a318a04acc050b3e254404a895b0d02256448985fb087e1f343dc8a5b12ae09c469d8954812b167c4a88977146e2d8c04a8ba5087e1804340877692ef25442cf843f0d0625dc69d8b9912fa2e762fd87cd0f7228d652d8b9292fb1a0c5108d4d146925de4a8859f12ee28e41388b9c92ef25dc514868318a525de51d8271173d2586170863892a330142cf8d0d1aaa25444be891d0c021a0413889731a7625dc4bd866312f6258483a4d558b3e30146868d551a7635626a6c5f91a993566341843f122e17ec3e687b912e2355e52d896a9aab167c6868d11980a1afa686c59f1a1a2fa43408a5518062dd40e08601012a30f2686c59f1a2234326a8c5fb1a9b)))) (q (q (q (ReplayFast.packedGroup 6 0x2f145b18685187a1f9c3cc87b3098637245bc8c3b0f7b141c5b247b397d22f145b18c3d196a30ea2bdcbc514421a145b18b5d0fca1ecc6978b98838b1a1475487bd1d46083c2bd8111038934be5e28b950882296c69d8b9296c734bc6dc41c5838a3d0400b4a21944218042fc8a3694432d8c2fd8a209b9707e40fe80f90165372675181c106d9371e00f803307b936e65ae85551719261e34189869b6f30f46444b6f96de17e42fd8a24987b30f42fc85fb144d30f65ba860114a9228633f8803114230f2289c51316a1368618683669007200c2704cc185f6199c18f4c3d8faa1f7c3c1874f09ba154c1cd8b169803099c519480985ca0e62402cbc909862e5a04ac095180a0754641856f089e19de600854e86a72d445f58be7176a2f8c1f786051ce10a266cb83668147028c61e8db681472e145cb850b167d02565e283cb0a3a0f64051828906a60254011805b00ba031406991850032054c1238805101102566d18567178a02541ec83c51b4200bc26a867714692e0676f85ca8513028c2b38bc5012a0f2c28e8ce907b20f141448cc11b420d445c04cc1811e0334067839506d52e061868dc906da372c85c81bc8cef0f641e285d30c6219dc23c8b81011a3682144cd931b2e3684017858309aa197469d867681470f2c6748db9060e43542b38bc5012a0f641e28da1005e054c1ab83cb060e369c0e68dc703fe456c0178171078a0f6426a8d0d0806159c14480a31981371e0f98247097611e2660c51d03fe11dc3df88e116a62cfc5a88cc11691028e3188625094a11e405180de9b73159c5e2809507961474674830721aa0f641e28db91b42048c5c08dc71bb9377e31884789bbb0c1c86a83c507b236845c08dc91b960d9c1a081bc9b970db40fa8eb108f137260f8836c9b730c1c1ec83cb078a364c6d0802f0b06135432e8db91b8f0cc41b34db98b06165c3188479182206fc0dd81f306820daa6dbcb510a0a2ed2555c6610cce198c555434382e20d0a6dac49b1a4936c60a38efd21ee07f26d4c49b0add369e6c08369043607e26d2c08f06d5368e06180cd048e442a6d0cd97006a36760e8836c9b37366c28785171689366e470850b11d9365e186830f0069364e047808d03f9364627c810f0116432a6c7c23d03fe03dc0db4d878b06097a6c2c6790cce199453e4d8183f207f407c82469aff15545134d7b8cca199c54b4d79827a3c9c11b4bc5978a2fce2658bf303aa35ae2a7849b190615ba692c3d518192e0618685830cb928be5c085f90bf628ba5c0ca670c022e025bfc605216e4382516cb7f0bf217ec5164b7f94ca18045bf4b6f949a18045b74bc5978a2fa452c86830bf60f541e78d0716a62fac5db8ccb8cca142c83a4bf784ce26da5e2cbf7178e2c5c5e48bc50c0a0e441b8837b216a2a6a5e2cd3b17892fde1ea8ccb17ee289c52b85f91a492fde2fd8bf708822ddc2958d3b16e514ae7c08c890fa63a74295868e97ef35ac6b48d3b17ed35ae2fd8d3b12b235aa6bbc5cd0b9235d62508ede9ad72dcc692c5551911332e5f38a5507aa2dd42aa860118760f3c67c4c8384520daa556ca9b0aaa2a3229fc1c10a7d26261368988930f1a043428bd4914304c411581f88f2f199c83a478d89fa1e343cb48678cc2199c556483f8cca41d2397c72f129634946b5802719951cbe013809517e61cbc4338be71a6e2fcc04884cb17d22dd45ed896d11421a0433085fd0aba20fc83a8aa30a06063c18390a917c2013c6864867875a117c0658d4505762f9c5f48b7512da2954340855d0c02320a397c027012a2fcc69b83d50792219c5928be917ce2f6c4b686610cf61f4c39a8e9d1146114c265809107ae11d401a824b061a261c5f0897d15460bec3978cc70f823bbc116823104da123c16887c6930f063c2ff82bb14a90a2614483890685179e138826d130d009e2f38027129535a65e4855516ed25f633a85890cb9009e0138d691a4a25f26b9c561176935a604a802707aa2f7267ec0dd19f9009e2f380271295357e3308d0796f215545e54d0395fa155458b485f96e215545e14027804e2f4c3308665176d009e2f3885f012a009c683470b8b1219d46b44027804e3b9c04883d507ae0eb423a846501ba036c24e8d03061a2f7c6af85890e160d9c32983951ad30a2c2e8470b805e0c3438583670cea0e52683c3d512d1217e2f381e11a0e118423180dd01b600c442f4d079a0e179c6928d691ab619843418d718bee3e226b4c55704da272a683c5e7129634946834d5f97b2357c3e98e9d1ad21a3a6b0c65906cd357e3bb8bd89a0f025468383d517be357c1e486831ac135a62718bc29ac319845a58d6120e9341e04a855707aa2f0a680cea50cf120fe3e58ef10cc2446468390748bcf02545f985e7107e34046ac8d3b087e2fde3418b770bf22fda680cd6901292fde83d8d00907f179c04a883f07aa2fda6b7c66116f935b652c8d5784ce276a5fbc09517e610fc63a8d3b1ada2fdc63a868b1aad35b6345855d12b22dca6b5c3d5012920fe04a883f1ad30f542f3483f812a179c341883f19071f2c77887d71a7635a428190a90262320a6b4cc3b20ea2df63318be4907f17e457e85f91a761bd45bc8b730cf618142fc87d31d3a331c870879315191bd6330866316f9179e41f85e712fa2f742f3cd69107e179c04a8bf30d16) (ReplayFast.packedGroup 6 0x152475081210cba197c7288c3d14ae291c44d8a269ca3261c5348a2f1a0e41d2646d0f7018e032c02683dd075e15bc2a480a316c629646468a0994b239445038a8314ca18145304a07940e2822728c25714ad37c652b839113ea0dd45024a6782d606da531ce31192237c474480f5236d27f64fe8a6914ce298c17e8cbe918f189484b4505918e1412633ce5118cd2e265c485ee9bdb3a4c72e86911d1d349e18580349897125425e499386f60e0c4c948278032209a429c2dd051d0b9e7168e111cf639b41738dec8a03015c69340d3815a01340468e6901a642b41d68d2508c6035c24d84cb0a96074c01a85831441034e15a8637056a0bcc55d83c710a601347208c11011a100c2928c4b03ea0d5c31985970b0638dc14780d3230a0e4c2804c4b89da195c6254e798996153c0fa90a89caf2af41c18a8494430c6c2cb486b8abe1522280ce451c7e37547198e3918e639346c482d10b46083428048539cd2013472080a1011a0ad41798abb078e051c31b86330b2e195c2c1885309d921a601a88691cae1292429c40310a6157c2528ce910d300d406f823b039607e2429c50308062884435801910d22a0c4294a21806a288472bc56703a6153a510c4a51c9e037c0e58a2095770ad402680ad07ba16046254ab9964a1814591436386c62ae447782fd15792ae617e8ab89507095c8b3837518852a0612b916715020e0c55c4a81950618145404363964e3e0412b87d50e7e0d8c55ccabb0c0a2ae272acf8122ce1f4c1ba837b1d3a29d43478a729b2318145f34c4398862b8a691ce571caa39646b38d231b2231ea646c51d06a632dc7c087d50f06137413d84c1175132067488e2d1cf639b46f68c8d1d0a12242d1829701da3202734ce412265399e6b98bc89ca30a7414b8c569c8318b415a4e3d8536376271bc4cd006a050c2764e2983fe07f411d8ea0963f2fac58f8b989c4f02b423c4a6f86ea0dec5374b1f8a222d4a13acb3916662c3c58f82751e1933167198e1d072e36aa1aec37506b932de5c28561171923c6478856111d9319e6e2829918cd2ace027815294f72acc1c18a7a94ef0dec1ba8a76958b19fc3ea872d0f063c045624cb5839e153a562cac515aa3bb4568484586ea211262dc0cb01b6091a5c5c23d19892e262bf86250b2d2df613c8eee968715bc2a54a4386ea4382366c2530d9928f6269854a86870d5c1a14a398cf63e045be4a3186ea0e4250ac5072245284e2bf85ef14260754601836b05be08a481d4a13919a15fc2f78a118c5a44ba477cc5b2349234638b86f8919b15fc2f985ef093a453a464ca3d142a14344664513893e10f2282c8d10a26141239dc73b143d231e46485110a2a231a464ca110a2e2322465c8ef0a0e145446548ef9462143c46448eb91d614442838a1291d728c42858a1091c732dc5a0850b171123465c588eb0a1a2d0a282c8e30a0a23ba284ca39148614244684027996a009a41ac0191069333e0ea854e9903103434d4bbf8cd22efa5f9c0c9018e0e525cec15f1ac5226e2aa8c3a8f330dec1cc47979f1a12b234bce31056633d20a2c66b1e2502a62618b9c812b02542f38bdd0d2e02a40a284b916e215545f98bc289732ebc2858e28828b3204054c6970bce025444b889b01521e5c25c8b710aaa05145e14797812a179c5ee8bdf0cc202a45f98bc3175e19e43e98e9d0cc215843cc40a98d2e179c04a889711362f745c88bdf0ab2154c3308b71178607543cb865b05f2153c054912111e51e5e2f380950d2e2e442a98dff17851a5e3cb85030bce02545ed868314a217ec5ee86970cb60be477c8131199e13b45c846978bce02545ed868314a217ec7138bf317862f7c5d785610d2d38ae479850f175d38a61e48b4a9c4f1e5c640c5e7012a2f7441fcccf17211e5e2f3809517b61a0c52885fb17ba20fc5d7470985f61e5c281870909d91f9e2aa8b748e1304c477c45878b0e1c223ccd0b71df51a5e26287e70d2e1e641b88c810a7538961368e239382141c4e34e1b83aa0da209ac5610269383628788fa9c171e0438041358faa1f4c3ca8e9d026a14ea3f9c6610fe5380e2ea85249bff07541b641458cb605126fcc5ff0bee29923d5cf8d095105363d5814c9bd303d41638ea68c17199c3054de78a2a141c4764d2d9a5a2e626f1c66b098a15847bf8efa9bc326dc2aa89ca8153075422980a91b2d333617d8ccc9ad707040fc4a2b861e0db2503c605140d05160ea8d6b212102a60a280a903f912e61eb83c31b2d06560ca819903f112c625884b8945328a45154ddd876a101a6e4c139221936e616e914a996b126c230452b8a5625625fbc04d03f92f16196836696df36a42a74a21836241e23d9c56116c90716065856e812b02543d981c491571a043418bf48f670754602836d0cb6153c1d6857b8936117a12ac6650cfa3bb20e2c095038a2f2412a8be709862ddc5f58d731d5109565e28b96838b02540e28bc516c62dbc4c38bc5171a09545d441c5812a07142bd42558cca41f20e2c7b3187a2f145b18a2117ee1a143f3879909863a8c04387cb0fca1cd40f08359196a14542838c2104aa22ac55382fb0cce0c8c0e28ef884ab1a143f387991d46021c3e587e50e6a07841ac8661152e0bec1918ef900ae071612a8043038934be17d8320996b1e5c61d8aa697ef2fdc5134a21860e)) (q (ReplayFast.packedGroup 6 0x2e4a624c16500161e925dfc10f02c916fe24385be9713110462c4b4394ae099c4ec4ac5987a30ea55dc5e105492a061dc845c94ef15fc5c44a69906a209c4048ce6947729343028a4a900320045df4a2f9f021f7c3a78399055632ea50fc2db051d282616f862286c728241b18121166a0a8455e4a1d9c2a1a447084a078cda42824ffc4f921d527f65768373155d27be58f89ee93f3268c1338a0493df34b44c38a59145e30e44f749f786ea0e6a4f6c37b14e1178e2bc85fb0bc522f61ad88bc93b736ec72d83971c59274671989939c921a44726498f89a6074c464898d8af6153a464c5490a96117c0e98ed2914336fc7188397072121a60e7854a81a734ec06948038caa45ac6cb40d390060f1c1ea80d310d2025487b80c70196228422e901e914307542658b4290d3200c0698a1310d236d439748698636034c0508803078e0f54026808d0b2e195c32c86510b06228425e82b506da0d9c179862d039a410c1ca828f10d20d22450c0d71da6226e71b814303a204bc0fc819b1b4d21a6026808d06ae100c4348ce91c6d21a60a384e719d221a2401c0d315760254856901e8cbf1984882908a81a734ec06943278ca635da0cac6750a0a1972091ca771cad034e09180d30552065419383d521ee03ec31c887522a5135601d806e864f048c06982a9009a0c9c07d80b305ee0f1406c80dd05b20b5c28e82a9032a100460887bf014615bc6f68b52864f048c06982a9032a18e402690ad203e454c05983c519d230440468597146a195c32c80a30a3a23241ab8351027e05ac53381f3025d048e319859501a60aa444d80d305523044091838f06a213541ea90f701920a4c63389db064e264c4c6898e89ab048c1a880d30146147446443539caa2a02193cdfd05563862091c12301a60aa41ea90f7018e032c2b79085064e407c59389ef1ad22b945f3837505fa43d2193c123011a013406982a907aa43dc06280c701960f1c2b79085064e140c71b802f1d420cc66d88d9a864f048c02680d305520f5487b80c7019615bc84280c9064e0a3c0178ea10552372c6d884eb06ae2322193c08d009a0f1c06982a907aa43dc06285050b2a031c065856f064e407c12f84cd0a920aa461e8c3b04ce3782193c2a907aa43dc0628595009a0234193812b09990c9e154865d0a92197c683901f145e261c83a41238b2a034c154804d011a048c02f83270a0a0cc419f82db0cba336c1c9828f045200bc2a684d48663013406982a902460c9c046805f0a0a407c18a85950a3a028c464835306ae0cd4199865d097e0cc45f58ae506ea2c9a198c179182228e445089a1100604c40db81f30c4a0cc44f649a1938a099c4d049c586ea099c4cb48a18fbe1d3c4508803026206dc4ed8b2904563e52450c26713890d4e71082ab1c110cc6621837515710c9e01983c5051e032487b42e7869208ee094865c82470b9c046804d01a6165415488c701660f140ca851d1e06028c20183711822407c4648ce906ae0c9c198825f0cba00d425f84d3024604b4533823b0726189415f8c8113a232dc450835293a309d44e8867f13df099c4f249d18faa1f7c3c1874f07320b944e2827b13a1231e06480c707250b9e02680d30a3a0b9c1e280a30b2a304404688c906ae33a4282825f006a04fc0b58a67069a07cc329812e868714141a242e781a6147480f82a921ee454c02683dd07560b9c051835285cf0aa487b9153009a0f741d783ab0196031c7748195118e3ed432f867b014615bc1a187d5119215243c1833716c63a846c78d4102620b9a463c2a921ee454c02683dd075e0eac0ca88c70146232670e82ab1c01231e06580c706ae0cac6c780a30ade28e409881f50a921f546a08b630f060b9e1738ac509ca32da090c8ef15062ae2069c04d01a6065409082e101f602cc17b83d5078a037446388c891e339cc6498e8a919310046088c4913fe287c50c8a1d13de19a41ba86a6918f18cc090c0d3032a048431c88c708ea17ae2f58596918f034c09081950c72013480f915301660f542cb8195182216048aa851d0f7e285a090c0d30b2a048444dd0ad08ea43dc0658d250c4a17ba39dc73b04ad0b9e7488e8509060b9a2a1c2dd04bd14161848d26832b01347ec41218c4a034c41a88c70b2a0134608808d0b1e0484233847707aa0f1428e85050a86100c051819503e607d40db81bf024a42e419b832b066600d4095865c832b1c1c2a6889b032a0d4244dce391c9236247008c731c3a39147268059091a021c10782cd01da3f820cac31502f206544788371064e0cc432e84bf1136295c4508cb68e0f28ec4fe84c11489150e60888c903e607d42a181b7037e42e419b832b0cb914161ab85051c0231cc70e8e3f1c9a0b3401e829d0bc21c1a464cc110146159c781854f097e27f4464835706a206540bc831511e123267268e331192281a478c9ed140e0d2c1ba8e5918f638846c58d6701ea00f447849ed9c6232446ca8d7d007a03b4478c29d1f5d23261ba834a913737c452b873b940e203c1a5c9f70c0a27e2090c62501a620d44638595009a023487b80c9018e032c07c8393208e32341e381211cf238dc2b6802f1d4236c41ab889b119233ec39d834b11e235cc28b8a168e771cec534489b9b12331470089ed1c65048664690f7018e03e4065804d0a0613ac2738dcb0ade) (ReplayFast.packedGroup 6 0x7fc2a1c1471b350d4e5b189ef1685035e06b834b82420f5405140d781a60d2c0ea80d6869707ec0fe8095009e407c1d683dd0d2a36c48bb40d7824202540518695203e035c8a742b1a2fa31148c08c1c847b28b42ca82b1047a0dd413389bb13be27844e7844118a10ac63408b3516622af45818b1d0542181422085550bc90abe17e8362839f1a1c3418aea824335b469d81cf07aa048211ec267133d04865a181cf047a0abc15890850abe025409042b1812a0ac41a9834a8a570aac80a435386a60dd42b54353987a2b8c56b852b15c10d2e4fa83750f8628ec6bf8ac48563340c5028c3b0c0217ec58042af847a025484587df0e9e09d40e783db078e034c21f80911a4a118c2bd8c8d099623242a58583038227e41588353055e1414275825f0cba07fc19a822b0a860aac1cf42b1a1161f5439f82b10f860d2c270c2fd06bd08f65a181cf07aa407c048908b0fbe1d3c06981cf047a09d42f1857f119a11642f7861d0c5a1a5c85484e1028e0d5a34bc4eb03fe2e2c292423d8d2a407c06b823d229e08ac0ea81fa8d2b0f6c1e3901f0122365c6ff88cc8bc715fc50288cd0bde180c12b87c30abe3014158459593f6282c4c58a6114ca0dd433485790c0a1a543fc87fb0f5e1d3c6a985a8839f073c5a1458186ea20222b6cb970ab22dda2a1ccd11bed13867008e1d055a33821bed1530c7109d66738019108a29a211ecce7106a3e5441341d384520da20e7cd3b04ea073c53b81d301a6138411e42759a7629dc04a81cf03a6034c13a855f09c21cea13ac37d039e09d484f854884eb0df451e8ce9224a073c1d68a3504e90ac61ba89f484eb0eb40e78a7703a6034c158827486fb074c53b81cf01a602541be84e18a3a38bc67982ad1c250df684587d50f0613841be8a02839f073c6b642af8a8637ec1578cd8847b025438341cf94ee02542e989f9039e157c54141cf839e034c11e8dde8a870aac1598cd4847b073c11e844f0ba60eb421f8a3d224a27e453b809519d2074c06983d90b2a00d42b683530a0a14742c085e30d221a5c2a186228bc733c41598e2c8b0302542b543538cfe1f543da838f06a60d4466e837b06ea1a4453a85e314e515b604a867f0fbe1d3c4fa89f7045607fc0988cb8847b27e40e7867f0fbe1d3c3ea87830ba629dc04a81d301a608f423c862709c214742b6822b13ee3e544cd827b132d15b6450856b06e21a444ed456b8f8628bc62144e18cfe1f4c74e87d50f060df44f98a4b1476290a1bec27b14650d8e1ba835e847b27e433f87df0e9e29dc04a80d3075a119406e80db093a0e4c1be8ea1023e14740ff822b07360e7c4fb8a1d055627d20e7cd6d09c229dc04a88050cfe1f7c3a785d303a6034c318862506c62a0c2af91250a92153432b84d1039e08f41b8839b045620740ff423d8806147404a8a8319d20f74024804f047a07fa1b1c5d309c2189453b8095100a18c40e980d30ada07042b5836309a221aa2b6c1fb03fa153475e8edd1f3a3c0c7268c7319c2391470e8e3f1c660b4c01e80ed053a1af22b5c08f0382073c201851d012a0d8c67483dd0092013c0ff823d06e22ae43e1423d8abe12940f089d106ae06640bc823d01be0afc2b58691143a38c46488cf505560a74373456b9a46084c6b344e194ee174c0e980d3075a30341588d6c86fb07ec0fe8ebd1f3a2742158c0dd012a124424e867f0fbe1d3c1ee801f0092013c14781ff0456316c0bc89f915060e6c348837d06f61474531427588be16042cb41d39a7615b406981d308f2042417b82d5057e349c31a8c9301a611e42b584670a3a39f47378e131d2637bc1d185e10b461dba0e9c67f0562323469383ad08ca33a413a856d05c2034c3ef874f073e08ac0488a3503a607ea158cc8d075a349c2328091087e025464982750ada31ec17080d307b2415c2ca82b11aae1c1a158c67f0fbe1d3c1cf822b07321f543c1809519d21e641ba82b10a0a15bc51e851d132600d41ab825f06660cd40db865d026212fc27089c513e10ac61a9835113ce29cc53a869119ca381c158895884eb34ec5948d27192615b46468095118e31ec069827508f218d42b78d2c84eb349c6498095191a231c63d8275020a091c319856f1bda06c47278e530d2238d213acd27192615b404a88c704ea034c0fd86c31a5916fe31b84788adb27e46938095191a303469d8c9319b60b84069867f0fbe1d3c1cc839f1ada081c541837d0abe1a4428e8405143a33d47448e7f1ce216fc04480e508d201647f0427584ea349c06985d30c5218d423c83d9075a165482b856d1356099c506456d8cfe1f543c1809119ce025464688c718f607842b683150a0a14742b78a3d006a097c4e88357066a0ccc32e81b7097e1b6409886d309c226845004a3d83a628f22b6cab71572445453f4275991a349c04a88c718f6034c2b68c6b08f20f1408486350c5e0bdc16a8b8104ea34b628e8dec991b0374646480596c62012693c57f0c5a17ba683c6190bdd27be6db8b1e900b174c40289ee99f7087c0b84cdd9c320acc66e4c7b81b23cd2369cdaf18f6359c3698d8a918f231c82c4cdb821240ca649d1532071323606582f69713087c092816e957f2afc2888aca900b30f461d8be715ca201452b481d809e2072402c80516ee2f8c5e482a105fa2e22640c01f0066207262cc9c104f2))) (q (q (ReplayFast.packedGroup 6 0x2ff4390829d007a372a6f4cde9003e107403e4de9819610740198ede9bcb3b7c065807c914b122c4528cae9bbf08647ea4dcb81de01c20d6c049035a328a392c0f5095d1c86206840b17fa3afc656461385563f921bfc33319450bbe2f082c1011242f415587211eb61d1c39286c90c260dfc1774dc9833e14da6dfc2cd22790d1624d83449b770cb46514db7883a34026dac089237136c610082091b5f170c6574c6b850a3d1479d800318d5369e2d1848d0eb21c3c1fb801500a1368e0d98ca29b2b03d4168829b081a2d0a50ec4711439363e3138cb0914b121423f8ca91956024445247c785861f1c1298c9e9b1708541068caf0a8a32626c4c003001a41426c0c21d093e15ba6bfcecd195135f664b90d31e590e4e2338393194a08343618c988727126c05a80bb040228241c985db06b212ac64f90530ef535e60ba8d6d9946359e0ce81a117fa103c6564d57a0ae32c26a9c19d194516ce84c84e08b5b16cc2d64d4788361c120abc4ed2102055a198cdab188a06146a3412382460cc2554ce99155127b64f68a7f07062ada6a8c0eb1ed12c36586813b128120160788f788943128440285c50066101a6a0c20509e6059a69ac47f081612ba696c48f0f4934ae077903e9a4f12842034613859a184a692cf4f0b4a348e00983f4962b376414c8c76961f2e04484495786da08841b348b9917204e44ab4ad595aa23024f6c37513d92b564d1822f120d2a5654a8ad106e62c3a54ccad515320dcc58a4d0782023406024807c819f033c0668cf1072a369250ac665142933ee74c8ef51d2d207e40f855b10fd33d6048808d08f1171e32a86590b8d33ce262853a910b19544424cf1811e40b2674c4690955339e04885f299cb02440478c610a9933860f2823698c30344066856e8fdb1fb47e68c2a8f5b1a0c2fc855d0f7519066138bd30f5a19046304cdd8cca336266dc92d0ab62b2a505c03109a2153c505854899b334046134cd585ae0db411080de99a300d40ec836a8fcf1f9c5e34c93856a0aec07d80b09923157c84949758a8a3b1a486c97504da24323d4c5e70f51320679f89c698f73edc4504c6b8d5e01b2628c4771a89310e1088bbe98631cbc2a445d18cce1c1a1dcc96f02762e5a1a4c37318aa0e621a2c3b90a821192173c345069208941738170867319742e88f1105b60ce414646e789461b9a60ec457180d306e251849b0709074e11181d2982f043c1028d78816701140594c09898a444a5c0c5851a0d1c9e39382ec968712346044b01840e03cc368473d9d2e0dcc39e4aeb9c3e0a5c6ec4ae19bca39942d18e82948700f45214ac5807a01ba55ed183031a06046b14ab985260a3c19a8f10950700e404b4117822e059253ac117038d29ce24d8545229d29a669a840d1a55298e24d914e94c3158c086852903b9294e1d883de949716c432e4a43853a01b251dc41707fd28be01c806e943b12446064a0d85fe0d7a505c22303b52806113817493fb120c1598de893f7040c73b49f98432091a4f7c0f3046d279e6c0821903f1277e0928cfa80f705d40b980c7003a01ea4edc4990766101a4e8c00f002a1f1a47dcb2912e208bc47d49cf881612a24e2c48f0c2d26ee02a805706450c7e191831f00aa40224d0c6df0d3e131c5df499b8276156c694499781da3eac03846a98d521f721ddc6570a96153c1dd857a863f0c7c191821102c9264e87d8efa9197126c22e450991961422422c507108a422a4c5c5351b0525662d18e3a905b0b0c41646cb80a61b2a495cf11052124662de904691ff00ec08881e301d6071c34b806e918f23fc2038ddd00660cd414848ad842613c45df48a58206016c114892a914312141d183f4913b105c80c489b8222080c0e34897841230b2443c2131ffd21ee21b8103189521c66ea83191c65208607680708fd703ac3f5803b104113fe2c285ee8993043c26484fe84ff09fc2d4486b82764462431c1471aa12166768913690a7156c272483589f2375a40ec68705fa1a8200cc0191149056e17f8373063d006641a889d0cc6321c3c1801910c620740ad8896903b221c3d3801910c620d444e857510a644dc40e83c910e1214e2ba87830f4e0064431818f226e1a2c4388eeb079221ea0adc88707960f3c438887b02b6156477548458faa210e3c18eea906b018402f801910c617542e58603115a0e441b8883510860dec42c483580c2017c02e86750bca19641a648279ac217ba40ec15b114920162e2885287d700fc1f547b582f61ed229cc53914a5010607380409003039460d41cf8d02073a3fcc11d182d1f861698f4c8f8701547a542c5840e0b122d2c0550b491ed61028bbe8f5f0604618840d1dae1f84009800520bd1dbe2aa87ca8e77246417e8dc88e3304ec7804707a10619ea373c2d921b51b66024807e8da7023c048854e816703dc05946bd99ee153a1a3c6590ca20d1a34bc6eb0d611a5633088008bcb19d42e645439b2e150a2f1c4cb099e3a822cac2f3057115ae6c981471b45150e266889b00690d4e2c185968697085c750433193fa2ce206bc4b32261034e06982bb01ad09d62c18c80847b04fc38c4121991e0a646f740d79a760d2c6b68b4301ae08f409085030a8642a211ec0a30241035e06b812101a623341a9823d06620f6c1e3808f0a063e043ef874f04ea38dc0178ea1042e) (ReplayFast.packedGroup 6 0x1b3e6dd8ca4804b325c035820117fa3b3c37280eb004a32b436790e31dae1ad401e806c80eb01d476e42b782f23a4203ac0c7003e0adc79c8da300e90ade15b8bfd192e08ac0c08025195a06dc45e42b7993e096c0358c9b042e086c64c836f194a0d6c7108c9f19420adc15589808dcb326c10d8ca5043a32bc10b8c9901b21b94147828d1dba166418a8cb31e7a1b8c3d087e08dcb326c10d8ca5042e3264035825b193e0dbc1ad899c804b2ff403580eb03021b946598edd193e00f403686af0d6e1b6c39580251d163292012c2010442009486381648dcb2ff4763803d030201ac74780eb04021b94036800b21f11b96767805300d608040758e8f1f5e3d0c64c82d304423292367cbfd00d632b476884f109e632bc6538223043a128464c8c9b196603ac747803d1f5d01d631481ad03720ca419a86cf1bd20ed476e8e2d188e01d431c46cf995a325c03586cf194d18a603580d9051a096c063801f1e7237a46538629192e328c0d98cad0d9f13cc4e34629993e089410f8227033e329464c836f195e32b41ad84ef13310fe66a98f3880d70fe45fe8ecf00d50fe665880c71d6d059e31a8ca080d7080406c8bfd196201ac1498ed3193e0c5414e8e11196602241668ca1192e328c19686350c5232ac64d8e7101de085c86387c280d732c45fe8053040216642db85bd1966329c246806b192e089410f82270432329464c8caf19360b4c348808701d61b3a035ccb10b6e32cc2de8ca7091a2ff41fc806b195e08a410e816687f30d4465141678c52326a035cca709f232cc2cc8201062a059c372875f07f20fec035800f00261f0c1668c9e9dbb0364728ce51051d3b667588bfc917b2ff4100803d1da622f4652821b044a08841148c9b192e431c65780eb09e201b47958164917b2ff47698c9f04b60dc476c8c9b042e32641b788bc9db3327c5fe8ed3007a03ac03686b70e563a2e40c8e8a9da70a747454ecf9d9e3b4665690d3031a086464d4ecf82f232c42188524918f231c6504173866605ca763c48d090612246538cab1952107c76643f989f20fe2747c315193e0b3404480d9051a007c1498201018e328c7638f3900fa37a40d98409194e32b424684f31a4a03cc7474ec797fa3bfc658848d0b7a329a314ccb117fa03ac652820101b2014c31483150526327c2de85b7053a329c6598ca1091a0d0c7b58ac5081a231e31a8caa8c5332c45fe80eb194a036c14e8ca1194618a46598c4f194e16f44634c4f84020b4c2468c4f09f232bc1118c99218e021c3e14c4f989e3af60448c9e9ce739cc6534eb5862a0a32757c5bd19613a9664b84f9195e0a2c16d8229072900967288c9f006600ac0128d27194e13e465784a31d9208a472d8f8f00ee042a2e2c5c51a4d3a8e1668cb3058232847288e5a9d4308940bb41b182f213cc0b18cad040a06c464d4c47992e06b408080491e7201f4623810100fa3ce40bc8315036632b475881ad193632ac750841d194d3a860798d411d3734d43c086e482e70a3401781729d2704147574e9180923ce2747ceb119553a2e7108ca08c2b166464f82d519420b746598055057e43cc3d0861501ba03643488e769d13327c04482d519420b746598055057e037406c80f509061b4436487470dd6184430a85e10d2232a465785710a52151464c90c71d0f0d6c0e44e858422015418c8e831eba3d9c3878011050d3a0e005800d22f539fe07a82bf05b6327464f82971e923b943094e7d850e1b848a34e7b992e0cf46524e7985820aac176423b867a05dc093823a9ce736346564e5b821232ac73880e102022ff40848cab020a326c72d8c9d019239e46538e73051d39e60828c9b02022ff40848cab01c2032c06387af09f239de2b78cae9ce700cc06584069ce311f423f8e5d9952276c6534e5b8112060410282c9053246dc77f9187062a12042418ca5195e304c6594e5982f2060472bc16f192d395616082ab1fb63e5a728c5b7196139362408eb49c9332ac2108cb09c8b120c6554e3f845215ba719c429196138c631a8cb09c5f108c6554c498efa1de436f8c489c5b10a42de90bb080138863148cb09c33016c08080de9c2b326c02e817900a6018c0708cad037e0ccc1978c9d194a0b3c10387a5000634aa617ccaf185e13bc05f8cac9c270d640f081da985f32bc6b6875500ba05e407083f5001e0024651806f06660cbc7b58c9d185e32921a1c08905963d7202ec05d017e384c0d0c199194502fe0d08ca280bb067c02e4077892e15ba02ec19700ba32ac05f8ca506760d0403a8ca7091a229416f8cb280eb0ed4211405d833a017423f847d0906329c6548cb301220ecc4ed8ecd00ee19d42e280750685384e23d81bf066e0cac1978ca5017e32ac658847f0906329c65985b51bb905b6192847f0902329c6c08cae817f326c05f8109020632845fe81bf072e0ccc64e829b134502fe0b6805d02f20c546568d5317fa06fc19983370656327405f8ca7076a105c80840bf817202fc23d840f090a12346548cb30122037c16c8c9f1942094c14d82811e5201ca03bc47b012211fc2408483194e32bc65983b31dbe01dc7644e118532382665183331939381e6518333192d380609281709bff18a46594dfd8ef230626fdcda322b137de1608c9e9be301242058cad0812368c03f4def9b460fb26f6c0ff064a)) (q (ReplayFast.packedGroup 6 0x8c0148025016a083c101820d195e326c6528ec9035a308c16d8cb317fa328464e829b0896329c5a18d95081e32ac2e08cac889732c476a840685e30bc46528025072a0ede1978ca285e3049464c810d05e20edc7a0844b094612743948cae88970bc40948127089616b62d68cb088970edc7a082f10962049464c820d1bd2327408680310d221c742258ca90d9a3b2c64f85291d0d112e01882f10e3a349c65384b1024a326404386cf041a37a464e80570d221b443b883a30c4600942ed8e5f08951c7617884b1024a32646f48c9d006204a434883b71e820434657871d0e5332a4615835b193d1c7664c86cd0a961192366c0570bb61b3464f46918e3a32bc24585859a4e329a1dbc2f10962049464c820d1bd2327402b80870252049c36780c10b0a11fc23e8ca719520edc4ed45858062049c09482f1024a326410680870d9e37a464e8057096203040148023004a11ec06f8585195e1ca465583251fae040c64d8ca11fd22ff22c2c4810916329c1db8e4922a912c60118029004a038403a80df092e32aa178c125193208340118029004a32cc17880e100ea037c6558493092a12446538caf19521a4429a84b10eda1fd464f44b180ea32ac24a8caf092232a429a80b90f3e1592178ccb30b0a049464c80870d9e08346f48c9d00ae185c7be87a11e4a00c41788caf0962168c55d8ca689631a446f48c9d0d9e00944e285db193e204418a84b102e90bc630b80310ea6329c6518de9193a168c02b81251932021c367820d1eba3dac3ac8ae9140205e40ce8d6705e22ff2574cde9193a168c02b81251932021c367820d1efa3c9418a8811193d185e24684891cb916166598de9193a015c09280250b32161433a81750962185c23d848f1ced185e2ed85991966326410680870d9e3df43d086170d2232bc60d871d804a15ba258c125193208346f48c9d00ae1b3c64f825306b61c741538ca30bc206746548bfd09620a646da45858b3232cc0928c99041a0dc46f48c9d00ae021c09481270d9e0434018865d0b0a15f464f836f04a60d6c38e82a3054e178465484b1018236d47a081c90a523b2c1348caf0d222ba2258c031004600a4012847b0906123422f8cab194e12c4808471d810e1b3c086871d1eb63d0436481c9091a12242948ca71dce32a26f4c37f1bd137be017828e8b8b00c42e24de9805e0a32367cde9057e00bc1468de91bde32cc16986ce9be310346f88bfc9bdf37a415f802f1ca115c62b88cae9bd332746a0c2c9193d313e109820f0412325c64c8c9b024a00940d08170988f00cc55dc4031303106c65847e9841239322e4c5e1193d0b46301824b006600bc00f80250b3216244c083150cea0a2c2e48c9d02e21fa4168828702f22ff479d86af157632ac03a8fac957710848084981805e00940bb47e385a213e42d18e7c8943120c24684891956329c65480910fc5002e108805500ea060401e89990d5e3dac36d81630016260465984a1194e11fc530c343193d266603a8fb500de10242068ca7196216f4201498189060b4c7ae48218536208245ec179048d2066278818300ae022c104848100ea00941618f310da243ac7a781e10f46298464c47f185be1f8601283948e8703ac372c18d00dd18a61f286030c6a172a2e0c19b1ea916961478c9f04960b3455d45018b4a0fd220bcf2510210e760c18cac804b32c40128ca701b60ade1d5900e82cf37fc658407581de03cc03a406ba08e32c2012c1671956009464e8057040201ac64b8225043e089c10c8ca5193232bc64d82cf010e03cc15b8bfd081a3932178c06f00120fda15bc06b192e0adc178819f07390bc60b38cab00d6325c1138caf195a102c2778b44856f059c655806b192e087c64c80870402009464e80570432326c0798225194a0b3c1138caf08123932035c167195611fc0128c9d040201ac65682b7193603cc17884f9195e08a41118ca51932431c1678319010e1f0c0bc818117fa10cc1cec0c701010bc60b38cab056e326c23f80f30f5e2ff40358cad018e37bc65842b782ce32ac23f8025193a06b410b821d04362ff464c8caf194a03bc27c87f080d7059c655847f004a3274279806b193606b410b821b17fa326465280ef0fe101ae0b38cab01e63a6c0c18025193a350403582b682cf3b64658842d02ce0ffc653416785e232941108c99010e08a46578225192e0e746588025193a080424584f90a02059a178ccb102ce105c64b8219193603ac10f8c99010e089c6578cb1004a327414d8025193a0b3c02b82010c4e0bc46598d2d0e45105e7678025193a32c420b829b02cd105e0128c9d196208048c380ed02cd0e7610d82251936060464b4387882e3b3215bc319194905ce07880ed00eb326c0d68bfc80d7080411282210452325c863839d195d0096012806b17fa0dfc314406b804a0364035817902e6328a035c03d004a086464d80eb00a6089c6578225194a01ac100806d0d6e3dac3958c9f10320d0c650848f090232cc3178caa804b01ac64b807519660adc5fe80251d9e3a3c37242b7818e0e1c65382b70fc10e1e3148075192e015406c8de9051e311c33a85c11942328c65982c7035a326c078831500d608041968329194a19741cb82f10e461d0c834838719521a4465785410acd1f863148315035a326c03a8cb3192e311c65080f1189e) (ReplayFast.packedGroup 6 0x82c04380b9194e0154367847b093a128c24b86d1195232bc655875f074613e46f883f480d3014464b8129193a069c18c8ca5062a328403487e0834f32840348129193a02e46538051192e008c0148025034e3294151847b08fe229406f832517fa1f6464d42a3994205cc1fc8cb300a2325c10580870172329c367810d004a3d9c27c8caf0393128c2b741a780d205cc0948c9d05ca02e46538051192e008c014802508f611fc06f8cab02060c945fe81a7193501a60b983f9196604a464e8051192e082c05c8ca70d9e043401280dd05be329464f831906b601a415181c9091614a42b843f9825232740288c970416021c05c8ca7091a0fe438e8ca087f30fe406e80b9194e04a464e8051192e082c086802505ae327c652825306b60c643f187ef195e1c343758e5f03910fe605c8ca7025232742d18051192e04340118029004a0fe420080e100ea04bc06f8cab063212542488ca5195e32a47ed87ec8803014464b8129193a100418c8ca507f21f82200c0b9194e12340288c9704161b3c04380551efa3c940948c9d0b460a0a1fcc0b9194e12340948c9d0b46014464b820b010e01543678315025e0dbe7be8f2505070934143412f8172329c0288c97021a008c014802501c201d406f8cab092a124465786a3195104a60178283025205cc28f8ca082530704141812f005e0dbc16d82d5193e3294650812905450dbe1418dee825f02e46538051004600a4017802508f612342458cb3195e0b7414a80df061604bc2698ee2850700bc14182db1b760a32141ccb1050601d40b988c68507329465885b10b6e0a0c05c8ca7196612340288c970416021c367810d006200740118029005e1f0c7b3817909e632b41b78ca11f16065426684310a450dbe6528cb10b6e32cc2d882830172329c24682e5993e0a8e0288c97010e082c08686cf0f8605e402a86c90dd640c41ad81e1058a090c64d42838172329c659848d00a2325c105808700aa1b3c0868031005e009418a8199194205cc14686c901ba327c375835b039214a42f78465195230ac2b840b985ca2ff4151859906de014464b86cf0062008c01483f9193a0c6465280b9016a084c102815d195e326c24f8c23193e3284129829b05063cec35786cc8173014464b836f07f2327418c8ca505ca2ff405c82a30b320c543678025072a0b5c6508c9f02e60a6c6da43f99d5e0a8a172ce33006200746f240b981720b9465240b981722ff405e82a30b320dbc18a8051192e00c40178319193a0a347448e2e85cb02e45fe847b0062008c014802505ca037c16f8cb308463912172ce33020640646558481195d02e623d836f062a014464b8023005200bc01282e50172434c0c08ec7193632cc60a8c9d0632329416f816d01bd0b961518cb10b7a16d464e8cb30536120c6508e31195502e617280b908f600c436642e586de0c540288c9707f232ac2418481196632bc1728c9d07fb0c646098ca487f300c423d810d017a014464b86af0db6059476f8025083e32b42788e76873b014464b8023005200941ce42a380620a8c203439da05604246528fc306323272151c051192e1b3c086803108f6127c24c8493195e32a46558213011601d41ce8f4f08060a8c64b439d80a2325c24f8caf006213c4201841919590dbe0288c970d9e0434018836f08f6127c24c8493195e32a46558213011601d47b384f1195a0e7420c8402873b0dbc24f8caf00a2325c23d8213092632ac03a810d0d9e1264654808b1ece13c465687c302f20ff4292436f8062260476f42f1923232c2172c4830b8a32ca153c29b1042001c14042a385462ff4869842519610a8e0d68427073a326a0cec6e11021066616a802f1d6904a618a829080d31bc43a2871f0dda1c3c129831905460a041728ff280a300c40288cb300d2161400e82f10192014465982d919420b7464e82a705be32940b986cf194606745fe812902f2359c0cc80730d66326a094c2f100a232cc16e8c9d0252327c00e80c905b232841538f1f062a00940ba419d833a3ce2153c29b07f22ff2094c2f100a232cc16e8c9d00ae049464c82df194a327c1ad825305b232840b9869101ba021c367810d00621c343878f5b0dd63d7415381c9090a176c225406980a232cc09481270b59014634882f1024a32640438129024e1b3c2008ca105aa1b1c0288cb100d23b546534069993a015c24686c900ea18a465540518d8e1c34178840119420b5464e8057024a326416b8ca5193e0d6c129812706de1a4404386cf0c2e1b243948ca70b4601446ab8ca317fa03ac0348c9b03322352394c2f101ba00c420346c7824a3264178840119420b5c6528c9f06b60b5464e82530d220374367810d00623d6c37582a70392176c2f0844b8a5211946544401880232740178127025232c46518333052216ec5254401852e05cc34882f101ba049464c80870d9e00c42258caf091e1b1c5fe871d194e1ca42cc8e3308011ca60b98db5193d1c760b985a304911b3603984091dbd112e2258483091a32ac44e8ca68897015c0b9869105e2049464c80870252049c36780311efa3c9422546c78d22015c0928c99010e1b3c7ae82f101ba00c401286c7194e168c6d38f45062a35e2363c4071dbe166420486c68897037464f825300a2112c653469185e203740648125193204a409386cf0062))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56464b820500aa120c0cc8ca71bf632b40c18d3509e63122097c183081604ba0ccc4290332328c0d38c9d085235fc82b8ca102d232ac0ac8c97035a326c40c86d9036632b20d3c4290b7a42ec2024199a03232ba0b4c0490871056600a80251aa605c2097c20509e61402096c213042a39ea094c1811c0d0436484810519360424655800b99460c54199832d066a0ca464b800b194902e614d82c302e600540128f6b0e1e01cc153817921a60c540b74077992e08446be40698756351a028c051193d01962de8c47051d014638b85e1217a12242f08767194201442cc861080a30b6c38b89090b4a0cf41548c971cb60bda014c023195e122c653848719520ecc23d904d19362ff40c08159036e230200dc0150056006c0168091195232c42428ca70b6a10848ab4023804a11ec2b740158172329c0348c99002a122c2428caf0d8632a200ac0691932014464b86cf021a008c0148025025e32bc0328077025232cc75e84a301be005465583251fba040c64d8ca117fa060436b4015802a05a464d4015834e01dc0948cb31d7a04bc657819900ca04b464e80b9194e014464b80550d9e008c01481ad0dce1c845fe8ca1200600543ae875f1e4a1ae4153815d00e5005605c8ca7025a32743908029004604a4659812f195e1b9c65081a7035a2ff4416859900a2325c367805500ca01dc0cc8ebd2006128c0348c99006222841fa8ca9002a15141c9845c834f04a4659812d193a04bc6578023005205a464d81ad0dce2ff414d8ca082d301dc75e812f195e066403280b9194e014464b86cf021a007410287af1e9e0b945fe4129825e32bc03b819900ca01a464c80b9194e014464b86cf021a00740118029004a04a46508fdd195605a464d82050f5e2ff470c810109363ce4654817901163d3a0b4c077025e32bc0118069193204a46508fdd195601940968c9d0d9e02e465385a30052436c390849b184a32a43ae87a10b921842094c0b9194e04b464e85a3025e32bc03b819900ca014464b86cf004600a414b8129040a326c0d6906517fa3654655407780ca04b464e80b9194e014464b86cf00ee05a40d38cb30b463a1465282d71942327c14b8e7f1e9232ac38a875f21de43220b4c0dd00ca04b464e812f195e02e46538051192e043405a807502e632ac650839d05b205a46598c9f0dc6168c20b41a780ca04b464e8051192e1b3c08682df194a327c10883191f9d01de032812d193a04bc65780691932014464b86cf021a1514654808b00ee069c65982df194a08447df41a780d232640978caf0a8a32a42948065025a327405c8ca70b4617247e3407781ba01940978caf00a2325c08680b500ea05cc6558ca1073a0b640b48cb3193e1b743b4835a80cb04b464e812f195e02e4653802500ca01d40b981991956328406e839d05b215a46598c9f0b4620448d8835a80cb02e46538051192e04b464e812f195e01a464c810d004600a4032820502c2326c0d681a717fa06746598ca90b460e8c03b9065195636543e88ca10eb6436c76b8c5b0362328a03bc0dd1f1d01960968c9d0172329c0328ca500ee0b5c16f8ca1193e32cc04482530b463fea03bc077062a01943f08ca480ef019465280b9194e014464b84f3195a04bc65786cf021a008c014802506de32cc75e8077034e3b243e18e2102f2456408540658172329c0288c9709e632b40968c9d00aa1b3c08683191d7a3d7436487c30e1e0a0c1f887fd02f204b464e8051192e0154086801d04ee1a74032901317f90a0e0288c970d9e01547ae870f025a0a0c64e436f87fa04b464e80b9194e014464b80550d9e168c1b7812f195e01a464c8023005200940458ca90936151477180de87fb04bc65780691932009406e83fd0116467c65443fd87fa3284064812d193a014464b80550d9e043400e8f5d0f861c3c0bc8c9f1e3e0a6c79c8bfc87fb04b464e80b9194e014464b80550d9e0b646598c9f0b4602247908810825b04bc657812d193e0b7465980890d9e0b54650817300a2325c02a82db194a0844368877106b60374012856886b701a464c80b9194e14a42a287f5195104b60348c99025a00c400e8023005200bc146828f032a16c465841a789463e3a0cec49b12e906660118029004a038403a80df092a32aa097c02f033a32740cc82db1d6a067464e819905b6014464b82130172329c27c86cf021a04bc75e8f66825f00bc0974199833a32740178ca50332069c0b98ca105aa04be0978599051d069e65280b9194e04340288c970332221c36f821300aa29820ccc19d193a06646508173062a014464b8213005e0a4430a828c833b014464b819d06320ff4652419d834e328405c8ca706b632cc2d1819d00a2325c10984f90d9e04340978e831ecd0ff60d38ca10172329c1ad8cb30b46067401291aa833b02e46538051192e043416b8c9f194a0c640ce888687f305e42e7435b9d7a069c65082d90962014464b82130172329c27c86cf021a3d9c18a83190fe23292172c1790306404c65642a38b460a5c09441a782e63af40288c970d9e084c65180b9194e13e40868f4f183e3d9a094d06d13a20fea034c06907f232cc0948c9d00a2325c10580870172329c367810d004600a401282d90962069c06f8e19020a04245fe8c9b1956060423f89ff0f8632bc18a83fc834f0fe46598051192e) (ReplayFast.packedGroup 6 0x326c0c08007193a0c640068cb0800f002c6508007194a01d45fe803d003604340118c97020a326c0c081091956084407080531f1632c412d8c9f0b760d0c7b58998801701d45fe829d0036038403a8bfd00a6008c64b8ca504223af47ae870f0dbe1e9437c86af0196002c64e8319230e3d1415380510b32019c0d38ff9194d002e03a8bfd007a001c0118c97194a084403a8bfd00a6006c0708ebd0f4a1abc00a80251e86396401b8c9a800f32940038c9d1d7a002a01bc01b019600da005c3150046325c108801b01c201d45fe80530f4a3d7437c86df001601460118c970422006c070807517fa014c00a802519560c940848c9b19423d5c1cb82c51932384c6a8400b8046325c108807517fa014c00d80e10f4a1abc06584a70016328408580379bda0bc4653400b803601d45fe81050015001e18a8023192e3294108801b01c2032c03a8bfd00a6001c8c3829b196232840848cab001b3af43d28f5d0f861abc3878005002201bc143840d0b32411c6534007862a008c64b8ca50422006c07080cb00ea2ff4869818119360c940828ca105363634653840d000e000c0069049104100b6208818d00e5008e00a802502ee38240168ca10046329c00a802502ee05c40bc801b01c2032c03a8bfd053600dc0948cab081a01cc357856f185d00de0168ca1058601d45fe829b0046329c00a802502ee05c402e801b01c235b434d402d802a00940bb802d076e3292016c023194e0054012817702e2017418a802d193a00dc2d18166806f006c070807517fa041464d820700a606b464f402d802a00941bf8176804700540128171017e0054012817702e201740bc831500360384065807517fa008c65583250212326c0df8ca106660cbc19b832b193a32946ee829b0586081c2cc8c6a80470054012817702e2006c0658075005a32cc0118ca1020a06fc19b832b1bba16d4658402d805a008c650402d80ea2ff46568411002a00940b8817902ee006c07080cb018a030c08281bf066e0cac70a8ddd076a1abc1688035006e01ba011c075094e0054012817100360b840d0810a80370144653801b0046127c6278cae8047006c0128065192e081464d88bd033200b464e8c9f058605cc01186b70e56184a032c051194e06640168c9d058601d45fe829b002a00940bb8171062a05e401186af1e760a142cc8ff880470144653807517fa06640168c9d053605cc0398409200d006e00d8051194e06640168c9d058601d45fe829b02e6014c1d580231eba022c65480650b323624035c4091d9901960288ca7011632a424c806a8047014465380231dbe008c00d8051194e01d45fe8199005a327414d8173093232a404584030b321f1a011c07517fa06640168c9d00a2329c20484190171006e011801b1955008e05e8caf033200b464e82c302e601d45fe829b00ca008c03b8ca500a2329c030848308fa32cc65480911d91006e0288ca7003632cc24483871951006e05e8caf033200b464e82c302e601d45fe829b00ca008c03b8ca500a2329c030801b1d9102f60cc802d193a0b0c0b9807517fa0a6c032802300ee32940288ca700c20094240848f090e32ac6598ca905be3d4a011c051194e01840128ec71966008c6578481090e32ac654841f1ea6187c8584065802a00940ae4051802a009402880bd00ca05760b8805d02ed04b618a8015004a05e40ae8e5680a300b464e8051195604a403a8bfd03320a6c161812d02e61a6c2078cad002a00946d88c9b02de325c1098caf036312547c7416f833605c2096c02d193a0144655812903320b0c03a8bfd053605cc00a802500ca05dc0b8831502f231aa094c5a3025101960288cab00ca04a66c78cb280bf122c02f4065833200b464e8c9700a232ac1618173004a123415184f91b5d017e0118cae800f014c3d28f5d0d96400c357870f000e01cc0af828080a300b464e807517fa06646588d950c4a32ca016c19902e601d45fe8c9f00a232ac0168ca7081a017a016c02d01ba246401682dd033201444b0405f807a0a7403886b70e5639e2028ccb100a23f2c6534051805a327c04482db194a0b7465982bf033205cc03a8bfd00a612340288ca9143a3ab42ed8d8b1efa1c7c85e4051805a327c16e8cb3091a0b6c652819902e601d45fe805305dd00b602f819900ea2ff4012806519563d4c654802d194e0a74028402d80ca32ac02f80250926037c0168cb10b7a1084827405180ca32ac02f8025087e0144657849501be327c6c78cb30bc2363c2f8883080a30194655819900ea2ff400a802500a2103c6c78cad196604a409682090426326c64b819b02dd04a6163817300ea2ff402990690d5e00540128a4302f23d5464d81291cb10146242808b00ca32ac0cc817300ea2ff46c78cb3058e014401e86ca80a301d45fe8015004a04b410a8213194a325c028816f0d5e05e403940659962066403a8bfd00ca329c0d8829d00ea2ff401e81a6836311fc03a8bfd081a05cc81e4199833232820d6c3430e1e2042005c00b1935069e2068dca833318cc65841699e220a3a03ac075196105661638f5c825f107480c4075833232cc03a8ca708520eac3824075a0ae32846fb8159192e05a465581ad193601d40078cad0876368c36c400f88fe08140c1840b09e604bc0078d248333415c6508df702d232ac03a81ad1936)) (q (ReplayFast.packedGroup 6 0x19742b8c4d309a200d2241c483095d148e6e08db30b46367a28fc5f3093a17ba164c6810d0e2bb2129c25305920a92036c36f0d2e01b2280c0cb018e15ba27ec58d0bdd13ee0438fb2887313c408b44258872109449844e389c62f7a272ce991d3e331a1f1c72f2109086e02483e280b7394c4ac8dd8803703fc02d81c109ca13ec048801b0436152c32b85ee8437070402d80ff09ca086c2b744fb89ca153c32b85f519ca006a272c0d108b215342a78ec90cae17b2036c03b01d6061c03644b19b362d42222c5d70889128627d8478893337e452e85fb17d90e1622b838488cb039c7a744618cce398222ec9450aae2d22225c37507361d347c0444586a60f0221ec93102762b4221cc923084b10944a183831249109e1b98a0c884b0dd41b989288847107c1ba8cda8843156c09d90fc883f2c1c2ad893a882f177c1524407972217dc5ca43ff99de0aba158c2b121150b3e59785f7166d0b2e16782cb1b850ff60f189f6876f0dd43f94257824e3a82030c51b1d9a100c81482570a363b3476f849f210a034417c83e500c20edc1ea83d71b2e14141fe8be7176a1a1426283ff15ca04a45f58b2717ba0dd42bb899287ff34643398aae87fb140c1fe88670cf21f4c3c48bb3098a13f42b08be887fb140c1fe8baf1af633621fec6850a06199426287dd0faa1f4c38987890aee19242b08bde876f3b3476f849f210a140c1f283fd17ce2ed40948beb16ee19ac1db43fd8a060f941fe8be91766158433084c50f1d0ff61f2850307fa100c1ff8b65176e15542fc8c3a87ff1a1428182f907ca199426283ff16f2158427e878b0e2615dc69d8b7087ff1a142aa85f919950ede26283b687fb2d445a28b53169e2cec33084c50ac20ede3c683b684af0ff428d8edf1d9a127c84284030a060ffc5d48bc9205242145e38407178e174c2008256880f33745e144019d02178470b43ff975a2f5c281902917aa337469d8bd087fb146c76f80d11d9a127c84284031aea0ffc814850317962f1c200908b0faa2dac2fc83fd01a6174c1ed8967100615748838ad68803399c5eb43ffa10a140c1ea838507fb2f0c0948ba919ba2f1a198c20306610a6e334829a837f080c0df400f81e6003a1f8c0f31a690fa62298a0a876f1554604434f843a091a017c02f069d0c9e32b8326876b156c83f439d890a465a1c9c2190b8105be10c816e870f038c517437f82fe22b21b7c1e3113505660f8815883bf087c0ef435b81fa314206ac66301a90d3e00e898e864f13441934343861225f219bcecd07fe11e219ac0f91a890cce07c83e88663039467041178416045a197c2ad15050cae02683ad08ea0f7a194c5451d95060e0c18c34864b052c0a1858686330b6c14942f798de19fa178c67307de15d413c85aa85df342c6cb42e59ff210f216ec4cb10c50b5e145825e85a304c46b542c586e628340f18c5c856f143c5ce42b18e9a27da146c28d06cd0a9e09d88528547196c183830903b61af214dc5790c0a16a214ac0891ee106066cc8d4f0302315a146c2db05290a1e3338f88850b1a1c17f87128507009432b909a850305ac1a642779cc617ca10ac205046d08460c489ee837f061c47f41b786160c241e041b38aea19bc32741ad809e335c1f041a7876a3b7a0d0c02f0066371c51a83e0833322e409d813711d105de2eb887482e7175c2cb416d912e3db43a141678f96190c2c9415d94120d9a0acc11f042e0772025c04b016104d65378a7c825b17cc15d849d22a104a67338bea821b37d414c8c948217187481340bf888a02fc28a8b84818b12442398460817f11145da40bd91f2379c47340b9a12e294c2f64077957a0cc203ac55b02761e1c2724073898a04d2033cadf04da2672032c6510b2d017e1c182ff02be143c32f405d8796034a028c4c10a0e156426e403da122333c0e98da8806f0f3c069402d806a00a62c6802588ae17ca011c96f0ab62e5a00dc2df21b900560bc81510561003602d84331c6d002e0788158801303cc8224007801232740038023192e006c7518c9e80133504003c01b000e002c0b6800700ea002400d810b004600a464b400b8012328403a829d17f90026003805f194e006c06580c9004a04242508cab08fa32cc65483b3201a32c2003c007001232740058dbb0046325c00d80e1019201d45fe828d05260a746508cb1021204142de8cab1936329c75287ae8017002464e8007001605e4651832d069d002e005802d0d6e1cac75e800d1942327c00d80e11cf1002e75e801b01c201d45fe8053007a3d0a004c025049a006c06480070012002c3578f3b05020c5401b8717002a328472a8c9e806f0934004800b0d5e3cec140801b01c201d45fe8053025a3af43d2400b80ea2ff401e80090046325c00d80e1019601b4869818119360c940d3800a805b006c0118c97040a326c1928213195e038403a8bfd00e61c842088ca717f232b200ac0091d7a00360118c970036041464d8205021232ac07080cb00ea2ff402987a50d5e01cc016800c8013008c64b801b01c2032c03a8bfd00a60a6c6508cb1021204146558c9b0302081475e87a51eba1abc3ac8015001200143e182790fa20adc653401580360384065807517fa01bc208800d881a39ca005cd8d194d001e0118c9700360384065807517fa014c65282110016328408481051956) (ReplayFast.packedGroup 6 0x19e43ea872d223625b218bc6670cf21f54396807b199a0c5c18fc03717290c5e18b807b063d0d565cd826d13850c7e33386790fa61cd44eb819904da0dec5f7431780f6199c33c87d50e5a0c5c5968037199a2c2a18bc07b04d709b44d3407b80f6234c135807b063e0c5c1aa8243074a08bc49343a59b56105c6d6431f80f629fa18bc26b00f600dc463829b80ba2292135c07b046726441368a9e8333199c3538297198101ee18b8233087601ea08dcecb0e5d01ee12186670cf21f6c3d883551a7601ec0a885271a3e36ac0cc8ad504f20a6c47d407b9a7601ec241824306aa1d3433386790faa1cb4130826b05f61f4c39a87db0f621a0c3fa86070af209e42cf85ab0646046c1d284f7101a0c7a303c2fb0fea3dec63e448384860d5456a874c80f70d5433386790faa1cb4292848307aa01ec45a87ad11ad10ee11985d706aa392c1e78520882f175c2924317846600dc1aa80d30bae249215bc6c71c4d08ce1aa82b70c0e08cc33386790faa1cb418b86bf2236233c13388c2862f0aa433386790faa1cb488c80430fbe1d3c12184171b5a36ac1cf8c5d0a4a0ddc204843b062e3112119c2330c0e219c5c84233856e181c33386790faa1cb488c804309ae07843e9873517be281c66f876f046623ca18bc29d132d0ade33386790faa1cb415b8929062e237215bc6670cf21f4c39a83551252269446e82fb1626199c0af83230e3a09e4595815f056e380c6b246078cce2f4a18bd11b1279069626086670af232fc1f785ab062e06922d3cd39191e061c6de407b8b4e01ec15b45a7856e05d47c282190fd9120e46c911b12710fce2bc860707e6169a13fc5790c1209fa20bc9691a0a2c8207ac0f509050cbe16684168057038c197401f8056007a2f1c0f312610d3e1e286cc8677041c1a7402f806200ba12bc33b04ad0c2e08d89a0825b04b42f742a380a63d0a11dc30b05450896112823a801b012400641a1811a1c3200fc01f03410026104800882af178c0ab47059b4a1c12498c47f139d23ae4758a5685133694144471d9f0a1c72494c67f0faa1e9c61349258a42392a491c96d0aba2dd2463c8c711a63444549486790ce23ca48fc5590f791f463e889c092332e4c2ad896a91ff25a42ab8bc2844308847d348e99a962f6a46ac1d711aa153432d81d291ab075c2a746938d262d7c2aa8b8e918f234c28a8a928fb31f645b848bd8d062fa245cc1d906d922b60ec8a2a914b2a342ac8a92910f249c2ae8a8c90e3221c54947879d321f7c3a784e5123e1e6239ec78717210ba645289c084df199c1748ac104de143c5a347398ab604ec338426f96aa28641378af485d32d5450c8ac110e22bd2137c2a105f63a5c1b9873d0e821cfc87a82e91de21ce43a58f0104de0c841cd84db182d19163228a0f0bf2286a322c5fb0c022cf231fd1011981137631f864509b922962ad89069137156c4b848878ab6249a438c2a119f5219e33382fb0272145488f48599466154c52341ff8dc607fa429c57d22d20eac6bb48318ae21522416c30716fd0a06328828090430a3c16a82b4903303ec1be4811827e299a401cb110a0e2c1a3fecd1712a51fd64b5822f11e91fc64b5855d16e51fbe2bd872e8fdb31cc68f81871b551f8e16a8ab8897712ec25980de8a57422c3ef874f0faa1cfc1ba852b1f251f8628084a08fbb0efc37044e389c62f0a3ecc55917211f462ac89b68f973e4c59047c792ba266c5c2438987120e2c06f47c3875635d23d7c5670ade088c2a743258cae0c94276409f88f2152404f85708f3f38345db478f8926069a05fc557017d1e3614585e48f171a043418bee8f0f156c4b4414f823e053a3b8c7d31d3a1f042af8c048edf05ec60b46738ce62cfa3b6c48f1d4d15865a4856116891d9e5a5875d84da26b20fdc0ad03f51d362928daa8e8b25142ae8b3a8e63032475c434ba15213b4267834b03f91ca688c8131216625548974721815a38a238ecb8913cd1c5615989828b0b19947c44019803216122b8c0190ae1111600c8444864b006419242a380320a8a177c01905dd06de00c81b6834300640d0410b8032042a387c0191ea51c3600c8cd4832b00640ca470580323342376c019210d0a2600c82888dcf006437346e380322e2a2a1c0190a851b8600c8e368a0b006428246cf8032365a366c01914691b2e00c8d0c8d8f006467b43c180320f0235ec01918451ade00c8fc48d67006481046a980324192351c0191d911a6e00c902a81bf006406f4035803200d2266c01909991a5e30b85ee8d2317e450a46738ab62512335c2e1225d193e2bf8024805b0f5c016464d8d022d4a13bc01921360764849845704ee17c476484bb013e11e2324cd610be518a60ea836a8c3f196c667402d80320f7c84d81d90059187612590c48c2f0064731434b869607fa30ac5fd0bd904de09b8e608c2711fc1fa45f58bf23e222f6c6850edd118617d8460816b02d403745cf8a0e1aa42e6c55b0b6117262fe857510b1171607580ed19a516f610482368b7721c46b145b789d62aca2dad1a30cae424a2d8c5071dd516b60278bf68b530db41b58659060e08a47d385ee8b4b196432a865b0b9a36e42e343138e620c4c323864d18fd161e51f85071465011e023807c8a83150424d8a80817f070c6f1409b88fa11a42548f8d013502f605f80bc8b0b))) (q (q (ReplayFast.packedGroup 6 0x15542ae89668467253c2ab8b6a84630c1c1f4850481530abc1fe8f0080f702a45518231015201ec11983d5053621c2119c0a9046508c6135823100f602a45498a970b9e0174493426b80f60f54118c0a90d062a7c2fb832280f702a403d8231114a221c55683cf078e105c0e081d5150e29fc53883ff154d08c60548a8d0d0617e4191407b815201ec11888a5110e051c54b8665155a42a42818cd9153d08c6054839f0bee17e454741eb972a156c4b640a9815207ac52a82670152275a0f5c66701520bec730827f03d60f5418f813b172907ae05482fb052209fc333807b04d639840f5832102760d520f5c17907920c8417d86670cf61f5439f8e6103d61d9c67582c515c507ae33382fb1cc207ac1498bdb0d120bec3338e61026219ec3ea82a904da09942c88713097e13b4281823106f62fa2118c2fb0cce19ec3e9873513761f7c3a78e6100860e6c1cc8cc12206228c118822d05860c2c39341eb878607ac14b85d08527199c33d87d50f4e0a4c14341678cf61f543d387d702cd0c864b9826d121509ae1358b2c863f02a4148896c84ff0c7c13f80a905f6199c33d87d30e6a34ec4eb8be116fa2fa218fc0a916ea02a4148832116ea0c7c2ae896c863f199c33d87d50f4e0a1c321859317b50a4e32185930f150a46333827f0cf61f543ef872d0e9e1ca40548b7505221564333867b0faa1e0c05485b117650a46054831f015209fc333867b16ea1f7c3a7834904fe02a4333867b05260a44190c5fd17b50a4e3f38be90ee22b8a148cc8917d109fe0548b2484df304462b419989b62e42099c44501a502a6054819904de066405481330cce19ec3ea872d223204c413f87fd0f5a21ac5ae427f8a0642a414883cf04fd0a46333867b0fae1f542fc87ad0bda259a13fcb3b04e7142c5b2413381520664099826f87aa0f2c05141338cce04cc33d87d50e5a446417d80a903321f4c341807b04e6025469d86670cf61f5439f868304de161c61e882b050e247c565426f812a078417d850321020f3c25f8cbf04de142c5d84273806e09d469d86670146175c0b9857306a2388c41086a1225213645c9424d8ab2289a0b0c0ef00dd02a612680a902c206640998d3b079614741a88f151c7209fc139867312320fbc3e3427f8cce18fc6ea837112120a4c3988cc484e7199c33d87d50f0631644cd8eeb12be09e4482424d815205846a481990cce04cc33d87d50f061a0c83a85fb0bf234ec13a824d0a3a0d441488dd504e6266c775894c84e72d8413c89b4849b09d469d86670cf61f5439691190086163c2eb81730ae60ec43058115049a34cc3c38b788153066402e80a8849b0d441488e4b1c863764219808b074e09348788b1504e502a60cc8161026609d4333868301a605cc2b9860b04fe2d8c4a590750bf617e419080a914490c862eb81730cb2199c33d87df0e9e44741a484450ace0d447278e4b1c8610ac6ce85310f0e2b7213fc02f02e6195c36983c082c30c8433381330cf61f540cc83d500f605e41e78d3b06f21d143f8816112ba1eb45b241618cce19ec3ed87b104fe15e43ea872d2232010c17d87d30e6a1d8c0b083ef07e616ac20a82790b8a20bc15143798332199c1ea868320ea17e45b286830cce41d42fc81991a7619ec1ea87d306f22dcc5b58579098a167a1bcc6830cce04cc83a819907aa0f1c1ed841703820e941bc8c3c874b199c33d87d50e7e109c34190750bf22b1a1bcc4170512075c6894321806e066214bc37107ae0a220b0c37902c20c820ccc1330cce19ec3e9873517a6274c0cc837b17bd06965d7850b169504de220846e82670a5c09b8af3074a120c20f858f0cce19e43e987890fb61ec43ea872d0d0644643dd80430bf634ec0d2886b02662bc45828857161215e41f7843b0b3d06964998939126e069449f4483874a163c3338af30cf21f6c3d887d50e5a1f4c34183d51a76120c6a68f888907446402186830bf617e4577885515f22bfc49a857907de167c099843b8b56131c13c90f1049a09ce3818272874b2bcc4948b20852f04dc14b83cf0796199c40186790faa35343968803074a210c4358938874b24dc3d68af6852f04dc33382970792200c33c87d5083e2c843418d1a852f04dc6a686830cce35c45904137826e034c14b4137852e04dc5838b11074a0f2c57e43a58d061a4214bc1370cce200c14b41378cce0e945798137190d0e9601b83a4882f132c4c68750874b199c14bc6790faa1e9c6138b20826f1e9c61383cf164101ee09b88f700f6143c5d98137852e04dc469439f8d060c8e6bd8f88852f01ec09b850f152d04de333867b0faa1cb419181370d0601ec28485fb050e0a5c26d9118852f0c8c03d81370a120a5c13388be86470c8c03d431792ba155c5d44137826e0c5c333807b0cf61f543968323116e21ac473413780f6145418b8667074a254c17d8136862f01ec18b82970646199c33d87df0e9e1f54396868322321ca447285f9050e136c47343238cce19ec3ea87a71b36309c1e78e2a852f01ec18b83a50a2a143c333867b0fbe1d3c3e987350faa1cb417d911902fe0624191839f052e26fa1d2c07b074a145c28783cf16890e9603d850f0cce19ec3ea87a7184e2eba18bc8db00f6143c588407b80f62a8c03d831711be231433386790fa61cd40cc837b11f90c5e18b807b0cce) (ReplayFast.packedGroup 6 0x7245fc831b0b8d050e0b385f700ff17f45ba400d828e050c0a58b8100f613a41ab807f06861b1c14e84e9170201ec0a3858f029a0d5c1a1800d029613ac09885d50c620f7c1d5827f04da19044d7429d8b32394c72184891c0a202c12782711b7d01fe0a38b8100f613a41ab8131068618b400686251c0a387c63b82ab049e03b414e86411ec100360a3814b1e7201fc061800c851733c42fa414d851615cc2b583251a3a140c5c0814d0bfe469a0a6c503029a309c4c4428b85160f0c2f283d7032a1742145c28b0ba20f5c67a82d709990a2e32d84b70f1e0f5c14584cd0bcb3474138826d10450a2e2e8870b0516189c2f2464784da37822f9c36d0cb217ca245c6db0eaa13e42458d23088514567f88515010106ce39981b285cf194c17341c982e632d40e44645943e0d9a321c4bb08f118fe1ea801880fb176403e8b148c7b25ec09d8ba28c7727042a989ca8c471a5477d42e78cae196c173454387ae150a310c3c307ae1b82126c24d146518263de8b5c8c0f11441c446018b6202522fac3070d9504fe09f81fe88c30b74431865708c108f611e87d089ff13fc2f986211501178606c80db0c4517462f38d1d026916c684e865708ae468c60e88d5039112762e1847888c317cc2f7849d15010b4678082d109c10bb622885f083430ad415d83a5011a02ac367828919fa068209ac417026a14c403d82ef06e22e0455582ed087b315435342ef874a209c1b3836b0c5a0bba176c26d134504d620b813505da2a9c1f4897115ce10f45e542ed85523e043ef874f00f6176c1f491670722123c136846107320e6c07882c704123de41768cbb0e46213c42687a488c32adc53f893b162e10f60e18c3285070aec27b80ab0d9d04d6298807b19ca115c09a84cb210a426c1118501021617c209ac07b0a62115c8148aab0cf61f5439f85c5026a0a0c01291670cae3242141c07b16522a9c23082830879105e6ad85b104e219ec3ef874f0fa61cd474e89e905f609b44dd8a05140e1f043cc912d198e084c24782c701e2105a2d8c6610cce16c22e2cce504ed16c613889ea84ef115c2f986490cae09da298c5b1003214c45b845b1803214c42d88d3d0ba219942e28f888ba3006429885b11a7a32245de445b88b63e222e2c6810a6200645ef459f96422f7c7c0859f12d116c6300853100321434528459f95be164e3ea87df0e5a1cfc3a780a88b0f0c1c27b45318a6209b469f81668a63143420044f786ce258c15a44db8bfa059e0b3863d0c76442222ccc850c76191c73042d78b120b5a185c055061507fe6c981fe813f030c04f43a781e61fa2177c08f05dd00361df800c834303ec0d042a78fc60d3213ac5110a2d09ce0e9856e84ab382c60c423d84da1f620e5c4590e5d05de2888254803334ec00c41738d8e20c200cc2a7079e09cc00c82a709b605cc13a911d088a195c32c81770a060e9c05e82bb02e6194432c8657223a11142eb816b047a072c0f9882110220d342178fdf1f3218e21d3c1d1047a02f20bbc273054e006488e844504ea175c0b984db074e194432c8657104205dc0b5823d069a3e6415a43a782e6196432b911d088a175c0e8823d02ef0d5c4924019854e0f3c15383d304e6131c0bb82750cb2194400c8b63074d00660178ce500310a9e0698272813703a404d427394ee0a9c1e784f70a621bd418486810ac230f47c482730e8914c627b82a7079e29dc6b783090cf61a043ea8cf90bf21eb47c487450a16257227bca7709ee35bc63a8b790a622fa227bc2a709ee15861ed8c9289ef29dc15383cf1ade19e43ed87b109ee30f464489231a7e1fc40f68267122a288c522855d18750a9e28682a689bb130440e42a7854e35241d3cd6f187a0e9c7c442a782ee028c6b786790faa1e0c26e8d49054e3004775899b122a18044a641578996055a184c56116a50b5e18482d689ef191427b45618a162eda0abc15706f115663678d9d0069155e2bf84c68a631a0c2fa4517827634a228ac1010579144e639829d1c3914366498509809a0aea27bc64d0e8a30e226ecd4909ba30ec5cc42a78d1613dc77582a7120913de4c286011369136e53b807a89b310c428e44c782e6034a13dc51104f50066376801888832c0c59a844116390bfe33382ff21fd12c65d9850f11ed120e56a8daa85cb144c172446f94ca254452e443b8876339a22dc6650cc62ee222ac89b173110ee32b86d2884b130c5c342838506109a20fc2ff06e6440a1f4c9ed07d1105e4208ea685070704141441594d230a2200c5ff0bfa289a1e3c36712ae0e5209ac425078e04d42e78122870710041c1837b15611006535837514f10ff62e187e087e70754268845b0a9d0e962c583a487d32b9c5948373154d04d654c8135070629bc55a43c7952a29ec1ba837b14d90f065b48a8b06f62be21d8d155216217c21d3c68111790e9622a85f2873f126c2f8437996de152a1aacc7917c90c8e7fa87be852f39d414b8c9485ab0b548a542c38586392a13fc27f06450c861908c56852312c46cd8290830b37540c28d4e864738e48e18c728643373c2068dd2863f17bc2f880910c2d0b162b08b52800f00ec01c8006858746b463b429b88023a5214bc40d1d190a4e73a8e650bc2383a148c8f90a1a2ed213fc27f18e2102c636427f881e46ea135cc771c8e103471d42338466)) (q (ReplayFast.packedGroup 6 0x34240c58dd5017710c46ec406980c636640bc80011d22315c07a800102f23a4425380631b3201a46a78219020a10241908dd9075602ec201817505ce3b52082c10503c2332400081791d22315c01c8dc518ce3d947cd8dca80d3041400081791d22315c0318d9902fa34240f88d830416376466484a7086201a4190810680d3315c0298dc5010a01a46ed8c6713f9041e6e28cc918ce0af438a410582f2018c1218d9881eb37540c2818b0ff23422061c0e90185018e0bc800100c6315c07a8d4f02f63dbc68440fb80023ce207ac06318ae05e407a8d09031203de8ac8dd48103000404040f580c6315c000807880c7018c115818d1baa061c6848181023a05e42db40c38f56026205dc12702dd026e10382051b9a095c6a7404188fa3742004c78107e1000e6c18a731ba100062808dd70002373c0018cc90012366407f81050082026c6e8404181fe315c0828dc5020e374c240804101c202ec254877b1e3a0ab43e740bb820a371407f8c57010a01640838dd30902010407080cb018e119c6e183ad0582117c2ed90bd0e363d6c38f8f6b0d9245141c3820f1a9e05e47008d828013021402c81071ba601041d380c30412002430181071ba6120402080e101962fec05d877d0f3a12a4233846908d611b46e8914f0a520b2c2b281450ac502ee031822b0082031c05d40099bb600246e2810118ae04146cc8041020e374c0638c190efa02ee7b581088013021402c81071ba6120402080e1058e03d41d3877d0ef236647b587a509f603fc1098d8318ae353c1748386800700046e78dd7020e374c240804101c212bc07c8d9901ee315c02c81071ba6120402080e10ef202ec00140018002002466480bb81f602ea004cdd700020024061cc57020202ee0618dc4801302ec02080e1018637140828d99001234240c381e920360e1a061c2c11b8500260838dd309020104070903d001101c60f28d828013018c02080c7070e05e47ac81808003041c6e98dd70902000466480f701f603e46e2807118ae014c6cc81071ba6120402080e10ef2000e00184fb02f206044ef8d828007014c3be87791ed60024001806e80e3010408387251ba500060838dd31bae120402080e1019602140008d4f00aa084c3d286d10ef21e8c254846708d2374475985290ac613c46c68dd48003041c6e98dd70902010407080cb0192030c0008d9901fe3a4c62b8dc500a600e415184fb1b0608f403886b90f021c9211ecc571b8a01040838dd31c7a0ba41c386b90f0203d411e42e982f2277a151c0390082041c6e980e10d5e1de403880f51c7a08f60348dda8137315c01c8dc5020e374c020809a800302140838dd31bae1204020823d0012014c0008c57020237141518dd10137026c156c2ad1b850a8e029824d98ae3b342148dd8847b01040838dd301c2032c3578779095211a46e88d8d1d9a375420e8c5700721b92020c1071ba6032c20480411baa102c8038dce808301040658d8c833307a479787b48083102408383210082373a0cac19f1a9d01060808dc501ee33240838dd301fe366402086bb0e2e0654362878108fe03842564195820e374c065846708d237441d6845f1b86176c85e40418092010423384691ba20eb41f583dd09d634220a1c40f1bb201a46e7411f83c207946c1811f100d041e083862b1bb504261c381790302061c0cc41079476373c24681091b8a0b1c08180fd1992041c6cc80e1032a050a0cccf591a11050e0428c5700a61e9439186c91e3a00e46e28c6702860a8a0cac1071b3208242808dd68047093411e802300ba0ba4011823d032a0aa4300819904e206520ccc19516422b7c5ee8cb9033214aa174c19504e22f7a126c63b04ce06560ca823d8ada006411e41eb83aa16620cac1951a3a008a0caca5700462164126860113ea281452c83750cc206542af83910c0616d452a805d17a629420caca5700462164126860113ea203c5024023832a07ac39e8135004507ae0ca8d490a72008c327807a832b0654174873c832b14e46a4881f0c9e07ac21189190ba615f41e2835307b215c40ca442380461154302839106e242d421142e984da0ba214ccc290532343a2ccc5a91809160e02e88cc8a131a1c6aa44e186ea02b4284874b0e5a1cfc7808cc309c114263358f92899b1a04632448981d63cca231c03b1a550e3e2a288ca865b1b04131880084b70b6c1968f8b04b60f1c1c7443d811240d2206c1c707a714a42b343bb8afe284c09680250a190d1e3c1872d0ab62dea1a1c37504da112c65d82710722459c35380f104120b343b6432586e210f2175c40d000d0a76361872e83b70eb40ed88cd08c5076e14e81db0bd618e2153c47f095d001e003806e83b70bac2a382e1075a024421f85971a76006443a858308be032c0ed83db006e1bb43828d451ab2049415d82a7145a22ac3dd87cd0e961ee41928b351672296c598432587d20e620edc597075a21d422f80db0b060bac2a386c3064a3ba4069872f03b50c9643a80cb07a623246a282bb19190a9e3288659054e0d1a175c5970afe0eea14eca1d0c5644ca0e4c9a9133e0dd44f2414d96ae2d6c3028b588297016404584851eb9050e07882b31eca08bc175400d970201ec33a8b8100f6053400685e70286052c8544143970205343238142829700bc28484cb068644740b986cb0d8e) (ReplayFast.packedGroup 6 0xfc0c5801b075606146ea8dd3000a342401f806300d6000c6eb8481018634ac2338c571d66012420e88888007006c0358dd301c63664001824c81c7006c03583ab0002038c023c091000a342401f8063070e011c2338eb3071e14a405c8d82803706146ea8dd301d20014684803f0126018c6e7840b08fe030c23384691ba202441d6818d1b3205fc1c7854114c615ec6c184ed0a52006c62b80b905d5006e1d680490036086c1ee85d703b505fe6e98dcf08fe375420580630002375c69584af18ae1de4245817f1a9d063623f80051a1200fc20580c308d2374423380e900c60fc43bf86ff046e0cc41048d83071e375a0c5cdd108d211f43cb8098830b06140c4c001086634020c2cdd3000a342401f806318ae06141c380470d7211a43c08dd1030e373c07482a6830f1064766418588120c84030cdd91e2a16e42d783ab0a3a149427380610cb902e60028d0903ce044435786b10dd23c740e380051a12079c107820d1bae373424d86bd01710606000824682ff065c7484017800a34240318d4f040a005c23387fe802f353c00b822b00ab353c0028537147606e46e7887b1069005e0028d09021e01540f4803f0116018c3da86dd1dae3c7436a8413027a119c26b8049085e0f741d0832d002d05f60f081e902eb0d6c66441598df61bac0ac4161800a34240f18dd502c2059462b4171882633220b6c06305b20b7c6e281531b9905961d68049085e223a0b0c0051a12080c1088dd3112e375c44e8ead1b9e14a420781be82b3071c0abc5291d59054e0788fd0829f353c0878442829313bc27c81951ba90506233846907ba049e0268cc8823f18d46e2411d9d62315a071cdb718ad01062338475008212a2001c0e300c60e1c00186b51bae1bfc2de40b99b8600ac6e240798416018c36d86e90f4a3cf486682bf07020c541ac838d1b9901c63618d82808f0e1c071904080731be41718238800b02e40848dd30172011c002811d1a9e00e423f804f8096373a01cc1271bae00140a08dd5007213cc6c08dce80730014027804700e2373c01c820b1b0607c40aa40718172012e20d8dd8807305046ea8dd3017210240318edb00261abc01c816118ad00e67bb8005828237546e980b90812018c0008d99000a107403c8dcf1a9e13cc23f820500261de41f840138eaa1b6c1fa801302c900166e98d9901e6049c6eb804f028202e4204806318ae001401c8cc900e20e1c00181bd0d72089c3c0811f1ba211f4674403981e6018c000804b08ce11d46e8847d02ae12a2002cc571ba636640938dd7017210240f08003000a3322001c0f300c600e41c386b10d6a3c7437f809921a20cc42338002800b078462b81271bae05046ea8dd30172102403181f51b06080c4f786fd0df63dac3758743000a1032093c1411baa374c05c8001029207840938d4f00f2315c0a9814f1b31054e02381271a9e047608e804f0322054a0a7c40904aa225a093c14903c2374c24081411baa02e42048063042613c40938c5702e21b6c0ac81651b3200140b6412782823754278814903c2374c05c840900c610746e7812711da068c6cc41499ba612040a08dd5009e02e40238063029e366475d8d4f09e205640a48171881205c20acc4f10426018c36d879b0872158c6c1852902b105c607784811f91053e6e981411baa02e403181711a9e13c44768d4f0456102403181bd083a373c2458dfc80e3011c031814f00e222da0b8cdd301721024000807918ae3064079806302af1df47b58ac48293315c0d188ec828302ec05c412781e6122c37c82148173011c0518d42808f018c26b80971ba613ac6ea81710172373c0938d4f0282011c62b80ef0756052428c87910d6a2b120a4c4f1202e375a023c1710002011a0a0c0010822011c62b412789d6375404b8dd30002049c2088dd918ae064c1f6412782e202e46e7901900c623840a38ecd1ba2375c8428b491916262a05cc4eb1baa025c6e9840b02e22d1427784f3024e375c6a781490282051c113902510ca159c265823b0d962d342b7815716a6126c2518ddb0c0a2d3c13b80b882e3376420484eb1baa025c6e984d700c600041e484e9077e10d420d8c571b9e05c4664804b10c6049c476417180c60e1c35a86b90dfe1e040b884ef09e6375c6a787f91b320cc42f18d8308d20e3c6e8417180c60e1c35a87910a3105162408d2a824f13bc2798dd71f46353a084c42d1bb1041e31b8dc481f7103c63d838681eb159c6eb40978c623762034c62f1b89018e0318d9902f2090c0f080f5199203ec62b803901c6014c04280691ba6018c6cc81791bb2189c31a8ddb1b8a0b1c15980970d763d5419d82011a5a375a082ca3b1b9d03d60318d9901ea07dc684810518ae05f46a7818b1baa01a41c98dd2820b018c6cc80f503e607dc68480691ba605e48ad84371baa05fc4f38d4e81eb018c6cc8179000209047a38c5700c636640bc82191a9e05f47f58d0880d3018c6cc8179048601a40318d9902f200040fb8d0901ea315c0be89f91a9d03d67a3806981ea01a406d80fb18ae06146c680f501f6315c0c28d4f00c63664034821d1bae129c6e7832109f237642188b4481f705e40008e9080d301a403183f91b3103d60318d9902f21fe468480fb18ae062c07a85251ba903ee0bc80631b3208640b8801d01f503d60318d990ff2)))) (q (q (q (ReplayFast.packedGroup 6 0x124029826e809300ac00b8dd301e6001c6e884870412022c7f08041009e353c03580450f860152022c041002e011c6648dd31b9e0124190840b008a456a024c0071ba20e8c7b58759002e374c07980051a12018c309804909aa315a035c0171ba603cc0038dd10efa3b12027c0051a12043c00b802b1ba603cc0038dd1090e082403184ad0efa1dfc36f86ff02c60dfc2218239062a37546e783771b1a33f46e64041809e102400b8047199200ac6e980f30412001c6e8806300020e8c05d8dd509de184c3ad87590dfe1df40208236809300ac277814901ed01160cf8dd4802f00ac11580051a12018c0228017081201246a7810f00d61ed436e86d500da02dc0c18dd51d62315c0da803b027a135c293406d805601246a7806b000a342408780170812001c6e884870412022c0318f4f0dae03ac6e28d0718ad01ae27c810480d3023c00082bf01be125c02acddb059a370a024ceb118ae37640248d8300a601140038dd10056121c104808b00c6122410f808f00020afc06f84971bb60b1c08f404998ae03ac0028d0900a601140038dd10056121c104808b00c614d4036836f1e821ba406086f9046a0b8c6e286351629005e02280491baa005c02a8dc918ad01560158209000a3424031803b01d6406c03740178056001468480631a9e005c62b803b01d601bc357848b0209005e0248dd5085608ac0038dd1002e332423b805516890126022802b04120014684811d00761d0c7b68c2c808b00140be8d088057001c6e88dd70056121423e8dcf113a374a015c0491bae00ac02280711ba501160358ddb009237540158143023900ae0158dcd040e01246ea80071ba2022c0028d09008a315c01d80eb0596026a022c06b1bb600ac6e6806901620b2c02240b19bae01640978dce80d303cc07880b0808b375c0358ddb094600ac6e68207000e374404580051a1200047be87a50e561be40348cc9011a011405c81e103c602bc6c182a90446037c16c8fe31b8902e610380071ba2022c3d286f900c6054c4f780b19b8a18bc6e94069840e0014684806303d2011c0a980688137014c04d406b80d6332402380051a1207a4072802b1b9a0b4c1038dd7000e3744045889d1b9e01643648f1d01862002035c0491bae0004035840900e2374c24a8fa880d700ac6e682d3040e01246ea80071ba2022c0028d0900d6315c029803b01d6026e78d874280d700ac6e682d31bae00040978dcf00b201ac6e9849508ee10bc25e406b840e001c6e8808b00c600040798b011e661e04020c1e100823512015c06b023a01ac0248dd50056103c082402b800a342401d8dd700d6370c0248dd50e861ac478e809b199207a4015810681371abc38b80011b86001c04686a30d3644ac85e8dc480d701246ea80051a12018c6e9806b08c6315a035cdd9086a011c03540719baa102420590191b9d01266eb8bf90176012404b8047064201ae6088cc88093375c05d80051a12018c000818918ae00ec075806f0d623c740248495097a119c23b81708093018c0028d091bae062462b803b01d601bc35786e90db63dac0038dd117f2373c24280590116011c664806b1a9e043c10281630f4a012411182291b0637341c08fec80d7375c0238cc9009a023405d8b4517f2373c0038dd1090a0e8c03180051a12062462b803b01d601bc357875507ee19bc7b580590a06022c0008bfb044e0124101809b040e360c6e6812521721a8c1a08ddb1f6a166c01a824b0d32044c08a87c50991012604680071ba2121402c808b00021e9415f80df0946376c21e8dc2808f001468481e90005006e0d789fa800f006c0028d0900c6011c66481871b9e04246e9800301d207a40f38d991b063afc62b8321000e1abc0248d4f091601aa024c12502dd011e00d80bb000211d402680b1075a0f7401b832a803700140238cc90172011400d8475083a012200dc0711bae37546e784ef017200140b28dd300362d1421a8dd8817301c46eb843f028901c60238cc908ea126c0388047199200140008d451f1e07e2059c6cf06d901c60238cc900e2375c24d854522a101c60388dd3008e33246ea8063017202cc0f98d99041203cc11b87010f02006c60c40b3808e332421f80b3028902e60238cc9087e05140f080b388ea1d82038c047199210fc23980711bae02cc0f08761028902ce05c8547008e332403880b310d20d6a059c001008e3324387835b0172011c66480711bae11cc2488091087e07cc51e8d9904120eb422f81450bb60afc02280b3006a0aa412584fd1b860a94468816c8173011c664849122a101c6239854504460e3c062858b1ee617ba023c0471b3205fc6eb8071008e36640028d0903d2000c088820302b20582023cdd5012200146848063030a315c0238dcf081e0e1c0c68d8303ce02e40ab8002831b10fc0c2814500d706746eb4047887e06140a28dd718ae011c0ce8d82808f0ecc0028d0903ce01ac0234185830a062e0008db6830b37540028dcf02ca374c2058dcf000a34240318dd3000603a40f081e71b063b046a7819d1bae11fc2458fc88103065c040417f887e05140028d0903d2059400141459baa37440028d0918ae00ec0318109028a374a084c001092211c408484bc81c731ec03740c38566371431b800280930eb44448eb28037102c0358dce8007374c07480051a12) (ReplayFast.packedGroup 6 0xd61b383710abe00d41e482e502aa140c0118047021a0a6402288ab17c62c345708eab0bba18f2023c02313a6011c4a889e0808f459c6b78bd313c5010619f8168806b0d9c1b880410a06011c01a82970092459c1f389aa80932f8c5f5860513c1011e1b38371021a01145f18d9117d501168b3867f0faa0f9c3d382cf166646bc59740418f7e00d40868121029a459c18440359362459c4d9401b99ca07641a78245072a42e41e38351051219542d283bd07863b0c16a8d070146147403e85a70035007e22780150a8a024415a8c830d6d005689282770e5e34dc8928c0711aa15342a490850ca6195c32d84d1007602ac0528289006a30dc15a862d05e61adc31b863304be12941e3825b003e089420c841d062a102400a81bd02aa02f46b18dab1a3e1fac639403f817a347a01dc5bf057100ae30f836c803b0f2c00c401b8b7606ec45d40079382001c1368b90800f2e5c00c8b97002e2a4c0038a331732199c02e89530cf61f5439f801b0776193c5658b8d03861f2200dcb9700f6005e5cc801b1596005c5ca8b97004619847c08c890fb61f4c20387b11d3a34ec5c986050d1e0e441b8916110fe2e1465b81ed03b2111459f401b960e005c5ca8b9700462e646448cbb0bbe28c200bcb97160e005c565801b0c0628c45cc401b972e2c1c5cc801b22662e4200dc0171596112c1ba916704120e447c087df0e9e0e6443c8007091e21f416380f112ed005e0038a3310fe008c85a8b9906e23e0464483910fbe180c3a791330be20e645c882e10bfa0ae45ae80a50c0d001e13389c0800b01ec1a881231c69000e6f58e8d0b4639aa000c00100960014684800318ae00ec0008063075628ec76f8dd308f6001c6958dd4800f018400040038316000600b8d990036000400181970a6d000e00080171b32006c10c8dcf18ae000c20785c11ba9000e0028d09000200740038dd11b9e018c450875f0d72135407681068003000400b8d990036102404083208003000400b8d9903c2000c6648dd3003600fc077802a807f001c6e8801d1b9e22843af86b90002005c6cc81e10006332400d80051a12018c26a802b9eea315a000c01d0036373c00b8d99000e37440028d0900c600046e98ec118ae0c8401d80ef01c5000600e80171b32006c10c80071ba2373c03180011d82090462b819b1baa03ec0ba401d802e366400d82190002091400b8d990036086400e819b002e06046cc401d83c2373c6ea84ef1bae007401f8126803b373c00b8d9900360864003801d227e42e42a78dd509de03d200ec0171b32006c10c8001003a373c6ea84ef1bae091c62b840f000a342401d81e1000e37441d180590116018c0b5802b007e332404681f31b0604442e18dd301de0ebc037861d006900fe00b8d990036086401f402b9b9e37542778dd703c2005c6cc801b043200ac664803f8b86000a015c0171b32373c6ea84ef1bae001c0f9854f0acd007600b8d991bbe006e6e780171b3200046a78041003a13e42798dd71baa06bc11f81e11fe2005c6cc8cc90036000a00ec041005600146848d4f021e001c6e88dcf0746121402c80171b32022c02288a1008e1b743b48f1d073a111c29480491bae14d46c1801d03c207cc664803f013a1a7414f8dc2803b005c6cc8217042610240028d09021e001c6e884850116018c0ee801d218237542058dd31bb2415c1ad80691b8a119466440499a9e00ac02386dd1e3a1bac024804f03c201540298d8280ab078400b8d99000a342404781f30dce33246e2803f01ce0262029c0171b3208746e180051a12043c0318c2120620d647ef8dcc8093373c0038dd1074612146a7802b008a0fec02386dd0ed2111c2bc839d000a3424087805901162fec6ed85a10bba010c34e8251009214bc6c1404f802e366410e80010489012602c80071ba2022c0028d09021e0e8c021869d002e366410e8001048a001468480431e3a005c6cc81e103e63324131809c808f001c6e88dcf1a9e00ac1d18485000a342408780590116018c22181171886375c6c18dcd0086011c223876b0d3e093c6e140478002023c3518007225501160028d09021e001c6e883a3090a018c00087570eb61da476b84470886045c6218dd71b06373404786a3225501066a78dcf000e37440028d0900c6315c01d8045008e01044504047812e0c82022cc570056353c6e780171b3213e46eb821d008a170c1904045800a342401d80071ba2373c2428063008a374c0778fb100dd011600b81b11b3101063ad875f1dae1ae405a8bbe8057353c01580971ba500ae23380051a12043c0038dd11b9e0e8c02c80171b32022c03184691992013419a833303c2360c105802b01de315c75f8dd51b8613cc76d824f201500ae10580051a12043c6e780171b32001c6e8802b0dba1b7c375814b038e0afc29a8dd7043a1acc25180548057082c25380051a12043c0038dd11b9e121402c80171b32022c0318bbf088613cc6eb8dd5043a3afc62b8321007601bc03c86ae802f00146848063000200ac10480171ba6011c0798cc90092119c6a281e1046e1bf436f80411b9e01140a740418056005c6e980f3008e3324000804908ce35140f0804d008202342af822b000e37440028d09075605041ef84d7210a07e40278d4f0ede00ec137404f83be1b3c6c385588093005c0238cc90082)) (q (ReplayFast.packedGroup 6 0x4d401d85d1012100ee01a85d10046001c01d8b3b02ee2d9201dc007006a008c03d85fd1a6201845c08b4c806b00d4035803b0ba2014457e403580d600ec03d85d1026a00d4287846111b500d6035803b0ba201ec09a80351a06013c16e8a7f008a236c02f8b28806b00ec2e88afd007636143e987350faa1e5403585d100f604d42fe885d14fe118446d815f00aa441c1b880450c9218a421f8b17006a131429f406b962200ee0358a9700d6174409a807b011e00ec0278aad0cca11845468a9b11a617f4342850f20e901ae09a807b011e00ec02785d104e201ac5138a4708020232035c06b007604d403d808f009e1744230809716d6239434284c50a1e182c2b9812c812f09b44e585fd011b1a142aa828680d700ec09a807b011e013c2e88b65175217f4342855512261c245d8865709fd00d61e8836b06da0dc417c830d1dee00d2027c56b011900ee01d826d138d00ee02785fd008a01ac04b808f00f6174409a8461031e00ea04bc50f02be107a035c08f026a063c035404f8ba2025c5b280450eee1f4c39a87d50aea198c03d85db026a07842e88271151a1cfc1b98e97084e056c14282ff04a61314377804e812f023c2e88135012300345b94051800e199402885070cf9023e01184db0ba22de401185d10c1219fc3ef874f04e2289c0478c890cfe1f7c3a787d50d0235ec2e88591056a13dc17082f90d4e1e6438983c109822a22047c07b1af6176c2e8808f07061c1c1cc80f1158e32ec1368f78811f2a441a48ac8811b0f441f981d50165020626583f303aa00f42d686ce80fb2c0c59a8b390882293a03ccf150f7d01c64bc813b174101be0378071107e007405140719c4a01be03d807d00f201c4098806f08b20f2403f407d879e01e6038813100f901c6037863f00f20f2403885032152261c037853119e20f443ee807f05ae059c22d407180e214c403783c907aa01e667c8951034901c628190a9130e01bc31f8071010228a41e48cf912a201e2040c58502ce27241338a4080e318fc03885032102133c854898700de1c841a5809300fe1f342c281670eea2eec5d5813716cd01fe4748d4b00fd01e603784b9175e23a42c24071817a01c471583cf1b3501c625885f700de32243cf406f80de01c403780230a0642a4098807900fb33e4320863f034901e601183c90a6101be011850300de42a409881471b3612c41e786411c5501be037802307920f3c3f38d5f17a6217a03bcf01008901be038806f0046140c1488cf90612420425f866117a6008c03b863f17863aa45b8407787aa12e2038c3170a16117411983c9004501be0118071004601bc31f84e280df01bc6af8bd30fcd01be011805d00de12e45db8bf1176501c6119831700df142c1e482c480db04e4189406b801a2a82015c1d5005500d601a87dc80d317dc629406788ae1ebc8494063801a04d2030c51105ed01563338d2e808301043f740538936072a027c20b14e901362c98af08097008c13a800680930e2485a404595ca0114011800715ce21145694047808e019c02e801915c9011e4968ae5008a008c0038abf0a2d0116033863f15c90106001811a8077003447a40358a360f3c479826d118100ce1c4807a805b04ec189401f89f2066200ac00d0a61000e672801507ae0f0c00184cb07aa0f2401686cf0c020f8c02081d307f900560118003008a007c010804d0b8a0054397832906da0dac183837100f600ea00ac5c50006339446a84790976357400a401f8b8a011401a804700660f8425b801f0b12010400186010095007e022804700660f8425b8035003e0f94001860100921e34020804b88f220642504049808212dc18680030c02128406483c6808f22b467286c702e62354001860107f9011601a8ce5078a0f6436788b9069d00d60228631006a11e402680030c0212840238049013d011e00186310c0200d425080cb11aa15ba022c0030c62180401a84a1019623542b780030c62180401a84a117e60c1c23c80f90d4a18cc04f854909b204ac5e2833d00ee06f405e8513118100d6312801f07ca115c229803500830104397403587b20f342ec872f06520d141b686550cb20ce41b5401f8006007c3128631006a00841ec83cd009a176423c83850e5e0ca41b68307002900d602285c50e5e33940228d3702e60c3400f80350c62000c300854908f21284329865718d2032c26c804700922fcc12f8bc5067a06f405e8e38809300cc14440478836069a022c01f0006010446a86310c020714250404199ca011201ac631000618043528eb708f2115c280872e803f000c01a860119ca140400f80af0082011622b844f08a60ca471f86cf06d1010646a849c806b000c3008ce51a6e171401a8c0303ae007c0b98033061a09741a983e1051212dc16d839505ae0cfc3b2847909423e7c1be401f879a013419b801e8077126423788ab164e318c4ec403599ca00ec32b865b006a0f3412f85708077424c6184035864e3c5400fc0a30a3a39ba00dcd5b13ba099c52f401580f62e7a001c01f0076005400180ad0cee303c3d7400399ca007c01d82b5015619dc0ec8633069e0b8400a849f094612cc23d80dd015a303c46a80a5048a17142af852908ce006c118828b06ce0dc402080351a0e10240018be322ce2f92001cae10006148c07984ab0ef61da4224839d0525) (ReplayFast.packedGroup 6 0x15e00581351539002e18a813516420c5409a8bdf00160dec18a807b0cce19ec1c891670fa61f7c39a874f07320b1c247837b0bb644b410480f10c221d1c3d0806b0106015c18e400b862a04d4333867b0fbe1d3c3e987350fb61ec41bd83910c1a459c44a8969225a0e64117822d00161b7c4e9827916fa0c743258301088616aa01ec4cb007902163dd868d0fee021a03ac68d0e661eec3fb87370cd215d408c8cc722320dec50387c11f72133408a860f0c1a05ec27a8084809b028405390b5060e0e241b6851f03a2185a023c75d1696034c3ae8b4b008e008c1ea8744808f2d4404780470c9a01bc3ea87bb169e17ec50b404796a21d745a5808f006601d400c805d07aa2d4403787d50e5a2d4c0238d3b014a1c6402640a5926602644a3407580662b0c00c83d51a3a2d0447180751291026e225822b0135023e0478766813f0bcc897409d828e07fa04dc37505a1023e04782671359023e7348a16805b156c016407d8a22001a032c51113350026004826a80b724bc2fd890e80ab19bc26e402f8032158401981cf16ee00bc5728023011e32f4586803186ea3552017c1cf15da026c4bf8421174d001618d8353000a0364114822700fa00c403d8d3b051e00ba018cd3b000a036c0668055080a1d4c018844480ab0c6c00285e117c60d4c06c828f0452089c03e805b06a200be032834c800b01f4019831b06a63c0c2b38c610ade037469d802f051e288432b865106f2416c1a68004806700cc02a807d8cb2288202ac31b06a634ec32240338066159c02a8c61088a0c3c26981d903a60de202ac31b0066015404f8567000601f4068809c813f22142e584a304e50276019856700061404625831b213e015403e8053094618e42a78d0703b22884376801907b614743df89d9029a043203ed09f181a1eba02ac31b093e15bc13980cd0caa0c3c22288531e2900ce18d85971ac2390432b872f0a9200cc1b8857d0636015478a8493079618e417089870afa00645f181291ad201f4755839901361d2474e862280ab032c2528637096a12cc0698d45057900ce32c90d50afa194432b872f06360d4c0ae8ddd0a9200cc35b863900aa0e2407e82bc80ab01ec02a403382ba4354063838b00660156146805481372e0c2fc8bf481331814518403f86ae054401f409780060104397844d03a615a2048c2f5217d023e2fc8be6805f01740174087998e1f04247837b05f61d3c355839907363bbc0788209010d023648e899b146d007600e80d2811701bc3ea87bb19121a145e5406f8cfe01bc33d86630cca3e045c08bc0809f013c1a1400b809e002a044c04f0615021e0278248810b013c36b4083809e4512035c04f0da1018e02780c08073013c364401f809e3d72009c04f0e21003e67e8e3e8013340406590071c761b6468081031c8e11fc07f8dad0202387c0708c1102f2007c725840b135a00240c98d6509e6003c1028013007100266d68ce31a42449c40080090d89007e0278d0102f2040c723847f00b203fc6d681011c3e03846088ce3033e06a46b28d21040a007c727912700c6418c4008397062a1aec71a87a518260b1c729401f840a007a01fc521007d018e0bc8c110352338c86c83a91a4101865ec89d304f22a7a02fc557012901560948df317c5013e453804f0faa0152027c04f114e01567c0867b0cca222a027c06100aa013c39f805f07aa01aa02fc0550e7e2ffc02f40618e7e2ffc02a88a7003201ac02fc26d1049015602f8055114e0064605405f809e0f54605805590b61f7c3a780550106017c1d2828280bf0154453805f03d614c202fc85b0fbe1d3c02a84f70cb204b2027c73f00aa229c041808d009e21b45ff884904ee017c440805d0796205c025886080bf013c046886d00be1f7c3a78062809f023402f87df0e9e013c04580870f2a41bc39f8055114e0184298886f03d62ffc42340618116021c3ca906f00c2224c031c8a710b6018c2c385d080c30154041808b010a115c13b8061015a44bc6768e26809f017c39f80890b1e01545ff804e8113022c043879520de1bcc042805d01120ed440d40898c9e015202fc05f0112023c41c82691051023e0448271106e022c043879520de20f439f86f300aa02145ff83b5106616c4409405f8de6229c04380850032017c04782671051023e04580870f2a41bc453801900aa15fc263806100062242044c7950e7e216c043808b01122204439906f1126000c45890a310a10236046808b010e1e54047906f08ce1cfc02a88a7003214c444981eb00d5023e23388a700322202046c773011a220c4538773011a17f439f805510b6021c04490a31092023c644855d03d6205a047c5fd0fae17b443b4055811e229c451805520e1023e45188a7011e01563db87d700a9023e047889f1a762262047c08b011217a4457408d811602142fe90a480c31cfc3798087010a2ffc030406b97fe2142031c7950e7e021c045806b17fe018a035c73f17fe2122031d06f109501861da881480bf20e41da805d10250156037867e809f211c1dd8872805f00bc099403b806e008a01ac58f006a01ec20b8055009e17f40c78d7b008a19ec3ef874f00762c8c1a48aa0809f00d42c7804f0ecd0156028832b0575014632485f3044217c201dc0630075013e2e88d7b0cf61f6c3d88b65151a013c17889b6809f))) (q (q (ReplayFast.packedGroup 6 0xdc470d84e311de006a014c06f0fbe1d3c004839100862cba012c0d3001714c400583cb008e005400583d5003228e43ea87830afe0094003400b8012167c0058029216a0dc403787df0e9e002415a82e107322c82005c0090015009613d8025002100a60148009006a2942014c029006b099c00640298a620f2c1ea88eb000e266c48b401d8022008c271853b19e6109200ccb81002b005400c83d5006a011400a80190796011c0258015001a00a400e8035003200e418d806f0faa1cb42cb85731a763c043e9803d00e2256c02a8964807b0054014801d006a006403783cb008e01f400680390636165c2b9826105521a2c3e98661103a00f40038845162100f603787d50e5a3c0415883b707fe28c465d853306de1bbc197403980de0f2c02383d500fa00e4133808d1a7600f448889210132246a01ec7d50e5a1c64003403980b601944f885fb159900d600e8029002a00cc01a8c3d006601bc3ea87830796000c02380110a22137c09d8ba4806b005401a83d5000d00d600a8033187a00a200ec01d002900a600a801900de1f54014808b0f76000c0e74029802a005e1ea8022802b00540048bde802b00245ed8015002e01ec183800912d23e043ea87ad16e22ebc001801111fe01ca00bc009002a25a47c087df0e9e1f5439f872d008a02a45904015802a1ea400b807b060e00e200bc01500fe00245ef8f810faa1e2c03d83070f76008c01e885e802b1ea40048bdf008a3e043ea87d30fbe1cfc74e874f002e005459080870045005e004912f05c21f2a00ac00917be19843c5807f1f11003600a806f0faa1e0c483800d000e17344e3400d802a14c41ea800c802b002400e89d2801b274c004c00d1a62002413689d48013005c0048014801b00340048afc801b00340048b78801b00a42ed800d1f0209b4031400d801a0112014cf810faa1e9c0048c2716e90036014807b1f021f4c74e8009002e00d401f916716ea157c41690850a6200341aa403f8f2601ea01ac03506e20a748b04035a2ce157c39740298012005c01a90b506e2459c01487b3002100a667880810a61005e01a80230012005c644826d09b626f200bc0090bee00fc01480090a62005c2fb85fd04da26e40f58994807f17f402c40178bce002488e806f0fae163c00880850c2a17dc00b803f00b309b44de403f808a00a6037826d05fa01d44d140178bce14c42c7801300fd002603787d504da1e9c61389d70bce00240148d1d002d00a60048357007e011c02c83c30db200a403380790c6a14941614079808e149413f406788063b3481440298a4a090c1488513090500262f38067056a18dc02c8b810bce174401f82f500ae011c2c785d91e2a0024680802900f200442b381ab11e210541aa831101aa13146404067807e17442f3809505ea3474033805799e22e040248057074a0ec4228861b09661292033c03f008e174403787d50f06179c047802988ae00a421d902900ce02ac2df4095856a179a047c01104f6001a01fc5d100de1f5425b85e719ea0f341de850504da1e9c613803f0792008c00387df0e9e1f543c1872d0b1e0d1c6208903121a0c4403a84f7120100fe68e85e6802f174401f8c4d002d019e11885712136424c012806720b63c0c32880dd02d20d3202cc5e70b1e003402c408982160bb2043c2af233207042af852d0ea20042042c01100de1f5c2f6808b0d26154c13689b480d704ec2d940698faa01ba02bccf1216a0124351839e809f3e4c155835c803f00d45908bdf153e0dec17d805719fe013c66f8c5f22061f4c3ef817b003d015e54f8179034a013c3e987df003f3a7439a801e8017002c54f404394be20244ee401f98be010c17d866713761d3c3408cdf09ca0dec3f9865f010e1e64777848f058e08242ce827d01e2007c044860a809f422c554403b8d0201aa009c04d057500465e5801300ae2f24008807b0b062f0a009cbc9006a004600982710022004c5e480570f0a00ec0098011009e0a845e48cbb1631013e00880130bf60aa42ed8bc900ae022c04a803b15b1004e0098045009e015c52380110bb62f2468e80190109013e0088bf11791004e52380110bb600cc0094039812e02b42df912e80270c1c5e4806f0fa63a740088b7f0cc2004c5e98bcc80272f0c0088bc90d02015c006802300d100465e4806f0fbe1d3c3e98e9d0fb61ec43ea873f062a198402b81e1009e02840478a03107627cc2258f931462466410482c701e2123c0098039052a1bac0088259038e0d8a047cbc900de013c0508057013a160c138808e813b02840278bc900de1f7c3a7809c8143013c02b809500ae013c2c18c3e813b2c6c56d8a4d0b022732047ca4916322b64133806385fa01d2027c08f1786015c68e804e80b302b41e4809f01ae027429280ad013e035c04e83c9223a011c31084fd0572176428a862f0645013e031805900c62f243308045111a013a031cbc915f617f4681808a80b32f2433083252169004e1ba835d06c2192c1828303038e1bc47a087a10026018c30880590b55026e39f872d0135023e5e4801d00ad02165e48057179e3e043ea8d1d16da217c2fc91068107284c01940758fbe1d3c3ea873f13ee3e4c402835c80d701d40424057962e2f2c4b38bc900d618fc4b38bc300ae09c40378a470fbe164c3a78587008901ae00385cf1751) (ReplayFast.packedGroup 5 0xac5c0806f004e010a00cc019203d00ae01983d31cd900060008076804301e401b401b808e004a00bc5fd0bf201cc53b80288007005c001801c802f005c1388072802f017c001c01b002e000c1b5401b804200e404180730bfa00840158003216a006a010c00305de36840678049015a165401d80970e5e010418786c300420adc35481fa8077033c056859500ba190c23c80db039a12dc0fe81fb0dc606b200dc015007e00ec00d404980060bbc03a40478276002201ec26d00e500ce02d80148057155401c401183820042012c0190049009e1f780468023152c00840258a9a004200cc4570021005e0ea8010801f134c008400b806e005c02c4003800601d415d80030016003c678804d0a19003e001800b19fa14340f5914f00a1002e1e480568007000c00583bb00e600f4012800b170201bc1dd82b505c2000c0118371003201cc01185c8801700a43418033000601fc15a82bb01260bcc17a82e1223a009c00583c7001e196c1b2872f0aa1002e1c4800b00a600aa013c065000600a415a8567004e18b4319829a807b17f401c40258d02005200cceab0079000e68e8049005200cc03985770bee000c008868500460dc415a82bb05c2024c00384c3001601ec17c8eab0d5a0064336802480f70bcc1e3400b80460dc4183836d0d1a3aac0e086f7001601840f74049a23a02440d0838b0112012203cc31b10ea00ca02bc09100ae068203ac02f006f01cc136801e805f0f5401b802e800300041dc407380022f72038c00111f101be0008be280d300040e44065800204a2031c001059101860008b0c80b700046b940598002356202ac0011151012e00088b2808700045da403f80022c9a01ec001160500e60008b76806b00044b7402980022f9a012c0011509007e00089d8803b000452b401b80022a9200cc001167100560008bea802700045d3400d80022b3a005c001128100264bf8001802a29dc0048bdf000201140048b2100d2026c0054001802a00040058a1300bd00060098001003600541a88019001a007432d86550cb224ac2f7862515d500761b3831918ce10d4575400180360054587801900120d440308000803701bc3ea879500160054009801d00de1f543ca8015060e004c005836d06ce07040e881d506e2004401486030be2006c18f401d99e20c1c0f5804d06da004468a82b90382074435b861b0d2e17c400dc3d1087e41bc003401380160054012801f19e2004c00d8015007216342c5800b004a007c03787d50f2a33c418380090be20db421f81c103aa004400e84e30a8600d201cc015003617ba01ac85f0a79006e0058025003e0c1c00486030052)) (q (ReplayFast.packedGroup 4 0x434387e51ec6441c3a582fd003a013c00a4003800e000c02240078002001c0168034800b0044000803f0046002403680710042018c002800b009635541b883e900d200f418d835301a6165c69d81b710420a04222400b86ea1422002c005007d0026010803f001a004c1ba800100461422002c001001632f4010806300160004018801a8003000400b803880030064013800f000a01cc2fb80290d160bf40008013163e1ce43388009026204e4056809f00e2035c0ff4001800a01cc2fb8029004a00045c0806e804b009c1ba803e800319a400c8027000a01cc2fb80290bfe00040128efb0fee1fec396873f1a3a1d3c780901500c20e644fb826504da3ff2012c1c10abe00fc01284e1038600d2000c02705fa00641ac835f0e823bc468e8000804f001403985ff0022007200cc00500e617fc00e400f800a01cc2ff801d001e00460108044801f010c003800500e617dc014868b00221cec0388035015a027c06b813f001d004625b800500e617dc014868900220d1c037874b0baa186401f801512c23e4a008c2fd098206cc38c400f896e284471383cd09fa1b1a002c05d000e009c00c80290bf6007402180050636015400a8035007e01141a78375017e01ac0078010804f006401485fb0042007200cc3cb0a3a028c1e280670032) (ReplayFast.packedGroup 0 0x1803700020c6c43a802e8007007c133801c800300fc00180050046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29539 : (runProg 6 (evenMask 217) (s29539,get4 s29539 0) p29539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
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
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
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
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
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
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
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
  have u82 := (R u18 Z864 18)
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
  have good : Claims4 f s29539 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3931,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z705,(R Z5237 u96 96),Z705,Z705⟩,⟨Z1814,Z6716,Z1814,Z1814⟩,⟨(R u62 Z2792 62),(R (R Z7648 u28 28) u85 85),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z192 u84 84),Z4567,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z938,(R Z5438 u96 96),Z938,Z938⟩,⟨(R u7 Z1986 7),Z6865,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7840 u52 52),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4907 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1251 57),(R Z5604 u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2213,Z7052,Z2213,Z2213⟩,Z3475⟩,⟨⟨Z551,(R Z5059 u84 84),Z551,Z551⟩,⟨Z1564,(R Z5749 u127 127),Z1564,Z1564⟩,⟨(R u121 Z2541 121),Z7300,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4102,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z745 71),Z5258,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1850,Z6742,Z1850,Z1850⟩,⟨Z2863,Z7701,Z2863,Z2863⟩⟩,⟨⟨Z287,(R (R Z4658 u48 48) u112 112),Z287,Z287⟩,⟨Z1032,(R (R Z5489 u48 48) u112 112),Z1032,Z1032⟩,⟨(R u71 Z2022 71),Z6890,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3323⟩,⟨⟨(R u65 Z421 65),(R Z4936 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5632 u48 48) u96 96) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R Z7135 u28 28) u52 52),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,Z3525⟩,⟨⟨Z582,(R (R Z5117 u84 84) u96 96),Z582,Z582⟩,⟨Z1659,(R Z5782 u127 127),Z1659,Z1659⟩,⟨Z2630,(R Z7427 u85 85),Z2630,Z2630⟩,Z3756⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4227 u48 48) u112 112),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z806 u112 112),(R Z5279 u107 107),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1879,(R Z6781 u85 85),Z1879,Z1879⟩,⟨(R u57 Z2941 57),(R Z7756 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4761 u48 48) u84 84) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z5527,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z6935,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3376⟩,⟨⟨Z470,(R (R Z4989 u96 96) u124 124),Z470,Z470⟩,⟨Z1386,Z5668,Z1386,Z1386⟩,⟨Z2332,Z7179,Z2332,Z2332⟩,Z3593⟩,⟨⟨Z599,(R (R (R Z5150 u48 48) u84 84) u112 112),Z599,Z599⟩,⟨(R u98 Z1741 98),(R (R Z5810 u107 107) u127 127),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2655,(R Z7488 u52 52),Z2655,Z2655⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4475,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u26 (R u18 Z866 18) 26),(R Z5305 u124 124),(R u26 (R u18 Z866 18) 26),(R u26 (R u18 Z866 18) 26)⟩,⟨Z1921,(R Z6816 u52 52),Z1921,Z1921⟩,⟨(R u57 Z3019 57),Z7819,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z334,(R (R Z4842 u48 48) u112 112),Z334,Z334⟩,⟨Z1182,(R (R Z5567 u48 48) u112 112),Z1182,Z1182⟩,⟨(R (R Z2160 u34 34) u58 58),(R Z6997 u28 28),(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,Z3427⟩,⟨⟨Z512,(R Z5025 u107 107),Z512,Z512⟩,⟨(R Z1471 u30 30),Z5712,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2413,(R Z7252 u28 28),Z2413,Z2413⟩,Z3653⟩,⟨⟨Z652,(R (R Z5188 u84 84) u124 124),Z652,Z652⟩,⟨(R u98 Z1762 98),(R (R Z5843 u48 48) u112 112),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2735,(R Z7616 u52 52),Z2735,Z2735⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4002,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z714 7),(R Z5243 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1818,Z6724,Z1818,Z1818⟩,⟨Z2838,(R Z7656 u85 85),Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4614 u107 107) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z954,Z5454,Z954,Z954⟩,⟨(R u7 Z1993 7),Z6875,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3181 62),Z7845,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4915 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R Z5612 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2246,(R Z7097 u28 28),Z2246,Z2246⟩,Z3495⟩,⟨⟨Z559,(R Z5069 u84 84),Z559,Z559⟩,⟨Z1590,(R Z5757 u107 107),Z1590,Z1590⟩,⟨(R u121 Z2548 121),(R Z7358 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4151 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z751 71),Z5262,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1854,(R Z6746 u52 52),Z1854,Z1854⟩,⟨(R u120 Z2911 120),Z7718,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z291,(R (R (R Z4668 u48 48) u112 112) u124 124),Z291,Z291⟩,⟨Z1076,(R Z5498 u127 127),Z1076,Z1076⟩,⟨(R Z2052 u48 48),Z6895,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3337⟩,⟨⟨(R u65 Z428 65),(R Z4965 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,(R (R (R (R Z5637 u48 48) u96 96) u112 112) u127 127),Z1369,Z1369⟩,⟨Z2295,Z7155,Z2295,Z2295⟩,Z3548⟩,⟨⟨Z587,(R (R (R Z5125 u84 84) u96 96) u124 124),Z587,Z587⟩,⟨(R Z1680 u34 34),(R (R (R Z5789 u48 48) u107 107) u112 112),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨(R Z2635 u52 52),(R Z7448 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3778⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4383,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R Z810 u96 96) u112 112),Z5286,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1895,Z6787,Z1895,Z1895⟩,⟨(R u57 Z2945 57),(R Z7763 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4774,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5541 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),(R Z6961 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3384⟩,⟨⟨Z481,Z4998,Z481,Z481⟩,⟨Z1391,(R (R Z5680 u48 48) u112 112),Z1391,Z1391⟩,⟨(R (R Z2342 u110 110) u125 125),Z7195,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3614⟩,⟨⟨Z625,(R (R Z5159 u84 84) u107 107),Z625,Z625⟩,⟨(R u98 Z1749 98),(R (R (R Z5821 u48 48) u112 112) u124 124),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2661,Z7583,Z2661,Z2661⟩,Z3837⟩⟩,⟨⟨⟨Z158,(R Z4506 u124 124),Z158,Z158⟩,⟨(R u18 Z877 18),(R (R Z5312 u124 124) u127 127),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1928,Z6832,Z1928,Z1928⟩,⟨(R u57 Z3029 57),Z7823,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4863,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1196,(R Z5576 u127 127),Z1196,Z1196⟩,⟨(R u98 Z2171 98),Z7018,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3441⟩,⟨⟨Z519,(R (R Z5036 u48 48) u112 112),Z519,Z519⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5724 u107 107) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7262,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3663⟩,⟨⟨Z663,(R (R Z5215 u48 48) u112 112),Z663,Z663⟩,⟨Z1768,(R (R (R Z5849 u48 48) u112 112) u127 127),Z1768,Z1768⟩,⟨Z2745,Z7624,Z2745,Z2745⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4042 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z722 7),Z5248,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1836,(R Z6729 u52 52),Z1836,Z1836⟩,⟨(R Z2848 u56 56),(R Z7682 u85 85),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4623 u48 48) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z967 u84 84),(R Z5463 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2007 71),Z6880,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3231,Z7850,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z392 1),(R Z4924 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2256,(R (R Z7116 u52 52) u85 85),Z2256,Z2256⟩,Z3503⟩,⟨⟨Z573,(R (R (R Z5095 u48 48) u84 84) u112 112),Z573,Z573⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5768 u48 48) u112 112),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u18 Z2567 18),Z7378,(R u18 Z2567 18),(R u18 Z2567 18)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4176 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z772,(R Z5268 u107 107),Z772,Z772⟩,⟨(R u98 Z1858 98),Z6753,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u128 (R u120 Z2921 120) 128),Z7729,(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩⟩,⟨⟨Z295,(R Z4691 u127 127),Z295,Z295⟩,⟨Z1086,(R Z5510 u96 96),Z1086,Z1086⟩,⟨Z2057,(R Z6899 u52 52),Z2057,Z2057⟩,Z3352⟩,⟨⟨Z440,(R Z4978 u127 127),Z440,Z440⟩,⟨Z1374,(R (R Z5645 u96 96) u124 124),Z1374,Z1374⟩,⟨Z2306,(R Z7161 u52 52),Z2306,Z2306⟩,Z3569⟩,⟨⟨Z591,(R (R Z5136 u84 84) u124 124),Z591,Z591⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z5797 u48 48) u107 107) u112 112),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2643,Z7470,Z2643,Z2643⟩,Z3789⟩⟩,⟨⟨⟨Z88,Z4399,Z88,Z88⟩,⟨(R u18 (R u1 Z819 1) 18),(R (R Z5292 u48 48) u112 112),(R u18 (R u1 Z819 1) 18),(R u18 (R u1 Z819 1) 18)⟩,⟨Z1900,Z6792,Z1900,Z1900⟩,⟨(R u121 Z2955 121),(R Z7767 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4782 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z5550 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R (R Z6972 u28 28) u85 85),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3390⟩,⟨⟨(R Z489 u90 90),Z5008,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R Z5691 u48 48) u112 112) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R Z2347 u125 125),Z7220,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3620⟩,⟨⟨Z631,(R (R Z5171 u84 84) u127 127),Z631,Z631⟩,⟨(R u98 Z1753 98),(R Z5827 u127 127),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2665,(R Z7591 u28 28),Z2665,Z2665⟩,Z3854⟩⟩,⟨⟨⟨Z164,(R (R Z4526 u48 48) u112 112),Z164,Z164⟩,⟨(R u26 (R u18 Z882 18) 26),(R (R Z5424 u48 48) u112 112),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨(R u98 Z1951 98),(R Z6843 u28 28),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z3033 57),Z7829,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4876 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1207 u56 56),(R Z5588 u96 96),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2196,Z7031,Z2196,Z2196⟩,Z3447⟩,⟨⟨(R Z541 u107 107),(R (R (R Z5041 u48 48) u112 112) u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1553,(R (R Z5732 u48 48) u112 112),Z1553,Z1553⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7276 u52 52),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3670⟩,⟨⟨Z679,Z5225,Z679,Z679⟩,⟨Z1779,(R (R Z5862 u124 124) u127 127),Z1779,Z1779⟩,⟨(R (R (R Z2769 u85 85) u118 118) u125 125),Z7629,(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R (R Z2769 u85 85) u118 118) u125 125)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4086 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z736 71),Z5253,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1846 98),Z6735,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u120 Z2852 120),(R Z7688 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z269,(R (R Z4651 u48 48) u112 112),Z269,Z269⟩,⟨(R u18 Z973 18),(R (R Z5480 u107 107) u127 127),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u71 Z2016 71),Z6885,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3317⟩,⟨⟨(R u1 Z401 1),Z4931,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1358,(R Z5626 u96 96),Z1358,Z1358⟩,⟨(R Z2264 u48 48),(R Z7126 u52 52),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3519⟩,⟨⟨Z578,(R (R Z5106 u84 84) u107 107),Z578,Z578⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5773 u48 48) u112 112) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z7413 u28 28),Z2613,Z2613⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4215,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z783 u48 48),(R Z5275 u124 124),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1863,(R Z6762 u52 52),Z1863,Z1863⟩,⟨(R u120 (R Z2927 u118 118) 120),(R Z7750 u28 28),(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4746,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R Z5516 u96 96),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨Z2069,Z6913,Z2069,Z2069⟩,Z3359⟩,⟨⟨(R u26 Z456 26),(R (R Z4982 u96 96) u107 107),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1378,(R (R (R Z5652 u96 96) u124 124) u127 127),Z1378,Z1378⟩,⟨Z2316,(R Z7168 u52 52),Z2316,Z2316⟩,Z3575⟩,⟨⟨Z595,(R Z5144 u84 84),Z595,Z595⟩,⟨(R u65 Z1703 65),(R Z5802 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,(R Z7481 u52 52),Z2647,Z2647⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4442 u48 48) u96 96) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z828 1),(R (R (R Z5297 u48 48) u112 112) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1911,Z6811,Z1911,Z1911⟩,⟨(R u121 Z2962 121),Z7787,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4829 u96 96) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5560,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2140,Z6988,Z2140,Z2140⟩,Z3418⟩,⟨⟨Z493,Z5017,Z493,Z493⟩,⟨Z1447,(R Z5703 u124 124),Z1447,Z1447⟩,⟨(R u62 Z2365 62),Z7241,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3645⟩,⟨⟨Z644,(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),Z644,Z644⟩,⟨(R u98 Z1757 98),(R (R Z5838 u48 48) u112 112),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R Z2716 u84 84) u124 124),(R (R Z7595 u28 28) u52 52),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,Z3861⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4561 u48 48) u112 112),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z926,(R Z5432 u96 96),Z926,Z926⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6847 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7835 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4887 u48 48) u112 112) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R (R Z5599 u96 96) u107 107),Z1235,Z1235⟩,⟨Z2207,(R Z7043 u28 28),Z2207,Z2207⟩,Z3469⟩,⟨⟨Z546,(R Z5050 u127 127),Z546,Z546⟩,⟨Z1559,(R (R (R Z5737 u48 48) u112 112) u127 127),Z1559,Z1559⟩,⟨(R u57 Z2518 57),(R Z7285 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3689⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5231,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1790,Z6151,Z1790,Z1790⟩,⟨(R u62 Z2780 62),(R Z7636 u85 85),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3939 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z707 7),(R Z5239 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1815 u107 107),Z6718,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2825,(R (R Z7649 u28 28) u85 85),Z2825,Z2825⟩⟩,⟨⟨Z194,(R Z4587 u127 127),Z194,Z194⟩,⟨Z940,(R Z5439 u96 96),Z940,Z940⟩,⟨(R u7 Z1987 7),Z6866,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7842 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4908 u84 84) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1253 57),(R (R Z5606 u96 96) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2242,(R Z7072 u28 28),Z2242,Z2242⟩,Z3488⟩,⟨⟨Z553,(R Z5061 u84 84),Z553,Z553⟩,⟨Z1566,(R (R Z5752 u124 124) u127 127),Z1566,Z1566⟩,⟨(R u121 Z2542 121),(R Z7322 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4124 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z746 71),(R Z5259 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1851,Z6743,Z1851,Z1851⟩,⟨(R Z2877 u127 127),Z7713,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z288,(R (R Z4659 u48 48) u112 112),Z288,Z288⟩,⟨Z1044,(R (R Z5490 u48 48) u112 112),Z1044,Z1044⟩,⟨(R u71 Z2023 71),(R Z6891 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3326⟩,⟨⟨(R u65 Z422 65),Z4952,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),(R (R (R Z5633 u48 48) u96 96) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2292 u107 107) u124 124),Z7141,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,Z3545⟩,⟨⟨Z583,(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),Z583,Z583⟩,⟨(R u1 Z1672 1),(R Z5784 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z7437,Z2632,Z2632⟩,Z3757⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4342 u48 48) u112 112),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z5283 u107 107) u124 124),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1883,Z6782,Z1883,Z1883⟩,⟨(R u57 Z2942 57),(R (R Z7757 u28 28) u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4762 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),Z5528,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z6939,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3378⟩,⟨⟨Z473,(R (R Z4990 u96 96) u127 127),Z473,Z473⟩,⟨Z1388,(R Z5670 u124 124),Z1388,Z1388⟩,⟨Z2334,Z7181,Z2334,Z2334⟩,Z3606⟩,⟨⟨Z609,(R Z5153 u84 84),Z609,Z609⟩,⟨(R u98 Z1743 98),(R (R Z5817 u48 48) u112 112),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2656,(R (R Z7568 u28 28) u85 85),Z2656,Z2656⟩,Z3830⟩⟩,⟨⟨⟨Z141,(R (R Z4486 u48 48) u112 112),Z141,Z141⟩,⟨(R u26 (R u18 Z869 18) 26),(R Z5306 u127 127),(R u26 (R u18 Z869 18) 26),(R u26 (R u18 Z869 18) 26)⟩,⟨Z1922,(R (R Z6819 u28 28) u85 85),Z1922,Z1922⟩,⟨(R u57 Z3020 57),Z7820,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4847 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1187,(R (R Z5568 u48 48) u112 112),Z1187,Z1187⟩,⟨(R (R Z2161 u34 34) u58 58),(R (R Z6999 u28 28) u52 52),(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,Z3428⟩,⟨⟨Z514,(R (R Z5027 u107 107) u124 124),Z514,Z514⟩,⟨(R Z1472 u30 30),Z5713,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2423 u48 48),(R Z7253 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3656⟩,⟨⟨Z653,(R (R Z5189 u84 84) u127 127),Z653,Z653⟩,⟨(R u98 Z1763 98),(R (R (R Z5845 u48 48) u112 112) u124 124),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2740,Z7618,Z2740,Z2740⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4014 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z716 7),(R (R Z5245 u96 96) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,Z6725,Z1823,Z1823⟩,⟨Z2839,(R Z7667 u85 85),Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4619 u107 107) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,(R Z5455 u107 107),Z958,Z958⟩,⟨(R u7 Z1995 7),(R Z6876 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3191 62),(R Z7846 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z386,(R Z4917 u84 84),Z386,Z386⟩,⟨(R u121 Z1277 121),(R Z5613 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,Z7100,Z2250,Z2250⟩,Z3498⟩,⟨⟨Z561,(R (R Z5071 u84 84) u124 124),Z561,Z561⟩,⟨Z1591,(R (R Z5759 u107 107) u124 124),Z1591,Z1591⟩,⟨(R u121 Z2550 121),Z7366,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4154 u84 84) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z758,Z5264,Z758,Z758⟩,⟨(R u98 Z1855 98),Z6747,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u128 (R u120 Z2912 120) 128),Z7723,(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨Z292,(R (R (R Z4669 u48 48) u112 112) u127 127),Z292,Z292⟩,⟨(R u18 Z1077 18),(R Z5502 u127 127),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R Z2053 u56 56),Z6896,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3339⟩,⟨⟨(R u65 Z430 65),(R Z4966 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,(R Z5638 u96 96),Z1370,Z1370⟩,⟨Z2297,(R Z7156 u52 52),Z2297,Z2297⟩,Z3550⟩,⟨⟨Z588,(R (R (R Z5126 u84 84) u96 96) u127 127),Z588,Z588⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5790 u107 107),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2637 u52 52),(R Z7449 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4391,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z811,Z5287,Z811,Z811⟩,⟨Z1897,Z6788,Z1897,Z1897⟩,⟨(R u57 Z2946 57),(R (R Z7764 u28 28) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4775 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R Z5544 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),Z6964,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3385⟩,⟨⟨Z484,(R Z5000 u124 124),Z484,Z484⟩,⟨Z1392,(R (R Z5687 u48 48) u112 112),Z1392,Z1392⟩,⟨(R (R Z2344 u110 110) u125 125),Z7197,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3615⟩,⟨⟨Z626,(R (R (R Z5165 u48 48) u84 84) u112 112),Z626,Z626⟩,⟨(R u98 Z1750 98),(R (R (R Z5822 u48 48) u112 112) u127 127),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2662,Z7584,Z2662,Z2662⟩,Z3839⟩⟩,⟨⟨⟨Z160,(R Z4510 u127 127),Z160,Z160⟩,⟨(R u26 (R u18 Z878 18) 26),Z5420,(R u26 (R u18 Z878 18) 26),(R u26 (R u18 Z878 18) 26)⟩,⟨Z1939,Z6834,Z1939,Z1939⟩,⟨(R u57 Z3030 57),(R Z7825 u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4866 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1203,(R Z5583 u127 127),Z1203,Z1203⟩,⟨(R u98 Z2177 98),(R Z7020 u52 52),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3443⟩,⟨⟨Z522,(R (R Z5037 u48 48) u112 112),Z522,Z522⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R Z5725 u48 48) u112 112),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z7272,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3665⟩,⟨⟨Z665,(R Z5221 u127 127),Z665,Z665⟩,⟨Z1770,(R (R (R (R Z5852 u48 48) u112 112) u124 124) u127 127),Z1770,Z1770⟩,⟨Z2757,(R Z7625 u52 52),Z2757,Z2757⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4055,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z723 7),(R Z5249 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1839 u34 34) u52 52),Z6730,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R Z2849 u56 56),(R (R Z7683 u52 52) u85 85),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z247,Z4627,Z247,Z247⟩,⟨(R Z968 u84 84),(R (R Z5466 u48 48) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2010 71),(R Z6881 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3232 u64 64),(R Z7851 u52 52),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4927,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5619 u96 96) u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2257,(R Z7118 u28 28),Z2257,Z2257⟩,Z3505⟩,⟨⟨Z574,(R (R Z5102 u84 84) u96 96),Z574,Z574⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5769 u48 48) u112 112),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R (R Z2581 u34 34) u52 52) u58 58),(R Z7381 u52 52),(R (R (R Z2581 u34 34) u52 52) u58 58),(R (R (R Z2581 u34 34) u52 52) u58 58)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4199,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z775,(R (R Z5270 u48 48) u112 112),Z775,Z775⟩,⟨(R u98 Z1859 98),(R Z6754 u28 28),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u128 (R u120 Z2922 120) 128),(R Z7737 u28 28),(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩⟩,⟨⟨Z296,(R (R Z4732 u124 124) u127 127),Z296,Z296⟩,⟨(R u18 Z1088 18),(R Z5511 u96 96),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u120 Z2059 120),Z6900,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3353⟩,⟨⟨(R u26 Z446 26),(R Z4979 u96 96),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1375,(R (R Z5646 u96 96) u127 127),Z1375,Z1375⟩,⟨Z2308,Z7163,Z2308,Z2308⟩,Z3570⟩,⟨⟨Z592,(R (R Z5137 u84 84) u127 127),Z592,Z592⟩,⟨(R u65 Z1698 65),(R (R (R Z5798 u48 48) u107 107) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2644,(R Z7472 u52 52),Z2644,Z2644⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4422 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z823 1),(R (R Z5293 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,(R Z6806 u85 85),Z1902,Z1902⟩,⟨(R u121 Z2956 121),(R (R Z7768 u28 28) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4806 u48 48) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5552 u48 48) u107 107) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z6975 u85 85),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3412⟩,⟨⟨(R Z490 u90 90),(R (R Z5014 u48 48) u112 112),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z5692 u48 48) u112 112) u127 127),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u62 Z2354 62),Z7222,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3627⟩,⟨⟨Z632,(R (R (R Z5172 u48 48) u84 84) u112 112),Z632,Z632⟩,⟨(R u98 Z1754 98),(R Z5831 u127 127),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u120 Z2693 120),(R Z7592 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3858⟩⟩,⟨⟨⟨Z166,Z4531,Z166,Z166⟩,⟨(R u18 Z887 18),Z5426,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1954,(R Z6844 u28 28),Z1954,Z1954⟩,⟨(R u57 Z3034 57),(R Z7830 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4883 u48 48) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1212 120),(R (R (R Z5591 u48 48) u96 96) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2198,(R Z7032 u52 52),Z2198,Z2198⟩,Z3452⟩,⟨⟨(R Z543 u107 107),Z5043,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1554,(R (R Z5733 u48 48) u112 112),Z1554,Z1554⟩,⟨Z2507,Z7278,Z2507,Z2507⟩,Z3672⟩,⟨⟨Z680,Z5227,Z680,Z680⟩,⟨Z1782,(R (R Z5868 u124 124) u127 127),Z1782,Z1782⟩,⟨(R (R (R Z2770 u85 85) u118 118) u125 125),(R Z7630 u52 52),(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R (R Z2770 u85 85) u118 118) u125 125)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4091,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z739 71),Z5254,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1847 98),Z6737,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u120 Z2854 120),(R Z7692 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z270,(R (R Z4652 u48 48) u112 112),Z270,Z270⟩,⟨Z976,(R (R Z5481 u48 48) u112 112),Z976,Z976⟩,⟨(R u71 Z2018 71),Z6886,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3318⟩,⟨⟨(R u1 Z402 1),Z4932,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1361,(R Z5628 u96 96),Z1361,Z1361⟩,⟨Z2283,(R Z7130 u28 28),Z2283,Z2283⟩,Z3521⟩,⟨⟨Z579,(R Z5107 u84 84),Z579,Z579⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5775,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2625,Z7416,Z2625,Z2625⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4221,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z785,(R Z5276 u127 127),Z785,Z785⟩,⟨Z1864,Z6764,Z1864,Z1864⟩,⟨(R u57 Z2938 57),(R (R Z7752 u28 28) u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4753 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R (R Z1127 u82 82) u85 85) u94 94) u118 118),(R Z5517 u96 96),(R (R (R (R Z1127 u82 82) u85 85) u94 94) u118 118),(R (R (R (R Z1127 u82 82) u85 85) u94 94) u118 118)⟩,⟨(R u120 Z2072 120),(R Z6915 u52 52),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3372⟩,⟨⟨(R u26 Z459 26),(R (R (R Z4984 u48 48) u96 96) u112 112),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1379,(R (R Z5656 u48 48) u112 112),Z1379,Z1379⟩,⟨Z2318,(R Z7170 u52 52),Z2318,Z2318⟩,Z3579⟩,⟨⟨Z596,(R (R Z5146 u84 84) u124 124),Z596,Z596⟩,⟨(R u65 Z1704 65),(R Z5803 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2648,Z7483,Z2648,Z2648⟩,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4443 u48 48) u96 96) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z851 65),Z5299,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,Z6812,Z1914,Z1914⟩,⟨(R u121 Z2963 121),Z7791,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4831 u48 48) u96 96) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),Z5562,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2149,Z6989,Z2149,Z2149⟩,Z3422⟩,⟨⟨Z496,(R Z5020 u127 127),Z496,Z496⟩,⟨Z1461,(R (R Z5707 u124 124) u127 127),Z1461,Z1461⟩,⟨(R u62 Z2367 62),Z7243,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3647⟩,⟨⟨Z646,(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),Z646,Z646⟩,⟨(R u98 Z1758 98),(R (R Z5839 u48 48) u112 112),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2719,(R Z7596 u28 28),Z2719,Z2719⟩,Z3862⟩⟩,⟨⟨⟨Z189,(R (R Z4562 u48 48) u112 112),Z189,Z189⟩,⟨Z928,(R Z5433 u96 96),Z928,Z928⟩,⟨Z1977,Z6852,Z1977,Z1977⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7837,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4888 u48 48) u112 112) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5600 u96 96),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2208,Z7046,Z2208,Z2208⟩,Z3470⟩,⟨⟨Z547,(R Z5052 u124 124),Z547,Z547⟩,⟨Z1560,Z5739,Z1560,Z1560⟩,⟨(R u57 Z2524 57),(R Z7288 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3690⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5233 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1791,(R Z6411 u28 28),Z1791,Z1791⟩,⟨(R u62 Z2781 62),(R Z7639 u85 85),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3947 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),(R (R (R Z5240 u48 48) u96 96) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1816 u107 107),Z6720,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2836,(R (R (R Z7650 u28 28) u52 52) u85 85),Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4590 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z942,(R (R Z5441 u96 96) u124 124),Z942,Z942⟩,⟨(R u7 Z1990 7),(R Z6867 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7843,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4912 u84 84) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1254 57),(R (R Z5608 u96 96) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2244,Z7075,Z2244,Z2244⟩,Z3489⟩,⟨⟨Z555,(R Z5063 u84 84),Z555,Z555⟩,⟨Z1574,(R (R (R Z5754 u48 48) u107 107) u112 112),Z1574,Z1574⟩,⟨(R u121 Z2544 121),Z7325,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4135 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z748 71),Z5260,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1852,Z6744,Z1852,Z1852⟩,⟨(R u128 (R u120 Z2909 120) 128),Z7714,(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩⟩,⟨⟨Z289,(R (R (R Z4666 u48 48) u112 112) u124 124),Z289,Z289⟩,⟨Z1046,(R (R (R Z5492 u48 48) u112 112) u124 124),Z1046,Z1046⟩,⟨Z2024,Z6892,Z2024,Z2024⟩,Z3328⟩,⟨⟨(R u65 Z424 65),(R Z4953 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1366 u28 28),(R (R (R Z5634 u48 48) u96 96) u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z7153,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,Z3546⟩,⟨⟨Z584,(R (R Z5121 u84 84) u96 96),Z584,Z584⟩,⟨(R u1 Z1674 1),(R Z5785 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2633,Z7439,Z2633,Z2633⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4374,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z5284 u107 107) u127 127),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1893,(R Z6783 u28 28),Z1893,Z1893⟩,⟨(R u57 Z2943 57),(R Z7759 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4764 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5531 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),Z6940,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3380⟩,⟨⟨Z477,(R (R Z4995 u48 48) u112 112),Z477,Z477⟩,⟨Z1389,(R (R (R Z5673 u48 48) u107 107) u112 112),Z1389,Z1389⟩,⟨Z2336,Z7185,Z2336,Z2336⟩,Z3611⟩,⟨⟨Z620,(R (R Z5156 u84 84) u127 127),Z620,Z620⟩,⟨(R u98 Z1744 98),(R (R Z5818 u48 48) u112 112),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2658,(R Z7578 u28 28),Z2658,Z2658⟩,Z3833⟩⟩,⟨⟨⟨Z155,(R (R Z4488 u48 48) u112 112),Z155,Z155⟩,⟨(R u26 (R u18 Z873 18) 26),(R Z5308 u124 124),(R u26 (R u18 Z873 18) 26),(R u26 (R u18 Z873 18) 26)⟩,⟨Z1923,(R Z6822 u85 85),Z1923,Z1923⟩,⟨(R u57 Z3021 57),(R Z7821 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4852 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1193,(R (R (R Z5570 u48 48) u112 112) u124 124),Z1193,Z1193⟩,⟨(R (R Z2162 u34 34) u58 58),(R Z7000 u28 28),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,Z3430⟩,⟨⟨Z515,(R (R Z5028 u107 107) u127 127),Z515,Z515⟩,⟨Z1485,(R (R (R Z5718 u48 48) u107 107) u112 112),Z1485,Z1485⟩,⟨(R Z2425 u48 48),(R (R Z7255 u28 28) u52 52),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3658⟩,⟨⟨Z654,(R (R (R Z5192 u84 84) u124 124) u127 127),Z654,Z654⟩,⟨Z1765,(R (R (R Z5846 u48 48) u112 112) u127 127),Z1765,Z1765⟩,⟨Z2743,(R Z7621 u52 52),Z2743,Z2743⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4015 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z719 7),(R (R Z5246 u96 96) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,Z6726,Z1825,Z1825⟩,⟨Z2842,(R Z7668 u85 85),Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4621 u48 48) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z5457 u48 48) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),Z6878,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7848 u52 52),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4920 u84 84) u127 127),Z387,Z387⟩,⟨(R u121 Z1279 121),(R (R Z5615 u96 96) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2251,Z7102,Z2251,Z2251⟩,Z3500⟩,⟨⟨Z564,(R Z5088 u84 84),Z564,Z564⟩,⟨(R Z1600 u96 96),(R (R Z5761 u48 48) u112 112),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2551 121),Z7367,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z761,(R Z5266 u124 124),Z761,Z761⟩,⟨(R u98 Z1856 98),Z6749,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u128 (R u120 Z2913 120) 128),Z7727,(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨Z293,(R (R (R Z4670 u48 48) u112 112) u127 127),Z293,Z293⟩,⟨Z1079,(R Z5505 u127 127),Z1079,Z1079⟩,⟨(R (R Z2054 u48 48) u56 56),Z6897,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3341⟩,⟨⟨(R u65 Z431 65),(R (R Z4972 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,(R Z5639 u96 96),Z1372,Z1372⟩,⟨Z2299,Z7157,Z2299,Z2299⟩,Z3564⟩,⟨⟨Z589,(R (R (R Z5131 u48 48) u84 84) u112 112),Z589,Z589⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5795 u107 107) u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2640,(R (R Z7451 u28 28) u52 52),Z2640,Z2640⟩,Z3783⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4393 u48 48) u112 112),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u18 (R u1 Z814 1) 18),Z5288,(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨Z1898,Z6790,Z1898,Z1898⟩,⟨(R u57 Z2947 57),(R Z7765 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4776,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),Z5547,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z6966,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3386⟩,⟨⟨(R Z487 u90 90),(R Z5003 u107 107),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1393,(R (R Z5688 u48 48) u112 112),Z1393,Z1393⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7200 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3616⟩,⟨⟨Z628,(R Z5168 u84 84),Z628,Z628⟩,⟨(R u98 Z1751 98),Z5823,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2663,(R Z7588 u28 28),Z2663,Z2663⟩,Z3840⟩⟩,⟨⟨⟨Z162,Z4515,Z162,Z162⟩,⟨(R u26 (R u18 Z879 18) 26),Z5421,(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨Z1940,(R Z6841 u28 28),Z1940,Z1940⟩,⟨(R u57 Z3031 57),Z7827,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4869 u48 48) u107 107) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u56 56),(R (R Z5586 u124 124) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7025 u52 52),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3445⟩,⟨⟨Z525,(R (R Z5038 u48 48) u112 112),Z525,Z525⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),Z5726,(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7273,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3666⟩,⟨⟨(R Z675 u30 30),(R Z5222 u96 96),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1771,(R Z5858 u124 124),Z1771,Z1771⟩,⟨(R (R Z2766 u118 118) u125 125),Z7627,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4067,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z725 7),Z5250,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1842 u34 34) u52 52),Z6731,(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R Z2850 u56 56),(R Z7684 u85 85),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z267,(R (R Z4649 u48 48) u112 112),Z267,Z267⟩,⟨Z969,(R Z5472 u127 127),Z969,Z969⟩,⟨(R u71 Z2012 71),(R Z6883 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3233 u64 64),(R Z7852 u52 52),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4928 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1341,(R (R (R Z5624 u96 96) u107 107) u127 127),Z1341,Z1341⟩,⟨Z2258,Z7121,Z2258,Z2258⟩,Z3506⟩,⟨⟨Z575,(R Z5104 u84 84),Z575,Z575⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5770 u48 48) u112 112),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u98 Z2589 98),Z7394,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4206,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z779,Z5272,Z779,Z779⟩,⟨(R u98 Z1860 98),Z6757,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u120 Z2923 120),(R (R Z7739 u28 28) u52 52),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4738 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R (R Z1124 u82 82) u85 85) u94 94) u118 118),(R (R Z5512 u96 96) u107 107),(R (R (R (R Z1124 u82 82) u85 85) u94 94) u118 118),(R (R (R (R Z1124 u82 82) u85 85) u94 94) u118 118)⟩,⟨(R u120 Z2062 120),Z6910,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3355⟩,⟨⟨(R u26 Z450 26),(R Z4980 u96 96),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1376,(R (R Z5648 u96 96) u124 124),Z1376,Z1376⟩,⟨Z2310,(R Z7165 u52 52),Z2310,Z2310⟩,Z3572⟩,⟨⟨Z593,(R Z5138 u84 84),Z593,Z593⟩,⟨(R u65 Z1700 65),(R (R (R (R Z5800 u48 48) u107 107) u112 112) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,Z7474,Z2645,Z2645⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4427 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z825 1),(R (R Z5294 u48 48) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1903,Z6807,Z1903,Z1903⟩,⟨(R u121 Z2957 121),Z7778,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4821,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R (R Z5558 u107 107) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2131 u107 107),(R Z6978 u85 85),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3413⟩,⟨⟨(R Z491 u90 90),Z5015,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),Z5698,(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u62 Z2356 62),Z7223,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3642⟩,⟨⟨Z635,(R (R (R Z5173 u48 48) u84 84) u112 112),Z635,Z635⟩,⟨(R u98 Z1755 98),(R Z5834 u127 127),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u120 Z2698 120),(R Z7593 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3859⟩⟩,⟨⟨⟨Z182,(R Z4554 u107 107),Z182,Z182⟩,⟨Z919,Z5427,Z919,Z919⟩,⟨(R u98 Z1957 98),(R Z6845 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z3059 121),(R Z7832 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4884 u48 48) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1224 120),(R Z5593 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2202,Z7033,Z2202,Z2202⟩,Z3456⟩,⟨⟨(R Z544 u107 107),(R Z5046 u127 127),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1557,(R (R Z5734 u48 48) u112 112),Z1557,Z1557⟩,⟨(R u57 Z2509 57),Z7283,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3675⟩,⟨⟨Z683,(R (R Z5228 u48 48) u112 112),Z683,Z683⟩,⟨Z1787,(R (R Z5871 u124 124) u127 127),Z1787,Z1787⟩,⟨(R (R Z2771 u85 85) u125 125),(R Z7632 u52 52),(R (R Z2771 u85 85) u125 125),(R (R Z2771 u85 85) u125 125)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4094 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z740 71),(R Z5256 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1848 98),(R Z6738 u28 28),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u120 Z2855 120),(R Z7693 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z272,(R (R Z4654 u48 48) u112 112),Z272,Z272⟩,⟨(R u18 Z982 18),Z5482,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R u71 Z2019 71),Z6888,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3319⟩,⟨⟨(R u65 Z415 65),Z4933,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1362 u28 28),(R (R Z5630 u96 96) u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z7132 u28 28),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,Z3522⟩,⟨⟨Z580,(R (R (R Z5108 u48 48) u84 84) u112 112),Z580,Z580⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5777 u124 124),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2626,Z7418,Z2626,Z2626⟩,Z3753⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4223,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z795,(R Z5277 u107 107),Z795,Z795⟩,⟨Z1869,Z6772,Z1869,Z1869⟩,⟨(R u57 Z2939 57),(R Z7754 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4754 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z5519 u96 96) u124 124),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R Z2078 u112 112),Z6925,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3373⟩,⟨⟨Z462,(R Z4985 u96 96),Z462,Z462⟩,⟨Z1384,Z5659,Z1384,Z1384⟩,⟨Z2319,Z7171,Z2319,Z2319⟩,Z3589⟩,⟨⟨Z597,(R (R Z5147 u84 84) u127 127),Z597,Z597⟩,⟨(R u98 Z1739 98),(R (R Z5806 u107 107) u127 127),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2649,(R Z7484 u52 52),Z2649,Z2649⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4444 u48 48) u96 96) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z853 65),(R Z5301 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,Z6813,Z1919,Z1919⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7792 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4832 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z5565 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2157 u34 34) u58 58),(R Z6992 u28 28),(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,Z3424⟩,⟨⟨Z499,(R (R (R Z5022 u48 48) u107 107) u112 112),Z499,Z499⟩,⟨(R Z1469 u30 30),(R (R Z5710 u48 48) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2368 62),Z7244,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3649⟩,⟨⟨Z647,(R (R Z5182 u84 84) u127 127),Z647,Z647⟩,⟨(R u98 Z1760 98),(R (R (R Z5841 u48 48) u112 112) u124 124),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2722,Z7613,Z2722,Z2722⟩,Z3863⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4563 u48 48) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z932,(R (R Z5434 u96 96) u107 107),Z932,Z932⟩,⟨(R u7 Z1981 7),Z6863,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7838 u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4900 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5601 u48 48) u96 96) u112 112),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2210,Z7048,Z2210,Z2210⟩,Z3471⟩,⟨⟨Z548,(R Z5053 u127 127),Z548,Z548⟩,⟨Z1562,(R Z5746 u127 127),Z1562,Z1562⟩,⟨(R u121 Z2535 121),Z7289,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3691⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5234 u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1797,Z6713,Z1797,Z1797⟩,⟨(R u62 Z2789 62),(R (R Z7643 u28 28) u85 85),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3974,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z713 7),(R Z5242 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1817 u107 107),(R Z6721 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2837,(R (R Z7651 u28 28) u85 85),Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,(R (R Z5447 u48 48) u112 112),Z943,Z943⟩,⟨(R u7 Z1992 7),Z6869,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7844 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4914 u48 48) u84 84) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1274 121),(R (R (R Z5610 u48 48) u96 96) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2245,(R Z7080 u52 52),Z2245,Z2245⟩,Z3491⟩,⟨⟨Z557,(R (R (R Z5066 u48 48) u84 84) u112 112),Z557,Z557⟩,⟨Z1578,(R Z5755 u107 107),Z1578,Z1578⟩,⟨(R u121 Z2547 121),Z7346,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4142 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z749 71),(R (R Z5261 u48 48) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1853,Z6745,Z1853,Z1853⟩,⟨(R u120 Z2910 120),(R Z7716 u52 52),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z290,(R (R (R Z4667 u48 48) u112 112) u124 124),Z290,Z290⟩,⟨Z1049,(R (R (R Z5493 u48 48) u112 112) u127 127),Z1049,Z1049⟩,⟨Z2030,Z6894,Z2030,Z2030⟩,Z3333⟩,⟨⟨(R u65 Z427 65),(R (R Z4959 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1368,(R (R (R (R Z5636 u48 48) u96 96) u112 112) u124 124),Z1368,Z1368⟩,⟨(R (R Z2294 u112 112) u124 124),Z7154,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3547⟩,⟨⟨Z585,(R (R Z5123 u84 84) u96 96),Z585,Z585⟩,⟨(R u1 Z1677 1),(R (R Z5788 u124 124) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2634 u52 52),(R Z7446 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4379,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z5285 u48 48) u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1894,Z6786,Z1894,Z1894⟩,⟨(R u57 Z2944 57),(R (R Z7761 u28 28) u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4772,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R Z5535 u48 48) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2097 57),Z6941,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3382⟩,⟨⟨Z479,Z4997,Z479,Z479⟩,⟨Z1390,(R Z5675 u107 107),Z1390,Z1390⟩,⟨Z2339,(R Z7192 u28 28),Z2339,Z2339⟩,Z3613⟩,⟨⟨Z621,(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),Z621,Z621⟩,⟨(R u98 Z1746 98),(R (R Z5819 u48 48) u112 112),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2660,Z7581,Z2660,Z2660⟩,Z3835⟩⟩,⟨⟨⟨Z156,Z4498,Z156,Z156⟩,⟨(R u26 (R u18 Z875 18) 26),(R Z5309 u127 127),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨Z1924,(R Z6829 u28 28),Z1924,Z1924⟩,⟨(R u57 Z3022 57),Z7822,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4861 u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1194,(R (R (R Z5571 u48 48) u112 112) u127 127),Z1194,Z1194⟩,⟨(R u98 Z2164 98),Z7017,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3439⟩,⟨⟨Z518,(R (R Z5029 u48 48) u112 112),Z518,Z518⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R Z5719 u107 107),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7261,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3661⟩,⟨⟨Z657,Z5208,Z657,Z657⟩,⟨Z1767,(R (R (R Z5848 u48 48) u112 112) u124 124),Z1767,Z1767⟩,⟨Z2744,Z7623,Z2744,Z2744⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4022 u48 48) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z720 7),Z5247,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,Z6728,Z1827,Z1827⟩,⟨Z2843,(R (R Z7671 u52 52) u85 85),Z2843,Z2843⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4622 u48 48) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z966 u84 84),Z5458,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),(R Z6879 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3228,(R Z7849 u52 52),Z3228,Z3228⟩⟩,⟨⟨(R u1 Z389 1),Z4923,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R (R Z5616 u96 96) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2252,(R Z7105 u52 52),Z2252,Z2252⟩,Z3501⟩,⟨⟨(R Z572 u28 28),(R (R Z5089 u84 84) u96 96),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5762,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2560,Z7377,Z2560,Z2560⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4163 u48 48) u84 84) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z770,(R Z5267 u127 127),Z770,Z770⟩,⟨(R u98 Z1857 98),Z6751,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u120 Z2914 120),(R Z7728 u52 52),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z294,(R (R (R Z4671 u48 48) u112 112) u127 127),Z294,Z294⟩,⟨(R u18 Z1082 18),(R (R Z5508 u124 124) u127 127),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6898,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3351⟩,⟨⟨Z436,Z4975,Z436,Z436⟩,⟨Z1373,(R (R Z5642 u96 96) u127 127),Z1373,Z1373⟩,⟨Z2304,Z7158,Z2304,Z2304⟩,Z3566⟩,⟨⟨Z590,(R Z5134 u84 84),Z590,Z590⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R (R Z5796 u48 48) u107 107) u112 112),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2642,Z7457,Z2642,Z2642⟩,Z3787⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4395 u48 48) u112 112),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u18 (R u1 Z817 1) 18),(R Z5291 u127 127),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨Z1899,(R Z6791 u52 52),Z1899,Z1899⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z7766 u28 28) u52 52),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z325 71),Z4778,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z5549 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R Z6969 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3388⟩,⟨⟨Z488,(R (R Z5005 u48 48) u112 112),Z488,Z488⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5689 u48 48) u112 112),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7217 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3619⟩,⟨⟨Z629,(R (R Z5170 u84 84) u124 124),Z629,Z629⟩,⟨(R u98 Z1752 98),Z5824,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2664,(R Z7590 u28 28),Z2664,Z2664⟩,Z3841⟩⟩,⟨⟨⟨Z163,Z4523,Z163,Z163⟩,⟨(R u26 (R u18 Z881 18) 26),(R Z5422 u107 107),(R u26 (R u18 Z881 18) 26),(R u26 (R u18 Z881 18) 26)⟩,⟨(R Z1949 u34 34),(R Z6842 u28 28),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u57 Z3032 57),(R Z7828 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4874 u107 107) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1206 u56 56),(R Z5587 u96 96),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2194,Z7028,Z2194,Z2194⟩,Z3446⟩,⟨⟨Z540,(R (R (R Z5040 u48 48) u112 112) u124 124),Z540,Z540⟩,⟨(R (R Z1499 u85 85) u125 125),Z5728,(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7274,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3668⟩,⟨⟨(R Z677 u30 30),Z5223,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1773,(R Z5859 u127 127),Z1773,Z1773⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),(R Z7628 u52 52),(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4083,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z733 71),(R (R Z5251 u48 48) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1845 98),Z6733,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2851,(R (R Z7685 u52 52) u85 85),Z2851,Z2851⟩⟩,⟨⟨Z268,(R (R Z4650 u48 48) u112 112),Z268,Z268⟩,⟨(R u18 Z971 18),(R (R (R Z5474 u48 48) u107 107) u112 112),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u71 Z2013 71),Z6884,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z4930 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1355,Z1355⟩,⟨Z2262,Z7123,Z2262,Z2262⟩,Z3517⟩,⟨⟨Z577,(R Z5105 u84 84),Z577,Z577⟩,⟨Z1614,(R (R (R Z5772 u48 48) u112 112) u124 124),Z1614,Z1614⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),Z7412,(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩,Z3737⟩⟩,⟨⟨⟨Z35,Z4211,Z35,Z35⟩,⟨(R Z780 u48 48),Z5273,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1862,Z6760,Z1862,Z1862⟩,⟨(R u128 (R u120 Z2924 120) 128),(R Z7749 u28 28),(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4744 u48 48) u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1125 u82 82) u85 85) u118 118),(R (R (R Z5514 u48 48) u96 96) u112 112),(R (R (R Z1125 u82 82) u85 85) u118 118),(R (R (R Z1125 u82 82) u85 85) u118 118)⟩,⟨(R u120 Z2068 120),Z6912,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3357⟩,⟨⟨(R u26 Z452 26),(R Z4981 u96 96),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1377,(R (R Z5649 u96 96) u127 127),Z1377,Z1377⟩,⟨Z2313,Z7166,Z2313,Z2313⟩,Z3574⟩,⟨⟨Z594,(R (R (R Z5141 u48 48) u84 84) u112 112),Z594,Z594⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5801 u48 48) u107 107) u112 112) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2646,Z7479,Z2646,Z2646⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4431 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z827 1),(R (R (R Z5296 u48 48) u112 112) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1905,(R Z6808 u28 28),Z1905,Z1905⟩,⟨(R u121 Z2961 121),Z7783,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4827 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R (R Z5559 u48 48) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z6985,Z2136,Z2136⟩,Z3415⟩,⟨⟨(R Z492 u90 90),Z5016,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z5700 u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u62 Z2358 62),(R Z7225 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3644⟩,⟨⟨Z641,(R (R (R Z5174 u48 48) u84 84) u112 112),Z641,Z641⟩,⟨(R u98 Z1756 98),(R (R Z5837 u124 124) u127 127),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u120 Z2704 120),(R Z7594 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3860⟩⟩,⟨⟨⟨Z185,Z4559,Z185,Z185⟩,⟨Z921,(R Z5429 u124 124),Z921,Z921⟩,⟨(R u98 Z1963 98),(R (R Z6846 u28 28) u52 52),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),Z7834,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4885 u48 48) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5598 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2204,(R Z7034 u52 52),Z2204,Z2204⟩,Z3458⟩,⟨⟨(R Z545 u107 107),Z5047,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1558,(R (R (R Z5736 u48 48) u112 112) u124 124),Z1558,Z1558⟩,⟨(R u57 Z2512 57),Z7284,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3677⟩,⟨⟨Z689,Z5230,Z689,Z689⟩,⟨Z1788,Z6075,Z1788,Z1788⟩,⟨(R u62 Z2777 62),(R (R Z7633 u28 28) u85 85),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4096 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z742 71),(R Z5257 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1849,Z6741,Z1849,Z1849⟩,⟨(R u120 Z2858 120),(R (R Z7695 u28 28) u52 52),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z286,(R (R Z4655 u48 48) u112 112),Z286,Z286⟩,⟨Z1030,(R (R Z5488 u48 48) u112 112),Z1030,Z1030⟩,⟨(R u71 Z2021 71),(R Z6889 u85 85),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3321⟩,⟨⟨(R u65 Z418 65),(R Z4935 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R (R Z5631 u96 96) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2290 u107 107) u112 112),(R Z7133 u28 28),(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,Z3524⟩,⟨⟨Z581,(R (R Z5113 u84 84) u124 124),Z581,Z581⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5778 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2629,(R Z7421 u52 52),Z2629,Z2629⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4225 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z805 u96 96),(R (R (R Z5278 u48 48) u107 107) u112 112),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1871,Z6780,Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z7755 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4758 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R (R Z5525 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2083,Z6933,Z2083,Z2083⟩,Z3375⟩,⟨⟨Z467,(R Z4986 u96 96),Z467,Z467⟩,⟨Z1385,(R (R Z5665 u48 48) u112 112),Z1385,Z1385⟩,⟨Z2320,(R Z7172 u52 52),Z2320,Z2320⟩,Z3591⟩,⟨⟨Z598,(R (R Z5148 u84 84) u107 107),Z598,Z598⟩,⟨(R u98 Z1740 98),(R (R Z5809 u107 107) u124 124),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2651,Z7485,Z2651,Z2651⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4474,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z859 u82 82) u85 85),(R Z5302 u127 127),(R (R Z859 u82 82) u85 85),(R (R Z859 u82 82) u85 85)⟩,⟨Z1920,Z6815,Z1920,Z1920⟩,⟨Z3018,Z7818,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z333 71),(R Z4834 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R (R Z5566 u48 48) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2159 u58 58),(R Z6996 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3425⟩,⟨⟨Z503,(R Z5024 u107 107),Z503,Z503⟩,⟨(R Z1470 u30 30),Z5711,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2401,(R Z7250 u28 28),Z2401,Z2401⟩,Z3651⟩,⟨⟨Z651,(R (R Z5185 u84 84) u124 124),Z651,Z651⟩,⟨(R u98 Z1761 98),(R (R (R Z5842 u48 48) u112 112) u127 127),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2723,Z7614,Z2723,Z2723⟩,Z3864⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4564 u48 48) u112 112),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z935,(R (R (R Z5436 u48 48) u96 96) u112 112),Z935,Z935⟩,⟨(R u7 Z1984 7),Z6864,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7839,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4904 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),(R Z5603 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,(R Z7051 u52 52),Z2212,Z2212⟩,Z3472⟩,⟨⟨Z550,(R (R Z5056 u124 124) u127 127),Z550,Z550⟩,⟨Z1563,(R Z5748 u124 124),Z1563,Z1563⟩,⟨(R u121 Z2538 121),(R Z7292 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3692⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5235 u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1813 u107 107),Z6715,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2790 62),(R (R Z7647 u28 28) u85 85),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3903 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29539 ok29539)
