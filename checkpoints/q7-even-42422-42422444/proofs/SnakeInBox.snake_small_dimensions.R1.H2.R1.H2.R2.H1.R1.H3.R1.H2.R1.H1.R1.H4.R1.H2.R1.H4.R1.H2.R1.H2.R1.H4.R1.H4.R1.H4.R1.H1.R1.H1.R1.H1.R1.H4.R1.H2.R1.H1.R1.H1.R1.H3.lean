import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s37944 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 57349) (lf 57349)) (node (lf 14966595743) (lf 8855464061865049227292) (lf 14966595743) (lf 14966595743)) (node (lf 15503909071) (lf 14630469704) (lf 15503909071) (lf 15503909071)) (node (lf 16040911075) (lf 7674611229068567592982) (lf 16040911075) (lf 16040911075))) (node (node (lf 1155085) (lf 702645106632753159) (lf 1155085) (lf 1155085)) (node (lf 88859811084653856798556166) (lf 1008900880973856812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1958095) (lf 1008918473160097864) (lf 1958095) (lf 1958095)) (node (lf 1974385) (lf 7674755353052736733222) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 123151745351687) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 16643981364) (lf 11879702695) (lf 11879702695)) (node (lf 14430134423) (lf 8855446081551400173658) (lf 14430134423) (lf 14430134423)) (lf 16712016057)) (node (node (lf 101715631349911) (lf 8412670144302153367576) (lf 101715631349911) (lf 101715631349911)) (node (lf 136351858475160) (lf 12214403126) (lf 136351858475160) (lf 136351858475160)) (node (lf 140202699579599) (lf 6124985642184786214924) (lf 140202699579599) (lf 140202699579599)) (lf 3211553))) (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 88521357631641) (lf 128649974415400) (lf 88521357631641) (lf 88521357631641)) (node (lf 99740291179273090748661770) (lf 136353133035596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355549880550) (lf 828753601236353050) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 7527046280383705464964) (lf 128652189450280) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400875) (lf 119858310889516) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 1117018059967332424) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085498367650955440) (lf 999900284157935664) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 46732801187861) (lf 1080983764853276683) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 1008918473160097844) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136354475983000) (lf 9371999954911015813216) (lf 136354475983000) (lf 136354475983000)) (lf 1148553160883421374)) (node (node (lf 50031738740763) (lf 85765396955164) (lf 50031738740763) (lf 50031738740763)) (node (lf 483373) (lf 8265105215404137693238) (lf 483373) (lf 483373)) (node (lf 123710025113761) (lf 828747003226963980) (lf 123710025113761) (lf 123710025113761)) (lf 3178801))) (node (node (node (lf 11074084997) (lf 3506539) (lf 11074084997) (lf 11074084997)) (node (lf 11208532131) (lf 16107044904) (lf 11208532131) (lf 11208532131)) (node (lf 8634058123378647646346) (lf 131955757547606) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 130857655943338) (lf 101165807730720) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1433759) (lf 918836587893719098) (lf 1433759) (lf 1433759)) (node (lf 8633913990596238000266) (lf 8265123224305089069100) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6107586579) (lf 9150593979034708475980) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 1071971072872398928) (lf 8523817079) (lf 8523817079))) (node (node (lf 30238247673875) (lf 10200875032) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388627) (lf 1026938369496236084) (lf 12282388627) (lf 12282388627)) (node (lf 122060489244826) (lf 7674476113383164837896) (lf 122060489244826) (lf 122060489244826)) (lf 3227913)) (node (node (lf 8043618172539877081226) (lf 1080949679992504348) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551866551) (lf 123157785346106) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789635) (lf 127555697999884) (lf 15369789635) (lf 15369789635)) (lf 3211583))) (node (node (node (lf 79791760605869320014209030) (lf 3375481) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 29139809902597) (lf 1117015860944044072) (lf 29139809902597) (lf 29139809902597)) (node (lf 13960323212) (lf 126459138850916) (lf 13960323212) (lf 13960323212)) (node (lf 132507192090831) (lf 999900283352629284) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805715085) (lf 15033171979) (lf 10805715085) (lf 10805715085)) (node (lf 96768634470564) (lf 1144014369366392884) (lf 96768634470564) (lf 96768634470564)) (node (lf 186922681532436) (lf 9150666041026793046100) (lf 186922681532436) (lf 186922681532436)) (node (lf 17114783927) (lf 1044957173300052048) (lf 17114783927) (lf 17114783927))) (node (node (lf 963857191877664914) (lf 117657945423896) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 105015777091735) (lf 1144037459110920244) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451359) (lf 1044931879700398088) (lf 69825364451359) (lf 69825364451359)) (lf 3195157)) (node (node (lf 86321998758028) (lf 128653330300956) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161633475) (lf 8265105217603160948794) (lf 14161633475) (lf 14161633475)) (node (lf 127558718603428) (lf 936849887495585812) (lf 127558718603428) (lf 127558718603428)) (lf 3342667)))) (node (node (node (node (lf 548871) (lf 3490135) (lf 548871) (lf 548871)) (node (lf 12819095703) (lf 954857684640038952) (lf 12819095703) (lf 12819095703)) (node (lf 15436792014) (lf 15704342600) (lf 15436792014) (lf 15436792014)) (node (lf 135805726941351) (lf 999900282413105174) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000834017453136196747268) (lf 837755301926486044) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 127005875298467) (lf 1144008871808237612) (lf 127005875298467) (lf 127005875298467)) (node (lf 62127843434569) (lf 1080980466318344264) (lf 62127843434569) (lf 62127843434569)) (node (lf 1657386792661942320) (lf 127555698245674) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12013723795) (lf 139646433034251) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 117653516124212) (lf 12819226795) (lf 12819226795)) (node (lf 15101255893) (lf 8855491117547673960538) (lf 15101255893) (lf 15101255893)) (lf 1720444884563640382)) (node (node (lf 12416393367) (lf 8043744270026546003992) (lf 12416393367) (lf 12416393367)) (node (lf 4228341803) (lf 119858981978166) (lf 4228341803) (lf 4228341803)) (node (lf 9371954918371161129118) (lf 7010429357724455305228) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162407))) (node (node (node (lf 873787397950750852) (lf 3375461) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 123705863938193) (lf 12482723880) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410416455883) (lf 123159530176596) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 101165405077530) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385035) (lf 11543863340) (lf 385035) (lf 385035)) (node (lf 96218878664867) (lf 128654404042796) (lf 96218878664867) (lf 96218878664867)) (node (lf 132505178579089) (lf 1080992560946430024) (lf 132505178579089) (lf 132505178579089)) (node (lf 811091) (lf 999903583229689918) (lf 811091) (lf 811091))) (node (node (lf 86321931657363) (lf 1144037459110920203) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030833297) (lf 1144026463994478644) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909905947) (lf 8855491123045232099428) (lf 52232909905947) (lf 52232909905947)) (lf 2040049)) (node (node (lf 85232590957989897410068490) (lf 1008892084880736284) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 368669) (lf 9150593966940080570422) (lf 368669) (lf 368669)) (node (lf 1843361) (lf 7674566187574735667212) (lf 1843361) (lf 1843361)) (lf 3309873))) (node (node (node (lf 738671712145571973) (lf 3375473) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 11476983971) (lf 981896874993221672) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 125358956118106) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 1071944679626932256) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187857) (lf 1138760) (lf 1187857) (lf 1187857)) (node (lf 3288703019) (lf 8412724198492798189612) (lf 3288703019) (lf 3288703019)) (node (lf 14295916691) (lf 8855491109851092566092) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 936859778536783940) (lf 8523800679) (lf 8523800679))) (node (node (lf 84022336846697872777953286) (lf 94568200896536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187621) (lf 1144031961552699444) (lf 3557187621) (lf 3557187621)) (node (lf 1826911) (lf 828747002958528520) (lf 1826911) (lf 1826911)) (lf 3178765)) (node (node (lf 2214830107) (lf 102265050841116) (lf 2214830107) (lf 2214830107)) (node (lf 140200551833759) (lf 131953878499386) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007331) (lf 8191264172823892541452) (lf 15504007331) (lf 15504007331)) (lf 3350935))) (node (node (node (lf 9664798852) (lf 3473785) (lf 9664798852) (lf 9664798852)) (node (lf 125905692565667) (lf 1144040757645852712) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 139653278580836) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994831) (lf 8191291207615796346916) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879456905) (lf 15435874315) (lf 11879456905) (lf 11879456905)) (node (lf 1433647) (lf 1053944574500094004) (lf 1433647) (lf 1433647)) (node (lf 1540295950055694418) (lf 9150566962934502342742) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 9372063017957162926262)) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (node (lf 105015642841255) (lf 1117018059967332404) (lf 105015642841255) (lf 105015642841255)) (node (lf 105785658228184424664121374) (lf 936849886690279432) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211543)) (node (node (lf 2214846487) (lf 1008892084880998428) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 9371927876426256826426) (lf 55530505183301) (lf 55530505183301)) (node (lf 1612353545167495266) (lf 909808493555908628) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3457357)))) (node (node (node (node (lf 548883) (lf 3473755) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 1080958476085461032) (lf 1318945) (lf 1318945)) (node (lf 180325276262408) (lf 116561923440716) (lf 180325276262408) (lf 180325276262408)) (node (lf 132506789404901) (lf 936831191234412566) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 112710479126669) (lf 3489988615) (lf 112710479126669) (lf 112710479126669)) (node (lf 126456052375714) (lf 8264961094718503436332) (lf 126456052375714) (lf 126456052375714)) (node (lf 53331750395921) (lf 1117010363385823304) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192074417) (lf 8191264189316566958122) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7748434236364146507923) (lf 1144026463994478603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 126450682888244) (lf 16040583343) (lf 16040583343)) (node (lf 16711868569) (lf 9150612004428334268512) (lf 16711868569) (lf 16711868569)) (lf 17114783967)) (node (node (lf 10268876937) (lf 8265123213309972791320) (lf 10268876937) (lf 10268876937)) (node (lf 105015911211163) (lf 128655075131446) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 8191020978444014092300) (lf 53332689952801) (lf 53332689952801)) (lf 3309863))) (node (node (node (lf 2483101701) (lf 3506533) (lf 2483101701) (lf 2483101701)) (node (lf 1008894837821505688) (lf 13690830888) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 129207314784459) (lf 131955623329876) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630363545428901930) (lf 1044949473094664218) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81605370723245044590002182) (lf 1138740) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204227498147) (lf 981879282807144492) (lf 129204227498147) (lf 129204227498147)) (node (lf 8855446076609906966672) (lf 1144046255204073544) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023651) (lf 114361557975108) (lf 2023651) (lf 2023651))) (node (node (lf 117108525703317) (lf 85772107743256) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080961229026328720) (lf 1026937269984591924) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1558297154224209946) (lf 9372063008604333998182) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195139)) (node (node (lf 120407060603027) (lf 94568469331996) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216672815) (lf 9150666024534118629430) (lf 69823216672815) (lf 69823216672815)) (node (lf 7181475939) (lf 828755799320117260) (lf 7181475939) (lf 7181475939)) (lf 3473717))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 15235113123) (lf 1117004865827602472) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920104460) (lf 136354072559706) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574823) (lf 6494001601647080685604) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5435957261) (lf 14227767303) (lf 5435957261) (lf 5435957261)) (node (lf 3288703013) (lf 9150638997438796218412) (lf 3288703013) (lf 3288703013)) (node (lf 14698569923) (lf 8412679184486756958292) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 1071971067906097220) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615582834835) (lf 1035911484024455192) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307581975) (lf 1080983764853276724) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690001999) (lf 6493992579054663139336) (lf 53332690001999) (lf 53332690001999)) (lf 3293453)) (node (node (lf 2214830093) (lf 10469572636) (lf 2214830093) (lf 2214830093)) (node (lf 1144019321196232862) (lf 1080966172667084858) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876069) (lf 1071984264059142156) (lf 1876069) (lf 1876069)) (lf 3342661))) (node (node (node (lf 106507) (lf 3219847) (lf 106507) (lf 106507)) (node (lf 1026915284114751620) (lf 1144046255204073512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448523) (lf 131957099724906) (lf 14027448523) (lf 14027448523)) (node (lf 140203773452495) (lf 1044931881713664038) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14027202705) (lf 16107044875) (lf 14027202705) (lf 14027202705)) (node (lf 7449485359) (lf 14227767348) (lf 7449485359) (lf 7449485359)) (node (lf 14430134423) (lf 8634103164865969160278) (lf 14430134423) (lf 14430134423)) (lf 25233924214)) (node (node (lf 18143619751945) (lf 139648178307096) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 1144040757645852724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195727) (lf 7674755336560062316552) (lf 123710025195727) (lf 123710025195727)) (lf 3326231)) (node (node (lf 4228112411) (lf 8855355975473992138780) (lf 4228112411) (lf 4228112411)) (node (lf 55530236715013) (lf 9150611983537613340730) (lf 55530236715013) (lf 55530236715013)) (node (lf 15638257891) (lf 1044957169273520148) (lf 15638257891) (lf 15638257891)) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 10625473221738958618640) (lf 116553870114856) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 58829979623499) (lf 125358016593996) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621465828) (lf 1044957169407737878) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 112711552835717) (lf 327691) (lf 112711552835717) (lf 112711552835717)) (node (lf 22542605918217) (lf 11543314476) (lf 22542605918217) (lf 22542605918217)) (node (lf 101553310987325458780586000) (lf 1144034160575987784) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175145169) (lf 8781650071668893925418) (lf 16175145169) (lf 16175145169))) (node (node (lf 29139004497941) (lf 1053959967663112203) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695688745) (lf 139646433034292) (lf 62125695688745) (lf 62125695688745)) (node (lf 136354475983060) (lf 9150621011627589025888) (lf 136354475983060) (lf 136354475983060)) (lf 17114587327)) (node (node (lf 12416393353) (lf 9371954879332323426328) (lf 12416393353) (lf 12416393353)) (node (lf 104466155389082) (lf 1116992771199664182) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101321425) (lf 7453160222693544607756) (lf 15101321425) (lf 15101321425)) (lf 3195179))) (node (node (node (lf 4630618117) (lf 3359083) (lf 4630618117) (lf 4630618117)) (node (lf 1335331) (lf 15033172008) (lf 1335331) (lf 1335331)) (node (lf 129207314768067) (lf 123159664394326) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411765419) (lf 8781397864592202580000) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695889) (lf 12214951990) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 8043699245025388494892) (lf 129205167022243) (lf 129205167022243)) (node (lf 5839167571) (lf 8412679180088710447180) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 999910180299456586) (lf 1859763) (lf 1859763))) (node (node (lf 954848893111279762) (lf 8855139800492854706200) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3691421747) (lf 1117009263874179124) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066907) (lf 5460866824533992112136) (lf 122610245066907) (lf 122610245066907)) (lf 3514795)) (node (node (lf 120409073868947) (lf 963856087936040988) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732696719070564040734) (lf 112162668904506) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181459523) (lf 101164465553420) (lf 7181459523) (lf 7181459523)) (lf 3424567))) (node (node (node (lf 79790579942186610048679940) (lf 3424627) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 55528357404707) (lf 1053959967663112232) (lf 55528357404707) (lf 55528357404707)) (node (lf 13960323274) (lf 128657893703776) (lf 13960323274) (lf 13960323274)) (node (lf 110620845065368920025317422) (lf 828759099465662500) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288604689) (lf 14362435670) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 981884780365135924) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 8855464092651374805076) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 8191291228506517274698) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782161559) (lf 102264782405656) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091763) (lf 1035951066443415604) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825498701855) (lf 1044926382142177288) (lf 69825498701855) (lf 69825498701855)) (lf 3244303)) (node (node (lf 88521223348365) (lf 119857237147676) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 9371864826031473524794) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 828752501322055700) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162443))) (node (node (node (lf 1155211) (lf 3408255) (lf 1155211) (lf 1155211)) (node (lf 56628003282983) (lf 918828887084269612) (lf 56628003282983) (lf 56628003282983)) (node (lf 1695947) (lf 139654083887216) (lf 1695947) (lf 1695947)) (node (lf 8855513644349823500462) (lf 936849888703545382) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111379) (lf 17046683659) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 15301640244) (lf 4228243495) (lf 4228243495)) (node (lf 2023639) (lf 9371999949413457674326) (lf 2023639) (lf 2023639)) (lf 16712130793)) (node (node (lf 88520954929301) (lf 1143997876692123672) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653868811560468630) (lf 1144046255204073524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202699612375) (lf 5534689831825006821388) (lf 140202699612375) (lf 140202699612375)) (lf 3244315)) (node (node (lf 6375858207) (lf 9150539909450900865052) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115941660810297348) (lf 9372026955618059157562) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777063) (lf 1044923084546768918) (lf 131407277777063) (lf 131407277777063)) (lf 3391829))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 90117) (lf 90117)) (node (lf 10671579287) (lf 9371972895929856196636) (lf 10671579287) (lf 10671579287)) (node (lf 14362984642) (lf 15033172040) (lf 14362984642) (lf 14362984642)) (node (lf 131407143526567) (lf 8191120063133374562326) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 80999653353768227677749252) (lf 10200743943) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88859811120685952419553286) (lf 1026915279751774252) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040845519) (lf 1117004865827602504) (lf 16040845519) (lf 16040845519)) (node (lf 62129856716849) (lf 8191291208715307974694) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 123151745351691) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 17046683700) (lf 12819243183) (lf 12819243183)) (node (lf 16577716439) (lf 9150593986731289870426) (lf 16577716439) (lf 16577716439)) (lf 2089087)) (node (node (lf 10805780631) (lf 8486457120597125791768) (lf 10805780631) (lf 10805780631)) (node (lf 136351858475160) (lf 112162400469046) (lf 136351858475160) (lf 136351858475160)) (node (lf 9371954918371161194702) (lf 6272559594774731063308) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3244321))) (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 123705863954589) (lf 131948911951912) (lf 123705863954589) (lf 123705863954589)) (node (lf 99740291233317385855918090) (lf 139651667968076) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355549880548) (lf 7674611231267590848538) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 385041) (lf 139646432772103) (lf 385041) (lf 385041)) (node (lf 90067113590792198824411146) (lf 123156845821996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132505178595533) (lf 1053968763756265544) (lf 132505178595533) (lf 132505178595533)) (node (lf 974947) (lf 127555698294832) (lf 974947) (lf 974947))) (node (node (lf 83417800140907063963435012) (lf 1144034160575987723) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91882494582086001678942224) (lf 1053954470104891444) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136354475966616) (lf 9150666047623862812768) (lf 136354475966616) (lf 136354475966616)) (lf 2089209)) (node (node (lf 85231410240267290920763402) (lf 10469310492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 483357) (lf 9150548930943806783542) (lf 483357) (lf 483357)) (node (lf 15101321377) (lf 7453178237092054122508) (lf 15101321377) (lf 15101321377)) (lf 3211569))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 11476967587) (lf 16643981352) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478159274122) (lf 136353804124246) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129207784521898) (lf 999900283084193824) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695903) (lf 1080966174479351866) (lf 1695903) (lf 1695903)) (node (lf 8633913991695749628042) (lf 8634058105779951190060) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430150867) (lf 8855464088253328293964) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 127558248497246) (lf 8121147495) (lf 8121147495))) (node (node (lf 30238650343447) (lf 954846689523728408) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824099) (lf 1053959967663112244) (lf 12550824099) (lf 12550824099)) (node (lf 122060489179290) (lf 828743704423596040) (lf 122060489179290) (lf 122060489179290)) (lf 3260681)) (node (node (lf 1286173) (lf 1144000075715215388) (lf 1286173) (lf 1286173)) (node (lf 140200551866543) (lf 125356808634426) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369789603) (lf 7453340366678639755276) (lf 15369789603) (lf 15369789603)) (lf 3244351))) (node (node (node (lf 84122371432581) (lf 3408249) (lf 84122371432581) (lf 84122371432581)) (node (lf 55528894308389) (lf 1144039658134208552) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695823) (lf 128658162139236) (lf 1695823) (lf 1695823)) (node (lf 132507192090799) (lf 127555698196516) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879456909) (lf 15301640199) (lf 11879456909) (lf 11879456909)) (node (lf 96768634470540) (lf 12482723892) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916693) (lf 9372062998708729348180) (lf 14295916693) (lf 14295916693)) (node (lf 16577781975) (lf 8781650092559614853200) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870386017198226) (lf 119856968712216) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 135802505339063) (lf 1035953265466703924) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364418639) (lf 855785093397463048) (lf 69825364418639) (lf 69825364418639)) (lf 3227925)) (node (node (lf 87971467526284) (lf 131951865233436) (lf 87971467526284) (lf 87971467526284)) (node (lf 15235375299) (lf 8634040099078023069754) (lf 15235375299) (lf 15235375299)) (node (lf 15369781412) (lf 999900282278887444) (lf 15369781412) (lf 15369781412)) (lf 3375437)))) (node (node (node (node (lf 155659) (lf 3359067) (lf 155659) (lf 155659)) (node (lf 14966579351) (lf 981879282806915112) (lf 14966579351) (lf 14966579351)) (node (lf 126458200178882) (lf 16107044936) (lf 126458200178882) (lf 126458200178882)) (node (lf 16040911015) (lf 127555698081814) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720901) (lf 10469212167) (lf 86321394720901) (lf 86321394720901)) (node (lf 127005875364007) (lf 100067101294636) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750395977) (lf 1117009263874179144) (lf 53331750395977) (lf 53331750395977)) (node (lf 202317723467824) (lf 936842186350690346) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14161207443) (lf 981896874993221643) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 119852807815220) (lf 16040452267) (lf 16040452267)) (node (lf 16711868629) (lf 9371999951612480929882) (lf 16711868629) (lf 16711868629)) (lf 1720444884563509310)) (node (node (lf 88520954912905) (lf 8265105198911463276568) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576050203) (lf 123157516910646) (lf 34638576050203) (lf 34638576050203)) (node (lf 9371954918370892693662) (lf 666609715228344332) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3211559))) (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (node (lf 123705863905425) (lf 963872580610506792) (lf 123705863905425) (lf 123705863905425)) (node (lf 129206509478091) (lf 125358553464916) (lf 129206509478091) (lf 129206509478091)) (node (lf 58830516477995) (lf 936849887898239002) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 385055) (lf 102263909990452) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 131952938975276) (lf 102816082665643) (lf 102816082665643)) (node (lf 1080987069898670284) (lf 1117021358502264904) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 811059) (lf 127556101013566) (lf 811059) (lf 811059))) (node (node (lf 117108257235091) (lf 1080989262411497483) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318457409680) (lf 963886874261880884) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909840411) (lf 9150639028225121796196) (lf 52232909840411) (lf 52232909840411)) (lf 2040033)) (node (node (lf 102815008792731) (lf 1035913683047612444) (lf 102815008792731) (lf 102815008792731)) (node (lf 1423169371576303644) (lf 9371972910223507357750) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 15101206689) (lf 828752500785184780) (lf 15101206689) (lf 15101206689)) (lf 3375413))) (node (node (node (lf 73735) (lf 3408241) (lf 73735) (lf 73735)) (node (lf 12013854883) (lf 1008918473160097832) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 126458467762266) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574827) (lf 1044949473497317408) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1140957193) (lf 13690830855) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 9150593961442522431532) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 9150639015030982262860) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 127556905418820) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517438318590189256710) (lf 8412490000317058220056) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557072917) (lf 1008926169741606964) (lf 3557072917) (lf 3557072917)) (node (lf 53332690034775) (lf 1044919785072312328) (lf 53332690034775) (lf 53332690034775)) (lf 3195149)) (node (node (lf 15944730714125) (lf 7822257242551085383708) (lf 15944730714125) (lf 15944730714125)) (node (lf 860289795624386718) (lf 136351925076026) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772442819) (lf 8781559983183671934988) (lf 15772442819) (lf 15772442819)) (lf 3547567))) (node (node (node (lf 10201669764) (lf 3506553) (lf 10201669764) (lf 10201669764)) (node (lf 125905692565637) (lf 1080992560946429992) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 128658296356966) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994799) (lf 1044957170347261988) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14026940553) (lf 15704342535) (lf 14026940553) (lf 14026940553)) (node (lf 3288719403) (lf 1144016568389681204) (lf 3288719403) (lf 3288719403)) (node (lf 12618104422856248672278) (lf 8412724221582542372950) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2039929)) (node (node (lf 18143619768341) (lf 128653061865496) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841239) (lf 1144039658134208564) (lf 105015642841239) (lf 105015642841239)) (node (lf 105785658228184424395685918) (lf 999900281473581064) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3227927)) (node (node (lf 4228128799) (lf 1035913683047874588) (lf 4228128799) (lf 4228128799)) (node (lf 42336097181701) (lf 8412724206189379584058) (lf 42336097181701) (lf 42336097181701)) (node (lf 13208400242012121219110) (lf 936830091722784788) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490125)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53328528793625) (lf 1144008871808172072) (lf 53328528793625) (lf 53328528793625)) (node (lf 1477224663142137864) (lf 117661435084876) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 136904835916005) (lf 999881586957123606) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112711552868493) (lf 9328558120) (lf 112711552868493) (lf 112711552868493)) (node (lf 126456052433063) (lf 8633895976193365557292) (lf 126456052433063) (lf 126456052433063)) (node (lf 62128917192777) (lf 1144031961552699464) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194321) (lf 1044946175633473578) (lf 16175194321) (lf 16175194321))) (node (node (lf 1220629) (lf 1080980466318344203) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 128649974579252) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101239449) (lf 9371972933313251541088) (lf 15101239449) (lf 15101239449)) (lf 17114783935)) (node (node (lf 12416393365) (lf 9371927857734559154200) (lf 12416393365) (lf 12416393365)) (node (lf 102816351084699) (lf 131953610063926) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556818512) (lf 1044916486805815308) (lf 193520556818512) (lf 193520556818512)) (lf 3326247))) (node (node (node (lf 4630585349) (lf 3359079) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837821505680) (lf 14227767336) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 120410416439491) (lf 136353669906516) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630361895557480490) (lf 828752502127362080) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187979) (lf 139646432870411) (lf 1187979) (lf 1187979)) (node (lf 129205167038635) (lf 1008900880974020652) (lf 129205167038635) (lf 129205167038635)) (node (lf 1080987069898670224) (lf 1144050653250650184) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023635) (lf 122058139484228) (lf 2023635) (lf 2023635))) (node (node (lf 117108257235077) (lf 8264843990133075312664) (lf 117108257235077) (lf 117108257235077)) (node (lf 131953275027600) (lf 1035944469373550644) (lf 131953275027600) (lf 131953275027600)) (node (lf 1558295504352788506) (lf 9150666053121420951658) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3318163)) (node (node (lf 120409073885339) (lf 7822194192156302082076) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823216672799) (lf 9372026953419035902006) (lf 69823216672799) (lf 69823216672799)) (node (lf 6778806339) (lf 7453250294686092181516) (lf 6778806339) (lf 6778806339)) (lf 3506485))) (node (node (node (lf 22541666230281) (lf 3506545) (lf 22541666230281) (lf 22541666230281)) (node (lf 8338730055520019054755) (lf 1144026463994478632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495237412451287052) (lf 139652607492186) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574799) (lf 828753601907441700) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2214731785) (lf 14227767307) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 9371999926323713490988) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 9150548947436481200212) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 127558247759940) (lf 7986667575) (lf 7986667575))) (node (node (lf 118207768879251) (lf 1080947480969248792) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512784544503578662) (lf 1117012562409111604) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701911) (lf 828752500516749320) (lf 69825498701911) (lf 69825498701911)) (lf 3326221)) (node (node (lf 88521223397525) (lf 112160655638556) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019320927797406) (lf 1144016568389795898) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 55531981545509) (lf 828744804740546580) (lf 55531981545509) (lf 55531981545509)) (lf 3408201))) (node (node (node (lf 221195) (lf 3416479) (lf 221195) (lf 221195)) (node (lf 125355399856260) (lf 819749693805723692) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712335) (lf 136355146301546) (lf 1712335) (lf 1712335)) (node (lf 140203773452463) (lf 855785095410728998) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7674638256168252833928) (lf 16107266160) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3154468903) (lf 14362001460) (lf 3154468903) (lf 3154468903)) (node (lf 1827031) (lf 9150611998930776129622) (lf 1827031) (lf 1827031)) (lf 3080313)) (node (node (lf 1261021641035644936) (lf 918817891968155672) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653869361651925142) (lf 1080992560946430004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195679) (lf 1044946173351772168) (lf 123710025195679) (lf 123710025195679)) (lf 3490073)) (node (node (lf 6375596059) (lf 8412670146501176623132) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 9371972912422530613306) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608643239) (lf 1071984264596013076) (lf 128108608643239) (lf 128108608643239)) (lf 3260753)))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 1597573) (lf 1597573)) (node (lf 87046200935750735069642768) (lf 119852807651368) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979639883) (lf 126457528238156) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621465828) (lf 1071984264730230806) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 112711552966797) (lf 112155286634503) (lf 112711552966797) (lf 112711552966797)) (node (lf 26940786663433) (lf 112161729380396) (lf 26940786663433) (lf 26940786663433)) (node (lf 101553901283135817486237712) (lf 1035951066443415624) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175145137) (lf 855785096081817648) (lf 16175145137) (lf 16175145137))) (node (node (lf 46731190542357) (lf 1144031961552699403) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672361) (lf 954875276826345524) (lf 62125695672361) (lf 62125695672361)) (node (lf 123159665344664) (lf 9371981940512506298464) (lf 123159665344664) (lf 123159665344664)) (lf 140204310388927)) (node (node (lf 6789122479188201341064) (lf 9371972893730832941080) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 102816283967642) (lf 8265060179407863906358) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843423) (lf 7674521151578461880332) (lf 1843423) (lf 1843423)) (lf 3260715))) (node (node (node (lf 4630683653) (lf 3391851) (lf 4630683653) (lf 4630683653)) (node (lf 2617548835) (lf 15301640232) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 125358687682646) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129207851638955) (lf 765699902146953248) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302667) (lf 12482723847) (lf 1302667) (lf 1302667)) (node (lf 6862972516324592599178) (lf 8265060173910305767468) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107603027) (lf 9150548943038434689100) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 127556906319946) (lf 1728691) (lf 1728691))) (node (node (lf 954846693886673028) (lf 9371648634557661675544) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3959873587) (lf 1144030862041055284) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 5903588682303826657288) (lf 122610245001371) (lf 122610245001371)) (lf 3383707)) (node (node (lf 6862900449933387776138) (lf 1026906483658752028) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96114251522628260181950494) (lf 116560715481146) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181459491) (lf 909828289194442764) (lf 7181459491) (lf 7181459491)) (lf 3178813))) (node (node (node (lf 79791760533807327459983364) (lf 3473779) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55528894275619) (lf 1117010363385823272) (lf 55528894275619) (lf 55528894275619)) (node (lf 114362968260748) (lf 131956428636256) (lf 114362968260748) (lf 114362968260748)) (node (lf 110621361578709332299202606) (lf 1044931881579446308) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5436088337) (lf 14630469639) (lf 5436088337) (lf 5436088337)) (node (lf 95119232770189) (lf 1008906378532012084) (lf 95119232770189) (lf 95119232770189)) (node (lf 186922681647172) (lf 9150611997831264501844) (lf 186922681647172) (lf 186922681647172)) (node (lf 16712130743) (lf 1044949476315889738) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782145171) (lf 10201137176) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957927) (lf 1053965465221333044) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909938767) (lf 828755799051681800) (lf 52232909938767) (lf 52232909938767)) (lf 3260687)) (node (node (lf 720662262378037388) (lf 123155772080156) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663171) (lf 8634031091878768312378) (lf 1663171) (lf 1663171)) (node (lf 195719848296484) (lf 828753600833699860) (lf 195719848296484) (lf 195719848296484)) (lf 3195211))) (node (node (node (lf 1269899) (lf 3441023) (lf 1269899) (lf 1269899)) (node (lf 56628540153895) (lf 954857684640104492) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966972619) (lf 139654620758136) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762365821102) (lf 999900283486847014) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1812127763) (lf 112155286896651) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 15435874356) (lf 7449468967) (lf 7449468967)) (node (lf 1761431) (lf 9372026971011221946454) (lf 1761431) (lf 1761431)) (lf 2040041)) (node (node (lf 84122774184073) (lf 7822338305145354944536) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614297241) (lf 1144050653250650164) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245099679) (lf 5682263784414951669772) (lf 122610245099679) (lf 122610245099679)) (lf 3277083)) (node (node (lf 10805829787) (lf 9371900838335818137628) (lf 10805829787) (lf 10805829787)) (node (lf 97926681115943860034904068) (lf 13690830920) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16577798375) (lf 828752501456273430) (lf 16577798375) (lf 16577798375)) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 155653) (lf 155653)) (node (lf 12819095707) (lf 837764092583575592) (lf 12819095707) (lf 12819095707)) (node (lf 15436726466) (lf 15301640264) (lf 15436726466) (lf 15436726466)) (node (lf 15504007335) (lf 828759098526138390) (lf 15504007335) (lf 15504007335))) (node (node (lf 81000833945388945089052676) (lf 10200743947) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88859811120685952352403462) (lf 1053936877918650412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712209) (lf 1144026463994478664) (lf 1712209) (lf 1712209)) (node (lf 202317723713616) (lf 828759099868315690) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14161191059) (lf 128649974579211) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 112155286896692) (lf 16040468655) (lf 16040468655)) (node (lf 14967038103) (lf 8855464095949909688410) (lf 14967038103) (lf 14967038103)) (lf 69826438225983)) (node (node (lf 101715094462601) (lf 8855392002071987912728) (lf 101715094462601) (lf 101715094462601)) (node (lf 16644513944) (lf 116560447045686) (lf 16644513944) (lf 16644513944)) (node (lf 8265145767599913156766) (lf 6493920523659648335884) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3277089))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 88521223381137) (lf 139646432870440) (lf 88521223381137) (lf 88521223381137)) (node (lf 99740291233317385788735498) (lf 117661971955796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 8191120065332397817882) (lf 1925227) (lf 1925227))) (node (node (lf 647185) (lf 11543085063) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 125355869110316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353741) (lf 1080990361923141704) (lf 132506252353741) (lf 132506252353741)) (node (lf 974931) (lf 104465953226814) (lf 974931) (lf 974931))) (node (node (lf 83418980732527781374738436) (lf 1053965465221333003) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124826914795094032) (lf 1080976068271767604) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1794139) (lf 9372026976508780085344) (lf 1794139) (lf 1794139)) (lf 2089201)) (node (node (lf 85232590831888008332066826) (lf 918820090991149084) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 434221) (lf 9371909859828724056118) (lf 434221) (lf 434221)) (node (lf 1843409) (lf 828750301761896460) (lf 1843409) (lf 1843409)) (lf 3244337))) (node (node (node (lf 11074117765) (lf 3309935) (lf 11074117765) (lf 11074117765)) (node (lf 12013838499) (lf 17046683688) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 139652339056726) (lf 1679437) (lf 1679437)) (node (lf 1071985919098699946) (lf 127555698163744) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695919) (lf 589831) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 8855419034664868462636) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 9150611993433217990732) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 1071978769453793374) (lf 8121147479) (lf 8121147479))) (node (node (lf 47830836387863) (lf 1026904284635398168) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824083) (lf 1080981565829988404) (lf 12550824083) (lf 12550824083)) (node (lf 120410617757850) (lf 1044916486537379848) (lf 120410617757850) (lf 120410617757850)) (lf 3293449)) (node (node (lf 18143888236565) (lf 100066027552796) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866527) (lf 126456320278586) (lf 140200551866527) (lf 140200551866527)) (node (lf 15772475619) (lf 936825693676273676) (lf 15772475619) (lf 15772475619)) (lf 3277119))) (node (node (node (lf 83572548509828) (lf 3424633) (lf 83572548509828) (lf 83572548509828)) (node (lf 55528894341157) (lf 1053968763756265512) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 131956697071716) (lf 5436465227) (lf 5436465227)) (node (lf 132507192058031) (lf 1071957877390688292) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14026940557) (lf 15301640203) (lf 14026940557) (lf 14026940557)) (node (lf 95119165653132) (lf 963872580610506804) (lf 95119165653132) (lf 95119165653132)) (node (lf 14295908500) (lf 8412697199984778100822) (lf 14295908500) (lf 14295908500)) (node (lf 16577781943) (lf 1071984268622544976) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870386419859607) (lf 123155503644696) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 101717107859607) (lf 1053967664244621364) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364418591) (lf 101164197117960) (lf 69825364418591) (lf 69825364418591)) (lf 3277077)) (node (node (lf 1302559) (lf 136349911810076) (lf 1302559) (lf 1302559)) (node (lf 55530236715075) (lf 8265123232001670463546) (lf 55530236715075) (lf 55530236715075)) (node (lf 15571132580) (lf 127555698065428) (lf 15571132580) (lf 15571132580)) (lf 3391821)))) (node (node (node (node (lf 286731) (lf 3391835) (lf 286731) (lf 286731)) (node (lf 14966841503) (lf 1008900880973791272) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 16643981384) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1071957876451164182) (lf 16577781927) (lf 16577781927))) (node (node (lf 112709673787525) (lf 10469212171) (lf 112709673787525) (lf 112709673787525)) (node (lf 100067236438178) (lf 819749695013699628) (lf 100067236438178) (lf 100067236438178)) (node (lf 62127843418185) (lf 981902372551442504) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194345) (lf 999892582073401386) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013756563) (lf 1008918473160097803) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 123151745351732) (lf 12819226791) (lf 12819226791)) (node (lf 14430150809) (lf 9372026973210245202010) (lf 14430150809) (lf 14430150809)) (lf 1720444884026638398)) (node (node (lf 101715631349909) (lf 8412679151501408124952) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911276715) (lf 125356540198966) (lf 105015911276715) (lf 105015911276715)) (node (lf 9371950412022486253726) (lf 7453151215494289850380) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3227943))) (node (node (node (lf 872488965) (lf 3424613) (lf 872488965) (lf 872488965)) (node (lf 725166411895472272) (lf 1053944574500093992) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 120410282221763) (lf 126458065109076) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098570) (lf 127555698114586) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647199) (lf 425991) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 136350985551916) (lf 129204361732267) (lf 129204361732267)) (node (lf 1008921229322190992) (lf 1144042956669141064) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 679987) (lf 1071961177267748926) (lf 679987) (lf 679987))) (node (node (lf 117108525670547) (lf 1080992560946429963) (lf 117108525670547) (lf 117108525670547)) (node (lf 131953275027628) (lf 981901273039798324) (lf 131953275027628) (lf 131953275027628)) (node (lf 1558297154224275530) (lf 9150639029324633423974) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 1974497)) (node (node (lf 120407194837147) (lf 1053928081825529884) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 9150620988537844842550) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 828753600296828940) (lf 1859683) (lf 1859683)) (lf 3391797))) (node (node (node (lf 188423) (lf 3441009) (lf 188423) (lf 188423)) (node (lf 15235080355) (lf 1053954470104891432) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 128657491050586) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929871) (lf 1044957170078826528) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214731789) (lf 13690830859) (lf 2214731789) (lf 2214731789)) (node (lf 3020251173) (lf 8855464070661142249516) (lf 3020251173) (lf 3020251173)) (node (lf 14430134467) (lf 9150666036628746534988) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 999913472794427460) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546408279848181766) (lf 10200973336) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1387137825643986964) (lf 1035947767908483124) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701915) (lf 828750301493461000) (lf 69825498701915) (lf 69825498701915)) (lf 3244301)) (node (node (lf 18143888187405) (lf 7896044218846057807900) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019321196298414) (lf 139650460008506) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15772442787) (lf 1044949472155140108) (lf 15772442787) (lf 15772442787)) (lf 3195205))) (node (node (node (lf 10201727113) (lf 3539321) (lf 10201727113) (lf 10201727113)) (node (lf 94569074278532) (lf 1117021358502264872) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731147) (lf 136354877866086) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485263) (lf 828755801064947750) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11879587985) (lf 15704342539) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 589876) (lf 3288719399) (lf 3288719399)) (node (lf 14967038163) (lf 8855446079352376918102) (lf 14967038163) (lf 14967038163)) (lf 25233924214)) (node (node (lf 13745439023113) (lf 131951596797976) (lf 13745439023113) (lf 13745439023113)) (node (lf 100617327796375) (lf 1053968763756265524) (lf 100617327796375) (lf 100617327796375)) (node (lf 105785658223678075989245982) (lf 127555697967112) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277079)) (node (node (lf 6375612447) (lf 1053928081825792028) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 8634085135074296856634) (lf 55531042054213) (lf 55531042054213)) (node (lf 1612353545167495206) (lf 7674755343157132083220) (lf 1612353545167495206) (lf 1612353545167495206)) (lf 3178833)))) (node (node (node (node (lf 1138821) (lf 3162463) (lf 1138821) (lf 1138821)) (node (lf 53328528777241) (lf 426024) (lf 53328528777241) (lf 53328528777241)) (node (lf 1663051) (lf 119860458373196) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 7674755344256643710998) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 95118293049477) (lf 100059182333963) (lf 95118293049477) (lf 95118293049477)) (node (lf 1035927981531652258) (lf 102266124582956) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 53331750363153) (lf 1008926169741606984) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194289) (lf 1044949474168406058) (lf 16175194289) (lf 16175194289))) (node (node (lf 29138736029715) (lf 1144030862041055243) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450033) (lf 131948912115764) (lf 1450033) (lf 1450033)) (node (lf 16711852185) (lf 8634112177562782056544) (lf 16711852185) (lf 16711852185)) (lf 17114718431)) (node (node (lf 10805780617) (lf 8412724187497681911832) (lf 10805780617) (lf 10805780617)) (node (lf 104466155454634) (lf 136351656640566) (lf 104466155454634) (lf 104466155454634)) (node (lf 193520556818464) (lf 8781316788803793485836) (lf 193520556818464) (lf 193520556818464)) (lf 3457321))) (node (node (node (lf 1409392645) (lf 3424615) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837821472912) (lf 14362001448) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 129206509461699) (lf 139652204838996) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411962059) (lf 828753601639006240) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302673) (lf 12214255623) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 1116987273641525292) (lf 102816082649251) (lf 102816082649251)) (node (lf 1080987069898653840) (lf 8412670172889455689804) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023603) (lf 15570763844) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670533) (lf 8412417942723020161048) (lf 117108525670533) (lf 117108525670533)) (node (lf 131953275011216) (lf 1053958868151468084) (lf 131953275011216) (lf 131953275011216)) (node (lf 12765570287405265141786) (lf 9372063010803357253738) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3449251)) (node (node (lf 102815008776339) (lf 10469408796) (lf 102815008776339) (lf 102815008776339)) (node (lf 11732412989545260630046) (lf 9372062982216054931510) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6778806307) (lf 1044928581433901068) (lf 6778806307) (lf 6778806307)) (lf 3522869))) (node (node (node (lf 40133852274697) (lf 3359091) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351717) (lf 981901273039798312) (lf 1351717) (lf 1351717)) (node (lf 1495239061920055308) (lf 125359358771296) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826438324327) (lf 1044926384021225508) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473609) (lf 14228217940) (lf 3288473609) (lf 3288473609)) (node (lf 3288702989) (lf 12214255668) (lf 3288702989) (lf 3288702989)) (node (lf 8043744303020015894674) (lf 9371954912317672259668) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114800375) (lf 1071978764487606340) (lf 17114800375) (lf 17114800375))) (node (node (lf 100615985504407) (lf 1143997876691959832) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437512784544503578646) (lf 1144034160575987764) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690001951) (lf 1044925282630533128) (lf 53332690001951) (lf 53332690001951)) (lf 3162383)) (node (node (lf 88521223397517) (lf 116558702215196) (lf 88521223397517) (lf 88521223397517)) (node (lf 9371806279240076607646) (lf 8855355991966666555450) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 195719848542276) (lf 828747003763834900) (lf 195719848542276) (lf 195719848542276)) (lf 3424585))) (node (node (node (lf 352267) (lf 3359103) (lf 352267) (lf 352267)) (node (lf 1026915284114751620) (lf 11543150636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966989007) (lf 139653681234026) (lf 14966989007) (lf 14966989007)) (node (lf 9372026984762366017742) (lf 101166210383910) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1204243) (lf 16643981323) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 14630469684) (lf 4228243499) (lf 4228243499)) (node (lf 16577716439) (lf 9371972927815693402198) (lf 16577716439) (lf 16577716439)) (lf 16712130793)) (node (node (lf 1261025489527685128) (lf 1008889885857742872) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076626847213796245654) (lf 1117021358502264884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862871) (lf 8191291192222633558024) (lf 140202833862871) (lf 140202833862871)) (lf 3162395)) (node (node (lf 4228112407) (lf 8486457122796149047324) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 9150639005135377612858) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726957799) (lf 828750302432985110) (lf 135805726957799) (lf 135805726957799)) (lf 3342673)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 10625756950164884652048) (lf 123151745187880) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829979607107) (lf 128656551526476) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957033582820) (lf 6272613645666841002010) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 6346382602072256233604) (lf 126453166161960) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26940786647049) (lf 116559775957036) (lf 26940786647049) (lf 26940786647049)) (node (lf 101553901350691461298487312) (lf 1117015860944044104) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132506789224625) (lf 101166881472560) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 29138736029701) (lf 1008926169741606923) (lf 29138736029701) (lf 29138736029701)) (node (lf 62125695672337) (lf 963882476215304244) (lf 62125695672337) (lf 62125695672337)) (node (lf 1117015867253227672) (lf 8855491120846208843872) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 140204310257855)) (node (node (lf 1269787) (lf 9150638986443679940632) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 8855355989767643299894) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321377) (lf 1044917586317459468) (lf 15101321377) (lf 15101321377)) (lf 3309867))) (node (node (node (lf 9463472261) (lf 3441003) (lf 9463472261) (lf 9463472261)) (node (lf 2885984291) (lf 15435874344) (lf 2885984291) (lf 2885984291)) (node (lf 8634004080183119200394) (lf 126458199326806) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130857656139978) (lf 1044928582776078368) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433739) (lf 12482723851) (lf 1433739) (lf 1433739)) (node (lf 8633859947400709554314) (lf 8855355984270085161004) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107619411) (lf 8855419052257054507084) (lf 6107619411) (lf 6107619411)) (node (lf 135255098540210) (lf 999913478834339920) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 954848892909928580) (lf 774702701744554008) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550856883) (lf 981902372551442484) (lf 12550856883) (lf 12550856883)) (node (lf 120410684874907) (lf 630578719186059272) (lf 120410684874907) (lf 120410684874907)) (lf 3178761)) (node (node (lf 8043492070650799079562) (lf 1035913683047710748) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911309487) (lf 117660227125306) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504023779) (lf 936849886958714892) (lf 15504023779) (lf 15504023779)) (lf 3309885))) (node (node (node (lf 79791760605864921497911300) (lf 3506547) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 29140078370853) (lf 1026943867054456872) (lf 29140078370853) (lf 29140078370853)) (node (lf 114362968260748) (lf 136354475212896) (lf 114362968260748) (lf 114362968260748)) (node (lf 110621361574202983892762670) (lf 855785095276511268) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5436219409) (lf 14630469643) (lf 5436219409) (lf 5436219409)) (node (lf 97318390243469) (lf 1053942375476805684) (lf 97318390243469) (lf 97318390243469)) (node (lf 186922681647124) (lf 9371972926716181774420) (lf 186922681647124) (lf 186922681647124)) (node (lf 17114783975) (lf 1044957172897398858) (lf 17114783975) (lf 17114783975))) (node (node (lf 118209782210711) (lf 112160387203096) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957911) (lf 1080987063388209204) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364451415) (lf 1044928581165465608) (lf 69825364451415) (lf 69825364451415)) (lf 3293455)) (node (node (lf 87971467575444) (lf 125354795368476) (lf 87971467575444) (lf 87971467575444)) (node (lf 1728707) (lf 9371900854828492554298) (lf 1728707) (lf 1728707)) (node (lf 128108474425509) (lf 828759098391920660) (lf 128108474425509) (lf 128108474425509)) (lf 3244363))) (node (node (node (lf 1400971) (lf 3473791) (lf 1400971) (lf 1400971)) (node (lf 56628540203047) (lf 963864884029063212) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714443) (lf 954875276826345544) (lf 16040714443) (lf 16040714443)) (node (lf 9372026984762097385646) (lf 127555698212902) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5570224147) (lf 112159514787912) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 15704342580) (lf 7449600047) (lf 7449600047)) (node (lf 16577650839) (lf 9372062999808240975958) (lf 16577650839) (lf 16577650839)) (lf 16712016057)) (node (node (lf 101715094462613) (lf 8265060162915189489688) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416630936) (lf 102266795671606) (lf 12416630936) (lf 12416630936)) (node (lf 140202699612367) (lf 5903624713299868942348) (lf 140202699612367) (lf 140202699612367)) (lf 3326235)) (node (node (lf 10805829783) (lf 8486511165991677591580) (lf 10805829783) (lf 10805829783)) (node (lf 14430101699) (lf 14227767368) (lf 14430101699) (lf 14430101699)) (node (lf 135805324288167) (lf 828753600967917590) (lf 135805324288167) (lf 135805324288167)) (lf 3473749))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 286725) (lf 286725)) (node (lf 14966579355) (lf 11543085096) (lf 14966579355) (lf 14966579355)) (node (lf 15436792002) (lf 15435874376) (lf 15436792002) (lf 15436792002)) (node (lf 16577847527) (lf 101165136642070) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017446539126980612) (lf 85764591550471) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100617059360931) (lf 1080958476085526572) (lf 100617059360931) (lf 100617059360931)) (node (lf 53331750412361) (lf 1008922871206674504) (lf 53331750412361) (lf 53331750412361)) (node (lf 202317723713584) (lf 999900283755282474) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10403111059) (lf 139646433034247) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 116553870278708) (lf 11745452199) (lf 11745452199)) (node (lf 135804653068439) (lf 9371972930014716657754) (lf 135804653068439) (lf 135804653068439)) (lf 1720444884563640414)) (node (node (lf 10268893321) (lf 9371900836136794882072) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 117659958689846) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194654) (lf 828743704692031500) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3326241))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 123705863938201) (lf 12214255656) (lf 123705863938201) (lf 123705863938201)) (node (lf 113813212455107) (lf 119860995244116) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076801099) (lf 828759098794573850) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 253963) (lf 11543085067) (lf 253963) (lf 253963)) (node (lf 90068884532267569981440010) (lf 126455380754476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085556881) (lf 1144040757645852744) (lf 123709085556881) (lf 123709085556881)) (node (lf 974899) (lf 936853188446388286) (lf 974899) (lf 974899))) (node (node (lf 83418980840616371656237060) (lf 1080987063388209163) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132503030849709) (lf 1117004865827602484) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909905995) (lf 9372063005305799114848) (lf 52232909905995) (lf 52232909905995)) (lf 2089185)) (node (node (lf 85232590957989897477251082) (lf 954848888546983964) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 434205) (lf 8855446061760190873654) (lf 434205) (lf 434205)) (node (lf 15101206689) (lf 7453205258689818394636) (lf 15101206689) (lf 15101206689)) (lf 3260721))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (node (lf 15235063971) (lf 139646433034280) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 123159932829786) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 999887084515262496) (lf 1957999) (lf 1957999))) (node (node (lf 927837191354318986) (lf 589835) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 26941055131685) (lf 9150566939844758159404) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 8855473095452583051340) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 130857454469230) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832447000599) (lf 774702702281457688) (lf 47832447000599) (lf 47832447000599)) (node (lf 837769598262853778) (lf 1117010363385823284) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 999919527894007962) (lf 828744803935240200) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326217)) (node (node (lf 18143888236557) (lf 8264961085922410414108) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833775) (lf 128655343566906) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504007363) (lf 7674755338759085572108) (lf 15504007363) (lf 15504007363)) (lf 3309887))) (node (node (node (lf 83572548509828) (lf 3449251) (lf 83572548509828) (lf 83572548509828)) (node (lf 55528357404677) (lf 1080990361923141672) (lf 55528357404677) (lf 55528357404677)) (node (lf 6376005711) (lf 136354743648356) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485287) (lf 7674755351953225105444) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10805715081) (lf 15301959780) (lf 10805715081) (lf 10805715081)) (node (lf 96768634421388) (lf 1026922976333217844) (lf 96768634421388) (lf 96768634421388)) (node (lf 1761367) (lf 8855419057754612645974) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1071984269562069086) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870386419851410) (lf 125354526933016) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135802102669479) (lf 1080989262411497524) (lf 135802102669479) (lf 135802102669479)) (node (lf 105784551419033653416149022) (lf 909828288926007304) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162391)) (node (node (lf 2214846491) (lf 139648446742556) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 9150566947541339553850) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1071957876316946452) (lf 1892455) (lf 1892455)) (lf 3440973)))) (node (node (node (node (lf 286739) (lf 3440987) (lf 286739) (lf 286739)) (node (lf 8191210140627843104918) (lf 1053936877918584872) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 180325276262468) (lf 17046683720) (lf 180325276262468) (lf 180325276262468)) (node (lf 9076870068535266394278) (lf 909809593067536406) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95118293082253) (lf 918820095219302428) (lf 95118293082253) (lf 95118293082253)) (node (lf 126455515504802) (lf 8043600165833586163756) (lf 126455515504802) (lf 126455515504802)) (node (lf 62128917192781) (lf 1008923970718318664) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074449) (lf 127554757885994) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161240211) (lf 1053954470104891403) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 125351037042740) (lf 16040452263) (lf 16040452263)) (node (lf 15101255833) (lf 9372063002007264231514) (lf 15101255833) (lf 15101255833)) (lf 17114783983)) (node (node (lf 10805780629) (lf 9371909843336049639448) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276699) (lf 126456051843126) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 7674512144379207122956) (lf 1843297) (lf 1843297)) (lf 3260711))) (node (node (node (lf 1409359877) (lf 3457381) (lf 1409359877) (lf 1409359877)) (node (lf 8264866511433774596240) (lf 589864) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 129206375243971) (lf 128657088397396) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545429098538) (lf 127553684144154) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 647215) (lf 425995) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 139649520484396) (lf 102815948431523) (lf 102815948431523)) (node (lf 1080978823360118928) (lf 1117024657037197384) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1666396739890462770) (lf 111063023042628) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 86321931657349) (lf 1144046255204073483) (lf 86321931657349) (lf 86321931657349)) (node (lf 1080961229026328720) (lf 1008922871206674484) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1558297154224275482) (lf 9150666050922397696102) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 139654621692128)) (node (node (lf 102814874558611) (lf 1144000075715117084) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216705591) (lf 9371981917422762115126) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040483) (lf 7453232280287582666764) (lf 6913040483) (lf 6913040483)) (lf 3424565))) (node (node (node (lf 319495) (lf 3457393) (lf 319495) (lf 319495)) (node (lf 12013887651) (lf 1080976068271767592) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104516) (lf 131956025983066) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856929839) (lf 1071984265401319456) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288473613) (lf 13691347020) (lf 3288473613) (lf 3288473613)) (node (lf 24741897609229) (lf 9371972904725949218860) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 9372062994310682837068) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 127557308121156) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546408279781031942) (lf 1026904284635496472) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 1053962166686400564) (lf 1499191) (lf 1499191)) (node (lf 53332690034719) (lf 7674566185375712411656) (lf 53332690034719) (lf 53332690034719)) (lf 3260685)) (node (node (lf 2214830101) (lf 8633913981795782049820) (lf 2214830101) (lf 2214830101)) (node (lf 1144019321196298398) (lf 918836583665827898) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8634112179769926238370) (lf 1044957168736649228) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227973))) (node (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 125355869642914) (lf 1144042956669141032) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449862223) (lf 139653412798566) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485231) (lf 828759099599880230) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14027071633) (lf 15704612970) (lf 14027071633) (lf 14027071633)) (node (lf 4228259887) (lf 13690830900) (lf 4228259887) (lf 4228259887)) (node (lf 1761491) (lf 9150593984532266614870) (lf 1761491) (lf 1761491)) (lf 25233924214)) (node (node (lf 18143619768329) (lf 136349643374616) (lf 18143619768329) (lf 18143619768329)) (node (lf 7010591510958326464662) (lf 1080990361923141684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195735) (lf 1071957875511640072) (lf 123710025195735) (lf 123710025195735)) (lf 3293463)) (node (node (lf 2080595991) (lf 8265060165114212745244) (lf 2080595991) (lf 2080595991)) (node (lf 46734143692805) (lf 9371954898024021098554) (lf 46734143692805) (lf 46734143692805)) (node (lf 131407277777123) (lf 1044949472692011028) (lf 131407277777123) (lf 131407277777123)) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 1204357) (lf 1204357)) (node (lf 53328528744465) (lf 112155286732840) (lf 53328528744465) (lf 53328528744465)) (node (lf 58829040083011) (lf 123158993305676) (lf 58829040083011) (lf 58829040083011)) (node (lf 136905372803301) (lf 1044949472826228758) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112710479093893) (lf 327687) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786663461) (lf 8412553061706957799468) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192721) (lf 1080983764853276744) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507191877809) (lf 1044957170749915178) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801122323) (lf 1008923970718318603) (lf 46732801122323) (lf 46732801122323)) (node (lf 26941189365801) (lf 136347495497780) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711950489) (lf 8855473106447699329120) (lf 16711950489) (lf 16711950489)) (lf 17114718399)) (node (node (lf 12416458905) (lf 8855446045267516456984) (lf 12416458905) (lf 12416458905)) (node (lf 104466155454618) (lf 139650191573046) (lf 104466155454618) (lf 104466155454618)) (node (lf 193520556703776) (lf 675616914483101708) (lf 193520556703776) (lf 193520556703776)) (lf 3162411))) (node (node (node (lf 2483134469) (lf 3457383) (lf 2483134469) (lf 2483134469)) (node (lf 1008894837687255184) (lf 14630469672) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 129207314800843) (lf 119861129461846) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962027) (lf 7674593220167616217120) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433745) (lf 12214255627) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 1144008871808401452) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 9150539935839179931724) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 936859785516154954) (lf 1859795) (lf 1859795))) (node (node (lf 702645114753925252) (lf 8486204919017992585240) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1466419) (lf 1080980466318344244) (lf 1466419) (lf 1466419)) (node (lf 122610245066955) (lf 9372063014101892137072) (lf 122610245066955) (lf 122610245066955)) (lf 3482023)) (node (node (lf 120409073901723) (lf 954848888547082268) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732696719070832476190) (lf 12482838586) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 7181492323) (lf 828759097855049740) (lf 7181492323) (lf 7181492323)) (lf 3359031))) (node (node (node (lf 40134926082057) (lf 3391859) (lf 40134926082057) (lf 40134926082057)) (node (lf 29139809902627) (lf 1053958868151468072) (lf 29139809902627) (lf 29139809902627)) (node (lf 114912724082829) (lf 126458870415456) (lf 114912724082829) (lf 114912724082829)) (node (lf 110621361578709332567834670) (lf 828755800930730020) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5435957257) (lf 14362001419) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292645) (lf 963870381587218484) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 8634103163766457532500) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 130857453862980) (lf 16712130791) (lf 16712130791))) (node (node (lf 118208171548823) (lf 100065759117336) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437512780695877238806) (lf 1026943867054456884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701903) (lf 828753600028393480) (lf 69825498701903) (lf 69825498701903)) (lf 3211535)) (node (node (lf 86322065875085) (lf 117658213859356) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 9150503897146556252218) (lf 1597507) (lf 1597507)) (node (lf 195719848542244) (lf 828750302298767380) (lf 195719848542244) (lf 195719848542244)) (lf 3457353))) (node (node (node (lf 614411) (lf 3383707) (lf 614411) (lf 614411)) (node (lf 125355869642884) (lf 94562832252972) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040730831) (lf 136355548954736) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762366017710) (lf 909828290939273254) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1543675923) (lf 16644137080) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 15033172020) (lf 7449468971) (lf 7449468971)) (node (lf 14967038103) (lf 9150639020528540401750) (lf 14967038103) (lf 14967038103)) (lf 2040055)) (node (node (lf 1261025489527668744) (lf 1080947480969412632) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076653869361651826838) (lf 1144042956669141044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245099727) (lf 1044957168468213768) (lf 122610245099727) (lf 122610245099727)) (lf 3195163)) (node (node (lf 6375596055) (lf 8855392004271011168284) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 9371999934020294885434) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 720658408315027478) (lf 16040927463) (lf 16040927463)) (lf 3375445)))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 10625756950164884619280) (lf 126450682724392) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 99739700883462732043010058) (lf 131955086458956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080093924) (lf 828750302701420570) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7526974222789667537028) (lf 128649974317063) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1333091880732491784) (lf 117659287601196) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 101553901350691461298454544) (lf 1144037459110920264) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16174948529) (lf 936849889374634032) (lf 16174948529) (lf 16174948529))) (node (node (lf 46732801155093) (lf 1053962166686400523) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695639569) (lf 981896874993221684) (lf 62125695639569) (lf 62125695639569)) (node (lf 136353804877976) (lf 9150639026026098540640) (lf 136353804877976) (lf 136353804877976)) (lf 140203773386943)) (node (node (lf 50031738724379) (lf 774704900767809564) (lf 50031738724379) (lf 50031738724379)) (node (lf 483381) (lf 9150503894947532996662) (lf 483381) (lf 483381)) (node (lf 15101321425) (lf 6272586616372495335436) (lf 15101321425) (lf 15101321425)) (lf 3326251))) (node (node (node (lf 10000343173) (lf 3457387) (lf 10000343173) (lf 10000343173)) (node (lf 2886000675) (lf 15704342568) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478226456714) (lf 128657222615126) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130857656139946) (lf 828759099197227040) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695883) (lf 102263910105146) (lf 1695883) (lf 1695883)) (node (lf 8633913991695816810634) (lf 9150503889449974857772) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5839151123) (lf 8486511192379956658252) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 127557308973136) (lf 2023543) (lf 2023543))) (node (node (lf 954848893111279748) (lf 83566373699608) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12282388643) (lf 1008923970718318644) (lf 12282388643) (lf 12282388643)) (node (lf 122060489244874) (lf 7453115184498247565320) (lf 122060489244874) (lf 122060489244874)) (lf 3211529)) (node (node (lf 8043618172539944263818) (lf 1053928081825628188) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911309471) (lf 119859250413626) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772459235) (lf 999900281742016524) (lf 15772459235) (lf 15772459235)) (lf 3162431))) (node (node (node (lf 79791760605869319544422404) (lf 3252619) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 55528357437477) (lf 1080987063388209192) (lf 55528357437477) (lf 55528357437477)) (node (lf 13758972044) (lf 139653010145376) (lf 13758972044) (lf 13758972044)) (node (lf 132507192090855) (lf 101166076166180) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9731940489) (lf 14630871130) (lf 9731940489) (lf 9731940489)) (node (lf 792728653582860428) (lf 1080963973643681844) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531270608053633044) (lf 9150639019429028773972) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114783959) (lf 1071984268219891786) (lf 17114783959) (lf 17114783959))) (node (node (lf 819742003801809042) (lf 116558433779736) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 105015777091751) (lf 1117015860944044084) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451407) (lf 828759097586614280) (lf 69825364451407) (lf 69825364451407)) (lf 3326223)) (node (node (lf 87971467575436) (lf 126454307012636) (lf 87971467575436) (lf 87971467575436)) (node (lf 1859779) (lf 8043744288718243676218) (lf 1859779) (lf 1859779)) (node (lf 15571132642) (lf 101165002424340) (lf 15571132642) (lf 15571132642)) (lf 3293515))) (node (node (node (lf 1663115) (lf 3506559) (lf 1663115) (lf 1663115)) (node (lf 88858040197222780681601030) (lf 981879282806980652) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1827023) (lf 981896874993221704) (lf 1827023) (lf 1827023)) (node (lf 9372022478413690945710) (lf 1071957877524906022) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10134659219) (lf 117653516124167) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 16107044916) (lf 11879702699) (lf 11879702699)) (node (lf 14967038163) (lf 8412724223781565628506) (lf 14967038163) (lf 14967038163)) (lf 2039993)) (node (node (lf 10268893333) (lf 8855355973274968883224) (lf 10268893333) (lf 10268893333)) (node (lf 16644513974) (lf 8043618185729653817398) (lf 16644513974) (lf 16644513974)) (node (lf 140202699612319) (lf 6051198665889813790732) (lf 140202699612319) (lf 140202699612319)) (lf 3178785)) (node (node (lf 12819112095) (lf 8855446047466539712540) (lf 12819112095) (lf 12819112095)) (node (lf 15503909059) (lf 14362001480) (lf 15503909059) (lf 15503909059)) (node (lf 15638257831) (lf 1044926383081701398) (lf 15638257831) (lf 15638257831)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p37944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x169c25950658b12162c831c4cb0a891f1e40c87c68fc31f243f04f3f80823cfa0bdc03f02f51dd63a4886f0ee9418607b816b0291417e0e7821aa0bb098c781505b83fa031a0a8c151022119fe185867e8eb70e844e440b18eb602c2033c50f00cd41660788473018d415e078903988ea031a3b5cfdb010d05ee0bd80648ecb210c3b24759809602c4025875910be1dac81c8148a0ab1a0c24d50538bfe1022804d009043d3f167e280b09f4b0bcc7d2505181e23f1a3edc8710fb53f1e03e82ff018d10fe03f843e8eab012c058875510de1cf402e800704ed29c619480c68adb1c142b64a6b81623f1c0a5444380fe110a533ca6714d61954538504f8602031a826c40d093141260f880732091412e1a88790a09303ec1a88fe4a08f02e41995045805a021a820d0410161410e3f6849aa0831d643a0805c8ebf1d7c058503f8e0a0eea81ec04b02de052a81dc629084940e61a7828ca06f1d043f850358eaa02c213bc277050140be81780b090af21cc42b86aea0671a74199503180960a6401880588f4b1d043d24fd382de034c14d82ed0f21127e2c8849e9f5f02d406087050cb61a04199479180963f4c40c879104fe003c0038fae9fa7012c3a2876f1fa53f167e28282a05f1d6c3e2c8430f8940b634e832e9f6702c47d9821e9f77004c0588fbb0e611e7640c879ca05703142595029841613dc0b047cf90be1f3a813c273204b090c17150238d223c4a7edcfdb0161408602282db203f090c13647578eae02c280ec38b1f7b02c47de81a2a03706341c250198096032c041805b202f1d043a642a387160a8a80ac39f16a9404e25e854b0a5d40462a58d12a01f12ec26d500d80ea0a8a7fbcff7178d402e1cf8bc6a0133f243c150078e020e12802c7f50f921d4a3a8c79d10321d42801c0e305ba0caa4e7c39f139d4006360854d1f213f7e03c80e305ba3f7a7ffc30105191e5642887949ffb12ec7c647398e721ffa7fdc3011f393fe625a85949fef0e7c57e4ff590f22036439880c9fe7165425a86f090cb219c432475d8eba02c23fcc8730ff13fc636585530e150f5610283d490eb21dc43a8f809fdf11dc0634fed848209b23cbc86f0f2d3fae020806a8f1b217c3c64fe98f061d0642f87409fcf05bc10c4fe5809a02c47e3814e9fc707fc7f0c0ef0b4e08d20c5c03f03151d2e438874a9f433e841914fdf808a02723ccc8710f313f167e2878c9fab013c7ea4fdd83ce071c05880851fb71d5443787489fb300f401f81e09faf1d640584fd5847e0a027e9c059000a05227e8c04100d11e8e3a588710f453f3e03f8fcd88e2031a7e5cfc701611ea63d480b09f93217c3b54fc78ed63f1642f87588f531d6c79881488e671ccc3d4476790de1d9a7e1c16900c93eae026803101a605bc7cfc05901623e7c39e477b90861dea79acf3506411e267d587889f8307bc0a44fbf90de1e223bbc8710eed3ef63bb8fbb90e21d5a7dcc77f04353ede06c8fb5843202c47d9cf9f0efd06fe03d81be9f6302d4195476d8eda210c3c74faf829201647d6c7671f5721bc39e476190e21d82792c07f1e493ea639987909f4f21e441dc873107509de3c880b10e661d72137c26f003209da0e0c07b03813e9611f827e8383041c0e04fa386423e8605887a11f3f21bc3aa4f9d84820a327cdc30d1f330904147484f90fa1a1c39bc737109d1cd639a88650de53e5e00d802704d93e5624284589df701ec0e043cf8d823bea1e6c3cf01820f327c9c0c307a13e462498f4a9f1f092c12686bc9f1b13747c5c7ff0de21ce639c886a8e771cec43a4f89842a16527c3c15906e93e1604884609f071b0c3764f818d821c2a7bfc8630f5b21cc3d6473b8e76218437846cf8d9e13a27bec20d07a203142c54f7b8d821bc27bccf2900513dde02282709eeb1b3438547b790ee1eda7b9c5930ff221cc40f4f7184223dbe09881dc9edb12f42974f6b897613727b4c14706a93d9e13d835290b3216435747fb90ce1fea3b9c7390ee53d963fb880b90ee202a7b1c0ed06553d8639a87b906a9200e43b88029ebf0e5c1cc834305791ebe43387ae9ebb024411481de9eb7094418582bc9eb31b4c7abc14709d53d5618482ba9ea70c1c15e4f51886211627a7c7070d0a3d3643a887710913d2e3768f498b2612d64328867104112ae25580b909693d1e25c84da9e8b0914121839a9e870e5c1cd807d04860c2415e4f418a0a13fc0884f3f81d2019279ec103026d3c3e1ed8f0e9e7701fc23c83db08853ce609b802304e53cde395872d0c453cd63c4886f0f411efe43787be9e67101437184028317039c0c580669e63210c3b64f2f880a3cb62f885fb0d793cae05f80289e53091412386bc9e4f11e42014f2588f6110a791c701032e148a790c483018d3c7e08284d49e3b039c0ca8066902b063c291423790de2052118c237016a08c278dc5a11e3311d42594f17818208ca78ac0e900d13c4e07683329e230c1433e4f0f80fe11e421d4587840208b22c1c5870186160a786c47309653c2e07580689e1311cc2014f0784920aea782c4190c613c0e37785d71e03218c415c87310553bfe20c85329dfb041408781dc9df71bbc38488611df321dc43a4ef78d8a1bc277ac10f03793bce36386f09de3131c26480289ddf092418382949ddb152c775c4bd0a593ba624684931981) (ReplayFast.packedGroup 6 0x1f418480c6a32718fc79d519181ee03ec6bd518f821a3bea535c04d14d546362e3918b8dca1af28c4c0b9016e1c7c33d518781260b8a3d1c7a30645461606280b923070a3c00c8068a30313ec8bfc203020e059a8bec4f322f711fc204515b88f2456a7e5c1e91f9605328bcc20507220c241e5517787223d528bac62f22e70eb41508394866b204c43f88111072192c31686a30e0d0cb619a80b7065945c604d81e2a2df08442ca516d8b5e175a8b5c4b909b9459625c9164a2d3154c7f8859522cf209443f51659fe213748b1c7fb10f504fe2658540827304fc00b8138a2c3192c384515f86120f4a8aec0e50961456e1ed8404a2b317548abc827107945563f48452a2a715342ca50d5886243528a8c7f91056175435484da8a6b157429a514f898a13928a6c09b229706cc0f051498dce0dca89cd1390c61451e2a98594a28b1fec26d51438d6e177a8a0c5491f0144fe159839a8c63192c318513d8b7e18f289dc4310a7d44e641987e2a26f1fe42a99135903e164a899c1b30a8144c62a68530a25f21ac378512d86120f42895c8630de144a609a84e4a24f170c892c5c10051448e2428592a243137408981e308c208442428596a23f131429f4a71864e29c288ec2290446031a88dc2b30c7d44660c981dca22f16fc2f0511585660e52889c7e91021444612182bca21f01dc0389104a21b01dc03a90fca21718cc884c6ed220f219441e5105891e1142881d0132203203c87fc8650de143f62d88632a1f712ec29943d586120e441ea50f98dbe1c8287bc07901c2031a87ac01704d9426610c909901050eee1c583baa1e7011c1395039840203bc81c50f1806a013406690ed10aa43be3b38748a1db073404150eb8b8a18f2874c2ef0eba1f1c1da50e7819e112c01c8086a1cb033c22580390ed5438e1819032a1c300f404f50df8aee4376265853ea1b7080c08381ba8a7314e477a50d98106426410d42758d7a3ca401485c104e9435e0fa835102914356265856f0a7d434e27b81668ea30bcc11f8750a1a3034401c844d010d06fe0dd81bf021e14fa865c1d9219541ae2e6906aa19f180430386bca19b0f7c1ee86bca03b01d417a901c8f131e2414050cb8b5608c2864c5ab0d3e0ccc19a80c5013612c2863c4730809431641a880f0a593d8e1818f62a18712ec29650c19e8a09ca7d8c0c11f6142fe11d90310f1209fa819c0f1206542f634d8332a177119c3ec50b98412031a85bc303065542d6016840d089a016c80b8084a167005c0324fb98ece3ee2858c5bf0bbd42be1828691065d42b63968332a1570bdc7eb50a987a2429e1e990a5867a0e6a790c20d1e41428e33e867b21431714321509f8cc2031a84ec161004a100a84dc21b010a42663a58780a11f120c8474f2186223c8284bc5bf0c8542563b1874ca12740dc24c509188fe100a847c71f20f9423601680cb0ea1422e340861ca113113404250879e5209ca842c4730959420e2a2858ca10313cc201507f8fb23ee2821c7d9208541f6188867ca0f73d1413650798efe087283bc387034541867948274a09b1d0402e504981fe057a822c71f06220f4a81ec38707951d460418751054940ee0f987d8a06b01647d68fc0a0331bf41bf4fdd86221c5c1e94fd3807e01927e2c8250b253ebe07784ac9f5712ec1f384da9e7305bc7e043778e0218821b7c36f0d6a0dda43bc46f1f5d1dae038876a84ef013c13b4873809e3f12438c0cd1fb921be0f48faa854701d4151486781ae413224fc467093d0c96177832490bf01dc81d456d88de15b242ec2f92091216e038901890b3011c79c485583d24182428c1e92079211e0f48fd2908b01c4822405d8096017202cc04b00b1017e025805e80b7012c02d4061809601820d1c073034509fe027827e810f01c4043408980e20222152c0750549069603981a4835301cc0d4408380e2020a210c0770841069e03981a6850b013c1424281809e0a02141c04f0505053e026814e829701340a5414d809a05320a4c04d0291107e03b841e884701dc211408580e2021241fc48f089d0a9e03a82a6884b01dc212483590ce2162416c8671069201e43388068fab219c3ea47b990ce1ee2413c86710591f9643987e48ec7217c3b147d990de40d23e5c86f0fb11ed63e587b4904b209c4124813904e204a404c82710111ffe41387fe8fd7209c3f5483990a220fa41bc851106d1fa642887e88faf21443eb482f90a220ba3ddc8770f7520ce43b8838903721dc41947c98f92211a40cc7c910351fd63e487f48fa31f243e8473190321cc2421c8191089205e42188168f0b210c3c2401390e2004a3e6c8710f991abe42e86ae8f7b216c35747bb90aa1aba1d5c7bb07551cc63de83aa80271cc40094fa5809e3e927e0c0fb009a3f02836c1e720d941d606f803d00c9414e23990529eb701f47ad4f5380fa3d4a7aac07d1ea93cf60238f3ca0e703ac7864f1b81de3c6a21dc07f0875028603c80a0887b01fc21e444180fe1102161c07d05850aee03e82ba857b01f415e42bf80fa0afa783c07d1e0d0b0603e82c0813f01e404f409d80f2027277ac07b1de906f603d81bc837701ec0dd4f2787b63c9a838c0411e2941be0fe818102bd41b603980f9038a068a835c5cb005140be17780d906413f0e01e80df1f85156e2ae855b205e0eea834c68f20cf)) (q (ReplayFast.packedGroup 6 0x175a9a4c8270bad4d1e8808eec90a71fac429534586020a4a9a1c023002e09ca9a0c35b05214cfe1208290a34b1a2c8d286f2a67b1aec1ba533b9f5a016a99cc2c7205d4cde23e830b0c7219e2937c23f24dd4cd62bc813ea6670e7c4a65331808e04f2997cebb1d8e18a4744532d87e646b2653cca3194e19246564ca38ca2192c651532b81d20cca994c39b05ae3d0a993c18720e94c9611d82f904fd438606f90e0a6470ac41725321898a150298fc5c900514c1e3609306a63b0f64223841ea63717dc9404f5384923d4a98cc0e700d94c5e23d853b0b114c562e5842f0c7942b607690ad046919de10483d28ceb19d40628676a6270acc17053118d621adc7c78301051d4c3e03980fb03de3eea986c0e900d94c2e036806b01724c2600d8402a4c71b0c2d792630ddd4bc60e692f09d8b3b1443553078e761c1a84dc03521354b3611d92cca60b1c0431153038dfe0e12980d1a70dd94bfe2928584a5fb14ec0de52fb83d2036453552f984da178a97bc34f22f14bd60e69099819a42626d7c07100ee36ba979c4d50d793b1641285969d0f3b1475c86291d0d4bc61698082a5df1694256512f89d2202489752ed839a033404252eb8dce0de2974c12525cf1d8c3bc477580761dd284dc1cd21354aa601a80cd25514b9635b84e4a5c7469434252e186a2211a96fc2d3010d4b762de85dea5b721a437952d98ace20643b852d78b4a12ca96ac23b04fd4b4e32885e8a5a3035414d82ed0fb229ac39e800500b14b3e11f82769fab0bcc7ea50bf853242fa43ac8751ef54b3614b928ea59706cc94552c98dda1eec43052c78a464b1695b8520a58716f42f04d619ac23562960c68d0cf94afe3118621257b16f42f1487180e621c2825c2f9209539066be81e91af1381e703816f1c814aa60e692a8a5771bcc39c8f46a5731d9c0a452b78986139295ac6c10e0d4ace218863ca5630d4417c8fcaa55f026c23052ad832e08d28eac1ef23a94aae392858aa553021484ad09502494a9e019805b07ee1f3439f52a58b5e17520a0c14302823eea951c7cd07e937d60b58d469ba737d40b781711ba537d66eb816d1be94a86142876d029d4a7e34c84b29f8b3f14385529d8e0e3f167e2887e9ac30a5c6b0529b8366077294cc2d706554a5e02b8d4ca52b0a6c14c8e58a527047c8b5529180320a32947c2ed04ed4a36086810303b94a2e19e8396a513080c93dc4fb030e05823bac0d103e6072c29590890eea49ea943c23b05f60a02826d04d0fe14a163e787dca5073cac20252818902101293fc5ff1f3149f606180b9030608d293dc0f90396069293ccf8f051949de29581a8a07f07e417e903ea4eb01340fb875ca4e70f8c35e417982f20582938c53b1e1d49be1798284a4db07d40a7526b8852437a934c0df00d1499e02385e29377077c0f181011df518d623e863507c610f24c0c839102124d64dd8981126a047c4f94981823204844c049bb929e26ec08d8b30a4cb0a3c00f80c6a4c7218c41585d4a4c3130c92fc6e70d79497601f806a90030fb427087fd100220bc3da85d90d571aac1a6525b87da49662d885d4a4af132c92ad15b0a7d3dfe1f485d48d4f1a9c41785d70d461aac3d8c6ef1efe0d32353c7b110d20d3435386eea4a707fc8ca524f8a9a493c35486a524a318b47d38706a49f153419a92408f67098c1a687b10f6620bc3ff85d70d521372926c3ed22a1136635484d90bb1492e425868aa49310c422f524788561172922c5a508c1490e32591598b62456431652418a9a14b291fc6490b6e18b291ec09b05c5428603f807d214148ee18a8686a47309542eb5237904e213291ac27b1cf948ce3d6834ca463044c1a647898f120172917ce891b820b2c7514e098a963822916c2d31b6148ae247922988323ada913c48d0d09366e03f807b0a85365e9138d9b088e365a913c44908963842912c2f30fb138260a38e08a4473be438452218d5e487e3ff84daa43b01e400e801500f604ec0f0521b8dbe161290cc6470e1137566eb8dd5038e361a90bc079002a01f400f827305c9485603c807d05c5484e03c807b03c148461d783cea41f16c42eb520d883218b2905c4190a59482603f807b2405481e3698f68a40b10643195203898a1512900c07900fa0b928ffc015003e09b28fec02d00b117be2f786bca3f7005400f8272a3f301fc03d84cb0af2151a7b0cf6110f547de4358ef2a3eb12cc22e51f38a9a14ba8f8c07f00f6418a8f7c02d00b6405c42251ed80f201ec11381dea3d701e403d81dea3d3192c76251e7906a21ea455c3a7115547961838249051d478e7d68148a3c30c047cc51df849e094435e51dd8686476e35e8251073547662ce858aa3af03c425851d581f629aa8e9c13f0885474603b846b0fb1473e1028391037547363648708a39703b48e4c1ff018d471e07691c58402031a8e1c4810811470634e8473095d46fe12182baa37b370401a8de4a3770104032487590ea21828dcc5b11e0546de25d852ea36b176c8d9cf010ddd46c6266850307be1af28d7c4cb226546b62d885d8a3574654063807b073546a622484471b15468e8d18382a34f1a1c8d2c73710d1468e0ff91a29feb3fd429751a38e5608d28d0c0ef01c2363a8cfc52b083d1e7e3e4879ea33b011c09d519b8c160a528ccc0b70469465e0c681e0a32b) (q (ReplayFast.packedGroup 6 0x24ea9e0c4bb24814efe57a8af115ee2c0458191018976440492053bd80520d149ddc4cf0d793d9625d90fb1eca136a9dcc3ed276f454443153b58242047c49851018d8244029d9c3a713b94ec634f8460a75f0b6c762413f827e3cea9d6c3a713894e4606e9042a6e30a849b853898a9a21d29c0c9dd02424e2291ac5b120b9442e2ef8ec58d32118240ec80b10392fde00d827295d3202c87d413f827e3b1403f842d0852026c5fb910b03624e0457482a1082a4eb4173825504860b0c0148309061609ac805839f27221c8c39086e10dba0dfc30d8a2916fa48d45e25391979a2f249c88bc2a75b01fc216842901362fdc88581ad1f8e03c4230539d9f161382762c07f085a10a404d8bf7221606b40d88ec5273a090c014804722e24e9e2d592aea73b026c1738fc7094e1182885c1e103be1504269910b05ce090c0238028a2170bfc07682c31f8e0064110813a9d8b2ba45fb842d036214f48858ec5061245e416186e123bd442e04d8afd22164e74173510ba2161cba9cec2a100fe105412a8243005209ac5818aff15f24e4631885b11625442e17f82c30dee477a762c09b15fa442c76282e6a2171c8c150807f082a090c1618029061609ac87c910a9d8b1c8c17f82c32726477a5fbc09b085210b403f81b3055e45340ef8541020a1aec1cb802923962fae02382e695d310a4216807f17d62ba25facaf117db0e7c5dd4ae995d2026c0f081df0a8204143968bed00324e4409782c317e3030411a4bed805204ec110939c97d701fc216842915d2026c1508415036206b49ce82c300520bfc1738255008e09ac39292af094a12148b882110e524dc45f6839f17d62f345a08bca97d72fac5f88597096b12d43794beda55e12148b88211073e2fdc5f68bf50d823b14376539d848629c41734ae9813606cc0ef85410d764e749298396831b0f4c0c68374827f2ba409f537f8c964c1a651c2430bc504fe09f9379027e4db25a3c3ed1e8d26fe9bf89be93c3328c654413f8a82134c35d86b7096e04fc1cb83ad168e278439687270e564ddc1d389e713ca278c9d2c64b079d3e363628f8c93c30abc15093a5274e0e9c4f0841513b60eb44f389e313ae3fc47d38630a74f10b403f872307820e9c4f289e113ae271401486c506724e7c37889dd10c616c442b53a5875a1c9439483a713ca276c4f389d727471b0439dc73b1fe12d1e2a086bb072e0eb415784d30d6e04fc21682a1082a4e949d393a30e562bf45818aff0c62192c41c887d0e121b043658b46a74710b49d383ad27454eae43e8ff0a75320e443e8708a74f01fc20a872315fa00a49cf910b95f22c0457985b10d8a442a9d2c5410d760e5c1d6813f0e5a1c949d1d38716062bdc4da8af322ca073c8b4539f84d6178a574cae9273e4e329d0c8651ef54e7e214807f26f6129c0498460a73b024c9c8539b8ca247329cac1fb018d2ba65749242a72312a4230524395ee3f2e1d389da961f01347e54933823e04844994ae995d22c3c9c64b6990c63dea587c461085210b403f8b0f055e06e49bd802901e209ac1734b65a20e3e0a587cb0f270d2d062d893989627455c2eb4b0f88c210545878b1316820e9c4f289d113ba49345b1c8630de52d06391937716820e9c4f189e713ba0fb49214b41874e2742589c42900fe12a49bd4b0f87220e4c23084850a7a10a4150807f082a4dec07884a905ce09549c89395273616b435186bd162616dc2d88b0f16ce2da45b18b6b1f221b8c2a98b4096272d945898b7507da46d29cdd39b0c6620f443288270de6175c5b4539b96ee2d945ba93998d823c0a9cad3950b5a4e5e37b86bca72b2bf4319883d104e2bb457c83ed23594e463918afd27224e4e36f8518a7231af439085ad0c8e18cc41e883b104e212c2eb868516cd4e3e17f8332a71b4de49b6538b842a259a9c4cde11bae16446f1538795e24e161d389d4a4974934249924aa70701a40cd538184920c1c1615145a28a20f2574c429085a02640498ae8a6fb0e7c1d389ca95d34df45744e0d9c1a0d4473f537f874e273a9bec07f26f24dee15581b7018d4de61d3839f13914dde1d389e0a6eb0c2c33d4ae995d206e49b653738d821b1c5704ae980fe00a4157936c937f2ba41d189bea6e32c0457e8af916064dbe7bd85b1220e18ca9b6c9b507462b8a978c1fb0465436606690d8a1a7082c869501d83e2407296fc0d925e1426e066909aa5a71b2496943bb85ea0eea01bc03725bd493e325924ea4ef07cc93b508981a242228e0c0f12381472e18191caa3b308048ec502d81e240b2876c03521d914d625e8534a16b034485a42a385ea0a8a24fc0db093d0c9606c832490bf11b442f456d83f215b242dc02d10b54d061259340a63b119498e5319832a4c6298bc207262d4dae10392fca5db00d49765023860a408a0bcc1fd02f14a260839288a3370c3c8cd5045841a411242ac04d10a921160658844a62317cc9885269807a49a229cc2070a713d6e31b8f5a9e0f0c1c783535ba6b64d940505369a29e10fa9b3c43f087a009c1f0913305814d9600c801b26c70af4062843ca6c306cc2a1535f83664d762a086bb07354d6e05b80b9057a009c21e535989060c2c0635357891e164a9aac39f11794d4e1d288a6923301dc48c8eed123d4d4694987391ded4d3e0d99320a69b0cf41b8534b84c6) (ReplayFast.packedGroup 6 0x2bec8849362a78b1b8c35e4a5d84ba2972154c2a9027e4d3c9b382a9027e4d3ca3742a9855204fc9a793e48553513c09f8725098a15040db934f05524f14a4a54a9867a0ef41ca549588521c9403f8b0315f229c42d886c1292a0b829e2d3c50d824ecc2d883a720ba268aa53c47d0d41529626294a3808e1392a50c54d101e21ec89893dfa7be3e02a4fc65526c63e9c8e6549d867a1b6c35e5469a8d20af2a4dcb2d16762cbc599854d29253d267a48f7aa9330cf41ce5497a3664962a4ac2551e05524e9b18fa7291120c64189258a43f0fb492d8831a43e20c2a48d36728dd523e1328263140d51bea3789b4a6cf0e9c9b34ecd89163b32a46c11f09b9522e56183a5169d2b4e5bb83a515a5522632a86c90e0d2d965b29362827f04fc79d548786724b22a42c3f322a1520e1d28aaca9030e945515473874a2a829d5cb0326df0e9455751458db21af2853c11b12a92d0619b839a966306f4853839894f74b346c049f984c6284a4f9c5530e0d04fe392813e936f206c43049b38b5e1b0c781413f827e45144d9947f270d26ce3968729082a451453d89b7027e30bc4d9935f054230ac619936f186926ce4fd89b313e627e41328b40936f2cd44db8b3b16622cbc0d991af26be150459582a10d7643f41cb8839075a4eaa53dc3a7027e29ec8a2d481027e4514a3f947326cd202640486cb0972154c2745481827e4514a3f9473136951fe0d985410d6e1aec7a185e2a8fb1ae47a1547b867a51d63728374a8db14f435e540381da0cac060822ca28b451409f872926e32ab41d28b00a28b04fc9b8947726e251cc8a2945b085204fc20a946b26ce06cc9af8541054212dc35d90fd072e20f418487fb057a0064a00925328060772a35c3a515494dc6a3984150dd626d49b8935ea80302440ef940103c15196a328b0296b319545ac5145827e45149af9473136a4d9e1d289b0a4e70f849395365804e006ca3653638b6e1954316418da6c64d949ad8f5300fe4d9c0d991af03be031406184331e5615040f08f5f049e1acc09d81790319451609f914528d651d4a3cc3a5153951d609f936326ca4d6c4db81b303be07840c7813aa8d70e9c09f914514f70ea453d5145a8e604fc9b1946b26b60a8420a914528ea51de1d28aa8a8eb0e9454d8aa528ea26c28a2c9b5235e4512a3ac3f321fa06cc0f0883d0a82044c3fd84b709bd51ce09f9471874e51be1d48a74a6c7008c0129362a8d74d94a35802728db0f8c97c546b887a3caca34c2511945519e022809e827f04fca2754658caa2beaa31c6c5188951868a88b68a8bf16f430885e0a8bb16f430885dea8b7134c0dc8540a8b3098c8b6545781020b9aa2ac2631345514e1f98f46a8a30cf48c6514595de2be45798afd07e643f425c9144a89f0f6c23c843c94431aec1cb46bf943e28945108655239904fe09f935f0d7e3ceaa26c72d0a31429e0de90a6a89706742985449867a0efc1ca538187364bc61ca820503791afe09f86bf00fe10b4214935d037206dc538944904d20b8235fc6bf270d461e1bf819a8d7f01fc09f842926ba06dc396944b037214f4394842d14e2461ca2482e105c602dc12282552662115c9788395077a0dfc79486bf26ee3f2c1d3938123722792a25c07f027e10b4214935d0e4a4ddc0db81b90a7a1ca45818a7128920b841228395075a3ca458083cf0caa2bec3718518a89329c4014944781320b8a8c3ca71230e031a459d41911655116a2092aea8871b7c35e544188e212ca154c2a91e7550fe0968028a87b1574296543b888611c4230543984c628ba9c5d38b13b950ce09b84e499cb030c1e9470f88fa1c3c939844297d7154c67242a980fe131421684290a822fac04d81b1035a44a41548028a6db50cc5764beba6da13142a08beb26f14db6262854117d64db2a1ac513286950de41e882724b150d60808136a8670e7c5db543189664aba154c24305520b9c06380f1255d50be249859697d710a4216807f17d54dee95f85e497d706e415784c526f600a4049846109ca03c45f5542d8dd61cba5e4c39f179150ae17f82c2a7df030406193eea8530c2410283d0a84f203489a5425844e508e012801b0275508625d941f81365032a04cb7916c22dc458c8649247e50249e9541d873e2f02a0dc39f179550661cf8bcca82f0e7c5df54158e4630caa09c339069950462d292aea81f13340144ffd823e3ff2a06d1210de5502e31085dea81320cc424540787261af2a02c221018d500e08984dca803089409d53ff8d461bb29fec3e308854fce1e093f2a243218c43587f9104a44829fdc0ef03bd4fe69e0854d10ff204c43f8706a7ef06ac06353f58b6e1b0c96453f38dc21c829f8c3e30bbd4fbe161802708854f3e59693cf16694f969f28b00a7db4f449d0d3a110f54fae101810703794fa612a85e28d5b1ab426e53e781de12ca9f2c3a713c9379e6f38afea7c70e9c4fb53cfa79e2cea9f0d3c516054f7e1d6819d072d4f7630992dca7b706741d6883527b30cdc1cb53d790764f564258684a7a7124c34253d18d92194438353cf966e493c59753cd8b624d2a9e5d16d0d0e0a5c2f553c981e20cca9e3c3bf06e54dde9bb8afc93b30e9c4ec4de7874e278a6f0cde70d0637829e2c3a713cd3a8674f8e3f0b223a82652c64b0caa32929e1c64b0caa345a49dc121023e)))) (q (q (ReplayFast.packedGroup 6 0x14625a7c41915e92d16247849316092b165bb854d169d0b56562872305a91c3e809854b284d160620c848b10390b5656282d5098a4d3c2bc8b1485ab2b14392858119461c3c5a28b0115fe2b543638af50dda218c4348afd0fca1cdc577848f08321a2c22882d514e92d165a58b2116b62a045af8b5d15b62c3420c86c7091a54743764b438b6e19243174b258d8e1b1456b470f958a1c9459294bb0e1d2c9622c845f01223c32387c5e30e1e130c56286df29ba44a4136481d8b2620742984adf968a2d444a98e0915bd1c3e3878b15a98e1392387cac519461adc35d94fd2a1a178c963870f1e852b16a7b8ac49613106476c4ac58b02542c285872929da545c59194e109562b1458a8b431dc2124c5844b23aa022d542a58b48958b12aca8b86130e0219d459294090cea2c8c5bb8ac516da19447604b25968a2c945a88b7316f22dbc2a594f096872c8c5a78b43158a152c7704b15968a2c945a88b79162a15742458ee0a8132c242498ee316aa2ca420c94089dc7192c77195018aa6153459e4b09960a2c2494e8b0aa9db53b409a86fb2a02177aa8ec8630fca469416a8450a5c71234971550baa16130c27281350a1a4d6ca8e92f906865486261951f89f21af2a8ec4c329df139409a94eeaa371ae41a192f8aa332c7c2a58b1caa2f2d2c59f8b2116b62d845ae94db8832536aa8ad3a51605544ea5a83972a2307fc0ee550f85fe038c197550baa161cbaa86c6b70d76131c2f18f4303ae50eaa85c52128ba04c4a84c4e5098e101aa83c80d15fa2bbc77f8af4aa070e5c1cc807d104553ee03d807d07314d6e05980bb046a47aa915c823005247760d794b6a247533c0d794cf29fe06ac0b0486d81721612411c343068a00a2388c5c304a516064118581098a48249a781b30afe13942a2812d026204d48ee87190e211ed636386c5170d1c467af8399016e4d6c11a81de8b0352044118725194621b438887b50a1a142c2c0843f09560e0491547b590461c8c38888231946520439291228e2321b441187110e461c64a7d84e52252044c3da95018b8253bc03c943a8f6b1af42f183370f6921b641194810e4a21b4a80850b2a055406411872510da54042728131194652041c084ab1e7648ae1d2947715422a6c9158aaaa247448ca41486daa021394098811310461c8c29086df29ba5414a5b83370d72178c3dac255069a1ed443686f3290554160eb8f3b08bd540641187232a01540e1d2947715422a6c555929d153d5406a41882319461c94261950122465202a5ac1dd03c2038411a5123a96a1b1c89154b597122e0c5c38b9317224a76247929ca2470e94a3b94b522462a8294ec4192539540641184c30d761adc65185e30e463d0c3878520a87750ec22f470f898e1c94387844308b2117ca7cc0e509651c3e09884c322fe1c8c35b85e301721c3c7e894f908bd328e19e83c10dc2533c1ca81ab2a020af465191deaa030f0419e839529fe031418593f309ee1612a7dc4c329f52e8636286c7174147760d9842d0e22477401454ff867a0f0437094bf06f153ee35d839529f60e5aa7ec6bb0d6e178c38c8f43072a53ee1039469018a16127adc33d27e60f0437083951eb61af2651c6bb0d6e0f0465183948e1f04c427286b70bc6131c387844322fe02e42388fd108c253e60ea91869047208ca7bc4c5036615149a7847b09ca04d490494e50b1613d4a6e94b70d724be2a71c64b256953862858582a9bb0d0c2e186bca9971064927482390464dba94ec54b284e3bb264bc48f0916325a654c6cb25392b16247848b19512b0e2db865522ea4732411d47315865204a71854d158a0e94a3b882329b9448e20c8a9a90471164891848510461cdc55594b98c961a12891d12308b12b1639494829587538ca4094b90d82532ca7b83a515862b1455c864b29c153de1d294dd28ed3b662458ed8a9bb2a6c20c94dc9b7f3ae4759844b1b7d532ea7194812972116424294f32996537c1d28ac4a9bf1b0432594dea9e71b042a68f4aa97352e4a2e947729e651caa7ac553186d53ce2a683a515362a9ca78c419292552e622c845f0d32177c2f286b70d7252e47a154ef8d6e170ca1fc5c1287e1392a3ec5df28fa1792a76c4e50df6450a87fd0ff109953ae2ae92b4a34f469c7bd54e98ca21a12a73c4810805538e03f94e308f64c5c2c494e5818208347af54e3a69e3ceaa70c48f29bf4b8c37854dda49e2aaaa6dc4bd0aba0cd429654d98aba1c1aa6bcf2904d952ee35b94baa9ab0674299543d897a50f2387c33d27e611f438783e10885534e089821103b953460ce94cf867a0f041cb54cd867a0f041ca54cb874a2b0a403c807101d52ee27286b90b860f8ca5b84430202030c23894bb0379532679d813f269e4ddc154c72905513b361f48ecc97d715345f54a0d84ca098c50654c782621482a62c6e50b921af2a61c55d0a9a33baa60c54d15ed52fe7a98394a97b025c23054bb88c252e60eb84e4a96f0e6c1cb8309057952d63788863074a20345518aa11dda2a7a154c2a91e7552ce2458592a96339e414d8d68a95f0e9454c54ada91e3c0aa55c3a5154d282e1328a0aa92b0cf49304ceb8aba33aaa37d34316614d8e35c8394a213097c51242a9827e4d3c9f282a9221204fc9a7841528ba1c944ef8b6513cd44261d382a9082a1c9458186c128ba) (q (ReplayFast.packedGroup 6 0x1ee613a946b031a466419e935b06861c8c2c182752a7a2b7c3dc83ad1ebe02dc060823503be3ddc1be8ee28f732b7ca9e818d23320cf419b87292a5e3aa4a3b864b0e1a21ec3dc83a515162a7c4a486cd1ed126262a6855313113b8e754948f1cc13aa62a694f495bf54f49ad8723031a160c3948adf075a0e647af830b016e03142598ea915f92b7e391818d23322bf4a9e8345067a058c9ad872915be2bf42c180c1016a030c259867b1d532bfc57684931dc52b7e5918583156a2b7c1be8ea895bf0c441be91e915bd54f639193aaaa770774a5a80c103fe3d7a9d4d3a90db146668cc86f723b554de32a8aa6a3330634a8994b7004e008c27184d48db316c4317418d8e4606cc8cc818d0db246bc26585770a8a476c21e83450036545c2858511027506360d995390d661aec26284d3296e0e6ca9b80191ea6545c0c694bb0b162b7405c837b01420dd40bc81dea33306cc391953b0db247c48d784cb0af6151421691db067a208c04b8ab52a6646640ef51dba3b652daa9dc1b30e4654eca5d94270b1554ee0d98f270a8506360d9818d0a8554e60d991330a8a52eca04553783662b6aa9ac42d104554ce097809703c124fe12f893eaa630fb4807552f874a2aaaa96d2370d1554ae07381e2aa5316dc36886492a4f09ec2f55525aa462ebca5b839b072e0064011830923be0f1406384c52801548e2be84290a852b6e56d94b6aa3b11ec2c2551ba1f6541e4c0862caa0309d4a3554c7833a404a901c1b32405526e20c844ea8d751ac57c5489a95e2bb2a41d47315e951fea3b8afca8fb2a6c1d28aeea45752dc1cd8023245551a64058828a6df4334205522b804e13548ef483187e620c28fbc48d089d45568aa8810a2eb07740ef804302753b660138ed885ab02e42c5427585aa06cc13a86fb28f9457e24991a4a2071b148814b5f818612b216acb5f05a944de0858162a26b0c6c5195119899a510a7cac8071dd93e2e20a8f949ee70c6c51b48a98d0e212c45488488b0311ec21f42d585aa160268dc4cd0d79322618d91a496f7192c8d34b35833a47ca549c41508b122a641d8ef915850b5637d82d50e5247d459a42d585aa22a457742d591520b545494b75a26e3d1a549caf715ea2bc45498aec96df0f9c2458f73201d2d7e391827496bb123c2458c0a9683123c2458c88915309d439188a8962f12f42a58f5891532c5c45481b328f922a658b948104ea0e949b79477154222a454d8419249e1ca455548a991522cd259cc48f0d112cd6a78922b0bbd2cbe2a9948896430d7c1ca4b17a90209d430b8613074a4dbca3b8aab15322a9c32584930d923d3c2a4854d28fe2a82586c419247d2b761cd915f072d2b6e00c802316dd2b460cb9118959748cc43c481b90362122563c6491a352afe551831b14712a46425884910763be4383870d0d4645d213ac58104ea2a4255cc64b0d9a1c1a55ac3d31ebd2a460d9947f15221aec2a29365156711ec21e4a9187360e5c1849468951b0f9c7a347fd95323e44555473585422d022c0c275151a0b542c087350ffa2c9c58b8b3916a62a3c5ba47fd951a09d416a85810e6a2a4457a8aef15da12ec1f387fd201e10643ff91f715b92a4e25d83e709161ff480784190ff22b1489a4a91951a0b54578473596422c3456d8b5f165e1cd45a54a8d8b0209d40e18b5d15220e945468ac715a22afc55a8a8f89762aca3fec3e709161ff2546c3a5151a2ae45478ab10d8e0f9c24586f110c621ac3f287f9104a115427085930b2e00d408f81ed21312a361d28a9b151a1b1c37888630ff2403c1f38a98951b12ec5468a9315670f9c24584190ffb136c22787e90ff92a461d28acb15762acc5488ac10e6b0f9c3638f8b201d160613a948305aa1cd4a6794cd033a1c94a8d85490b022bdc57a84bb2a0e207c2c9881d968a2bfa2c0cb1b160e2cb459a8581165d1cd6a41833d04ea207457b8735164e2dec58b8b5316ea10641f3848b27824f3e889844e8e6b2bd439a880f16062bf457784192781207616a8b1b16762c1c5968b35165e10642a6848b279e526ca63881ca9075404a41551ba7e60c2ca34551783ba078407080a0a5d7056497554c7833a1844a63550d89763bfaa85c48f2971540613a9501299e06745ae83a528ee2a6c54c8aa108323d961f38f64a98f531c7a185e0a31716f48c5550184ea2d749b783a5290251dc54d8aa129fb106488051f3897647caa7bc54d154148ae2e185c124552d7616a9478880315e48d7427584ea2d74200933529e2531c83d85e2a9cb51e4578440184ea2d740d994f10802177c2f285c304d910060d994f103561c9431092bf04da53940138343078650ec0488401235553c600d8097287553b618d91a6a9cb407c13694e186860e521a9c3390d8e0d4a13ac2750e5d531e35c85c3296d2dbe09d951284eb09d4a3e8ec50d3201e404b845926ca2dbca8d839a84eb0b540d981ab04ea162498b847508b109d60d7807b027e117c22c80970d32177c2f286b70d721ac413a54bb81765392a13c47508521162a04c47b0b1547d603c807f016602fc8fa52f980f6540a76cc02309aa5372704c82307290ad612982b5018d328e03d80bb017a0f4ca814baf80f6007ca5b4b7981de3e125bbc6c10d8e1b0c5d74b7382c20dba5b7d469056a48aa5b6c0270036170497c4b5d85aa) (ReplayFast.packedGroup 6 0x3d0c2d88267067a51cc1d28f708d5f09648ed8f430b62099c19e833715e24eac53a8b2515ae12ec57988090d5d476e13386bb2a72099c41886bb0366151490486b52786513a8b4c64b09263d3a55ac50d26b60cf41a283430d764d3c0d98545080215eca9d8ab5026a02dc0148235085a02840ef51238dc62b4e35e89f98b8e4c7a3fec1b3072d09d62ae852e84cf3d7c13a947704cd09d61338f4304ea16c436094ac8e3b0e945034275a75627e4891850d0986099c38e8f43031a510c5698381074a2a2c1d285b1031a09d4363841b0de2218c41d91690e4a1ff28b4c5b10a4a149c31690fd1e76191c1508725265e17c430c512384ce1c747a185b1074a3dc49d594cf033a440c54f4f71953e12f420d8a8a95bf192c56f4b69897614be4318861101a3be49ef852e84cf2bf41338b690a1a1c747a1818d1ee2153489186e727423e041d6838523b9448e2a68ad51de621ac43288252942164c20a8419090a11645774f7184ce2da438e8f431ee22b4c9d54f719606130c29286df1ee2476a884cad50d8e44227b8c4c315aa2bb4363949707d21394a828aee96d33d0c4fc8b6915e220ac7acd25b15d9099e1338f4294e729f4539854b097a3bcc881886110d6067440188251eb216547b88946a2131c9457f8f9115d92ae696d85d68e770bbc06e8fa28e3b1c7439d86e71572130c8ed81b328e6130c37391db03662bd2569c50d15a52ae639d871d290645a40d984cb235e0e5ca5b85450af615dc1de8019004e10f4a0091aa8e77442455c94731e8606cc1cb83ad074a1b0439d8a9ea21353d455cd10922462bd40d98397075a2bcc55c8af08e3b52fc38194d30e3a2c4ca39471da9a61c74a6994bf0e0652eca3954d3a97e1c0ca698af5162706cc58991aea9a74424a5f870315ea52ee0c681b315ba52ec2a1813f0e5d52fe4fc94d329fe52fca3954ffa9a653d64fc871d8e3a51caa69c9f922462bd4a5fd34f03661004589512393f2442638e8af49eb70f0437091dc8e3b06cc38e4b138af62b7238ec397098a4d3ca9c871d23b52b4ea7f9123098613dc7ad49f99e8609645698b1313f23c02589c3a522123c02509ca25074a284a542c3390d9a20d2418c1b304b21aec19e83452a7244cc2a291f10aee15ec55a80b716262cd421e801b2a2e02840c781de8fef13342e393c484b3096413a8aa504ea09641d28af8859b401424c425984b21004a728f43059a52fc36f88310dbe2aa4550948709761fda418ca7f150a12ec41887f714e520c62d886c71de6218c42b8337072e0e540ce82a1106152fe1e08a75290f2aa45508a8b0b6212ec20d42cda9ca3d0c12c9487059951a63239468859b0e942008ad709761b7c57e82cd0fef533ca66819d054220c45b142cd95fa100456b84bb0dbe2b5436385b10dda46e443182cd10ae1fdc4185487874a3d0c1e08ad50d8e2bf4a40d1b904be2852a34c54921f14c3e3e58748a5b720bc96d4adf95be212c415883b241e0b3436c4f53a86e1b62780cf010de520c6406883b0a5e1b6420ec5490c8e1c8220dc6c7290d096612c8f5e856b06743798863101a2bcc8098af484b30ad4a728f430e4a09641e086e1224653fc0c491dc84cf29d457e8af3142a1b1412f91b884b309641d28a9f15521b14a34834b2371096653a88ad15fa2bfc5928af315ea12e42a5934723721bb420d841d059a099c12c82d110c621a4430880d10761cdc401852f0db21a2c275864f092e4c3a15ad4e51e8606cca6782b5074a2a7c5548a8b0d8a12e42d89486856b06cca678afd164a2bcc2d884b90dda20c44318aef10ae0cdc15a4f43831a4dc215ac1b32a462ebc8b48f4307360e5ca5b8f53078a0064128940105693c06780920ea8d31bc443187f922d6137425d8c36a7b30cc407180ed03bd46b6a3491aca78706cc26295250a8a44a4a9a522395920e945ab4849a4462122915c057053d47a605888170acd477619e94bf2699466636584bd0aba3fd43855169804647728b2c09703c53d7ea408af6966b06cc216953310452c4e11a9174831b0634a408b12958f4f0c5638d249627063457b4a0b84c6282a56dc3390da620d2544c9f9074a44224fcc9f915112ae68b494d322c92a4636c8fa70e191fde0ce93d8831b09d4a358729031a339a39ad4771509063639a85112a7a1cd40c68a9112922a845548a750b62142c54e811f15723dac54587f7067a202c59a8ada95233b8c0c687352a7a2b5c2a68b130b62192c55c83a515aa0cf45488ade957312ec26b854d0d9a2ae443c880d10ae47cc19b819d15b53b8e1d28afc9627142ca724adf8b621a1c16482d116261b6239ac735033a1ca40c6953d15be339ea978afe95bf3aa46738a9f15422b7c5544ce79d522b5c1d28af315fa2b7e36590130c9621fa56bc3a515e91ee62a6855319cd1cd6a8087b9031a2b5c391818d0f7254f439a87291dc60eb41cb83371d520e945458a9f15562a8455486cd15bd3b8e391818d0f7254f439a87292a5e51dc75485b10c961c3443c887b10761b64150839b066e0e945458a9f15421b3425e88348e6b1cd456bc33d0db61454915473596461ca439a83ad072e0cdc56b8af515fa2b5457f8af315bf16c455c84bd23cd1cd659187290e6a2bf256bc6cb0d9a2b5a39ac5b115ea2b5457f8af30d9a3dd432584bd10f220ec42b87350db1))) (q (ReplayFast.packedGroup 6 0xb6c4aa945d22b61cb435d809b169a45f429f4b4daada5062562cac50a9a19545a6556da8020e7c5dd8bb717822efc5e38a8f177155ae09681af022207740c19512aad31b94ab3d5590d795596017805aaaaf146427690dca03b03e480e4b559676403c5aa552faaae289a94ad52f1aa64a54729556386ea558608586bcaabf02dc05a83d089eb0b149d544ed89da13d2aaec51925d6148aaa2c523025255140ee81830221556e37393ba89eb13d47945537aa6e4c1aaacc33f2ab113f627e84f10d7954dea9b8aa8aa871a3489e552faa8654ba4aac9550c7d55661a0802897cb2d2c1cf8be4aaaf0ebc5145555861e0a3a968c04f25a12f5e5eb839f164d52b6a5694b4aaa72f2c1d78b94aaa3122c2cb554f8e5a148aaa6c55319d1552e62c865518ad5526a0d9547a60e51941cf8bc70caa2f12a32d46515f955160ea810703352fbe5f7839f16c1550e14e82971aad55062458412aa7f06b411081dcaa7b35b4751953b853639f2a9cc6e7099e0d0435e55359c8a35b47058eab1d464b8473e4f659eca2852a40c5bf2902177a4c5c98b18b954ce0f181e104423beaa40c68d29013e1e3738f86a8ef026c22e4bad82b20dba4c9c6bb06e126463648bac93175404a3b4989931226442ae898a931f264c2a5898eaa5f39bc94a8d5ea837506c58055258b7e178aa91c2270e5d54165dd83af17095406628854d18b95066a0c8b02a97f1b6ca5f41058206041435e5397821a4e5a5d1c6c1174553fe05c80c3046953d60cb81e2a9a7484457154bf86820dc2a5dc10503c150161129404a90316fca4085f70bbd52b610081dca90f077c0c781e0a903255415684810cf92dbe5db8bbf17722dbc5dd49558b7e25542ef535d8202077a4aad35d12aa4f74960d45d0e5d25562df864308fa25549605477984231446198b6f181925569ae866312a9500657b8aed15ea2bbc578854d16dd3466530827b1a314f7e1cf8bc1177e2eec8808bcca6bb16fc2ef85bf0c8611f4396935d0bee19f29ecc4d30a814d76396872b28ed3dc657a855d15e52dce1c28b729ed30c141994f65873e28a2565c39f069a0ce45be47ab8b7e0acc31f87ab03664d741cc83110e3e083485447ab8b7e0acc31f85df0d1a16fc159863f0bbe1eac3338aca964b124c64b8c7e95971c8c31047ab8f5616fc2ef89558df61cba3d5c5bf056618fc321847d164a10ec1f085df2802178c12a802512aa01fc20a86470e5652b4393833718a22b2c16e8305223a078c0ef8113033a3d942848b01069a1eac4058c7b0a6a310a7b2cc51233a31ec2878a731ee230cc7b28c9095972c944aa85bf0566190c31f847d0876178c1f085df28021caca5683370e4e1a3412a807f05c6023c2d48c7b0c8e2e5458086cd28ee031c0d5839903ba0eb40898acb0e112c962df82b30c8601fc31f809b273e48f421782e5060a1a54134833301da00a40d781de92ab16fc159863f0c8611f403f84150c8e10ec01283e10bc6177c12a940127be1c9c39694ad066e255418a82dd060a44740f181df0226067437988630f5a20341a68b250a124f647b4853515e53da65a484bd0a652c968ce93d90a1e43ec59585351869255615985bf0c7e190c23e843b07c2177ca0093df295a0cdc39687270bc6095403f864705c6023c2d486f310c621843d687b72902139428485130226075c1a68399164a0eb41e7895516923da457054818566521ca4054ad87360e540d58fdca90f1bcc43187f90f5a191ca43839903ba0eb408983cf069a30d45948fab1631521e37581ab28ee031aa40c6470566520406381ab07320eb41e78c52a9031baca3bc66b0c415006159833d299a51248c68395077a41f48d58691011e0b8a9efc5bf056618fc2ef868d0b7e0acc31f86eb0bbe50b433386208e371c6c35e53d998a63dec43487370d0e313a7b8ccbb14e6333a56fd13326c2134421e4ab58c963d3a133c18d0e5a099a294cf7122c1099ea3f8ab515be099c2d88aaf14ea1b042944adf84ce4eac56f83a515fd4f56371860e900f1b4c25e84190aba3d5c403852c8b03160415453c3972225ac0a38c3ea7432bb498fc5b11efd2ece36086c717654b6e2898384a4430a8491052c9836615128d6d1ad1dfd488620a8632a3bb02dc05a83d2a3b716c43165173883232ea7abc55d1ead44265bb86ec9feb0c0c1e94f71a2e61b627aec4bb097230da7abc4bd1ead20261f988089e8715bc8d74e27a00a1272400c11f1001334e41593d4956b2ad49b84ba38d961b345d14baf8fb61fba4c0c3bd077e260255ac72b031929ce365855d097a3fd43834981975e06340d98f5d018e10a42b8936090630f140d5839690130fb464146af897612f466942c9894e128406342678e4e063212cc9811dfd0636a808f5f031a51dc57e818d8d5e3d0c133833d031a202412c850d07020b241d28a8b0b621b1c294d05d140d0b261648a7516061b04a4042c994ea2bd419e8ad50b620cf419b86c71de6218c41d8857221216c42a485290a4e18b487e8647059243e41e1838f0e4a4f64713425984ce1abc4048f43067a09644189487153920c61d2825994ea099c357880904b23d0c19b8ad70b624eac3608af1097648841f68aec90132ad441846af9012099c19e8f4323b61abc5398b250b620cdc56b8af3097a4b22539ca7314fd1abe3578809a3b6) (q (ReplayFast.packedGroup 6 0x4429dfc415277d52063968519062608843d5953704d609a489282e300fa52042ef85c129a600a2a40c3130f5654dcaa4822104d609a489282e3055617748f294812a960f561ea83d303fe077aaa5c07d29de13341fe940503be0e4ca8f51258d36177c35c9124aa930c4c134826b0f5608841bf833d2036449417191e507224baa892d22d0d364ca42ef81af224954de189822129ef0b9c34d85e4a9df00a40d79502a9a71ae435b81af292704a40a98110a9030cf47c35401958a2d8a5b7d401073e2f045df854d16dd4d9617282e70bc60c9c2e185bf0585346e3738d1a82a304a40a84df5a90244f26e9c54d0a5d2f666e98d4d1bea350a189c72d06264eaa5b2c39f17b12d3e26384e4862751741894aaf8cbe18fa189caaf0442534c0c68b4f08be118403f936508e212a4a1d84c509ca44a409681310a4200a42e185df0bc6551434e868f05820c4c7944b4fa6e22abca69818d169e513ca49911e969f53bca3f83a515f62d3c5b254efa9ee54da5a7d47f28fa0e945a754d38b7e177c346915b2279529e3828e5ca7771b8c9dd543f83fe557c11a522d80f601f41cd4aaf955e4dc2742c12f0091395e742922d1cad45ce2c493171d8b08341cb4aafa75651748b9818d29262abc8ad943e955f45cc1108aaf1d8a529c22f9173031a534aa53d3650882110c25194a69d8b088476294eeaa8b556492f54efa9de4eaaaa1c4750b1553be30894ef22e60634a69818d2a921524a1f54efa2e60634a6993651566551428c501b83be406c0f05173a162550c308915a969b0e7c5de4aafa8ba53bc0c68aaf169a53bc0c6915b22e650fe86e8518a2e71524aa34b4da9de2d34a1f822122e63ec634f845c969b53bca2e943f2aae06347d8822128323dec43588250d36450cabc8211169a14fc2a493070b2a552aabcc18d2832077c0f181011df6524c29f53d983624f6292fc4cb24bd55de9ea8402aabb41942a15557a6ca10f2a1fc0c5287d5516265944f0a7d548617f83050c7d53be2df869b0bbd2d7e05a8b5ea9a755b49d554c184060582a1fc0b9065545ce9b28442a11300e484442c184860b0287ac6b90bbd3c8e101810702bd3a1e01190f499d333a48b98cf69967202c8984be7888217042f14bdd99c62f746934b5396a60e7c5f34be981ee052a5eecd351966333c5478d0e97a70c241614b558c520a92562c7f9158a0e7c5aa8b3b16320f9c5944ac597ba2fa45e98fab17b126461f0843a84432b144c882210d1a1cb4aab87ab012a517403c8f2304aa40841348ef109ca044c0eb839b07320cdc19e83ad0d7e31ec098838522fa4d3ca648c732a023a1a7b3c37506e208240b04ac58e5a0884a2e8f2304aa408456286bb066e13940eb89551ece5064272811328361bccaa388630f5a0d34a608af49ecf45f42a04f2380f2178c5adc6b729dd25562df8954958b2b141348045044201e45ad85df16e31adca1f4b5b84422b1413485dd008a548403c8b598a422b860988acb9de21392562d021008a09b42e185df0d1a18fc110804504da51742e19371008a09b4013825527563dec43187ad080e130c272811324c22b2c56a946529a5264639685df15c216fc0c6422196b6555c570872d28ba2b140ea85190a463c8c11089910bc61ae42e1815915b926465ad955715c22b14396851903aa08443d580950136517403c826905b617741cd83992aee1aec1d68b5918f63034040898b226615244c888790fca308462e8c3309160f9c22a4b5996b2303c43a854929924d84601854d18012d66379886b104a2d6462f955118452d66379886b104a21d41e7854929924d84aa595510a9a3052570c09500f2177c2f286b90b82170c16d839b035e00a2562cb5b2aae0254396945d24d201e456285e30d6e1ae42e085c32af24794570954500512b8629186b906fe55741c88ad0958b2d6caab87ab012a026c396945d24d201e412a826905b6177428c85232aee0dfcac1811303ae0e6c1cc8337075a1afc63d917d158926463858f7513212b16a64936113151afe3798b7710c621843d68ef90f6e0d3435f8ac515c23d9c5b84ac5879e21d42a494c926c22b145ac558389f6066aabbc33d281f556c373940f0d79555e396958303192d6e3968b5aa7bf0dc40c4837882b305647c3914924ab0c341474b6da81215125add58327be2db45ad945d24aa011413685c30bbe561c022826d014202e421e9556a4ab51745ad958327be178c9d586b724aa524e2a49548a7bf5624ac280452b062d6ca2e826d0b86177c9d593df082a55da9efd493277f4f7c9df5589ab0a01145b68b5b28ba028405c8404ab0b560cac295892ad953dea7b8aa2ab131794a2e95878d32456c22c558596b64eaaac1c5bf0bc6177c81095818d1a18fa5b6cb5b16d955fe2168458aafb10e489e4aaf955e0e845e65493aa0231cca498c6caaef1a6422c5573971215345c54b5b8e5a55cc5ad945d2aee177416e957ba18e4a04350557796b655cc2df85c328ba1794abb95798d360b82abbc2c3018a1012abac0292adf134c0d8956f15661512ab9c5e305b625545ad809b28ba513c202840708fe43745a6556f8a7e150421e81b11e552d6e396956f0b82178c16d8955013651741ed83dd0d7a2d3429f850322f52d665ac8b5a86270f3499f86e90626031cab8c57b035a1502ab7c5c10bc6) (ReplayFast.packedGroup 6 0x57762798f26a257454489555db8c4a10642208ec8abb30abc1cd52f989064be2a96d52d0bb5518621893609d8b0f9ca304e71890611ec8754e55840e3b126b0c6dd0cce183a6aace551ac2355272ace5505360a6472d4e559caa0a74738421d8b220872aebc04b01aa0bac05855d589e249e23d2d5b7053a1e9295ac54d25695746362854b1e954a161ec8421250a0fda050c03d014146ce8d9925aa8db12f49054e1fa8da0e6a557c5c5155d3686ae88e1f1b414cde3489336aba7197c87555d1839a36824c9c6b31325573e6378bc5075e2e3aae6c0cb00b9572e23984089b4b398c75182971cf936866d281c51b41387e0e58e1ea1ff43fc34555b7806256da3d3c21d0f0a1e9aae4c29b277d571e0118136ab8b00b404155c381f6052aae0c105026d56fe79490f2834b03ec0d255bda3be0aea0dfc205072206faaddc525037956e68ef8f548f4b1e941904fb385de3eca2f9c5f30d7956de14e8058ab6b0be43ec55b3805a016aad8c207037556be03a80731b3d40260f4900902911f463e88752ab5b03ac03649fd8082177c13949c7938e26a413d89fcab570924183828cab5303a41808332ab4f52d4ad2c1fd03b9530608394c0827700fc09d55a381ce08d2859c16502c602d485955a188f20f6c205559f860a411c7885311a62247842f1559d88de11a42c9559b88de1972accc04d009e0d5a383c4310a89194e32985570e0d565e07f8162ab2b0c3c149559384120592949c7f9252556462a58594ab1f119424d43e38d6e15042a283e31565479e8f3870aab1b192c669920ea46f1a1491b85d4ab17192ca4b91db088e1a122b1c56301611cee23381f90e75562621c853eab0f192c36085b71ef621a441b85e8ab0b03742338fa2aa6f16c441788392a6e175a9ebd3d70c59457622b915cab0715e486e5579aa06041c0144fbd80e600040028fbc9eeb20ac3fc85db0696137a7b0c6cd1ec23dd2abac2b7055606327e6c1fb00f603bc7e6505581ba4152820c04b20814dbe01780f9038a034c0d28ac500b50d9e9a0840b26de009c1b38290857f03e40f381a484a30afc15d82510c7955ce083936a90ab4bb48778854aadb16fc31f556b8b8a446a510c1b31441555e05887c5073e0ed2aa7c4150c79067e0cf9012aa9b191c9834fe981a608647f4805aaa9715345b455498d721ac41ba5547867a4452a9bc6d904aa547e15082e0a79716bc43c887b10fa20ac4168737279553d697285e2a9a7446c1599362a9871a5417354818c16555296fc03525bd0eee0f883ba82d705aca4054938136117a01bc0cf006d43b606690ec82f303fc0bc4141809a050243bc2fd10ed4ac602792b08f5301343d450e983d643a2864c0e5219152060f48be8a8031034019805aa77f1e3c3a18059000e0a028eac07323a94ec641585daa6cb0aac1cc52f9860a471a919c54d1ee919ee05b80b90cf5406e06080c30cf53f8e03c807f08bd38368ad90c708b136fe0ad8374994701ec03e80bb017a42a497c40a181be02825bbc5c10bbd2dc635c86b106e52b163bb873e87ab182435e43138976137a110c823158904fe1898221027e0f545bb936504d209ac22f807f16e2442a5bbc461094a117c3d594c922164c5c35c81df290e3f8c1cb43d5a8ba0f52570c4c509923bea1eac72d04420c4c09f8ae107aa4d94134826b0d7e2ddc77884e5025a04c401485c10bbe1a6c17191e5194644b40ff820503bd328e29084fb06dd2dde189822107aa4d94134813f0d7e09ac77884e5025a04c401483470a421704a8f4ae1870a04c4a7a83848d7f484c098935a87ab1cb409f83130d7e0f5419e922d0f6217942ef826b0b822b16778956b00511ec62e182690bc10f5635f83130f5608842f28ac50bbe09ac13482e30b82328ca7782ab07a91afe09f83130e5a088434d82e305ce01f4157826b0bba2b8435f833d24c2148235fc221062604fc34d82e305560f54173826b0f5601f48f282af15c20e1412a868d0e5a53bc7788b4f022614848ad92c909f245f427d90cd066e1ec435f95011b7e308235fc6bf20361c1470695728f6331ec5818b770f61406e5bb86ef260e218c9199464827f517409f4bf1816e2fc26fac1fb1df504fe09f954e82a7078c0ef8101233904fe110831302a604fc9b2901b04d209ac6fa82e300fa0b0c062845f08c21a642ef85c127fa00a4892c1b1025207826fac2212762054e39685190e5a054c6fa912522fa495a946c3411df537d6189915b1be946c6a61954d1a0544964c58bdc958b09a4135912482a751340a9813f06260884562826b04d246c494682e300fa0b0c062845f08c21a642ef86b70d7217049fe80290362524a946c15304424ec28d8c221203716fc8854b6f8946491a562c31304424d9209fc72d0a3208841898ac50f561cb422f84610bbe04fc34f86b90b823c9498b82e31626406c8f28f86958b1a649574153a89a1cb411083132902054c858936504d209ac2ef85c1158a47c4aba4ac596de50020a9c313044252049b2826904d61a6c0a9872d05c60b0c18480c123ca01f49468bad158a132c8ad90630a7e06c41a391b100512b1637988632ada2b12946c37f20364bac1a08efb24ae1524aa3941882a70c4c110948126ca1a6c171807d04d209ac156872d0d1a44f49df913d2afa10dc2658029280a06c40948153251a))))) (q (q (q (ReplayFast.packedGroup 6 0x361285fc0b50182460a1b3c1e5018234e46c996911f320a3c8f282931afe291c6c1834f053a59646ca807505ee36146bc8d8706be40cc1b38d8f1afa42fc06b81fb23221ea2b37c0c12c7359bc1474a479afe0a7442ecd93215e3612029c85d00a635f242ec0c302d2364c0b78d791b0e1c0427d8403169e147a029c7c51b26012c06081fd03f608040ff8d791af636446c480531b025a5c42e80d501ae5a3c6c2485d85fa1c1403981e501861d7c42e87c909ce196c43bc5e708111f16237846d2c72364202ac8771b09014e0b78d7d03fe36241008d910e0a013405a80c10f8a035402a8d8506661c940298a468f8b07fc6c482fd04023644382846f03f635ec03981e5018202c43af87c50f925a5c32d85e7052647941a783bb1b055a5e06180b501821a047898d850d06419c6c75695869e0304b49c2932d2317fc6c943679b2603041b3834f0bfe0a4ab47d0331b1d0d9e6c98d3901a6362406180c12d1a35fc14e8d851b0e42bc6ca82fd0bfe0a3c8f283671b06139c28180751b2211bc58750af816a17e485791e505c95a366c980c124fd5a2e79c8d7aad1356dc6bf5687ab5601d46c1475985ae0cba07dc0fb00e607940608758ad0b52dc0325683acde139c01396818902102a437c2f71b2a0bac6c2966f10dd59fe1048166a09f0bbc17e8d851b2a03c423b904eacfb0664032567b851a008c0b1505b81da416ab3cc46507b21082b3bc19500d958f61838d8300ea0c046c2830f1b2a013417480c50182037423486830ebe1d5c3e487770cb2196c31487030e0a36346c8858d0a4a14ec6bd9191071606a2007c1f5009a0d449508fd71fca1e340078284a543002c00692a0a51f01d411f92cd251e35fc14d963ca7231a0c9c856759b2a11bcb1bc4f31b215586084956090df03240748d3901e2363c0768d7d10de360405b828f019203a469c80f11b1e03b46be886f1b02092c1268027017258c420550bf88ca119c6c68d910a065682437c07502de07a41798299217e21bc825834f08ce11a46c496371b2159ce0b4816f207b057c6bc500d85d60b1c81e900cace35914777966f8bf2364a841c20d0e3e18e4841566d8dca0da430286bcacd7003c140560fac1e3612b34c5ff230a1012b33c6911b25599607480c6acc70e1c0e181baacc307ac17787d8acbf01d417a8fd6a0a30bb41798d8520a2360ab2ec4770e3e16642c5565ba34211942348d8d1b2a58ecad056598532361c1b28d80acaf00cc6c5565583ca07a40f38d791af6061c27b810702c1583eb078d86aca7082c0b04a7ba2fa179c2ff8a7aaca352dc035564f858e360ab26c30303fe42b2b25d30d1b09017606b805cac930b1c14b8322ac8f0d946c3479f9f3a35fa152c2f7054a1e7c32c564586be361a32bc3d91b150cc61c6870301720c2416b93290662189433686810cae3652967c075259d590e1a796419b0658fe8bc8d7a8beb17d46c354b78332361a7d0c53b1e753d56176804f04ee1d747d08239047e210c1628d830cb245dc7aa8625071a52dab1ecfd11a711e26001800d0f1158ee2fb8d92a3b31c7c8ec5639abba3632a89c29d1afd41be0c48d868aeb0794b1c8d7d20de0604084810702ca35ec0f981f11b2236248d180b723ba0f2c2ba9513046158e60f38d7b03123c8ab1bd0451b2940be03681851b0d1e9e81781eb0f4d17d60cc8fea8bdf17d42f75635811e078a6ead33307422b8a6d0cda11ba958ce5c683af178558c627c84ef0d79140e27f85031f1d554eaa98c7a97573bcc5d5562f97160ebc5e04fe781a63f9a4c3c93b130d58b6aac9148ac5712f4a835333874a0e7c54a4e07a66625626b2ce071ac9563e8d48dea9bdb563c6f6844b1b1d563e22684471b19413606b904d2b1d58a60b7814cac4f1204a40860b004e102ab12c01b0809588e23787d8a3df032c8f75621808604f23f7c4472b1e18a43f787db0841563e223958ea14f0e148a449f59cc639f414c8d6c937b0e6c1028394926f24dc4fa811f137924ee49d90a71385586eb0d8940ac3f1af41c68642ac3b0954989561b947208544d156198b1255740635617833256b2b0ac10d0375584e50a948f147558461bd836eac1f03a40cc806cac1b130c9e2560b817a02cc03c807d06660b8ab04c48f0b2d581e393935aaa0f1064a83852caabb02fc05d807f00f65572b02d21504d9428e8518640a93301f403d83c12931429603e807b2149580e03f807d0c8558062658546a9db192ca7655ffa2b6431c22e55fd804e00941a355fb8d8a525aad8c02509a21514ad8853eabf326d49a589a2abef0b64181839b040a031aafad5f3055e3822af9c0290372540aaf8c42d08bd57be2df802505660d1488d9097073611f40dc843aabdb01f403f9096a90f0acc989940785ca038c04f53fd8b8609a42f1510b81364abca4984710b4a521ca1d93fd169e131c5bb910b02621bec31084b30a4203bc07886e303be501c1715487a55e026c9a781b303be521caf5c2011fc141f61f9925896af0c4431f4ac988fa41f2540c0e72375297607b81f70295287650e8b5704be2a02506ca0d14ba2b22af4c2ed050126663a592ec931f035ca0049899312263c4cc55e78dca0de29eac62327a957962e2863eaa4f1b44a9353f1a7e210f2af1ce7d1c160d4475555e18b8a199c31f55df811e0b9aa9bc3152a6d) (ReplayFast.packedGroup 6 0x9400e801710463f0417d8d950046014c31b8fad1b221c7c26793bd0a0e044238fc71f2106134c2c64fad9b020bcc6c182fb1b2a18e46c6862505f236247f783911af60e1c7d68d8f015e03d429592770efa1f848d484229fdf360402982e905f236241798d8305f636540128023058618dc1e5912d0682556c33396809f83360417d84811b293eb617d8d9500a611dc8284f1583f215d41b08d88849b3c54125824d2c613c5601384068f8711a42368d8f1b1a01fc82c43b98e0635f40f4834f019202cc6c2830f00a601440b780f31b0e0d7c6c4904f0772364c3e185f90e823e64b444b5583ea1d0402682392cbe360c39e800b0fb20be46c0860b23c929ee0fa804d047205bc3b7873d0e821d9cb14814909ce002c2b796271b291dbe11c8696800b07d402682390006001401881491afe3f248f0860b1b2a15be23482fd1fad0d766c481f903d636446be80ed1b1207d46bc81f11af6041c0f58d7d00a615d40c0835d02c208d41ca856f1df517d61828fee864b060c7f0415785ee2d52054c0550036364c785801b1e2a36141ed8d8d00ee363c23293191afa0364b2a8a7b0bea35fa02ac47f2101014e0f280551b020c946c7823900a61dbc69c93191afa02a46c8820b041a081c6bc8d891af6464417c835100e6055c3d484872011055e0548d910ede34e406180b502d2019400d908081531dbc69c83251b1e08e402a8d8103ca030c05a846702ae05a48dd80651afe006c20285e701524b34b2541578ede34e405a8157205e35e20abc3251b1e119c3b78d39263235f411c80551b02030c7d682051b120be41a881570bce10248ad84e71b1a01dc5874fad8ede34e402a8d811f5a0bb4b074fad9af60c946c784670ede34e411c80c3016a475427384031b0e006cb3e476f80a60c946c78755881a362a1bbd31b1b25014e1928d8f00a609e62328d8d08ce57746c8405380a634e4a5b80530edd055e02a8d81064a363c11c82f9001e139c8c140a9864a363c11c80551b02030c03b8073015236346bd83db040608146bc8d89001e139c201405384f235f41928d8f047201546c0805300e6000c0058d7b040608146bc8d8902de4cec86b40539b2609e46be83251b1e08e402a8d8100a636542fb8d8b02ae0be417982ed1b12360c6c2820d217e4cdc6c894011bda1644849415780a636542fb83251b1e08e40ab80551b0207943aa829b1b0a361c348837680a70c946c7823900aa360402781e500a60bec63fcfd70e821a5ea008d8a84fb13ec6bc4279864a363c11c815700aa36040f2931903fa07ec0ff8d391af235ec8c88d8900e60be41a887550f520a6c0298d851b26408c6ca423981ae036c34b41578bce08e469c93191afa0c946c780551b02030c05a84050812456c00d83dd09ce363422d806500ee46a40b481571af24ac46c48205041a35ec2a38d910a5631fa11cc5e7064a363c02a8d81009e07940618239080a456c1eb8d8d1b1601dc8d480331fae410c3e7868107ee361c6c985d1260908e602a8d8105f209f413c8d89217e3eb411c476f9a7202d40364325864a34e41b3d6171b0d0c9602a8d81009e07946c983251b1207fc102820d217e35f46bd8d9101a601cc1b390e31b0a362c176829b00663e7a1b3c46f08d636541b38d8c864b364c060832520650d9e1ed931a864b1dbc1b38d7903fa35f406982031af601cc1058d911b2601546c081e5018602d414d8fc1043e163c25980551b020be402781e50d021a3c1928d952c461e827e0c76f06ce35e40fe8d7d01a6080c6bd80730416364402a8d8105f2013c0f2877f0f0a1f649df85e71f811dbe6c980531b2a1a3c06180b525ad0d9e6c980c3016a0d9c029816f1b2a41a46be436780aa36041a88d93018602d43b783671afa4b846c2869d25ad1dbe02a8d811b2603043b78fa9205a0a6c819502d80aa36041a88d9303ca030482593251f4a03546bf8d831b0a0b5c8164fad9f5a018285fc1ff041235f40b78d78a15f477c1614fc188d6291e8ad8d8c940b036406a86979afa4c6469c460981aa56da1b3c1fd03f635e47e08d7a847307fc10482051afa5a2c6bc405580aa08e469c9647148d08e602a80c1047205a40298d951b0e0d94149967b0c12575211cd65700aa07f46be80d30096082c6c882031af608246c4836703ca02d406080590e7a1d143a087970e66281414695ab047209046c18d7f2672597c1518d8508de119c162832f1b2a1a5c6c74a05ac8e015685f805490bb59146c440fb8bfe0a3a02ac0fb1b2a35e469c805310ba015207dd66f016a0064b4280fb10ba35e207dc2410492360c12583671afa07ec0ff8d7b073a36241c580fb215e364a07dcd831afe361416f82c7140901566be81ff1b1208046c881fb1af603048f1828f051a59bc2f3834f1b2a3f0423782fd0ede03ec42180d500a9478e6be81ff1b1207ec6bd8367049609246c1839d071628a242ecd3906ce034c0b791e31b2a59bc12082491afe360c01880590e7a1d143b387332612362499c885ca613079410296832322052a8f1cd390f8a478c018968d1afd478e0b783672d2a034c0f2930900b2002c8f1530980a6012c1b381e501a65a5481a8f9f1af60bf41028d88a307030c05a930900d1291e060828d016a0064b424367a17e34e41b380531b2a291c1209480a17f5a4485f5033a066)) (q (ReplayFast.packedGroup 6 0x1fbe6c987ef05fe42f242ed6731af91fbe11c8d930f3636542f3915b1b1a0d9469c8d831b161e96314848508da00cc2068ded07b24a143f785d121151e6e3488f688edb05a40af471f9f1e0a3a1b2c3651b25195e03491852c490d96a5b90071b0d09366c9824d01f50d7e6c3834f06ca0d7c6bc8a7b1b1118066c985f71b2917d66c98d870d1e1c042fb86208a0f03bc347847720cd140e0c18160829f0c040a744258bfe093414743b99df635ea1cec1ed23a10cc607885f4814b0cc402980a5060a415a198c0a9003e00540108d930bee4a0a052cd7d1a72361414a846300a6031c1988d81014a0ee42cc8d7d1a720a541ce40a59a720a540b780a5015e3e746c98d7f0bf21e94777964e873b118c029858b0c16140c1474331908e4b841a78656852b0c3c1888d8125c23622115c48323b106a623a85990b09053eb22828c815306a46bc8025015207dc02a8d90815306a46bc814f073a36041a88d89045634e405482950bce0d3c0268507004a005c00e8053084a18046c290591b1e0f4c1e582390e061b7441183310532364c6bf85f10bee1af46ca810f1af601cc3ae88430cba18949944331804a007400b81a91af2053c1a88d890a0e0a542f380a9045634e4212834f00a618046c283cb104641646c7823907a601349678d8322f235ec0888073099e09dc3ae823b108635fc19884028c030a5438f86010c0e120428380a90bce08ac69c81a91af2053c1a88d89084a0d3c0128017003a008c02983cb277a100a38fc507140a02a414a85e7045634e414d92cf1b0606a46bc814f06a23624212834f1b2a364c38f8f5500e658fa38fc2950bf617c46ca814f069e009400b801d0046014c3418d8f1e124ef41e5442586060c246c28d83140a0a6c967439dad220a52115c0172ca102a611580a91b1108ae05682950bce053c1a781a91af2009401183511b02182c14696752c7a0e72054c22b1a72118c012801d00a602a406383112cea1c7c6ca40a981d602a46c784671b2108ae2318295029e0d3c0d48d79004a005c00e802300a608ac212816f0f8a35f46ca919b0c0e18046c083511b120c4406383cb277a596a115c295029e06a46bc8d930bfe17dc6c08d9506a20a6c2348d891b0a08ac6c74425814a02b423182950bce06a46bc850701ea009420184e702963cc49df8d810c16109232bd0451b1117f66c491951b050a560128295080917be3408683211e36522bac0330472413424d8d8d088a49c214ac14f069e06a46bc850701ea005c01180c50172118c23f847908e60a546c88d8d1b1e36040fb807704720d446c48d870aea29ac0b48065234634e40b78d7c8aeb00942738406829f053c23f8d91035235e423181f708e6363c11c80f50a0e11e46c680771fca139c3d481691b0e364c380851f04e31324272414f802e15d46c7814f1e1634e20a7c2711b0a15d46c780250806133c2738405035235e407a805309e636440fb814f1e6217bc2f9c16902de3f846be45ef940a179c0d48d790a0e57246c086030c1604346ca8d7b08de4752138c5751b1e0094201801d00a609c407885f52ce915d601284032c6e08e401284050bce100c26784e7035235e428380f503ee119c7f28073254235ec6c0810d0c0509c60d48d7901ea0094138830106060bfc6c08d891b06100c20284e70bce49b43b6926e84e306a46bc850701ea009400e8053018e599406480ed1a7235f40b781e90f5201cc6bd810d021e09c2212c7c51b290d862fe85f2835306a4062836086cf13ec84e41a983520d860858109004a09c67978d92835317bc6c082710352360c231804f020e35ec039850708fe11e42408d911b1a36540f9852b0ebe1f8432b885e84e3014c11c8d8f04e234e406983251af909c611c83671b1d08ae8718d92835306a46c4822b1b0e0d842ba422b88f2041c6bd80730a0e118c2f78d81009e02c43bd80f50046363411582c3070e49dc138422b9b1a118c0398507009e1d7c3f08625045614ac138c47f1b2108ae2318657084906a60128109021606a486792808353007402981a9019208e406384731b1d06a60d484fb004a101a0d4cd950bde36040278107004a014c2f381a90dc61b74372816504e208ac38fc469073b3c246c7422b8c4a179c6ca8d7b03e201cc283875d0162210c3c2865d0e0a3644738816903e2007402980c70b16163c115821f1af909c60838d7b03e20eb42f78d81009e042428380230c1a360c11f838b0e3e0a8c6c382c5030a34e43cd92cf05323a1c6bf41a98bce36540838d7b03e20eb42f78d81009e01cc08581090a0e03d4012801700461af42e285bd0c1a360c1ce823f07161c7c15182a7058a18a46c6879b01624b3c3bd81a904e214946bf8f2504be3644390870517e51e6e0848107004a11bc2348d911b1e3d04784471f80e6141c07a879b0f321dec3ab81a908da149479d8d8c8c1b0e5c16145efac8e17ba301c6050c1a1af22f7c0230519141e28382e900460a3428385ef1b2a0bf442e45ef8a0e0ba4011963887ab180c1ea450781460ba407a8025002e007401180531b020bec17c82ed05e636546c48d851b063f048e580c72cca35f469c8fef070e208c1c88d7b0a0e0af49948a711afe462433c8d910bde042c2698d79088605bc6c69031158a49da2f7c5ef1b25141e6c082f31b060be46c48fef0722) (q (ReplayFast.packedGroup 6 0xe1518d79001e03241b28d39009636240fa80031b0a03c40768d8f1afa05bc07d8d8106a2052207dc0031b0a03ec6c4818986ca34e400782a31af203b46be816f01e2363c0fa80c9009656ac6c1965f0e821dba001c0fb06ca34e4001829d053606846bf82411b01000e00780c906ca34e402582a31af236240fa80030fb21cf407d805d9b160d9469c803300b9000e07d8d89054635e400780b700ea000c0068d83031235fc1218d8b0342017439e8fbf04723e746c0423986a209fa0d0c00f016e0d9469c829b051a360202ec00f01920d9469c80a900a6017402c91a110b9062607d82a31af236241b28d39053a06246c0835111290626b4380fb9b1206246c081a100ea360c6c98249001e02dc07d41a1869e0a8c6bc81f5001e032405b83651a72012c3ec8fd70e7a1dfc7e48239034236146c5805d053a364c93f8d7e84730a8c6bc81f5001e03241b28d39009602a40298d8f234203c46be8d851e7243a46bd96631fcd068600783651a7203b453d4189869e0a8c6bc8d8903ea003c06483651a72012c0c4904b053636140788d8f029331fc005c00f01e2363c1518d7901920d9469c800b02923cc46c58743280106261a782a31af236240fa800f01920d9469c816f1afa46840768d850536362c019805d081a410439e800d1f7e09fa0abc5910ad5003e0d0800f08fe08e46c8400f86ca34e40ab81891b020a6c0d082831af207d46c4805303de35ec03d81f71b223c846ca800f1b1e1a0c8ca8d8304ee0bb450282a50e7a1d147df87331faa0c8cb2485e7058a35fc7cb840a850709dc0078d8f052a055c0c48d8105da0d9469c829b0152014c0b3834f054a1cf47df8fa504fe0a0c6c180070bce01f4ad080c71b1a362c185885f1b290a960078d8f06ca34e40ab81891b020a6c13ec05d1b1509de0d084fb1af207dcb1b41a1801e363c14a81570312360417683651a720a6c5028d8b00661034820878900ee179c523405d8066103402e400f8bea11cc1b28d3902ae06246c0829b140a014c13b827d232a360c6c58033001e1f743a0878d00b2050c7d2400f88e606842f3840507ae572c0078d8d1b2a014c13b827d232a360c31482950842111484282a51b2207b42d58d7c854b14142d08e408343003c6c68d9508e6014c13b827d232a360c31481891b0208fc14a815705da0d9469c829b01523f543c587930f321f6c3e482a70cb20e1c34084af088a108c29281a1077109de0078d8d00ee11cc14a81570312360417683651a720a6c5028053054a4b3c13b85fc854b055c0c48d8105da28140078d8d00ee0d9469c804b052a0a6c02985e72b96362c01984fb1f3e17cc6bc4277852a055c0c48d8105da0d9469c829b140a012c054805304ee21cc003834f06a23e7c3b68d7884fb3624239805303ea07e40f58d791b2235f42828f1b0b424aaa007d15b0bce06240ab82a51b120a546c082ed140a3c9c273800f04f90a961ed8473052a055c0c48d81140a014c8ca8d831e12456c2f3928f09f657746bc81f71b210a561518d7908c6055c1b28d3900a61f146ca82a51b22119c2358d8f1b1a3f3c8ad82950cca39c2152c7c51b2a13ccb1d91c2854702a4029906f09f605820a1c34f0152014c0b48143207909362fa8d94831309346c78189060e360c1878d9502ae28141b28d391b2617fc6c5915b0f4a3632126cd9303120c1c6c1830f1b2a055c2ff9053218e456c1ef8d8d0c8a18a4126933f1a364d046c3424d9b060c541b28d391afe0b7c14e82c7141d08e62b78d86831310946c941579b0a364c0ab8d81060217fc12641578546363c6c280530eb2055c23484651b2a3634182807f018d055e6c28d9302ae1e6c6ca41579b0a1fbc2b68d8305e60a8c6c7823906ca34e402582a500ea3f5c3c6926f069e1d646c380a900a6055c6c6807f018e0c0c6c483511af206240af41579b0a1fbc2b68d8305e60a8c6c7823906ca34e402582a500ea3f5c3c6926f0eba1e743af87c9047e055c31483030cba0a9c1d78d88854b1d642b68d83047e361c6c287ef1b26014c056835d0606031c3cd8333065601fc6ca8681058a363431482a48eb315b46c1823f05e60d9469c8d870546363c11c8d850fde012c062846308fe11e42408d911b1a36540ab856f9e2a07dc6bc41578c5201d43af875d0f921e7432c81570d020b14197456d86ca34e42b682991afe2fcc6c2456d8546363c11c8d850fde014c6c3856f1f8e15b4231847f08f212046bf8d911b1a365411d8077250e0bec7d4878f04ed15be6c382a31b1e08e46c287ef1b260d9469c804b00a6360c03a82f31faa1e347d4856f0eb2031c231847f0eba36443c7cf1524ea35e23accd8300fe22743ac8d8c8adf360c03a823906ca34e40258305060636546c4835d0add1d662f885f70c8a365431488a08adb0a8c6c78d8506ca34e40298fc70eb211e43408d8b1b1a00cc206904c854736140298d9308e63c2c6c08fc71b0608fc34e84b30bea36543f78333065a0c0c1628d891e821e2c3c78799102e055c1518d8d1af63c9c273915b1b2a17c4af291931f4214942b68d909e8349bc1a78d870e560dfa785c3010bfe4992738d0671af91d6617f875897e70bfc94c4ac5ab563fec1724a7b86be35f242fc485081a37b482683d900ba192439e87cb08411fbe2f38d9322b61fbc6c7845f2381) (ReplayFast.packedGroup 6 0x325e16595c498ff0c2c31c91108f47033c3d1808297e71acc99e4be18d621ae42b54b55826a04b44fc4b33861a0a4a410c3f3225512d625a8f88903f52cc40f8821105621949ff8f7e964b1e341734b078b263e2c2964a7ba76e1bca523c4b92241283e18a84850d1528162a98fc48e631cc43ae49f78726511c41142fb9ff23bda142c2fb0509072680981c92b212706089914c933b131458a4983a3ca0e524acc33d0d7925461448252926f0cdc42b48a18ca24f2c9e8489d844e077244ac37310ef4fac1cb48739e4e1162437c15305cd217e2d7952690bb217469786551a65217632586511a5921266988d370c9234d2423c29705a6033c79a481784ba097c5b347ef8c96334c92c47c5861619f23e1c8490d091e962d38fae8f3f16f49e2479d81da08d23cdc37306ea0c3438f47999c6a37f40b78d5684b3106412c862c8f2f09544d947938b5a1a8c90c863e8f1f267467b850d19bd1e36813826e8f1741ac321470d8e1a3d3491d478989723e323b7c1e90435155e0b8936e890f121c2ab8f48813b16fc05595252492090c02282db01391db62fc95948eb71d6c4d847599b2e383a3aac0810596395a355d0cd08051a5e58283f3160d199649b8665023604844a846659306046459946598c961b62300c46b233d17f60ef804303b917d6023804503c117ce05980bb046517be15995ef0f564e022d0c101037915d608081fb037915be070856d8086027a2b5d0cd080d14165928c97197910968d88d2688471734055440b9abe3a7c2068e9c87730acc1724377891e1a121b2c82b0f5a1aac2eb415582aa0cf49e3435f8cbe55aa1aec663213d0d461f985d4866b1c9c3608c5286571a9426e4323804a006c09b430f861e046c08f89c0861f27dc08c8b36860f01fc23d91c4854f152c67d42a59a021ee468642a3840e547214ac33d25190a0e35986bb06e50a06aaa863e84ff07ec117427d88320cd429842798b5e48da13bc419279e51b213ac4f308fe03ca126c725027d092619e80fa847b12f413a418983122f8211cc64b244d068621c863c83130e7c59f414f882a51da0a4c4152925050e09f872e81f744cc9648e55281103ce106858a815f0acc32140ad86c61c4c1e940ab8862190a04ec09d016e03947a882bc8153025c22f40a78d721ac41b840a588ce07e43ec405d86224722018c16902722f62007c95712e20ebc4ac400d81b642ea005c6750cfa11f4321400780f2025ca774005885643aa001c003069e01740068d8080070d940038003001e00146c280f305e20932002c05d1b02000c1518d79001e00146c4800b1b0621bc6bf8241029d002e0028d8900ba360400582a31af20d9469c80071afa05bc00780c9015209240528d7b206a00ac0188d7f05ae09b2002c00f01e2363c02e8d8100160a8c6bc83651a72001c6be816f000602bc05580c905fa00146ca80590e7a2d5495c40a5a39e58d48bb405d9b0e0a8c6bc83651a72001c6be816f001e032402e8d7f0062000c17c8d8905e6360c00580a91b2640641a790351af6078c8e7405d80060bb46c282f31b060bec6ca82d72cce0cb2005c00306ca34e40058d8105da0bec17982991b0a36546c18d931afe1a44029c2d70659002e0038d7d000602bc00780b306ca34e402980a71b120bbc8278d851b1e0d7c0c440078006003c0768d8505de36241758d8305e2365417696711b01000e0078003000e002c13c91a0800f03ec6c283651a720a6c0038d808017000c1b280fb001e03cc0528d8d1afa0a8c6bc8d390016360402e873d0ece3efc793915b09ce179cb358850814b0a8c6bc836508da11ac052405d815a0172005c0ad001e02dc3cf82a31af20d9469c816f01f63614056800f019202dc02995b70e7a1d143cb87330286360c99c800b1b11050e05696911ddd001e07d8d8506ca34e4003951281f7000c00780b700a603c43e18d8f1b2a11946c683db06ed02b6001834f015a360413c82a31af2003c1b28d391b1e46840788d7d108e3612056c34f015a0a8c6bc800f01920d9469c80071afe03ec6c791a101e235f46c2816f2b6e1cf43b3814d09ce414c6c940fb88ce11a46c88d950c1645f2052cd95014a3642003c00f016e49fc6c940038006001c6c080a7ac8a003600780b72d25002e11e900c800f002c1518d79001e0d9469c800702de35f48d0800d0e7a09f2006c00306ca34e41518d79000e002c00780c900963efc00687d9028607bc0fb8fa51af636446c183910e32557a006c07500e600346c18d7b25ee09fa003c1491b0a002c00180a7000e03ec3a387f5001e0a8c6bc81e91afa46840fb8d9103de35ec005800306ca34e40d08d8b0aea1a0c30085ee8343003c1518d7903d235f48d083650eaa34e207dc00f054635e40f48d7d01f64682003c1491b0a002c1518d79001e032405c83651a72012c7eb8f9f25a21e3400384e710ee0a02053c2a31af2003c06483651a7201d403980a71b0635ec97b87908293002c00182a31af2003c06483651a7203b46be81e90f220d3c0a4807500e659020a4c2a31af2003c0768d7d03d203241b28d390096595c7cf400b80060a8c6bc800f01920d9469c804b0536361407880ed1b1e35f40b781e900161f6439e814880170a8c6bc800f01da35f40f483651a7205bc03a80732c86002a0a4c00f01f703241b286971a71)))) (q (q (ReplayFast.packedGroup 6 0x3f1c9b684011f1a30346018c0109762bb4a0f94ae9fab199c9f94f8d9f1a30127e7d06b22353f1e39385188e2f1c5c88d4fc593a20ea454c4fc193a23eb61d38aec9f532feca298bfe9f4b026c8b892af29263f340f04f8d97f62d8c60643518d520d427c4c4152ba53da604d949303c21054a6a4f5781360b927aac7372a6e1a1a7a6d2af292638540789440990f10648ac4b419682321a769c48f1d6d2d8ea428b629d972edc1d08a989c5f3b4c765852b1c5d023638381b9227610c41c8878b0c823c84254808d08b93d061599363015d3ce60d992030872540a78dd26709c93c5602184e4944328849644f0b8d764b22645cc8b07221c1a650c48320c9322e21880ab0c82171484741bfa276518435b8431015606fc2a14809991620246504ef789a656240144ed5a0d61af2768c345026d3b36333956a9d5b0fcc5fe4e9d855e026c74e83e108bd3a76a778029072252ea74cd35f22660abc2694df59bea078a741c0ed271d3a0697186ec9ce303fc0b04e69aac20582568c19d15a1399eac286849c9700d484c4e499a9a35ac2c88d689c83149421d4e1581360b9a39cc73922d51f0e32387c29c1f1b1c9804df18c921a126f7d2b30d6e44ea6e7c2b3227e0e6435c833d041a3f7488d4dcd898a3bd26d5c6bd072656f25eac57d26412f4618483ca979f2f545e7848f17a12f56245849317a9368e8f2934c8913193424486848c5b18b43424d35943a0a421a9c27b06a528762e182410bc128365068a1c969711648704b3f80f64e52591cb23167e2d2a694ce4b1b9a43c46f740cf819e36f406e8db6819f033c0688e9e9a4337040e68e4493fb38647268dcf21e237c2163c2c71b55195e020824100d202dc7cc865713f90a5629d82949a1701c403b8da28a6f14dc23d8990852b0a54682c3951df533663148d7e998734a46828cd92a1a330a5d2c6c5174933e6232844909324014043477799f2348469a91031a150eee0f883bb07161f043bb81a68b0b383c2c24d978d7a134e26984d1005127f602082730b7a27f23accd970eb236642268e149c1f1c9c2c64dd5808209ca6cad3c9018a21726c9d3310bc536469bc89b486571fe41954d8f815e11f488d4d8d808a09ca6bac3152c391e3e3c78aee9ae31734158863e9a570acc1714d1d958e347232bd6690bfe009c32b80b7051d347e03e93589a2701cc81d4d11840a0e3cb0a4b61816a030c2594b3f96c2157459f4ceb99d6344a649c54d0a96324a316c4470c59340e7c19107168533cea64911e99d307b40fb8df892a701340278dfe92730c3c49c812112a5332e234939099830f344118adc80b300bc069817100b1217607884b2909321744244cab856655b2648c6b50d72183a5f7c09b28752f962d78f7e97af10c48754ba1aa424f225ccc48f0d152dfe23b84b296a7556401485cd24c129b60688a6c93f711f421d498786220f4249dc93b130e27ec08c8b3a96130ab4320413d804a006c09e4ae582b60442186c283061a2fca56cc0cb23f929b622484650ed52986066808694b73b5472485911da1274e35c879a93733a9c74d86831d591ef66168655185d1e3e1d389d285eb0be417a8e6c8c5758cc63443cb8d6a1aec857424b821259fa0c4c5130a1a100c23f8d8d067e0d0ca73824b00320f2c28a862b17de144c2868f27080611fc88f8d8d067e0d0ca73824b00320f2c28a862b03122e847bd886110062f94274c4bd0aba13a2322c553296518ae793840308fe447c31586c51b1e1bb4430864516fe0e7c56c4645977e3be480a83af1fe10f2e35a83cb0e4118ae35d8b150c562b941d189b88c570e9c1cf89cc84971434793840308fe447c35c94e71b1a093c3228343080e092c19f8245003202e47848515066e1ef4530878f195632443158b988f1f14347938f0929ce101c20180b908fe3634127833f06861ae4125911f0032091432287bd0a2a296c530833709ae05a4536878f161232ec5cf862b8da618aa584c48b1612576c2a583e919e51e3e3c78ccb1a56152c7664a6d8a1a3c9c784845894c3145488f8b5294b7447c22c945f00d22d4c52d8cab192232bc94e8c8294b72f5c2458a610a9633a46b88a5a94c3122c5848e691aea3a0c14c8a6c8f7b145428685131a06347c6778c9d175212f436987bd1a221164a2f8cc11a46298403484191dd235c67408e67053235c23dec5130a2a327419b85b10f7a20bc7bf845919812e9636386c1174920165d186d3176918ae25e854b09d2201440688571dda189c3158e989b1f1b1425e854b225d09de2a5848b04ed343e8d88d0e9b1b143420180bf1b161aec27243cb8186031405f88232ab20f2a6c5c12b026600a22abc1e70aad3626106965c9b0f07a4b1449f38d9627ca6c2c42d2b61360e03a95d69b0311a482a4d2d804634b26bfc4472cf135f616c950e9af706447e94d79858a3752192c1fd0649140e0fe85029ac317146b04d5f819656ca69cc02d2b9934de238915c857f071415f4ca38042328a2b7c1d90add15d60e985749a6701c4ad741c184060702698c47b22e534be1a09562966b01fc59a4d2d802e55ba693c6cb1ead2c4e2008b12994700546514d0d867e5312154c6250551340623987a4991b323464c8553192933ee96c8be899ef11e48ad8f2709de180c7979576854714ec1514cd3808e3de265ec1ef2b85) (q (ReplayFast.packedGroup 6 0xd2c519916b14694a3e9478c3aa5432854a329526941f283c70a523b971e2e4c7c186491a0621a4150873724760b8239dc64b16f64e94a71873b0d0926169ab848f06ee58240f6868b2b3a0bc4950493998221064613430f92720c3c4c252d1891a1152967c4931be14b364b68ffd189d0cee19d8ae2a5731b1c376886310761fe43d6896709ae2be44ee8339023e0d347b591fd04aa3124a4691af0996419c7a181b325921aa49108ab3284652d2958c64906ed4aae98f878ea543085c7d1529d82c605948bf95930212008c060860ca37346e42d8929984aa4882949c16522fe565cad2528f98564d4457c51d5a3aa30c2946caf3250f0e9c4eb5285a71631520daca972921007600e81b49e2f0efc78b45358dd614d274ccd9b1d312016362880489d31b2c27448a18d92228264bc0cb192d055e2338156843b036c10e4d2d804a34b2685c0731a152f461c68bd084970dac1254cf787b633da423c2ed108d3e7e0258f9ea507517495f4ccb85e2332a93fc0792bed1d5618a8754a4fb0364b30400d83da00320abc1ed02ad1e9e06c87a6a4f353ecaf9421d83da087293bd4fb2af149d6a7d95f49c1353ec704526f985e25ac9498c3e9ff7565c7fd526da4da51aa545c3a5151549b61339188a4433d5c910949287cb0f942d985d4a4cf26d44a6821515ed495e8d986a5243d3fe63598ff8a05b3dec8168868a3570f141e191aa8e3b1c7450a5237a9562bea90cd29b2296084404a85950a923a62905cf6b22a641b48f94bc997922bfa8fecbc323c70e7c57c51df987645ac6154a83831a2a0a8ecc64b13e547568ea8afe925724b4886892aa3ab4d4462051d195f60e9c4ef4e67937a37341cd49dd9cce27728e4cf4b248547161028fdca2e71aec35a9279192133aea649173104639525f5cbeb19d5076e02381daa35353846c651a3873e2f120dbc1b72342150c35d8e54a34306dc2a241b5804a005c7049503055606d4063519fa992150a8c8c4bb24152b9e503899f933e0e944d04a97831a4622541ca9715ce0e845415189a66635e453a4111835e53bc0f0839b03ba044404785a924fa494a845d08b05c14106a7186310a9241028c1c18d1f89201e6388c1f18f225b46208807189d45ce22c957f0b0653228b7c19309c9457650a83a71345281e1d48a06952f0e7c1d28a96a2b303fcb294301a3ca0c028a6c10b06e544ce022804703c544bea0281e2a25700a48938d1aa23315e492b51078a262c52874c11f0d59438e19e8ac28d5b1bc443187f90f5a1ab41a650d7818202d419750bb8d621ae435b879b01fe0584060820921750c06180828ea19f02dc06284b096ff19ec5bf50c58b7e54e285fc20d0b110a068f28280a17b40840f050bb8b860a3c053430186020b8284fd1e105c5424e5a68af2930f08144c3508f95665322845d46705c5420e7f585e4a10312a425180c6a0df02e40618232952b0acc91e4983867a260c975475b8eb60e8c1d48a94a0d30a0c38f4ceb99d633fa833c4cb2ae109461288640a0cb1adc29f4a0b9416286a82cc0b50172162216ac0b505a9415e4d783a71449415626286bca0a73bc4ab4418586e206141bc5051832e060c1ba504f877a0efc06343d5a29213c41ea504d8b06162c1038544a0971bac2904fc7867a3f1a6c6c2e11b1a0b8a821d043031941163758522a08702540f15041882a447a43bc87706f13f1e7e38396a0770cf481d8396a07b0cf4a6783c1207753041bc5035875a4e8a338c6730ce2031a819c2ef0149399e1d38af89c1f03fc1ba4c7d9a5e3d9a5a0c4cd22452ac62a6934f156128861d687928d4f2d0463e45359f821a9c602903117021b1c3a8936d1ef62884431880d1816231c4628c0115da0e9454c9033075a0ecc1d88e0f0a6a3022707c3a51ef621a439b88631056192c9bf93cd1cce383a29ac2b31e820e6420a872f033a14d42848bfe8d4f30148188b8126da1a9c510c1b30d8e3dec431883b18162bb41d28a9920660eb45108399082a0a8415990fd181140ce7bd88611df20f3c9cd91610c8e301cab58c088d4f1b1c7bd8863101a30045fe8aed09760ce41d28f7510ae2a641f985d317f6408c35350318ea2303a647cc8d0a9a1574647502f8136077a7b0c1470aba3d82816c64b1ea9408e0898f689f1b19a433580c69e9b3c9c8754f2f897a431278bc33d040e0e5a6fad0cd1e5d1d4639287511f812b4e36e8ad29b7702dc78b4db98dba199c39047c98f922f565ea8449088e36e25eaceaf089a36ea3e4cdbd1d6e112c758475f9bea07823a8c72329123e349b687510e4e14340988c03181a2ffc36286ed10c620343af809b229a0784a638c008ebf2fec3af8b5d2ba230023afc1b3269e480c5ea8dcf26d11d46a44936d03861c0c1628c05118e23146058c0d12b62bb43938c030de6218c415875f17f6026c7a68c09070a1d423afc6f310d62094434873710c620ac5ae83772c124d5c345959d05e2084c10b8fa30ebe098c9e687c91366566a507ca0f255d1d461628625077234ac76682b31e7e478430c8e891ada39f46e0802d01961d4280cd16f22e14056aac8374a01b026ca99500985c20b94803c0e306654016a6095a69ff73c8cad34ff98d761aaa7f7c2052a213d3690782551e993e365fe87231f193f9e0d994ce9fcb172c88c4fc7a9820dca7c6cfc10e4e) (ReplayFast.packedGroup 6 0x255c0b9811103a32a2c56a417382e604440bbd3ad15a905ce0888a2702ee1bcc4308ef910d21cdc5c988b7116a2b540b98727172e4e943258b7b29c60bbc0fc8685063e119caab417382222b540bb8173171a1bcc435882510d21cdc43186eb070607445c2811f06561ab412a923b25064b0a0e8cb8b15aa2e4c513839f16fa442c5c1848f2c124d5c6f882110a922e3c2de939f170201ac25580571c9105de08886eb02e609345c64173944e2b542d88263157104460b98111264905ce0888173292105d610a8aa282e70eac08890b3096a1b1c376886b0ee621843db8869106e1bac12b81730d8e1bb4435877310c61eb4375838322ba04e40ba83a715e22bb408d805702ee350c0e89075000505d64ea8a29136905ce1c1915d2a5247442de939f00d619341d38aed00ae1424946814702e605d46a381c51e463522326c9b513a20ce402b850913ae051c9038d471e464a740b181651a92356c08489bd0716272212bc6c70dda21a441b87d70dd60e0c8ae952923a216f49cf806b252e0e9c4ed825713a10eae25a8de7022304441d5841792920e944a643ab82220eac36386ed10d21cdc20b872712e2192c342848512b63a04957895c882f0444442888312820eac0e186c70dda21ac41288690e6e259420b868b0d0a0c6418f864d0e63165c7a581ed1f69105e249895a8757044425a896c8223105c08884b50756339c40387310222105c1d58a15100f1b1c1d28a9d26a23ff48c48a9f1e862a821d5c4170e4e201c4c282c503861b1c37688611df221a439b88af142a22b458193a50c962deca7183af07621a1418f80a50755261640384b515fd201e25a90b3082e044436386ed10d21cdc43187ad100e2614514c6eb023e504c12a937a930b1c9c5fe8c350c962dec9138315182216a4479c09b02a63852403c6c7186247549668f431791166e18d8a9e882f044482242999c2a3a0c7ab414188021cba088c4b52166050420b81c30d8e1bb44308ef910d21cdc2cd811105321cc653a94ed0e4e2c0a14cc8ad115e0b143938aed160612249d28b7b07620ecc1d7831f0e61044636386ed10d21cdc4308ef92166050425a84170b36163c0e1886b0ee61edc3ca8339074a566408888a70a122a7c0a39207295e122402b817302ea0d2c0f5829f063e49f483c4111873e12d48598141082e1b1c37688690e6e1c9c0888bcd0c962edc342848d090a4abc5dc4111a166050439384b5082e1b1c37688690e6e218477c859b10d61dcc3db88630f5a442c65185090532504c0898b4f29ea09a41358ef1022200a214cc3390d8e0d2c14c8147188a304c3258e8117fd166e44b8899142a0e9439d87271489105e57f83a515561c9c5e4910b0a12201c130c59b269d050647986eb096a42cc1c186c70dda21a44c287d702822bdc12b8aec828306d49ad86c70dda21a441b86eb130a54a443588250ee61cdc3eb88630fca1eb41cf814117822edc12bc49300ae10420a0d28f0282504c08994f48283442c13082570696050495e8c1a82831cbc8858521080212ac5f381411806311c24692288283443c2478141082e3ada4c2c6c70dda21ac41288690e6e28e450a8899112e06d41d2839f130a28a48858a3091e712d457f8bc9216612d452086c70dda218c3d683a5155623cc375886b0ee621843db838322161cbc7fd928f84aa09a413594130442044c5a74ffb86724a3c7fd8c41028e37ec1a58298a51f307c62d840116ba12ac6278be724510a660b9829906ad42ce96c90b30d8e1bb4431882b251d4b6685986c70dda218c415920f25ee12d496c8af124b614d2859d0b30d8e1bb4431882b266542ce99892f7096a142485952b98c46382a859c6eb07064a34859915ca51f259c97192b9251d42ce0a385350c46382c02b90b31ad94cce9998940a6770b94a1582e682830ddc24796090c9e1934345821702820a740b953318dd60e0c25a92f726761b1c376886310564cc4999533da50a24d46eb5331896a4bdc998533b8462586c99d533184621bac36386ed10c620ac1c189dd22ba16c4afc9331042a4cee3118e44a67301b483a925d2a554bde25a86c70dda218c41586eb07064b8c97b93330a6a188c02b8d6d00da49740739634a667259c9e6894ca5734ae4615533198aa4f3457b52f78d8e1bb4431882b25c620ec51d91b9260912d697b933109693c9679294c8a6631cb4a4893311fd6095436386ed10c61eb4375838322ba4a5ca099333266f4ed49c35297846226d457b894d15da085494b53338d8e1bb443187ad2826044c95b904aa6631bac29185e50dd60e0c8ae945f29ea4ff492e869b05224a52992c931074e253297bc6eb049a12d2592c27b15f504461a28110896b2c9436386ed10c620ac4ee920f10d6209439692d9136a253457b8215096a165c2a483a3090a2b8c97b94c908b14c2636386ed10c620ac90787f925ad4b661d39454964b1b1c376886310564b8c375838325b24c2495c8c2b164a4c9460c4b258986259c51d809b2252301403580571ada1a6c59253258dd60e0c984872d264a3152994c0572a814c96261896714761394602925d00ae122c6b686991ad14c2636386ed10c620ac971883b0b62483c12a9221260b1b1c97bc5b125ee41749d08aeea5ef28c498f8a2ea5c751ac90792e1a91e584c12f8a74a5b31cb482552d784c6))) (q (ReplayFast.packedGroup 6 0x1fe43d680130dd6044c094812f09ba3dac25b86a906ae47c41f791270bc6095413483472886448ca0992a115f50d5e57a88df06ad0fbe200814287d714340e182c502d230a457888d518220e7c5dd83ef2432309c49c8bfd2966122caa8854f089e11441f5909887df143446a8113025204bc1abd413224e4fa219dc1b502221b1c00981c9067627749c388210f1d0cee0b486c70dda21ac41288690e6e070c19d8c5511ca238c6158c1915f247f41ab8c6506ee582424790ff2b3a15521abc8e70d8e1bb4435882510c620ec3fc87ad06aa044c90c8c4929fa1c94634435591ce504c26e8f6b04aa12dc3548c4920ce46bc9648577082a29c4a8f863286771b1c376886310564c1212dd55129660f9c22a81ed1c9613820e4c0130a1a04420b9c131169e0d5a099c6eb0499045e1508d0282230d5419d81330222096ca4886c70dde21a441b81730b7a045c36386ef10d21cdc43187f9074e2bfc5788aed07462b8c5798a8d0f1e1c9c9cf93e126fe192c9d28f710d0a0eb40e441178d8e1bbc43188690e6e1fe44e889d7111a222c4ea89b513c6268c25c841b091216e42dd8f4722d60fbc08b872727c24dfc5bd856506320c7c7dd41738c8a0e9c0b98afe87e3106422943e5897a30021aac72d02650cee12d81110d8e1bbc431882b13ba4c247ac8af084b704cc2898012839349d4242957e82670444363801302d21bb4431886b0ff22094099825b039226d457b8af315da2bc457f916b0926073c2cb425b8d8e072457b8af315da2bfc2498f912ba2152457a8f27223d072636386ed10c21edc19c95990dda21ac41288690e6e3f041d38fcb13ae223419d89e2826704cc36386ed03922bdc57988611df21c949f089f328ba51920e4c6c70dda218477c83a71f96275c392945d27c22cbc8e841338d8e1bb4431813306aa136c5768af923662bc2099c6c70c9a1bb4435882510c6203412d89b515ee2bcc45883a303922b8c57a872519e613148a78549284e04cc8e4858b090a33ac8d0425b8d8e1bb443087b70672566477c886310563f041d38fcb13ba275c44687250b620f9492c920f04b64f8420d83f11fe2154c24384bf07660ec48e484951f751936376886310563f0495589dc8c8b268c4f1952913bd136e26d93b286ab1fe44ee85b106aa0ce41d38857270e12e44eb44db905612d61a5920e876f0e6c4de85a082e72854a948afa822305cc00986c70dd61bbc43183b7096a0934322822703ba45fc0f186eb049a1fe48f681112912339c8c4929b1eba136c1f3947d0e4e02449d5937f0c9a3dc491b85b7083519362de864d0bc504468bf80810fca1b1c37591712c6a0254326811117fe310460983e725a1044625c81110bc519367e89186822316b48938857035e0442322c6c70dde21a439b88630ff21eb4089916b273a2ffc5798c4107ce0e94a098c13153e095450744b58a26089c3758c25049a30c425a81dd22fe078ca729635012a01a48c344b5825e2bc4a72839f17761c9c61a937f0a92157474c8c26876f1b1c377886302e6004c11385130c8a19341db917124d90ede3fc83b70969193636386ef10c620ec3fc882b0226477c8b585b124b2483c1f98c1325320502322c01302e6144c61586c70dde218c415920f0ff24b5c57845b3a2e23da49579493044a311c21484b28aab193c06c873082e705cc275c6eb0a3112d66158c3b180a2a3460c43b78ff220ac1db92571f510ede608931f17f90eae910826686ab2bc48b58af282e7004c09886c70dd60d5461c8c0302e60edc1268c170756316c740864b18bd0ede5a7914f17de3d7a1d5cc030dda1c9462d8131169e218c4068c17095612341d58c47088212f420c8eff15a23ada1d5c131229d05ce601817318a90d5600986eb06aa050c00983550d8e1bb4435882502620eac1db817318762a0c634855320310ede376886310764db460291b904cd0eae36386ed10d62094431880d02620eac0b98c3b18d2191460c43ab97fe2fec6078553229e51b4600435582622d3c392835506af453c5f781b486ab1b1c376886b104a21a439b88630fca070c0b4835306aa233460988cb183e0cee24484931f221a1434585970aaa0cea1aac1310d8e1bacaa88b5d0422078c04084510832441c8a78af5096e313c20d86271d010d4e46288c718162fec5ae960906ee4d5c34581ed2b3a0cee3278fb682e71b1c3768863105604c437585b1263e441c8a784b7098e49b420d8bef15dd0506579811d874a2a7a088c3390675004e0888b91022225ac009811126ed004e088947f02e604440098c6315fa1b1c37688630dd6402c1cf811d185e49bc7fe8c4d1e86050208eca3f0d8e1bb4435882510c2200c3db88690e6e442c60e811d0e4e14241308c75187e349c626411d98e223b447586eb18b21cbcb04848f26ae0ddc3818213042e1a2c23783190eba1f1c42183b706a61972009c11100262bf208ac6a92819004e08888ed11d628fc36386ed10c2200c3db88630ff21eb441583392696098c805839f0d5216cc2da9413291a044c08e8115185e004c272914f0f821aec2618c4d278630fc1ab835509d608f417c81f9076d05ce08886eb02e6095e1268c6282e7044436386ed15fa28fc43187ad0d8e0ce482e826320160d343548113023e30bc396872509ca453c62c8c750d76374c62641118222) (q (ReplayFast.packedGroup 6 0x5bc7054425a3621094687854b19f923160c880649173187c15348b5885e425a445c52b1ae522162e293bb168200a2441d15b250244f2403cded2b1e37a23e0c5c52c191ee63dc848b0926293a3dcca5f091a292a3dbc5bd21751dce04884b28e730fb45ba4731995e320c2478c9c8cbb25dc4b9848f12e919363268997091a25f232acf27238644f22a8d5ab0eda55b2248c55109211936245849312fd191675f8eb5089a3702005c00b0c7d18ce79385f7227918a63138f110016172c79546278c7e190403f906a8b7717ec35545b9a19a3cac35545b3991e32346498c9e8aa3329c2a8456581a6087a2aacee71d2e18a476e42a79d7e35b42068eb4854b0a9c1524551994a32c22a7c48b19990a966768d250aba0a92153c7b9054e0a92270d25506e912464f08cac8913449caac926088ab26dc377445190762a4c8ed43ef867a3614aac43e3a31a27e4ab4425b9c2a3d5c17f90ae84af560c99a842d036200a20b9c7511631044660b83f31851004e0888b91002611440b94013822205dc0b98013044e096c12b81110f6a0744377917110c6044c3fc83e284b7095c0b981110e4e2e9437788630ff2096c5c043e3970a45ac5c3425b970a2e1c5468b8284af004c289817382e6095c0888013036a2e2c2758ad5170a0e7c1d38b7d138a1154a108b8882e7004c088825702e605da12bc111171605dc08886f310c61fe40da825b04ae1bac1f186f310d6209445c8b8315aa2e141cf8b7d24322e245478b8087c7044c56a8b85073e45ac7b58b7d170e0fbc5c4425b84ae04440bb8111002605a437581c30a1a0934379886910d622d445b8b8b17062e1c5c98737104a096a12bc11100262e0c5c68b63170a14343da949707d22e02088c257022251fa12bc25702224dda19dc1b307c5095e12b833b08a3143c009435186a23dd212bc11104ae31c4009833b0a1a30bc62c86c70dda21a439b8169038623ac476886b104a0ec460e809b224212ec62686eb08a10ec624783772c124d5c345959d05e207b47db433b82221b1c0098c3f0676316411383b122e2044c09886ef0e7230ba1d8c111187e0cec62c8013183a144c3938c2f18ea3dec43187f9151a302219dc11104ae31c447688eb03861b1c00981690dda21a44358737104a096c60e809b148e0cec6174355a9ea4ff41358aca8677044412b8c710d8e1bb44358825002604c48b88c09042250ba12dd609091e4d5c1bb81ed0d1615441788fb684af1cb4088801304b6143461788ef0d8e1bac62c86ed10c620ac12b8c1d013609348908c630d5212ec626906724d629c491c8e1484af1b1c08886eb0026096c2868c2f1042095a12dc111187e1cb408886c700263164376825b183a026c19d8a47185d0cee36386ed10d62094098872522e231d4108914684b7044462c88ed11d6070c009816904b61c9463a425b8d8e1bb4435882510c23be42a98ff113e63d242ca83b3076256742488fb4839f12ec8118f6a839349a46ab41118222004c28781b50222096c0e4801302d20cec28683550a1e1b1c9c386eb0dde218c41d87f92486379c9c684e108a63dac7e086ef10d6209443487370926122487f86850b2e036417881cf111a222c39844e1899647c439786df0af2560ca6e945b082a10b491f802923a216f49cf435580260444287835488a347d404d926b099657c422a872f0dbe15e422893d9016e42bc8978cd31ead12fea22949286af0894b1a435580261b1c088825b03920cec1aa86ef10d62094431880d06ae45c4108822508a212fc2708c47097616ca270d4210b2e124c60044bf98b650846274451a4d650c21aac6ef10d620944348737038614340b488d311a22bc46188c29073e2eec22a8c2717fa28cc2498f9109124f4c34585970a9e193c18f8fb486770444009833b0d8e2774286845086770444009850f0026044412d86c70dde218c41d882b06760d5422a84bf09b716c494c920e897f3154a108c4888ab132c9648b3516250d5636386ef10c620ec8dc91fc8677143419d8c2a8393072439681b483931cb40e4801302221b1c28686eb049a490c9c386ed10c6218477c938d06aa1c949f08453220212ec95a954b0c4e24da229c9d915e90d56265872527c20d549838549055214fa1aac65528ba47420e4c1c90026044412d83550d8e2774228d38723663f021aac6c70a1a1cb41aa86ef10c6114462a8c49284230aa228c83b23710d56833921724d629c470a82550d8e1bbc431882b0f5a1fe441d920f15f230ac8fe89c106a9096e12d80130a1e04421f5c3e91d590cee57892351465096e0da86c70dda21ac41288630ff21f9412d82c50222004c0b4878f1f82490c1f5938707ce0cec27043eb8a1a004a19dd4b30916554422a81cf08a1096e36386ed10d6209443187f90fca1eb419d811100261bac1f5825b08a6121c807936d07ce12e65778495873e2ee2243d41715e9114e126872f0837513cac1425b8dd6044419d83ef0d8e1bb400988630f5a1f94435882507d61fe412d8c17188e403c1f38c0284b71b1c37688630f5a1f94435882507d6096c57788cf182a0ce425d841b27ea16b460d85e30dc609a413583ff2779096e36386ed10d62094434873710c61fe43f281c3058a05a4375824d04b50d4e9008a712bbe031a12dc35316ba096a228c1ed1c950d5e434883710c6) (ReplayFast.packedGroup 6 0x2e864348737002605dc2e88bc9255e283c5d09343247a4034158812f04e53ed637586f310c605dc7d4809b058a0dfc0b48013088a174430d8dc11f6a35b48f7924d17ea0ee41598fb797ee2cba7dac191032a45c27d4c5d104de0cb4375837f0c463e4e7518e630e3a0b441318a7499433ce435b8ca09eb33d1c7ba8f5893cb06cc4f241bfa7b206fa128c0c508563da41284f75835e04a40ee4f69885611dc22c4f5d97ee334a7acd3150c7e0ae40144f47825e459279cc43125912b8e31f863d2aea2b8a650c431256651840d981b719413bde9248efa97ef009c5fb49f790d62094434873710c61f9488783b093cf3bdca7747979e7204d48a741778026279c0bb9491271a3b344ec879723a1276615983b90132024c4758079104638244de91ab0cda10ac320417793ce004c4ec938d13ee05da724c2b326260ee447580790132208c70489971c9127de9f086c70dde21a439b94911bce0acc4758da3079e1a1c1d68315222a27dc1cc4da3a922191c328956b23a1276639294910e5a3d1c4f38da3271a3f2c0098f49075a4f8443a854d13b13d2615988eb29a644541cc869513ed368e9b986ef10c23be49c693e115ee004c57a8da315a93d1e396801313ce5244774938c961310c4aae84cb24d6418c89d82071e8e1174049961906ba2c227a3c69316124202781c2b307a53bde15c8e089bdf15246f74ee9aaba023276ec6472ad52f2e95a8bcb2481023621880af1e821adc04649ed9ed647cc0e2915293cf17444f3466b856655ac33583d293d7210cacd49e78f1e279c1d3801313d6279c74e8255160626cca38938d1d9a2bea4f5ce9d04aa3dec431882b1dd2176a4f3c9eb1d3a095400989e71366277ca488ecd271927ae3608e9d04aa27ac7bd8f0310c616c441585db07d227b24f5ce9d04aa26cc7bd88631056176c1f48fc513d64db41af85349d3b2e444ee8e9d0f1d25de4bb933a9d3b3a749468edd1f813b9e2ae962a9dbb4e34a4883e92bf64aec9bb865d270d3a769c694911d3a3b749218b63270e19749bb8ef727c20f04a6682a11dce3f0277bd3770d82525c774c3e91f813b9e1f4881f28d23d4a76ed38d29223a7476e872726ee4f84360949707e614249c344df87e6137a76ec33d0772521c89f91152626392400b8205037a363c2b8843720c93ab62e295689d3b3a743c7485f8ca2217a74ec01329224e3498982b30cba0c549c383f324c64744af095e506be4f8432391a71bcd3a5e1f692ba9d0316bc96949518a1a3a022e4c5c912a12016273880491d7172c4754e85a42644ba740c515220d392e370903c991701f474e41bf9b363bda046c08d191606fa502c6cb140927de03d89f684933f9c1244e4981c649fa6f8c5b12a0d26be1d389ae8cbb0acca43865d002e006c8a78ded0d724bc489f4ded815e363c21d435190560d426f4c2632761374e159911b137a3e340054da3a4664ad41d6864729a518b6325862c9b270f9c9944d858ca2489a207c48b07d2103a543c263150d0d461f9835094130e945044a0394060e9c5b54d73abfa49ca6adc437299134962a48647260e5062687c3c11f8d2e4695e8b909a0f1c9c0da4d03867a46225c8cced0e4a2e42672c15b0f352e463758ce502862e4267dc0951d092e2e5c5830099f3034467c4ced8dd64dea672c6eb0e5a4dea668c13f0c41331691391f71797191caa74b91a71a33146728bcb17224ddc66891d099d7045ca664bcb998a1bac5e5911692ef010c4bb4ce58e4a331266dc6e10782368ca664cd1a99a0a846818de6998b2e44a9286f310c6218441d8ef926ee4f849c690e323a114de31e85370e4132c60628f9293a71adc4e94ca7802e04d43af4ca5820a364a4a8c33f12a132761ff8028814306440504c8f809200a2143c2870015323615c822099075324b004b37a7c62cda638c0e905cd2f9e1d389c6979b0e9c4ff4483890644f25e5c7250c412e46a928012971f1b8c9de4b8ba3ca0a1c8044b878bee3c3c89e497792ee15b405b82c29707548c0f14b21a3ca2c825bac1f719f52db604793fa96bb49cca494b41a79214f4a3b4b35a24e365a129c6bd04a63bc2436c0b510d92cbe8ad92810c812c4e54689d695c710ac0634ad1984231cc20c8c508cdb19bc33680c6955b192420c93d69557192420c848f27ad2a4ead595e49517586c7224a5f8c66188a4f2c4310e0e150c35b871525650e8e4f283a31795293e164845c92e749cc22f480992e620224f7c493091a27ba523c3f3235928c631f86410b9610ea514c66d0c791976a43804307711936326865c93f300a421c878a8343189c03e906b034200a24edd20913b5095e8fc825688a31a14242845093e714b477584bb19a12786b178c5e93b741ac82a43d3872a26f41e946078c0e18f21d0c3a1155918de2e68636875f2e0c1d78bb893ab41bc9f349c9a882117a31bd06b0c6e01f431349c182ce066a4dbcd9b09a615021d0c3a1179526d60d984d1087215124cbc0c519c92616266914491df02dc05c867c8c6f19d48358637017a23ba050c0a1032a078a4bfcce10c96338a4bbd40705c125ce4b9897719b525f6a828c3492ef0f9c1f68cc492e70fa41f68cb68e633ba439849718bf218fa4b5d0111a0d24deb01940e91df172c3138f2b0cf923ae217864291cf2db42a048cf886e437a465cd6d1c8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe02570c2b316611a4665582b30d220b8a552c3af16512a5e1358269005101860698060908f0bb414b92d481b30364190c2d3064108ee11d8847052e57a24f1c1e303be040409d49df9416584c57c825d154908564ef821518ad1dde036806b016a005c0af465f93c6085462d428389f6058a024c65f00261b945aa914f0ba2197c0098b550e5a2a5c90b8ae10506012484c8aca80930a0c32f8b551a1a1cb454b809503c6065402442838cbe2d54686872d00262a5c2e88ae104aa1ddc00c9133008217d4272819703060a0c55c83910b62363434d869f054e30223bbc5d10cbe34345fb82550e5a2a5c57087250dd6485c2868221055e53847a283ad033a2ae42d8877710ea31342a68c5895c3197c0098d0d0e5a2d5454b85d1242e1e346b384e515961aec570828920a207726b3cd0d16aa14340618ff909c934365aa86eb0e5a4b1267acafd04c628fa5aac65f002633d401080bf16a933d609a865f0026138c0968d0d00521bac67a43e3a14a0f8a67ac72d19e92d56271813116aa4d6c284840296ab04d45aa956899ef47ec7ae4cf587fe2c5232fc5c50cbe574c5578cf51ace093c67b4d67826a04b42e296032ba635261ed802899eb197c27284c31e992fae6b38d6b0a5635224b5c96b17d633d27fdc4ff0d550b060c682c09e731ca4126826e9e0744fc35c80ae8b3f10c479c9461036e1adc2cf8ffa8bab16c477f880f104e175238dc08d0b7e32ac159939f11d638244118311227e26f47818ef50e35328634f885c975f45345d7931c850f218c430880d1df22f2a140c5f7238509468f2828705010276218809d1942524c12851678272375a8b2c10523394536232844710cd451e07580df08b545161c7918ea25f1f2c98e512380ea489271bc03300b6263c0698e3692d72fac4b55121a242252288bc0c1222d448618d896ca22f02d4199459b946a166c620510b80da01ac05b9290a08f0314823507983c641e40f051078f3a030478950ffa4e610ea86fc303072942eea7f93e69bc337846ee50b7a0ea04ec0c5935c9c1f0c8c09b95591c1d42ce0f181e103f6568a7a8c6b31ea124ee187893b0ca219924e9c6b113a5426615785c89d070b9474182e6a12f43dc173508ba3ca0a3c98880b7211527fe8f29255072927be3d8802904d617924f4c9e913de27fa672c6e72ab233940144e1784d64dea694cd291c2d425635b939f1de141e60fd879c9b7f1b9c6df5069a29a1af2267c341099d4196ad095cb08b11f563ea884ca0c7420422e5015898a5294a6b4f9b8aa63e6a5f0cbe10bbd3e6e2c9916727a13c1e120828092e3171478389709ecf01040c390148a0b15342824ca7a1021182314d5210c512a1e3728ca69447186c72d414982924f5a508cf571c2a0bfc9e492ae84cb09945438a1084cb097c1328a2293933d9c7cd8f9906e603040b04947939212aa49fc6db20d20dba49ec93f127a098c4a3484f909e4732802ce71200936fe1a08dbea0470c8c5a75019a4e611027a8c6b70d7631f258dc3ed163510be2179492940b44a41104249898a09223b9c4931409094692482510ee63d42691cf2708bd32be66783f319c51cc6249958c8a9f1cc4691854f195d3d6619e83c122290076827801c840f44ec95980ab0e0e0b541038d1e91cf1314473493f84ca24fa6d2cda50319343e3708d0e994f51d407f8f6695cb1b04a3143e3867a0f8a509cf272ba5282e2e892e0910b3e3431f447d8c4e190c23e805c8f470ac40df44cf899e2b923c6c095194d16561f683e918210d5e098835688a3192c22844a5a62a00a2044c1292a2d00ae00981770112129404d802b1a560c9c34a87251e061ae488d402b82ee129404d82c501121a040e186eb0ba21c941e6878d09521a6434f8e15247a3f44ad5837f0b2a54f46e08eab1cfa3a8c01582f90f451e360bb92af09491a8604d8e15297a1e322cac09b0f1a3852252c177002602242ca84a50dd612a439291891942328c24286a10d3e1a4c442838300da35b475186eb070617441378e63141a0a7450994f31415221698a84a509463d6420246a181121a642cac0890e5a46243758177002602242e885950d42187cae9842b0e4a328c6d28aaf0572328c8ee838d22f2494c2fe88850a411a862e8826f0dd60dfc0bb801301121c948c48ca31942398c50686a11b4b52f47d489e68b2b174413786eb06fe05dc00980890e4a46246518ca10de621ac412844503863d6430f8ebf1cc628343508eab1b4a279c00c802b012e04bc7a38291248e370474282111cfa01c4068808505d2165402780a50e9136961378e63004e4c5414886951b4a584a350cebf132e477485f90b71d861a842c8805d1c893d662e28aaf0cbe574c7ac9575085650127d4c42f08b102260bb8fa901364914044501185623d5a7fec2ad24793fee22e863d0c86024468f4f93835e0e6a7bcc42f0051022600981770dd617440448f9326b63f149a18bf70a461484261872f22521b7c7bc4fc581363d5c70a82ad279211827ddd1a315f53e4e37585d101120e0431185d104de0cb47c94fb593ca32825d0c6ad023e2522044c177088a070c37585d102d20dfc7d482c501362e8426b81310a1a07848bf86231c1637046f291bd01ee42540444ba18dd6004c5d084310e5e560c28c4ba18dd61bcc7d480131f6a17145d08ecd0e5d) (ReplayFast.packedGroup 6 0x334c79e82bb136a0b02304c0d91cf211340e080710096332c73f802d108a29b43a68e770e8256842fb80088be302d405b80b921ee36b406c8e79089a02cc8e38e6f01ce355c27985a1108a1d243e5859d10da0a8c2ddc5250b75168617586b90d6a1aec05b82c5059616822ddd31d1ced16866d58e6c843308646ed44ff8b42388227bc8c724f906a671a81a91aad0bae05c8e7d05d616ec20442eb89f213bc6fa400d81b20c8473c4009aa7634e2000c0d91cf239ec23381c1019201c40008dfd009a07dc3ec84f6800301c406c8e791cf6119c06480b9016e02cc0008e3501ce416c6ab804b0be2344c0528e211ce6041c6ab802d1cde070406c8e79019200246af873f0e960c8427f400982d213eca60400180e2036473c8e7b08ce070405b82eb09ce17c43e5800d009600040048d5701d239bc7938e77089233e421082c505a60b2c3128e53222239b22f8c1c101b239e406484f78fda1264190c44d1ce90bae73d81ed00e2036473c84670382032419087d923d21fb42928499088a11241754321838213ec47f41c1838239f2175cf0f1ced070606c8e7901720c8414085f71cea139c27d84f3143a456c6fe8e7b01d2037c0738e7717aa36bc0268e6f1b5a38d40e087490f9608dc0068d7f02ae0bac31287030cfe39b2190ce7f064239d21b3c1cd1f7205aa190c3211cf6036473c8469019210346ab80e901be039c7378dad1c6a1a0c22681c10b22389a190c0d91cf211a406480b9016a57742798e751cee100c2068077088e009400d8d571e3a03a406f927b1c6a39bc6d68dfd03820bc402681e91fb5070601b92ed1ca6376c0c88fea81b3036473f80f11cde03ac6ab80e51b5a0c8427b8ad92a761a3c0778e350382182472980b9016e0d9c14085f7263639ec73a84e709f613e48ad86790c420f5c1ef8dfd1cee18942858511089611ac8b284211bb61f747e48be889ef036473f80e51b5a02e405b873d0f960d9c73d8e751cfa1a3c2fb931b22b619e41eb8e770c4a112c235842086cf13cc1408e7c8433070c0e38e2102024bf20e0c1ed03d607a473d8e731bfa13dc6c441a982d21e640b884f722b2376a06cc0d91cf6166473a80f11cde0bc40758d57009603946d6802d01de38d405c80b509e645f4190840303523c9c16a85e707ae149473b870308da112c438841f1c421f7c3f081c110861d4c56c865b0636439a06cc0f11cde0bc40758d57009603946d6807101de38d4064846f03da1f643bf832101b2376c0e6821881b303bc71a81ed01ca36b403880eb1aae11bc06480f11cde0bc473a804b06420364059804706ce37f439984e709de13e497d8f2901ea00a41ed85f08e673c2479385f19cee43941628f9686cf02e405a84fb02fe4272190c0eb01de02e405a816906ce1e620e0c73f0e961cf473a80f11cde0bc40758d57009603946d6802d00e203bc71a80c9064249f43ec8e7303d237f408384ff089639dc29d95730382070c64b83911cd913fe04380850596070c8e78e6c8643032407880eb01ca36b40778e3506421cfc3a580b9016a02dc059846d1cee0f6c9388fa10a76111416492ed10da41648ad8f331bb613fc6b085f1020a334a190c7450e6639bc17892950642394a06cc0711aae012c3ec87a11cde4a5406c8e52943b355c73c840d1ce9286671a8d570f3205c48248dda942328748cd41498b62026c23084850291269e04d924892d319d4763494383660acc8f847a39f6a063237ac5d704aa284232fc26904d62cd22d5c2e705c202543d1442f812a0b9a08cc9a7143204644a143318cbe25b210ac21512d10a668fb842f247a3d5c14c902f00f6445c135917102024abc8938a972926026caf88331232510be2d5829922e240bc080842f00f6026c37a8a972be2524c939839327de463a37ac29922e240bc080842f00f61bd4a788ac88deb385417f8299205e45c408085ab23ee10bc0d98b41215d16ae35885e323ee16ac14c9171205e0404217807b01362a5caf894930dea4fbc77d46f5853245c4817810100f62a5c5bb86f523ee16ac358939f0d6a1acc0d588b50e5e2b4c31045ab8d6a0a648b8902f020201ec04d8f57247a2a5c88b92af2be24f2486f8efa885f10bc2df939f2bda2a5c808802885330a648fb91fa85330a64af6809b0e4e16ac4aa9247055a447214cc299255d27be30b824c853347e411391f5240e48644f792130c2e0a624f7d20723f2089c8fa912513dd47d690a869f23e944968fc92070136449290cd1f9044e09348fa92070532484e04d8a97224b44945f75207a3f20894113809b16ee1a644a351f98b5247e28fdc09b255e2de44a351f9a3ee53fc9f392aea3ef1ca4126466b8f5619aa8f8cdcf26bd477e9a186950d3e52f47e751d585560b8a8e4c6cd0a9a2ad24fcc1b913f1470e365864b29b146e6aa9802b0c5546c68508f8ca35b1b443648bb49953154c65450ed8e9e0e9487651a1805a032c8d051a387b2112c8d0c601261e02128c3c0192b8d42ae03a90aaa2f344cc136516b826a3bc288dc4150c8e44f457e4ff9841a46526b3d4cf1fce06bc5648d0daa4a53c2564d1270bc522d615582c9255d19ae2df939f011a0acc88d80af116a38244118ac9227e26f43358ef51d5933ae5fb843a98b308c46eb4c5799d6004a5aacf590e352cc65fb8dec8be71afc2f9438186b2)) (q (ReplayFast.packedGroup 6 0x34e400492950312376c0d2814509f605e20a2c04b1bfa05146658e7f26360a041eb84cd09f20fdc2e88f5c828b07dc0a28e7b09e62ffa0d2cddb0096009407f81011bfa38840f78ccb263639fa0c4c0611c6a05b46fe844909f6140c012810b1e5a101a0b8c46908ce39fc97c8e7a82bf0004032406180c2355c086c16901c5040e83a8dac81c700040364061842205a402881710f32376c07f806109f60a0c0b08a8701861022030c051042206a473d879901a605a40308dad005a39d427d94c11c42071c8d180d99e4e39da064ce75005a103427d8f271cf23c24a608e77064638840e191a280c3014410881a902e2376c3cc80ff01a6012c0b480610506080c71082091ce6030402180791cf607b407f834f067a0cfcaac815d026e070c4db80c91cda0bd41c580d917be14ac1ed8e7681b30e2c039855b071601cc0d383bb0ef6158a064ce7305760b1416c82db1cde4a543d38a370a9628d2030c6b90d6a1e640b4800d89f639a2000c0b3016a0bac35a81031c6a00046d680df1aae00340e1806102d205c450c8ddb0086383a030c0011b5a037c6ab80e31cde062473d81031c6a07b406c8e790b22070406481a51cda043416d929500c2057c3a141a583da16442338d8302bf1e1410f410d800236b406f8d570096038c73781891cf6040c71a81ed01b239e42c8846705d61ae435a86bb019202dc12782bb1b560e347108e7300e63eca006c0011b5a037c6ab810301b2070400687830e8208ac17580011b5a037c6ab80e31cde036473c81891cf6119c0818e3503da00343c28d831cda093c1608109016a02dc0b481711432376c19e80430576023c09b400d831239ec0818e3501b2087473c4001831239ec0818e3501b239e42c884670382032400684990fe61e1410e810d1bb6040c71a8001016a070c0e384fe821b036473c81891cf6040c71a859108ce070406481cd0495040e0c48e7b05d602e405a80b721ee03b46d68e6f0206376c086877902be0b1416585a11cda38840f9824f0576072c07c907682bf04343a680b5016e02e487b8dad01b239e48688e74821b040c6ed80b5016e02e487b8dad01ce355c17581c10e82357c0b684491bf9040e05a80b7017243dc6d680e71aae00b417586b50d76070406c8e790166040c086815f048a334c1eb827304da17441628e75089a43443e883f682bf02d405b80b921ee36b40738d57005a03b473780d91cf2070406492951ca634e4169873f0e960c84043410d81da39bc05a80b7017243dc6d680e71aae070406c8e79008e4a547298e751a720b4c80b90d08003062417586bb0a4a15040af81c301b239e40c48e7b08ce0bac05a810d1a2206ec7398393067a07e473680011b5a037c07180e11aae39bc71a8d830b221e142b2816914310006175815f03863444739810d016a06ec1c982f5031239ec06c8e79034a39bc0768e350b2200020d2c2eb02be070c08680b503760e4c7368d111ce60bd40c48e7b03f2036473c80c9059606946ab80e71c6a164411b81cd043e376c0b4803f1da1069606c8e79031239ec23380c9009600b4190876a82bf036473c81891cf6119c17581c10192057c6d68071059a38d407380ed1aae39bc025802d06d611246fe8317034a38842d084f7010639cc8198748862f00b402580710ef21dec3a0874f016234e418b808289ef03b473780e71aae0bac0e08d110b42074c42d816d1bb5112608484fb0a050dae0c48e7b05d607cc0fb81f91c4237f4739836b23010b360af8dad01b239e40c48e7b08ce07040648591049739d422682cd211108de0c48e7b03da036473c859108ce0704064877f0f0e08dc3fa8569093e126438187050d02112473f867b1cee18e417a800082bf036473c81891cf6119c17581c1019202d406f80e301c2355c7378e3500961644160815f1ce6087427b877e82bf04240f6824b06d6139c0af856702d220643c3821a8583036473c81891cf6038471a859101be355c0e080c91bfa1e643b787830e8208ae71b8e7483130bac0e084f3045638d42f88e750cf2355c16080331fd239d40e080d9045619e41608d571c6e1d0c3c282eb09e638d42f880c9031221b410cc58f043d062610c8dad045638d42dd8e21038a376c02182eb020639d433c82c1038203646ab8e370e7a1f2c32d8e790a4a4c7473b83db2c42062409b45bb9cea070406c822b0cf20b046ab8e370e7a1f2c32d82eb1cf202d408681bd26d616ea10cce750382036411586790582355c71b873d0f96196c71a82eb1cf202d40e382191c4239dc08681bd0a4a4c7233cc65b045638d417580b501be36b433c81c7039a38846ed9615007e064476846798cb607044e8465b9cea070406c8e790cb6037c6d6844d1f0a2fea32dc1c31cea0bac279822b1c6a17c40e08d57058218260198fe88be307ac0f48e73049637f210cc1cd04310b0611584f305d61ae435a80b502d239a43cc422b9cea02cc05c80b7238e39bc05a90f71b5a039c6ab82eb0d6a1aec0e080d91cf2032422685f11c4208ac85a91ef03960b141698ddb1ca6040c0238cd320c20f5c2e892a6845717c471080b5016e02e487b8dad01b239e4226807101ce355c02580b3238e39bc27982eb0d721ad435d81c102d239a46fe816d03de16746ed8ccb10da040c73f822b1ce60bbc30482c505a60b2c7298e6d048a) (q (ReplayFast.packedGroup 6 0x7b42c8905f0efe05147934085810a36b4081847108ae1e92081ce7902063c9a0a5c5250885040e73a8009028a1cf44c78d57032a040a0a2c76709e603f473d4103820602160428123800259da042cf2709ce01c40088ddb001200046ab80cb010a072c710847907b613cc27d8b3f1cf637f417480f703ee29ac2378e7f263639f2042cd570196041c79380111bb639d401d8d0109e6111473d808521de03f2086c0f9038a4ba483641079cf200446ed80350012000473a90b52112355c3a68763020e3f44091834b1ca5041e0088ddb01ee03e46fe92891c4103f60088ddb0012139c27d8a5d1bf9038e0088ddb039a00d40048dfd01ee07a407184e701fa1d8c09284d7020e111484d858f0a321ca483941079bfa07a40088ddb001239d4225909b0b1e03fe000908481fb00446ed81cd019a0024000874d0f064bb43b784450b1e4212071c0111bb603dc0e68035001205ac3b48f310ec243b409140d988e2000497740c98022376c222845725da36b2041c58f1cf2002473a808301b207940618e750b1e39e40088ddb0012000479384031cee006c03b8465088e3c740328e35030e036c84d8dfd1b5a01345a581c30ede41fc39387810f0e1f6c3fa8d7f093a18943278681203639fa041ce750b1e39e40008083019259dc6ab40c980120322041ce750b1e39e40048e35010603666ab80c9805a0362041cf27010637f40c380e2810739d473c8e77088e119403b80db0b1e00446ed8009000201340f4909b1b5a01e45a581c30ede41fc3c0878705d21f6c3fa80c71afe1274240864f1cfd016e0c3909c805b263c81b914c802300b473b801100b63c9c2878509027100b60418e79000235ec6ab846500590296aee8e7a805b39d402d80110b1e0024016898f206e219a02dc0110b1e00240e1805b1b5a010c0ec81d71c6a38840f38e75010639e406d821b0f061d044c78d570322057a02dc05b1ce9020e2d2801080bf39fc1788e6e80b7016c06580cd014a355a02dc0110002016c6fe8d7b0072070c2c780090002355c85a8e790b4e38d40f4876f21b21e043a580851cfa111423984af2382041c737405b8022070c2c78009000203fc0bf90291cf605ec6ab90b51cf2169c71a81ed04361e0c3a080c91abd00ce6ab800900be357ca9e89f51fbe36b2016c001088a11342b68dac802300b400480011cea35ec6ab80111c6a063c28d84e7006639e44c7873d0ece13ec6fe8cbd1c42074c13f401180b60044016813d02721444784805b1cea39e40868fc080b700046bd8d571cea00240e180331cf2016c85a8dac80b704340e180010086075c71081e7118a00243048d568067004400087291e19004673a802d00121464291881509ce06440bf8e351aae37f4069803301061a040a2805b00221cf43a387670fea361c65e80fd069e388473c814b0386075c34f8dad1cde041c42d414b82ee30320a2c0831cea043473e86991cf1004601980d309ce0024000805b0e7a1cfc3a387670f9a1fd4428801107ee111407e90851cf103f6279849f1cf5020e73a802d0a4606446ab8033102a38d4069817f1bfa146427381130012051402d873d0e7e1d9c3e68d8710a2004407e80830ba24a9c1fc844509ba12ac3ff8e7910d63bcc2a741459cea00040868f0d1cf1020e3118e7c80c31114842402d805a39e40a280610a1a020a0a2c02d1cf239d408684d70012051428681911aae00cc4c7873f0f9a0fd41ec80d8828b00b473c8e75021a135c004800112ea3f4c6ab8033131e1cf439f87670f9a0fd41fd801107b2174473b87511e4e57744bc84e709f639ec2ac814b1bf90436000840d1af6355a041ce75001211346d690751aae10344ad40619cea00b473c84d7001200046bd8f271aae39dc01bc40d0066263c22383d925461cfa016c0011cfa11cc94f400980c238d40b480091cf2169c11880611c6a002473c85a702d242ec0e180371b5a04346ab802d0196012c03880091cf2018471a81691cfa141c34e8e7f1cde0bc408380830e923f84af581e52c4639ea083c2c505a63ce472940a5831638d201bc0611c6a00dc0ec8ddb1f86355c0b68dfd00120c9473c4037801239e40308e3502d2000401b85a7045d00de7e18d57001239e40308e3502d207f46fe816d2196376a004c00902d241d4004848500c238d40b48001006e376c0ec80430b0e02941ed915b1e4e11e4371822d03f6474c2e295c0814b11642b740379aae39d40308e3502d205b46fe81fd09f611242818025298238840b28f51081a3c9c84e840717fe39dc23f918b1cf6151c3a8852b1932154c5d740099cea05a40008009081a01b46ab40099b5a113424280611c6a05a40868009014a593401b40a580c238d40b88d57089a03440b480a5058a43443a987f510ce126c2c78681220d02960b480611c6a593473981711aae012c22680d100e200040a281c321121d243a987cb0fea126c340832f21ae0ba417f83050fb202947368e7f03ea07c473d8cd91bfa388473b8107052a3c8a0a2c16900c2500c71a40379ce601ec03e807f29f63884736845b07162302004c10d1aae36b473780370f9e04346ab8e6f1b5a00dc2268485001201fc22d88fc806f11343a687dd0fe2211401b8d81058a0b2c7298e7f1cda090c63f830b057a39dc3129678801339bc6ab844d007201c40308e350e82) (ReplayFast.packedGroup 6 0x716a9090068383206ca94401f8c2e04fa00ac01f002a58120ddd04f002506de35986bb099227220d4c33d10ed069ea538e6083131b9c0c440678e5a019c3d19490831f2a245318acf04ba2daa01ec93d007906261b892eb070905ee00993e480cf019c0db87250e5a55740bd8099031e06e40d381a914e20b840c48a9716ee1a64abf41898e5a1c940d380672aba05ec0db8189035229c4170809b0132063c29c904d09da09ca0d4d4270311069e03387250e5a55740bd8099031e06e40db82af055600a4840957e831f151435d95d909a5019e21481890a7601fc0338695064e29c434d820d1caa15ec94591732b41019e0c7842d0852062429d807f034a3d1454b8029013252946c68461055612a4840857b00cd069617382e101320abc014418f831210b4214853b00fe008c00b834524f239541cd91950556024c65341899b360234a6484590a7e366c0bd80930996447c251806682f706dc22e8fb123aa42020bcc1b30c9619648ed82a1082a05c6785839a8293192c0a4416dab2e44dc27241578aee46ba0a2cf8d2ad504962ef8fe316b5048e29e8ef4820f55f4aa241038b7e02bc134826b2bde10e401440ff8532004c19e8981259503f625d828681f3129c7c240e38d8a57447c5934681b30a6467340c9808604040eb8136814b09ec00040a38d8611542f540118022299a042c09505c5017e135912a80970cb41378ce713be017c1d280831cb20e14196826f13be339c02f937128d60e940418ab90d4616d402591b481070c6c50a404b82d239645118e5b234a4c04025837e80bf277c673946b26e2017c041816913662a9c53a81b50b8a46241d39367154622943798ab910c621ac4fb86a9101a209454d802b1f6a2a8458382870a923f549d5408393be09bc041405f93be51ac9b8826f00be144c041c623070a398a02fc6f310c65394926948880970d3c02581991aa1012e2f3898f0e7a17fc7df82851ca100f64a5894f04ba2512003d315000d00ce36191ac802319443258a6480133b5c6e8844b1dbd00060518d57009638d401e8e7700ee00446ed8009000239d404284e7010639ec2358033081a39f473c84fb08e6169c6fe84b301ee07dc02f869d14d603547374033810639ec0428e750022376c0518d57005e012c71a8009000203f47988743131e55946af8e7901aa36b423985a71cde12cc864869d006502160428e79014a100c1ee8409009638d400880011cfa169c25984e502e1021601e8e771cea0f640088ddb0146355c017800901ae10344c7802d088e4a9c39e873f0b1e17443e580850ea24c746498e7a814b39d40518d57007a39dc004847308fe39e473d840d131e00b45ff873d0a9644ba051c04b024638d202dc39117a5012e73a804b014a36b406c8e790b2200f473b8009005a0722025c0a31cea03640f6803d1cee00446ed800901f2040c0648dad019a112c97680e30e9a1d242a58fc9073a05ac0258dfd1aae11cc07e820300b5032606484d7014600f473b80d908d607b403b800101fe13ec07e8dfd1e62013408380b08207032426b803d1cee39d41ec80d9007a39dc23580111bb6002400080ff09ce13ec07e8dfd0ed22dd43ed858f00c2107a07fc47300cf169403384b281f3032401e8e771cea0f6406c80111bb6388429582bf0efa1f84300844508960f9c6d685571aae41d4870889d01fd03260088ddb1cea00ec06c803d1cee00240648e2101f2071429581570249038e225909a819316940008f0d1cea00f473b80111bb60024064820316be37f407b81451b5a041c0088ddb01ee013422280a3007a39dc73a83d901b211ac0f68077001229ac3ab84e70fb6107c784854b0aba2d3c3928cd48193028c01e8e7701b211ac0f6807701c605b40818dad020e03246ab804b1fae3f2473e847301fa10240b8c6150a31032608180c8820f034c0e44103814639d401e8e7701b211ac0f680770022376c06681cd0896040c083416d8022057e6e684e481c70364108803d0022057c071914f09ca1adc26181e3264e1c94349872917e618f4009842482bf028c0088ddb1cea00ec01e8e7701b211ac0f68077001200046ab804b01a63e7c7eb8fc91cfa03f4842869d1e12524c7cb929481c739d401e8e770012057c25192691b5a112c071818712f5057e01e8001095a49a422f4157a5ce0afa051c0a309ce00f473e8473081217dc2fd8e7f21d61aac17e82f71ce62f4473640a3814637f4174800108e613ec7848409004242e473e8e730bee0bf473f40a38022376c0b58fc90f06028c06c81ed0012000473e847300be0864259405f8d3a1a3c02f414588964aa2083c9990ead03660418e7a819349a46d640a58022376c0e68106810b1f343ed8447263a0fdc29285d10ea2160a041c00100220214279808309e611fc20183dd007a0294391904c814b13cc23f840307ba00442728518810b13cc23f85990966100c5a780678e52146201ec0a5010a38d40f6803d1b5a00446ed81cd020e11c4066800900023c9c27384fb01fa37f43b483670e96163c06484ac807b036422b8e79010a38d4aee8e7b0b22119c06d84451cea00240008f2709ce051407e873d0fda1dc44c7849d1032355c3408157007a41d438180670a221cba081c009009a012c4408dfd030e355a06cd5dd010a38d406c8e7901b600446ed80091cf6)))) (q (q (ReplayFast.packedGroup 6 0x41ac31382b1026e18f210dc37d148627d416b8273048a0f4c1e695531d5504de03d8d4882034adc0eb82e7026a04b403d846b00521ca4286813717ed0326010872704ae040410d841b0a1a1224064907901360b6497295e122320e8a064c21d08361434393825726b60084080821b0dbe130c09a812d019212646699322843b106c286872704ae4d6c010810104361b7c2619129266a0874096849919a64044180421d8a1a1c9c36f821c8913106c286872704ae4d6c010810104361b7c2618489093a44a499a8369005204b410ed4b5295a3fbc6dc821d0e41127612b841b0a1a0084080821b0e4e130c2728135025a032423584988913106c36f84c31c2a0a64894908688374e34080c25705663b34080840191d62cba080c2570566040489f83990d721c5a080c2570836100408086b91e1e02ba080c41b035e095c20083690a1a1c9c9ad87250dbe130c7f28ed502020254a5183168837095c1598ecd0cba143420d8fe5165d106e2618f3d09c9095e391825684b7345c13d8ba684af008400986df09864f94244841b080244a412d8f2904ad12269f287250a1a070c393802109860e0c24490bb255e153c79d8eb709ca3ac42ba856f03160f647158dbd0f9235a48d084f31d79122624493e5093a127c39287270dbe130c5b084ab22e240bc91e8e15025a334c77d839316b9127e9f287250e4e127425580f10136251a24ed3e50e4a14343938021255e153c79d838315a23ada244d3e50a1a581a235d02505cd119606482e2888b4f941fec17713b90f2e1bf8c6d0f9229440528b9e86d3009c180c5cd06010d6603e83a2848f09cc123830185620e8a115c029104657620acc44500510086373802109863ca4021835280431434010405b8dce056c267805b06f10086021802100721b9c261926102b208ac7c786050b9d08ae010926109f6142c1c2954882b3008493084fb02b24c0caa44159804249842e380270601010e286804309861394373802109861e7c3cd815b24c2170c0ac85c10a1604dc70b960b19c904de1268137008e08aa010c50b0d7200842ef939f06820d64310960b07fe12221acc0210d72177c19e81d98e4a00d600f938c8043142c01a81d9004214348f5833f0682130c272813500524ce419e84fb07fe187c1c288cb1c0d00d61a0833f067a00e401a41d98986076419f8353a94609ca0ecc33d00720cfc261897709c900d67f181d90a1a4adc014813707b6524a010c039067a0cfc010803503b3130c04c84e5008e4cea01ac021067a142c261803509c9008628480210be65562010c33f004214341a98341067a00e41188359169e07641b480c102ba07fc1e5836f193a427a1b4c2350f3a02dc2324359867e1434118833d00721b9c261933b04b615bc5a743538a1a010e28583848073010c19f834108d600e403f8d48841f471c0ef40398a1a11ac021833f06821ae4321807d00520ff41ff85090c7a4adc24e86e70986142c24f820f0f8a0d6430c875106a600e41c282a686b31ae4a054353868233da107c0430d720cfc1a092b708d6127431e85090c8601f40148137093e130c27984fb0a160ff415686e7049a1a543468cf7068204dc01c8353298603242b7820f06d20d64095449f8d2612aa24ec49b0c8601f4014850d29260c8a24dc07f1ef111ae95b8043067a04d49c64035808e04d401a43a38c7e27ec3214039a0ea31c403240359d3a0e8a001c039006a000a021c50b0a1a010c28492c6825754f41538a2e808749843e0812b0a1a142428585cb0b7e173424c8047007e010c09a82e50462187c235449980524d6c09b412b82561f04285803a8203130c916913f0566362c08080c919a60b92235c38523ca27d4545426584ca2b3201dc15b0682008c373803b214d11961e582e288af0f049c6445589fa4522226c2992719112e0f1938c88932e8c4028cfc888b091412192f11e89110ead5934505c110b67938f0908b5107e05b902a87f7013cada43f9855e35f464743f784c620021fad02308050f5e8d5839482eb09ec5cd40d7929205d44d840cb8196035c0688d3a8197353c0658da8852f0a5c72f43bb934a122c4d4439d874a2bda0b8c1b302e10e2e9078afc86d72b1c68a435b835e23ac8358e09238a18fa197d02108c10c961d3893084bb09749cd424f849e19aa08dc431209a44ea08cc1190236047c4d0432189263e6a18dc3a714290c5e74181e2843357b410c41cd839a423a07fc2e901fd0c2e3b68a1085ff061c3bb42f5809e448a0a8c34102a10bae23d8d5a806b00bc01a42e98b3e3ed2166cfe306a908161029144800b19a400242cb80fa3232160c6b30a6d0afe52f8620857b2e1c6b042bb86b62c8214dc5c50c6d0a561a18d8c850b507457b42839a322ea2140c5b7241909fe39b87e9105e3dfc1f485ad198909b68279546839f1fe440681ce84bb16bc43d882d25a5093e14c8b5484971c8c4b4423780ae420c6ac422f99a64ada116c32723a908ae02194f6843f0a6c000421da502086eafe8fe48433040ca9240ab8b7e02ac810924883fb169c85d41fba2422502004cdf31ba2393c70d800910a907ce1c287b683df19448d3413d8646144c09e403b870a138201ac035007634f20f3c64b195107963368fce83a73e5458b41cd80ce3c920e5d1e5299907263288e8110361a120e3cf9729cd) (q (ReplayFast.packedGroup 6 0x6ac157839300de02e4391816f29de04d4823886e82df0f7c03b80711a1615d46d3898502c2160c6cc8dc9131205bc7e98d3e873b08040d6839d07660ee43d58435008e091a1cec43f07720da43d590f2840306b4037807300e201d412f81b32296250c68581df1b3e0abc15582011a5a106ca7f83a90e460e721d4c06f0366342c039807500e2367c155820100de452c0d98d0b03be01cc03a80711b3e0abc1558d2d0836508c55983a88837501409784331e5508060d981df0e4610a4a02839d0752080481c8f852c310ea60d981df22964f642a0919d0d760b9c8e58396873b142c0ef93210402239a0d6c723035906c689f82b3068a0e641e281e4835b1ca404d81b111e20c040d688e100ee01c420d87e3089d0c0603980771252248c488839d221e142c3f18ae9122906b60d681b111e2023c04a809b11c201bc039807505f644fc78182b30d720d1469b86271c460e6423e8f211c3a164471242fb80ee1224485924f121d06c647088f1013606c412fc8bd073e22ba0d8c943119a23b412f88f8835b1c8c394830105f623840d681b1093206cc04d83a88933023c04a829b0c7a190c1588d1f037d0bee3948723013601dc03882fb11c2106c3f188f1089f4414466441b91ba202c0398077226222ca17dc3010e521c8c04a809b035e107420d85490b06142c13e88cd089e1224496892112262a3c17d448980e601dc038910504be1f8c659891e889f01cc03b8071125e248c48a9105222646da13ec073121a2494493892904fa247220ec29b015d106e18087290e4601cc03b8075083624944938929123a18c4325884114e6204c48b90fb0a1630a220dc09b00e601dc03888cd0836142c20e892f12462454882911321f5107620e891f04be248220ec1af012a01bc039807700ea44c42a688111d221fa441c82db221e2b24495439d80e601dc038892f1246246c882911320250c06394872301360c041ce441b91f223c403b8071220a097c3f1880b12310c061808723262e025420d853d037e1bdc794441b81363c3a1f5c08f012a026c4a181ab035e0acc989814506d20a6c314430187b601bc1f58723262e1ca404a809b08360b8418081bf208e10ea180c08f01360c046b881ad086e46c4788441b83aa0254158863b00523bf49cb43eb8e461ca404d839d91c223341ce81b307670f6c22043a9919a0e7647888ed04be22ca17dc903121223ec482825f18150ad63418a40823304644a0425f80ee01c403a91392209095e2e886eb02ee004c015811104ae001c551825f000e04440e886c7056a207c54c42b58a9205dc00982b505f64db45588ab685f71bbc43487d7081d0ad62e887510e4a1bcc434827f19cd097e003802b153605dc088802b00261744375825781be1afc0d38b1484270acc7a08f03238a19020d3c6b70992131426383691bda1e3401441118056004c08881a718222e145fe83eb0d8e122c93186f1185a218c43487e504fe113c7c48c30834f00ac5b18bfb0b2a29ea088c02b022229ec6144127873e2bc205ed103017a3bb2086c39f15e502f60ce84151e0502864a18c150a9a03f435c8b6880b316ac89981be805f3dec430880309d1001e003821309e9001e6bc80bd04ae0b140c68007005e172ca4a802b07fe0b141d28f7b10c62bbc91b948910562f92017c007058a06341098ca304ae00bc09a812d10460b2c4f3906b16a62d5c1e9402f84ae4adc003c21304ae328c162818d05a21bac1d28b2310ea0eb4003802f072e1aec19e912900560e0c0989516805f0b1412b83a515ee084c651818d05a20ad2003c2c504ae0e9457b8213194606341688b2310ea0eb42c184d70752043419e839520960ae40988169260e191c43a83ad058a00bc6b581950142001c0f1402f9bc621d41d69307074a1b0416285d1005e049c3b2874305f6078c7218f7700b2097c0d342fb84223fca086c213074a095c16283a90dd6043429042d1898a26d407d9129104504361c384d702d204c48a786c10dde21ac4128af71646160c43a93071bc60bf457981d115ea0bec1d994f32206567406d8fbd0219095e10982c527565394a4486c127721bb2109c3a5017a0e74379886b104a21a439b870307520b140da88af115a189412b8aef0e4a2bfc1bb83b126ae2e64b0482f12b3a084c10b82d10eba26cc4f54257858a4624379886b104a21a439b802b0dc21c941e094cd299e2bfc15c81af043a121409b421d8d0a10742c9413788b2118404b849a817b0b14a48407d80fa01fc05e80bf214504061b4827281bf0084222806589861394096850b0986040489480df026e093490b822b00ca172c1ed80ae80cb143408084c3225204b406f81370a16093490b822b004e087428480650042095c0ef808f002630341ff9085070622e212bc013181a093490b822b004e08741c1806529fe3ebc15383ff0c3d087681792af292657ac24d94c8826f1424285813681bf032401083cd0a12143408084c32252019428580c900420e0c397824d26da037caa9862b23720124ae791090b5e218c4158f7f03172a941d78b6481bf3a946b1840d1d4e1a6475540658316019406f81de8203142c080421b8026506a080c5090201075e07889468203040409bc0c90e5d040695b81d7025a04d403d850d019200840808329064e2b147e98729049a1a5434d821b0026) (ReplayFast.packedGroup 6 0x218c3d681a0802b1bac8c4824d05322e4413480e30de6218c3d68255073e21a439b8015034342542de86e5027a1af200ac8bf11820054461848d062a1a2a09ec6bb066e48c427240e383422e4437988690e6e517422180e3027a0d5453a413d9fc616f49cf826905320b3409e905286ab2bfc041868b090a21ca071d45d15fe038c5768aef091a322450a40e381c62c0c1aa8afd0b7a18cc2ef43558342110ca2e8aff0de6218477c88690e6e218c41d94e316f6152418a84571ee2482426290410a820d5428982a108c9115e53c823914ed110e07186eb2581038e071872515fd038e07181a117221b9437584430e4e2bdc5a28a7509121bcc435882510d21cdc22b821c891309a435f90951629038ea2e8aff08861c9c0d08b910dca2bdc07193fd0931038e53e80e3091112667f185bd273e425482994510899122680a8a7e889b11348c441a1834213aa160c6670b7a0cf41e082c1231511f657b86f30dd64e340e188ad13ee05a428e41a18e4e06841d6872d25ba18cc57f951515f9068639381a12756068423e94912596462223ec72d15fe1bcc4308ef910c6203457a849915e5068623e872d15fe1c9c37988611df2218c40687f90342122424e8b1d09322c7a24ec6f310c61fe4393847d034212243968aff10c23be4406849d16562cf47d58bfe893b12645968a8d161512662ae94eb2386446c775448996922cec5948a8d163106862de847508fa1b9424c88b1172209a42de84750e4e1b9437988690e6e365c1a08b9104d21cb457f938d0912068469281be89132bf4a0c936d04722bba23ec5bd0dca11f4244847505324e3424cc33d214a49d40138d96891311f4240d49101fe462223ec72708fa3dc4581447d8e4e2c0c3968aff0de6218477c94e3260e2bf43238f4c88f31bac025447584d62e42227c7c707bd110e16280830e4e2bdc37988690e6e1a2c249948880df01bc39d43b180de0ec2219c06f20fd108603787a8883701bc58743fb80de29aa058c06f01610f7e037875c87b301bc7d142bf979e2f020e3c33d28ea462c2de86e5057e17843078501038d0afe5c886e5067a51d48c585bd1f2e0cf4697850118fa0afc0bf85032922063494d851309a90ece29080210a450ea63fb8b8e86cf4cfc22140f3932e03ca180c69707d22c6a0e0c1c1259d0b4e381823a859f174490b42c380ae104c6f487d284771c8c629423786f206060be818103c505ae393825681cf3dcc55040d184f60d3c69a823680c735cc21d40619cae1d541678e5880ab13ec793403f80aa00fc0738e4501d23a8c05c80b724d237040358feb24ba4c2c00c801b1cc63794273840525be179c3a6823b1f9200040b5828d1c160db4280860280ab00fc03180e71c8a03a493481871c1607a41808ea31b820b14169922f203e398a01fc0551d8601a401f8de51d6a006c00c806d24d237040c381951c1633a47228d2100c2100c7938f0901a23aec75f87751c590186066816909ce143c0b583670ed216443a58ebf00c24bb202ac06900360152068c06f08c6031475a8dc108f2120423f84731d763b1c7618ebf0c8a0f6406890890e921efc3e584210c4a4cbc1618391070e3aac0fc903f07f60d3cad58000873b11ac6ea430182d249a40c88dc1237a4bd46f242fb985630d44508c2c85a306bc26742a5856627e489f427da2ae4f3212fc3f322aa5432099c299247a477c7ab407788563da431e4075843217ba039c2af212901c68c586e1018a19cc7fd872080df22bc9a982d1054a04cc478807100ee01d417d886310c220ec77c806f11f218c4476825f2a8e0eb41e7939b04f901be17d886310762034152813311e201c4037807300ee097c19e8f59299a3f9c4768c57055e237488688e921f62394469909523150a96457935300e2004c15288e506020e9c44643018f564d52152c071116e1b1c009807300ee05dc3778863101a097c4a188dd21f614cc46984bd00ca235a099c72d02660a944728301115d0a9612a8b9100e104ce1ce88ed0752239403882a5026622321d4d20f22ae44321cec8e1054a2234038839d11ca095c00388a7115e0e7c45e833d0e4a250c88a88f911ba0eb49c4439d915e0a94446839f117a1eac9a9430184c6226217dc6f300e301c4168c88d054b0e9c457427d9dba23a2038c8f50e5601c2100c3391ec1075e35e839724e6043c26a41ad823e30a20b7c1b3136a131416887972252419c660407180e24d4c457407184be06b4100816f292601cc038807503ae367c1598f3a83af06b4100816f255e1ca4a4981d7247a34ac1c98bef0dee49ca0b7c1ad00e201dc1ce80751b660acc68581ab040205bc2a487290e46162413e8475119a371c24788f082df0e7403b8071035a372403a8db305661c8c0b787290a220804152830105f623821cec201073a0acc1d9439d82de08040d68d3303560f7c1d4839d07650ea610283a90e46265a1efc07100ea0dec6d843a9887e43fc69586db0daa3fd20b7c2011e1e05ba1cec3b90f56534c31a8b3082df06b40b78723073a53fc0f1439d835a01c403b8d0b00ea36cc1c88dc303560acc1008729075105be10081ad00ee01c403a839d1b66342c1c882b30356370c394816f0e460ea6038807700ea36cc9ba85891b9637243828301125d05be0d68d0b0e5201dc03882010aea01d46d98391035e))) (q (ReplayFast.packedGroup 6 0xcf485281d708ea503a093c8d5093a028c61694e5021e30cc08b85bd03ae2e4423a8af104d20e7c5dd833d0751045e1c48c31022e304424e810f18661bcc434873710c620eca7280a3185a30ac9c381a118520ddc3238af1073e2eec093956b186a30bca668fe7054224e487e41a195e20e24618849d021e30cc37988690e6e0d3c468839f17ea1c9c61a8127234e1a141e7930705de037423381f905d9049ea7280a3185a0e2461886470c960f2a08bd4e5022e115c615411795e20e7c5dd9387071230c40878c330de621a439b8863105653940518c2d255e283c24282550d0a483c221410f8dfe1c8c39580a3185a127461a8bf5022e0a2414594e5067a0e245788c3114662ff437288d51852049c61582630e624e1c61785c51b1e44fc05782b31286374c35e8991021e49cc7ab8b79226600a2093c0a327ba30b208bc72b093a028c61686e5269a0ef41d6833d17fa0e246188c290ee630946df8f87270e045c9ee8c2a822f2ff44af83891862124c5788a3329ca098c16187310b2a30bc7d2919d1f89028ea7283891862045c3248c2f01461194615411797ea539424e833d022e30cc36d8127186a0e240518c2b11aa0c748e6887b105a06841ef8c2e834316fc0d043df824e30d436485b70bd10c7624e833d075a445461783df05de0c721efc3891862127419e8127115230d218ec49d069e0e1c1c48c31024e30d419e83ad222a30bc2db8395054218bc41c887d27a207e41da87c71076212c468868505f7037423383de822f049c61a849d069e0e2461888d10de60f3c43483ad0e6e2fd41c3833d05f62a7488a8395022e30ba17dd3ed03f207bca7482ef063a119c176c44f0769049e3918c330d861c8c619838918624c0424c849d15e20e24618839f17763d6462b8c2e814712741a78389186216bc57882fb18661bcc36189b320ba0e944348737024e028c343868501ba211c1768f34824f049c61a8af1071230c424e83a5153a19246178f5917d90bee24f8127871230c42e885e70e06128c09382fb1465128e1c48c310d9219448e693cb1465049e1c48c310ca2049c2518684824f0e246188651024e1a1c251c84b10562bc4a2c8a32824f119c0fc849d069e234417780dd07be1f1c09383b4893b09fc619872b17fa0e246188c2909261274615827f1866122461681c9093f1c8c61a449d891230b45c2849d04f628ca24ec49d182212246168bfd071230c424f8c351b0a21344168b850da219442f6449f84fe505224ed4e508af0a649c3427f84fe115c615427f97fa0e2413f8c30893344d454e4489871230c424c8c2b17fa1224619827f970a1b1c0158c110dde21a413f80128933122422b8c32891353949ee8c2b0e5630a43918c35091230bc5c286cd17fa0e246188493093a126425585951d621bf4767449da7ba30ac3958c290e4630d42448c2f170a1b345fe83891862124c613854d1e9e191cab58bf489333ba45eb897d0f8512265c286cd17fa0e2461884930b6245a432591c927ae15242a98c27082a4374612445780262bc41cf8bbb08ae5392221c647079755ac61743898e4a53943968c35185212242a4854d184e0e2412a8443185609ac578839f17763a649c243898e5a30a461a84890aa630942a68c270a921ca461988d509320e245c88c2a87130f2c61a87bd185e1ca4619872d185a095c7c1886310c220ec77c86d9079e0e248718bba89332c2474e85ab20ce233c53844898e5230cc61a83cb260e21d432387bd075a534c5fa446597ea115e3d593868887110c3948c3288870f2c4d98c2c87971c9457883cb185e2fd41af9478879730d4578945d185616c439483cb273230ca1e5c26314650cbe5928ad4838f004c1e540e38e5a012a055c0e3074a0052038cf971d0e135200ac0150b7a1b9419e86bd015601c485280ff86aa4252038c01501565174038949117221bac96d8513038e52241278feb05120a9c2d3917880e301c4a2e801517220cbca164071a8ba00542de86e5067a02ac82a8b9101fe0f0403894cd2042444423080050e4e36e45b0858481ff00542de80ab0bbe5174375824f25b61cba055c0ab08861b9400a81d701c651742de833d0d7a12dc37988630ff21bac54e83a7291a26c44a480ff26f6089c76c91788887075c37988630ff22a6c54e8a9f151a2a62055c01503ae517437580ab17221cbc197c33d05820f040389111299902ae372801503ae51742de833d285a0f0403894cd0bc63e5c74380ab2221093e37585ff038d075e375944d0dca16f423a8015214a0cf41aa8d970d7a093c14c84eb0bc6075c1df83bd1dea0b24197839a83af0cf40eb83952042117a1aac2692131093e37285bd002a0cf485281a108ea1af43758b9104d2365c127902106aa14643798863101a3f04221819d17f63004604950d17f90d5637285bd002a0cf435e91430bfe038c5c890210dca16f423a8015214a0cf413486f310c61fe4375835508ae4d3481d81812bcd115e372833d1b2e1af41c88519088707840ef94251e3d0d561d3878f16264e1a127c6e50b7a005419e8475172209a435e839b021e16e20d0c2b31b1e02bc1278e1f21fd00562268014815716f405592f2802b038c1cf8bb901c6005437988630ff20e7c5fa8bbd151a2eda00ac0150eb6038c1cf8015034222ac44441a1972209a412a80e30de6) (q (ReplayFast.packedGroup 6 0x1d42048c445029a5242031c9b51046365a027c097035606bc0d9807b297a44cc22f8b791f9a19b4aba83c315c61ae4682404d809a1c9c392804f00c6004c375804b2bda02444f28105035e02a41ad901f159102a60548d0d297a44cc21593e6820b004c4f286eb009604142fa8d0c820b1bac025907b1721024602680130e4a013c03186eb009657b45c88f971d0e02440d98f450bea00a2048c04d0e4a013c03186eb00960dfc00990b10aa2000415e81d1246e09ec38e4063802618940e186eb058a1eac4a182b31d9a016469582e523c2186c1bf960b17ee4d0c7448dc100020bcc11f908d1ada0104123835b0455016603c808f012a06c40d781ab03c9013e393804d022247f4027804d01a61c9c8c480132bda16fc23a8b9104d206fc6cb87150af20d1cab6913d0546041485e404f80c60134009918905320da402c828d057a1bac1bf80010e4e1c940e1827f009e2e4412a8091050a0d5436386f110d62094434873710c61eb419c834d179212e408f83b081232b54038c39f16f9018e393804d022247f202cc04d0026034c062866f00b201c4048956d227a018ca5e901f2a49024602680130cde0164038872508f101c606282ad255e28c202cc04d002619bc06087250e4e433c8c482991ae20ab47ab809b137609cc5f89343008e4032026c725009a1bac02c8f5900960134a6687272aea3f9c7ac94cf067a0f0437580d30b7e36ac0488b9105823e640c48070812316fc19e883129320f040698d6700ee031c0488b7912e6054c7a389e680b301642268bf500b21c9c08a82550de621a439b9189141e2f2208ac6f310c620ac14291fd2312175c04d811480b312e45fa872703260a1402680d316c647f4379886b104a21a439b8bc9091e4d5cb048377173208742a482110c8e0c541e383c92ada46fc12182db00b226ea0c9cb91038d01363928127009a341c14c8b9104d209ac0c9816903861c9cb0581971fce34b45e484b9033211f464e9118832f01346838299032605a40e181970e4e0a1425c819915ea2bf45478aec832f0f040cb41998de60e7c435882510d21cdc1428bc9097222ec1d84197809a341c5c8826903261c9c06994cd067a068466d957505b60a3c11b404d9a0e1bcc435882510d21cdc431880d0e4e034c3928197299a0f04a678fe70542067402681991986315410e848f18310666393812703321bcc431883b101a2bdc57e8b63163e1b648db86470a9243e4a8c41998de6218c3fc8351033230747b5834b1e0101363938d070e4a065c7f383c10de621ac41288690e6e218c3a8804d03ae30c43fc882b2a62496c68441d781a649340eb8c28809b1c9c6838725032e1d447f383c10de621ac41288690e6e218c069804d18ca075e249821c838f47f45fa8b630971064e393819303690666600924d1891065e5e486f310d21cdc5fa91fd16c6065c12a8a0f0971065e379886310560e2c907900a83271bac39383b282f7026c3af415ba3da48720a6cf59271903d60cc803e81a71c9c36a9392819b1ee451740cba9623a7a030ce5700c20b1c6db40878bba329202dd01f0745013667f81cf185100d6001821a805b0934004d38d00071cb400f8725000600242c18067005a02fc001872d0e4a00242c18067003e450c01682eb0a8a06e401a86b90d62197c2f240358372007c2f08b77152d00b6396914327e24132004c4f30007007c3d8872d058a532401a84e702f60d3c852833d0dce177c35b85c10b7a27fc0e3826b152e339407a815b06f20ef49818169032e064c05d957b25021014863805b2006118c0018af7001227f44a9802d1a520bdc67480cb01b60e9c219402d9d1e3a54749802d1ab9000e0eb804d1c7a000c70185911c01000e00181e9029a1da43a58db521e2201c530404d8006032c043804d01b603340698d40809b07a40a68fc9009a42ac00440879b3a1d6406680870e9237fc70c8ce905e9032e72680cb051637e40fb83fa85170bcc17b8e3883af296c0eb82f7051637dc72380cb03ee1082145c28b1bd637148788e108517036c2c8841b1c25075e7458e3b0b223a320e3c01f0bc905ee00f817b0bc906f633b927682f7007c392817b25ba55ec00f8b7682f7007c19382d721ea0f4a01ac01f006a177a05dc1991ecd00d62de8be1003f1c9401a81d70176007c19e85dd214a09ac134940f0c2245ec0ec86170e5a33cc28c401f83ae0764308817b04d2007c8458617002618441bf828a817718440bd81d704d2007c84581d90c2e0e2405d80b90166075c2ee826904d618441d440bb8c2205ec0eb8269003e422c0ec85dd04d6185c3969467037a02ec0618b5f087e071c1d4c33d281e10220dec17b03ae007c30882692116076430b81bd07130dfc009828b851600020dec69903ae076439685dd214a09ac134833d281e160ca64817b003e519c11686110ad6101c01281bd251602b43e4878e83b305ec0eb81d90f56086465586912bde1c943319467016a2b820bdc1d7275e05ec0eb85dd2b0105ee14c938d02f60e2437982990c221c9419e831c8713185c14c93e482f70a640bd938c86ab0cbc50a417b853205ecaf6871a82f7185c14c817a839b019c0e694c924e6109c72a921b1a610a2e1458a42863b218477c8863107647449f08ac326ed0a2e636827b1729075e30b8b9113de4f920d0c3550b7a) (ReplayFast.packedGroup 6 0x2efc0938c4702662d8c05041f3873e2bd20f7c703009a04fc22941118f56000a026c111189a013410b8c4e809b07cc628845303de582c16281110026314c0268b5b0029085e628811100261bcc4308ef910d21cdc1a786c116f6538c8b094b915ea0e7c17781f911b60ed43e382fa83e707bc62881110de6218c41d882b08a630046248c4d263e136c60a41ef95ea313c0f78c531802039c628915f074a1c9c56041ef8222313c628948b01ce2dea088c2c1189e31240f780e72c163144088802b04ae0cd439386ef18a621a441b8b89146e217c10b82c70b8a191c1e79211075a2efc59881f283df31440888c4904ae0cd4980864700961c9c62981ef058f312cab584868223044462482c188a6520c3d5848682231744025811104aa114c7e282c70ba2188c088825508a63f14160960b00ca069c58a8453020a314437988630a260e1499c8d6d0b4a3afc246840d163e37a452442c798a21bcc43182c704c62bd2163ca1b14920d4452a42c19482098c5a8411195ea17440258c510de6218477c88631056505c2eb81110566551c5108c528203065c0d383b92946040215bc33d209e0e541cb82b727ed0af6246810485770fb408242a3a626276415983b91c9252a4803428b867a225213ed5ed218a16fc2618f1b16a5091e6b8849a84370c8462942179712217c62540e781ce313a108c34f07f907ce00982b3073239241dc83eb1d39037606e82170b2d0796262802109ca4ff40f285c11b1607ca0f2c33d2316502a039c33d0dc2533403986bc809f0f0419e94cd0e4e359c1cb901f009e06320e9c14904cd064e614893315ed05ce4bf8cde81db03b4119416f855a54841714105820a1cac60182112062064c6008fc102de07946059489042230140c98247043505be08287291f821534a44817302de191cab5936c82df05cc850816f26da302c1599547032e0b8c1d6870c8397044c7d24193820a1c8c082819327ba05ca0c9cfad180a28bc5768c0f13a252249b68943057609f4604416f9f8205cc082816f27ba30120b7d36d02e6072c2448b8115da0ce40c98c0f0d9a300c0828729181605bc604818d0b62192c0328bff0aa647649288879082a215c90183e482df05cc0e5848915da2e044648c03032604142e2816f180252bc03280af17fe105428a81d312b5072e5768b811806064c607817326da084460294af06721b340e587af0545072e145880f107a0aec60081cb278247cc1d68415033a0e647a082a118124814a498bfa857704143948943181605e460442a38d9a52bc1458827150a50e426c9412851716b42d88c09128655ac0578c010c8e10549fc424782923022108c17327ba04120e5c54d039507de4b98bee82e7301c7e081e503ee05cc1088c0882e704143958172848720f411bc4bb1509086e6048c011806532c5fd417383ca12ac6058173020a064c0fb85e703ca124433a8ec10dfa3b92108cc0b0422522414c8149180907de0fb82118326303a0fbc1e518161944a4481f7273621e49b68fc110561eac602916d1aea213a0fbd4890bce0eb49b6915b1e8107963948104839712ec8f341938e4604120b9cbfb091e300a082cc0d0de6218477c8863105652240c987031f8205cc9b68ca305661eac60281050363551c0cb83ad07721e4c91c41059f8205cca44936d0f5630340828534832f023c04a9547067a413c89f8d8f035e41aa0c9cfc102e64db4a4487ab206105ce0b981971f8105ce60681930de6218c41585d10ea205cc6569439241d065e60681930de6218c41d882b181216c4907825526da0eac0d88c0d26da064c00986f310c23be4431883b18120cf45618b111056496436088690e6e2c14180958b032d06c60c98c0d181216c4360905d145d065e0248c0a832730247e0936d181a064c0cb8c050006004cb0586f310d21cdc0eb81b10395075e5c8826b04d20b1404880150b8208820e5cc0d0326065c60280031816327c14c8c85091e241c5c8826b0d0a12440e58bff01562e94ae88f4b1802152474c41cb83860194379852302d227da0d8cc0d0326065c602800318160a645c8826b04d2095451781c31ef62dec325958710c621a418a831f079e4c1c3d6880d10761cdc90a83ad0a9252e4a778e9908ce16cc03286a7033214144808c81193632543fb8f052a1a0cdc80e834c8333207457b4197a3063b2a0c9caed180a3034a5780131f82303437988611df230243968c0b0e4e2e44134826b2c16303c9b686c122c2561c19e83ad180e53bc3fb80aa806b192c01a4185a0ea3f4c0f14133856604ca0bec3271ff9054e0988e84802b11d404886e101922e4400a82690c423bc45bb9566829b18840924035907a21ec294401f803e42c401a4115a1aa2c22082cc05012f1cb412b4091809a024404b81150de6218c415937724b63f0204bc097020904560269386812f024400980970dd604540a683c1067a072c0c4414d809a4e3208ac727012206d402680d301221c940098097271a0f0419e949919b6533c1ca82bb207a0abc0d4818506f206e40be865f166a3a7400d83f90349041602689dc812301343758105012104463758f590e4a012a082c5bf0bbe1bac39280970c4102a62df86eb2815025e02680970152199ca488cab271902a604b804d0e4e004c0da81a12719025e02689dd009a4e1c3798863249a))))) (q (q (q (ReplayFast.packedGroup 6 0x2034415920f074a30fc54f82b30b8a3b343218c452696105435483a7248205b44eb41c183821cac62141c184c60e7c5de882b0ba2483c1d28c3f153e0d7c1598ecd2ad631046228ae50c8e0f3c98083ad062a46a20b5c2631469058619e818d01361cbc3708fe703ed04d635d8f152ab102ce738827102c100fe0e0803f039207047e886eb02d6188403181350de621a43eb81ed0082003c28c80b30bba0e7cb1883ff048a2e3c22682be83db01442088104826b01dc287803f026a003a0e0c07700c602440b5800f0dd6004c0e081d10a1e1cba0e0c00f020a177c15385c10b7a431a0ccc0fd009101de03181c904aa01dc4a08a150de6218c13f813d823e020e19586ac80ef020c082816b001e072403b80132bda1bac031809107061bcc43487950e6e04f402b8e070cd632ac323922712b904f67f582551ada0a7c29186210b4a17dc6b486831add020e0e4800f00ee05ac03180910026095457f8bb312da43a4232407782d6339c03180910de621a43ca81c904aa041409381c100ee0e944a6871d010648aa03bcba114e9018e007806300ee072409e80132bda52449c6826b04d24254af79432829b0414153847307e904f603b8063039205ac00786eb002642c42df8621027a385c16685fb2b8104f600290b120463a1c0f6413583a2004a092cd2308e653e203bc50d029a003a031c00f0026018c286812480c7003c00985bf2bda01dc0e4825502d61bac0f990b1258a1bcc09a812d10c621a443587ad0e6e20940e884ef2c6213e41228347027a018c57f8af703323c3c397961f043907ce0078509029b004c092c1d1216101de007816b0dd6053400781c900263f8c5ad8077024a0a647438f9703db3f8c3198f33098608ba0e8c6330ca907265c8800e82d7003c0b581c90c22004c5c88f971105072600790b1002505ae00786eb003d003e087825702ee05ac39381c904c250643758105021e05dc0b582570392144c3938261079a0e0c79b93391d5635b400780572a5d0726082810f024e0fb412b816b0e4e07040bb86eb0056208461181c90a1e3a5c60941c98e4e0e0c28f8f43079a0ebc75241c18d821b1c5cb416b820a043c024816b0122049ca9887ff10d63dec7798b9682d7043c12b8105005605ac284947d07d21ed43768863105607020b5c10f02ee05ac01586eb04ae004c03281c91e4e084a0e4c72d0e4e01f40d38135025a0a6c0328369068e1af43748f270c0d05ae08782570a26043c024816b04ae05dc009802b03921cb403e81a709c9072612b85090f6a1bb4430880302d6105c12b85090282074469393aa8383282c2ed410f821e2e3410881c118760194a3541c1971a1b1c08281c118aa1bc4430880310c62034108810f002607244b3813103da07be8a7804883db152c25e8eed0d9e3e4420a8c612ba631920e4c4e70dd605a429041c1a8d6043c5c682110dd60194289872d18764a4c1c18967028e4ae2087c1050dd602440098c2b088a51ac8fe8943021e012443181cf0ff23eac60c416d92860122087cf7b1755039e174804881bb4d5cb0480dd03da0f62068c43709050286af6808d043101361858a928093039c62580a1009a2e2411d8049189a03442a880a5146d01260738c4b03de311c0248729189e01345c48105038228da068c0e71896043c4b180a1009a2e2408280d1146d043e02482f50092144408280490e52313c61b80e705ee312a073c0a127ba0122050c0e7009204140508c4f09260bd2073c04903e631240738c3700920b4c629810502da1454087873905e905b602489630392043c229804d171230dc4b1814702da28dc082805706fa086e99c8d46839304141f68af5058628da073cc490392312c02482d318a6041410d810f07da1fbc62685c50d0228dc57a8263073e0b04a968bbf062a039c6f68bf726250b0651b804905a6314c3f78c4d0d02114c131839f2a5a2efc18a8a9501cd072602482d30392314a026c04d04771bfc024421b95ea114c0329472809b012417a821b12c628dc57a8105009208ec0268c4907ee0b1a026c04d18a608ec10d8963146e0b046258af50092142c0248729189e0414229810f074a2a8414c8c151b0a1f546c9423b946e041410d896300ae012411d858f0e063aa42c18301a61635aa10dc0490e56311c1608c4b0e52086c62742f7864208ea10dc10500921444391821b186d0b0602482c127ba3122160c04903e6012416082f58e56311a160c10500920b4c6298493058230dc75486cb1e9e2ad43238f4d18990b0651b804905820b1e285810e8583041402482d318a62bd41318731189a1a0446f845324960e7c18a80e7177e085e0cb8d2a83e71ca462741b1856606c20f7c72b009105f67f8916328a502863948048812f065c1dc404d8e0608ec024c04918a61c94026404980921c0c0268453027e3122024cc510092025c026404995ae121c0268aa1014218940018048822f026c116833d214a3ec4831923d08d606ac1df860c80930cf462886f310c23be4431883b01422b0c6258c49014231443798863107620ac02684530092136c08b907d1829028622980a118a21c0c026872d027e2a840038c4882a7026c0be8b6f02a61cb41d940a181423144026845300ca313461b872d188e4e8c1d68af52a8e505a050c1ef18a21bcc026845303e61cb446f8c49189a) (ReplayFast.packedGroup 6 0x26c089836504aa4cec013943a82f71bcc43187f9020a0124a988153007220ec415800717b6136c9be4153807200ac3798863000e17440a9825506ca044c9a181cf02f6001c19e8f59056652a44de8fa515c105ee2e880070072054c379886304aa073c9a18365022605ec9c641cf84e2492404c8272833f3f8c565415382a6001c7e2800702a60a8c9c64153800e054c0cf938d03770d7c1598400833f1a7c9574153800e3854989938c8237483c9bb4115a41e26fa05ed57f24ea10a40dd408d84c628b201cc02b000e17441308153011a073c0a982610056001c12480390862019c13887252ba6045405e8099249102f61f784d30e0e44ec103811b21b63df435880c50e3e0de201cc02b02a6073c0038261017a00e40488af7033e4f8205ec02b04c2054c0e780070e4a012457b86f310c6203405e819f84760eb4aa3938c817b2d2405e819e839f1cb40a98261039e00aa138c2b10845073e00385d1011b485c046938c82a7098437988631056001c2e8809b02a61cb47e286f50b5a05bc9578fa52792011c8134153800e098404d802b0de6218c3758af704e21c0c11d872f075a2dbcaa3815317ea507c0e784b70092045408d4153800e1bac0a94271800e098401586f310c61bac4d38049039e09c43978153167509c657b80070136098401585d101223d64392878d15fe3f14082827322be0c54235426195fa001c1388aff205a2c0c1308afd00561bcc434800704e22bfc7aa864715ee218c415838b04aa20ec2d89221020a457c18a82e105ce0a8404990fd082a116478c93f3271909c6392826100561bcc431882b0716095441d8afd000e16c4910827100ce4e32138c6eb15ee1bcc024938d067a4f8418e954b271215343729387075a14bc14584b722de0e12130c6f310c620ac1c5825510762bf400385b1244221a4130872d15fd0986393873708a24f820cfc9c315d6067c5a44249859e001a046caff0de621a439b88631056001c159833d295251241cd808d1eb223ac5708ef5002e3ab400585ad0bae095417083150d0e368c9f0423b8de6218477c83cf1f024e24323823a82834c8402440f9a14a03e415b84a108561162003c0070ba21bac0714007828202449d5949129ca462412b80071ebe06d4379833d16c6552c0248fb515350506a4891890ba2003c8528249036a050426194950b9a172c5024249a922462413080490e4e09c20a0c257292246240a0829b0492012214dcf5f04ae462413894d1220509c68c493ab194609c47bd427f8e5a339a138c2712922462412b8f5f031a1bcc19e93890a9a08f41d6852f02820e5c25b86e7035e44a476a4271a31217442848141047a0cf4007424583fe472c84b423b9bde0122117c3e7020905ce66f8cb702e637c210ec0231595086694d80488423073408b41f7835e0acc20e80af0c8202142e2959e83e701641dc41e7891e533c0ce870f00923f9c4ee41e583ca30ac0f3816113b9079e0108c3b0e4604146348c550926079a0f2cc6503a730c419e80ff0086074c36d856a83a718845f04179a14a1b8403983c116b606a20b6d0a503c905ae19e8269055e2e2c38840ffa14a0cf407f918a82931ca4255411d9d663abc2958e28821b039c394928d15e60e7c5de811d1876043461f85b1188205246098a3502da4f344258829106605ac622864b02f218b46438048821b05040a480e70e5630e40868bbd0566250c1b48af3023a30ec62081410292304c51a8d8d02da0c544258b98823b050408e928d0f56424a08ed28d212605246098c41023a30e42478c3f01ce04149ee8c3d0b6e4b3c3248aad10964f5c024883b082a18bc0e0c2a102e105260a0814918760a649464149946a2bcc0b58c4501ce0e7c1d283a702da2ef454f89d71096026c3958729187231040a481c1187e3aa41598d2b11420c5461e86870c8e57920b5c72301cd047639580e795e64a1c57981f301ce30ec14c811c81cf310c0fb8ae503e6074c431883b0ff220ac0828af302d6258446c83a5153e026c1cf84db177a30fc09980e7170604c409341f783e62bcc621816b12c202441d28a9f06ae1c9428984be83e7074c434873710c604145798c4302d6258446c8c1303e604c403181f7188a084461d92e50e4a31041cf848d177a1a2c039859a84232bcc0b68a3483ef310c0f9816b12c2074c43487d7020a07dc61d840f0a2630e20fbc703188607cc03181d310d21cdc082813f015631046c28c3c83e704145798c43024e02446228ec5074a30ec0d88a9e83a71bcc62141b195e6310c1cf83a7177a275c08887ab188230fc0099587015630f20b6c82b02da516461e416ba51a06c461d816b024e024457290930de6218ca428c130ff2039c08241c180ce0ba462081d3187d039e8d9953101ce30fa0b5c1b102d630ea0d8c1b115e64a341cf8bbd02d202ac61e8af30de6218477c886310761bac1d28a9f0f560e1461f8d0f03e505ae375816a836305a403b416b95e6310c946816911b206c40038257153e1bcc43181c1187e05ac1b2839f02262ef4159819720f20b8a0e0cc430de6218c41581c1241d07ce8718c4481bb4d5c1bb8b9908de0bc406e41b1988606c461f86f310c620ac0b5920e8363310c94688d9074a1bcc54f886310c220ac77c8727188a018c0d88b4c838305ac579416d838230e4131839f177a)) (q (ReplayFast.packedGroup 6 0x2447ac8062804300747b28011009e163c37580030042018c19e90a501fe05ac4ff803914de1b841e081d702da06a201cc02100c61bcc43487371eca007407f90a5020a000c5208011009e163c37592cf143e29a41d381d7135500867b2801d000629041628011009e024451288a3074e024c379829910d221ac5298737104a03744fb4011809e00442a980391eca007404c80a10006290403781050926537c52b8a590042018a008cf65003a00e404c80a11ef6218477c8003148201bc381930729c6004452b80ff00c5026600e80390d823d9402780490a9a02640018a411f22041204cc0490a9a5534655406f803a00e47b2804f1ef601bc2df80a1033101be04c801d00de2e4412a804f1ef621ac41288690e6e00e43608f6500062904058889f15fa293487483b081631b040278f7b10c23be401c8f65003a000c520865300de21a439b82c52a16538ca5c916116f6226c2ac849705de0f6204cc01d00de2e440278f7b10d21cdc01c8f65074e02c44498a170092040c0018afd2a162902037c04f1ef6218477c88690e6e00e416287031eca163c04c83a7112202c402480671dd229040378afc81633dec435882510c620343fc89ec8133007401c8299009e3dec435882510c23be4431880d0ff23d941c38887013201242a69101241647cca7992b522a63e04236877b03e20bf406d80b08133007401c8299110e013c7bd88611df221a439b82c50e063d942c780671dd2290403789ac80733d94027858f0072026402487a315cd0266027854d0072281c7b283870b1e3deca798875260e218c435848508d20eb417e880d104a454c06d81eb08b2105403f852d0a6213040d1877b0162369444340399eca0e1c02780991ef6218c430886b0ff2203477c8825007201242a6900f241647cc88094f3256a454c43a877b03e211b422382fd01b6226c0584039803a2e445038f650072267a04cc01d1722281c7b280fb134200e40248099020900e60d9803881f7281c08280990092282400e8b910e063d94027858f00c6131480a833d0dce03ec5734099809e00742c786eb200253cc520824d0775024e04889ae80fb02ac832404f8636268c0038a3b14721cb4520871d058a1c9c7b287ab0de6218477c88690e6e225c522806f147d00e62fa907a805f013c0a1401d9476001e003801d0072026435b84c7098a00bc03e86f310c620ac00e802f1d3a095408d402f800e024c12a92010132001c01c802f0d66007426286bb01e2406408084c30d6e0b841728093012a3bc412985c917161c94396869b0d2a160c08a8afd1646155208ac099096e098c1a48a3d27ea28fa017c2a1012600bc3798039013213140248007003a03c4431883b10c2130c25b81150b6233d208ad20515fa0d2408686c50f75024e37988631056024c01740f1898a131c35b80f0820300e404c84c5098e1adc00e8007002605dc078c359034d02662e88099001d02f617081c505c9026601c84e50dd6007404c8e9d007204c41c280bd0e5a16940829339257e0a9a05ec0070132007474e80390dd6008458a40998de6218c415802f04aa024e2ed808d87d2041203ecded271900d621b8a28805f023400e80390ba21bac00380df005e01f400986f3067a218c434886510562034049920f006a095474e8c23299e3f9c0ce80491eaa191c9f985491eda304a049c01d183a01f601785d10126003c340800700721c9c03e82b3003a174419e9449227e02644a18100813300e400e8e9d1b9a528ca1a84e48127001c34086eb04ae3d64397402f807200740038099011a00bc0bb8e9d0de6008412a88631056483c60f872d1846304c60e8c17206a551a017c01d183e00e40038065011a026400e872d04ae0434611833d012600bc0244099803a1c9460f4093898a03ea046c01d097100d63608034803b007401cc1050de6218c9268126805703c470a401d800e02340a9802b003a05ec04d80bc803b023401c86f310c6001c00e8e15247a095415581cb06c90076003808d005642940a980390de6218c00e825506ca044c5a7914f09ca50ec264809902b10076003808d0056008419e90a502a61bcc431883b0dd60b9c170809901260abc778819f02be06946c5801d0766128408a937682bf463483240bd867a4294375817b0132024c16c839b137a057c6e6845909ca02f41db417b88be118423885a5194103c695785a501e21a7c25f415f867a5334a5489bd059242043974115800e116423084150132024c87e80bd05420edc1cd89bd02bd02360a9810500721bcc4318007022a073c0bd839f17c601940468bdb07da4ec20bdc17b039e054c4e78038839f00e41d3802b0de6218c41d85b1000e20ac90782552442041492d8115039e272c01089cc839f0e7c01c41158de6218c3fc8105168e04540a980391056073c08984b5073e453c5ed41cf82f61bcc4318153007220ec415800706ca0e7c04684db1b2105ee1d38038822b00e41cf803900561bcc431811502260d94131800702f600845158207022a044c01c86f310c616c41b2804910c21b1425e81ce840f00e43798863022a044c1b2826302a628b208ac039022a098c0bd815309ca28b42d8803904c600ac0038021145612dc01c86f310c21b140e7c3490f75045600386f310c600e40a9817b039e20ac08a41cf8136073c5a7943a839f) (q (ReplayFast.packedGroup 6 0x1bac00280130d6217344ff803b03124f7c81d403b809e003c19e80050086002400985cd13fe172c35b86eb00961cb413790a50c3e0044029917700b641ac11081510076147a029c0090026172c0028b2e8027010c004804f001e1bac02590a5067a00140098019002e27fc03786470cc6198402982b7075a02d4045818916e604bc742406f800a00248ad863c80b700648bb85fd1fb23d8c6aa401380860024027800f0dd6012c39686f310c62034852833d000e016c31e863f082a0ae449b806f22ee01cc16580290a3e004c0444073809e003c19e86eb000a187c0218009000e26d421a9273217e25ac1b18ec280df1ff41cb804912d6512a02dc0430012013c00786eb00961cb413790a5067a001430f80070c8e198415b8053075a1ff44f390591a3625ac983818f1cd5014e00383cf18d1013e021800500121bac2df813f2815010e0279491000a0024375804303b21882021c0092162013a01fd26920e20e72017cd85020900760ec90b080271054218804912d627ca002c013000e043c002833d005d0016009800508f200745098008800b002400280090b8a1b9401780218d7a363c0578021132100be003801323f9008605782b31c3d001600e86e5000a1aaa00ec009003a00bc00285c52c06497c024960d012254e437286bd096e1bcc43187f90026001c01f8043016a09b4010809b0ebe044c1428f6b050e3372021c009003a00bc021803f000a1714b01925f00925834a9c86e50d7a12dc3798013018e014c1598efb00422db47c240218122218477c8863101a001c0104053801202443758aaf0e5d010e2e29603016e03041568884807f002400e8013000e47f407c89dc805f00242e280132c1a497c37286bd096e1bac01780e3000e488a017c0090b8a012404886f30026001c1438c68803b0074009806e803b00242e2925f2c1a346c00e402194062f2c142401d801217146f681c7002700242e2801301561b9400e80210d7a497c5c391428043004c05580092bda00bc19e84752311007600e80211722011492240218dd6002400980ab003a57b4010802f87fe5562010d5ed2162431401786e50b8a1af428784fd070a2fca00ec0092162002400980ab0b8a2e4400e826b0042340c92f402180422e1c004401d80422e44004801328ba171400e804300fa016a00ecb912bda02ac862801c8043002400980ab218a008423a85f7048e44f2017c5f905121292010c009002602ac01f86e528ba00841278971208a3e1c5d686bb2b72014a010c6eb070a0084004801301564314017833d067e04dc9c6402f802602ac00495ed0b8a00bc4b8807325d602dc0608309110900be00480132bda1bac017949080e700245c891bf00a717dcab6402180125494004801301564314a2e800510ba12cc0728021016e17142fb956d237e013619e963080873e5c5c8403f87fe09f2010d5ed05ce00761ff8a968027517400480110dd601340e4810500c6024400986f310d21f5c1bf803f15ee2bfc249801d03da0084255809d009240045814021a96217dc20580532ad9007685880088027002403b90b10a1e0742004c01d0dd60084126801d0026008400481b4803b0074a1680138132004c0398021003a0a649f0401380e6008400e80130132010c04994188087007402180730e5a1bcc431883b18ea31e4637923f16864f84a0c84150381010e009802100e61cb400e80430156308c02486f310c620ec63c8c6f161a31d2021c02117220264135826900e6010c00e93e0808701cc00e802100861bac0ad9419067a024c895803b02520b4204cc073003a4eaa03ec5dd0dd618848ff8f972a8a02aa039c07d00e6524203ec073271a004c01080731ef6007419e8093063901ce36080210e5a01cc5c8825500fa004c082809915fe2f240e9809321d2004c7bd88611df2218c41d80a11992438c66340a19ef6218c3fc8a8d12da143c0864099802602647bd88690e6e561c11c8c1b15de024c24a409980263dec434873715fa0e7c60e8d8518d62f1c049c0ff034101f6039827f1ef621a439b8011020a024c5548239153501ce008807d00e6024ea768ee280e701f4010829900e600447bd88611df2024ca71947e8127024c009834f009215842af873516f6229453a831f06320e7c17640939ef6218477c86c122c21cd203ec0210e5a0362039c4810043013c00e800718d21b0401080130de6218477c88690e6e0d3c003801118c6238c6328b7b29724584a71831903f20bec3e383b5000e478a010c72d004101be003946a8043004c00e806f004201cc03e86f3067a218477c80990126012496581b3075a45048cf4099800e31a2049c865000e153411e94a116d2024c0328cb9083233c2049ccd7083232d203ec013067a0842037c00715050076037801d0e4e01ce0038c5480df1c943938013012201bc06480ab19da00743758099050901bea48801d00260244375806f29322d6c039818d25b63d6a037c727050900763928091003a0324009806f01561bac03e8b910132024c5e4409984d20cf40b689ff02f1024e37988690e6e3fdc049839f15de4ac457d4093978a4ac45dc406f8122007400980070e4a2be4037839f178501be6318c65019230ec2c784d703ce079460c404f800e2772010c00723f900762c781b480231c740108f65003a1eac00890570073) (ReplayFast.packedGroup 6 0x4c629284d48237149421f41178a4a1102024c541009104562a18048821f151402441078a8e0122081c571009103ce2b9804881c315fc02440df8afa0122057c1b3009102b626880488153132c024409f80f204d204ec079032d0266850814480eb130c0db4067868241a2022c485029d00b62db86c90502106425d883d2a364f6ca4f401f8e4a1cb4016401d9e520d4a00dc5790091000e392800300361cb4081401b8006006c00e80de80371cb404c872503762abc06e801b214a0efc19e839b00ea067407e85af003e34ac1dc832914e209541ae8641082a10dc02480af0a624d24407401f8132000c0dd801b067a0e6c1de83bf214a065c32e90e105ba011400f81b9054a276c3138241015a1a34a9e802e803f000c39280990376006c85281970cba0cf403a83bd077e51ba00dc72d0132000c39281bb132e4774079801f00ce250c109801b0875019ea33865c80372abc07986e923ba009400d84c7087249cc04f862712a202bc34683811d85007e0018725132e02640dd822d07720f4c35c838f0c864c8400f8cea8007000c04989430132000c04e82e52402019c07380951e1e1e2a001c099013a0b841728081064e0ca490080670e5a016c00180fd0e4a02a407080490b02041c1df90a9033a0324038841904bd041e02483d3132e0dfc10290bf01db02c408e40e181c20f4c7fa838f041a320a054c7250132027417083270652480439680a901c20f4c07986bb071e53242a340e1a09e024c175817081531cb439280af0132019c02d809d05c2160c2c086950d36155204ec7250139028e2458104813b019c04c872d075a02a400e804f155e037407e85af04aa1b2403880a307e61764049882912863be404e870a8153000c04980a903663d142fa82728153019c12a805b000603f402480a9033a032403884bb148d02a6049809901c20e6c054809503b5039e1a28f928153000c1a1827280cf019c04c872d01c2024c088902f247a485c102869f021d0266049809900920e44070810703bd026615980e70e5a02a43818525012600b404c40e78722038407340a981c20e4407380a9072203840768093020f0acc1c883090e5a1c94047919f041a11fcb0c40ed83be024a054c09305661cb4392802d0151039e817809281c307fc07080e70e4a3fd2073c1ff01c20c9c19480db214a031c1e090ad075a1cb407680e7067a4294159835d155e35c46c789ff0d624142073c11101fa016c016811b022e013c045812700e205f407381570131038606d80e1070a038408382e30722465c04941078e5a038404981ff011e4ab2070c0db0126038418483bd045a0b84042801f02290386083872d03fe04cc11a94ff01c21c9469582e3071a48548ee8111005a043c098905905aa0cec92f413180b6532456f813082674854a028725132e085c3968107242a08943928111280a265c19e810f00b600b408d847f26c204c602480fd020a02c47578eb30a4e106490f808282370c1c154410f82660734a3b410783fe1cb40778233020e04440878309045a0b84042811583aa4302087c1ff0e5a485484080ef2109041e0ff872d01de08cc392912d196248f47d74103812600b6032802d01b6019c2c194c9292500b6032802d01fa01c4045810d00b604141f48277133a0122080d34f00910016002817281fb001463340fb800a25ba078c0050891038e002828281bb001463640db800a506a06cc005195d034600283a08193001461940bd800a23da05dc0050a9d02c60028808815f001421240ab800a2122054c00517b9028600286ae813b0014a804099800a262a04bc00526e1024e00293e481230014677408b800a3172044c00518ed020e0028cb680fb00145cf4077800a2c9a039c005197501c60028c2080df00146664063800a2c0202dc00518e5014e0028b94809f001463d404b800a333a021c00519f900ee0028bb4807300146714035800a2ec2017c005148500560028ce080234d94063400f872250a2004c6570175001e9ec8048800b003c01a804300ca001c00480050ca9003e008800f17e9004601c86f310d21cdc003803500860a6400a800f000a00445778fbb005e5062008c6f310c6001c5c88255001e004409e8e068023003c00886f310c61eb40218007006a2e4412a8009002a255416d80390d0209a423a95ed0dd62e0c0898129069a1e24a0c8337225606c201cc00f00721cb45e44039800e010c00a86eb007204fc57f4039800e003c02180150dd60e7c01c813f17f100e600886f310c600d4003800f00862e4412a82850106044c09e8e0704d200242df84752bda005407e80492a7e06fc2a480d1260e162c32381068023002400385bf000a2e4478386eb06fe0004008803904f6003c038832e8073001c00280430dd60dfc00a800f079a573c6688eaa800f001c00791fc806b003c8c44015801e4624048806300861c9c04880c90dd6005435b8b14802b1bac02180090e4e02440648521001e005409780950f1a05bc01a8e84802b002402180910e4a582c00a80050dd6188437087270192004429080f5026200e48438f070d7603c48289170807302f45c58d5505b20c5a00ac2c50dd616fc00a400f8012003c39280050dd600e4054804a802756ac1488b3329c1003e02180050012013c00790a500260acc7db80968027013c007833d0012)))) (q (q (ReplayFast.packedGroup 6 0xd407e8dcf00b616c439685490022328c01684b70d760e6c15082af01223bc4420800510264644038402d8006007c01d803501fa373c02d85b10e5a08342a483ad0022328c016802501ce017466080630542054404880fb107a20e43fd887d00be1a9425d870b0071017e002811f0087137c038403b8b3a17f2016c0030e5a00d400f8dcf041a15241d68011194603f4115803b0086265c09983ff005a016a021c05b0b620cf41f1839b01ba02ac1508091152220f406c8827254900ee001801f041a0044284847f0265007e1d680110006328c396803501fa007c021803b0a1244a428980fb02b60174040805b00be0234025806f00ee09741f180dc8103328c1598fcf062242a202fc0030e5a007c01d8513194644a401a815b00ba010c008862500be0cf41c089970101017e31280fd07362b7415083e301563d4a02ec12d043900ee001815b00be000c01a80110e5a03f401d833d073644fc150805b0b6250dc048403b800600ec1138229008600446518add132e0e0c35c838d00ba18fc040c11b023900ee02183ad0006328c2fe81df03ba044c02f808115ba33041a294230a1e00ea040c081000600d4008872d01fa0cf404e839b00b60a842d88091107a21043fd87eb06260fc404140918c5e48140a9405f806a02c2021c3ad0022000c6518035018202d40618223077e08247f7902f0bfa010c720822b1eea04b41c180ec8087000c2fe902f0022328c3968035004e00940218509193a19f405886191f9e046c7174043804a044c2fe902f002200d407e803b1ede061407d838300ee02346b2403b81e200d40088ca301fa028401d913f1f9e0cdc0318647009e1c2443c87ad0ff2215c1a685d30626032201dc011014203c4001872d006a03f402d85b100760cdc42b887901124584027403b806a03f402d85b10022028407880030e5a0e6c150806300be18bc9d4883d00862b6c01d405f8196016a00fc00319461acc35d801f044617f477e90cd0455007e35d86b3219a004435d913f0006328c00f805f006a0e6c1578091012a08ac2d48efc8123077c0f0822722d602c41c2811c80bf0f8408b401f8d7622d41cd4011800600440ef8227003e050402480a90a3d007e0018ca30022077c02f8229003d017e1cc839705561aec88e8103009100460018ca3012a023c019810300be03cc008405f99460254019808f003d00ce0038049015a08aa00fc003003e373c0818ff90121007e0af800380be00cc00f80af0e5e000c0bc4091815e05dc1cd4033803e02bc159839900061cba00fc0330122007c15983990006022200fc05f0066013c01a80fd00b6038c001801f01fe106403840ff80c60e64150928b0b6243f40298243024d038e04480918d021cba019c72f033a05ac0388003009e00d407e808b0066016c2d88091101e204441c920505420e54031801f067a032411b805280671534001835f1e82534caa380dd082a191c019887f2261024620c9131287a5434048806518510216025803901b204f203ec0851f9d017e0b5872e806b00d40a1805f006a04443d5805b053201f2065c0890c96013a03ec0710112013ca6d810d057a0564284822f019100b606e80ab00e216dc0278ee7005a0434284812680bf00d40888ca3015e05bc39780f30206168c2fe81df011e031c15580e7073608ac35d83db021d00d6393811105321eac0bd805f00fa00d4a6693f3054202ec95e80dc8177191c02d85b70c5e0224045884100e205cc3f58419062a515c882403586fe00d2052c12700ca043201ac07d022205ec39382990f56016c052904705c24af406e8eef0069029603e80a501960b9a052c17b00be01f405287ab0532046c088960b0e4e023c25880c7035602ec0a28eb6819704440bd87ab0532046c393805b23ae01c420c80891da6022a052c727016e55d41e182e107ae0c1435a872080fb05ec393829902221eac02d807d018a55d4a54811b019501f61358269022205ecb0587270f56016c14c807d0172046c05285bd01960cf407f940f0a31032e1bf807101161064044848f09563ada052c26901ba0a3c071837f005e0294029407d84d204440bd805f2c161c9c14c87ab00b6032c06e828f01c600d61bf802f006a029403e40e38dc20cf4a6683c119b60de40c48e4b05b60602065c72701960cf49f988310ce1032e199837f005e0a3425580bb1fa2032a01ac37f0002037407185b7014a2aac01a417d8832022406490c31022022c3f4883e82af12ec064405f88fe1eac02d818f08324ff414c81570e4e044402f8079012a023c25880bb1d9208bc064806516b1017e0c787ab0532055c393811100be05f20c7c29900e1017e9fe87270222582c1bf818f067a533c78b92bd035e017c97f418f86fe0e141e08f1713064bfa0bec4ab0f9105ee3d58299015e05bc38c8179872e05de35d944f021d05be057816d000e012403f86b707c205ba0b9c171050220ec42580891672022a0b8c649011105be54b85e282db02bc08a416b8e52000c7a487251946026c116949329924c5c9579039205d057e057815ba74e40ba03bc07700fa012c100807282b3526c42994b882af11ec08d415380de192c025414f9aee222c6a541459d7a14ac715413fa3ba265c259413d89761752082c413020904de206810480af015c082413589260412099c5250b19) (q (ReplayFast.packedGroup 6 0x29615d8eb48143007c015805d00ca014c4ee8263014203d4731811303362fdc83784028143049c1d387b30672271202ec231006a0284018c193026a016cad6803100b9028609c804b250a049c04ec2bb1bbd0266784813700b5025e40b8264812b0dac3288d1c8127028c15e8c5a807300e4255805a8123028c0c5400f93d2028c09a89f0800b003c002408f84960012046c93f0009022eb088004811352fc0024085a93a0012041c5170009020637c800480fb1b6c00240778dae0012039c613000901c628a800480df1bfc00240658a220012031cb8b06cd017e85b90b280b7016c002405da66e253202dc6fb1d7d016602b8d6c80a71bec002404fa4ba07ba024c00500ae01243808d42809700143958c58806b0c3c01a404980ae3512022c045008f01b403580b92c49011602b8d4280870aec08291510fa500fe0d68af680771c8c0024007829e38bc09b8006807304d415e8a4a806b08c4198916680674f74002402f9ac6397414e8e9a805b2d844ea89c080571ca400240218292001200fc72b0009006e35d8e66800b00140494015823a04dc5f540119e4e002c22c400f86f635b4394837b0a221cac0058ebf026e3ad2005c1250955001e7188ee10a563b6a001c50b0126142c03280d10a16000a002c0db0007025c0038003299a002c15094cf015e0cf441880050e4a00d407e8727001e191c9f98549003e019423f92fe8017000c00380050c4a1c943938160800f001431280030e4a002c1e1800701361c4c00880af07220e3c91e8973208e4f2400a4011800e40bc001872700160f141e1801100361afc5bc80c680370044003809b03c240bc001800b0e320f141e180050c4a02f412280c7280a011c0779423006600560a5845c8023001c817809b03c2000c39380bf29fe04a4097822b084e117a003c00300161c6400187270006001431280630e4a00d40088015015e01240b68007015a01fc115843d0bea17f47ec8cfb29fd005607e807108320224045812709760fcc41f87e7104e1fec996834b09bd004601a80fd000a018c03281010042022c2a5810c801753ec01a80fd000a000c392800b0556005416b82d90e4e00ac00d80110a9200bc016801f015d00b6001800b002a1c9ca7d82ab05b20b5c015801b002200bc2a48725006a03f4002801f005900be2a480050006018c01a80fd00ca0084057802d81be083a00dc00b0542005416b802b00061c943938035000a189403186b50dba1b7c1cb80dd015e003c05d802c8023002c00a82d70056000c0088720802b002c00180151c2a00bc36f801b01360abca7d902f22660e4c4b994ee805f000c017801b80364aba017ce1500061c9c04d82af29f640bc899839329de322c4b98b1501a5006e393872501de12fa00ac00b05560a84a7d80050006018c01a80fd0022005400d802d015e0e5c35d83370092043c06f80e1082a031c87e808f107a0b9c0f087af04aa48c2016c725005a1c8436e817101b900b607e8549004316c40298071021a0ce420c86d31e5d006e39280650e4e43e42a4801b003f01c409383f302f9005601a80fd000a16c400582a10c5e20f44138063279a00ba008c03501fa00142d8800b0542191c317883b1096000c3928727011602241bb8070801f000c393803501fa00142d8862f1082204c0ce80af011601c4809950d0149002e01a8395052a53847ff80030e4e0e5435c86b50d760e6405781ab006a00140058725200e402478995bf03c5002e3128725018a0c14390837f25fe4f5430d8fa1265d00160018725006a0b140e1805b1d9a07cc7ac82b300b20d9c30d837f00023a246e082f3047e423401f8d6c8007000c3968ca3000a06ac0d78011001e0e3c00a805b003e00b41de809d1a563c4c899906b00161b9407c8020805b328c7fa8fdd00f9005600280030022003c1d680af0356067401a80fd002a3fd491e802d0072142407880710832013c32591611f4e476a01cc5b1007100b6001872d01110056312800500220e3c001800f015e06ac3968ca3077a00b428486e7008a010c00a84bb00750116396809b247a25cc52790470295010e001802d0a1200d407e85b1000a02bc0ce8039810a192c03884192a360322016c10d00220eb400280af033a46640274011800600442848005015e00b400180110a120014057819d0e5a00d407e8039072a538435d8337067a03c4a08804300b60d4c00f40438b6220d44078eff00e100e60018509000a02bc0d5819d19461cb401a80fd05420acc02d85b1116a02444208839102621f477f80730096470c0374011800a02bc0089115072a016c1558039007700d407e85b1000a02bc0d5819d0006328c39680c901960964a8d8071082a0b24a3b40398976049a008c005015e055c0018005072602bc0ce872d0022203c01c805b03ee105487d8126807321344078eff00e248f418a8089019614cc0228688802300d4031833d01fa00e402d85b1002100e641387af000600d40318337000a06ac39680fd003e09541a681130192047c8b680fb01ba089cb1a8098803f328c1f583b88023013c5428052800b000c396803501fa0044002839925160e5c15082b3066e016c2d8815b012220f43fd80390a1216a400f81dc807303c441a802d897a043200fc113019212ec02140058006007c00285a3205d0016001801f0076) (ReplayFast.packedGroup 6 0x182c144851b0d563c9c87584e320a653fc8218cb08037004c7a884f117e5003e0098005800a0006000804b2671002609c82312679000600b803313ba00ac0008485001e014402193868003005c019802b003601c40108b3700460004500812116cd0006015801b00e2008459b8009057600045e68af6800306540c38065002e00ac0098027148203d42fc8001011651ec7be955f1d423f4414b4023802e00ac00d807100422cdc0c88033013a3192010c04500b5006e02d802b0036008a004c0170066016c0108023032a0644004807b00f201fc6d087c908b6223a004c05b0042008c0c3802b0026002401380450049009ead4932b0606022a004c01300fa2fdc0044025a4d2033c0158a4100b6008401181950322061c0128013069e39646ee8e3f1b6e381440b90f0804b00ac5209269032a06440c38169004a0b9c04b402580260d3c6ec8dfb1cca38cc07b81e908d20bc421040238056003c28d40218056006e0228018802f004c00b800300ca00ac00d802120ea46ec5408f3f0cae03ac4778dbf00b604ec4f18019026a064c6f04021804200ba00dc021005e008c029801700ca41d4001805f0056005c03280030272006c6f2893b004a16fc0474025802e00ac00c8065000624d40c9893b026a09e415d81268047005c032930d002e019483a800300260b9ca9c813b21665242010c021002e004c015841f16c213ec4e9808d009a0f42010c05b026e014c75a40178026005c0028021002e01c4009807d030e4c64934819113a6009419e8155010a0dd41b9830d230a479492a92650046009c0748131043200b48a38123073500b616f802b008d009600b926903224c642254021802e004c03e8025005a061c034865713a600841b789592abd00b600b80050025009600980170082001602980048043004c1868f9917e5006e11886650069005e015851b002e174400d861d00424ce400740218812101c0629047004e0a3c095401b8a36004c20f8b61002e01f4059808d13a60f4419e808506ea01d412891e500c6099c00d4017802e008409a95cb00b5008600b802b20ca008402d80a3183d005e00b8655005619d403b89651472015c9858d6e802f146c26b8017131a266c4ca855322fa0c0479395cb1d723acc01b805a802f31a451d810d18aa015c2a9917d0601004e015801309f6004c0278013002e05fc012917f030607740418073005a01ac8698006804b004c00b808322fe01cc01290d302ce030c5b0805b1e4e100c1ee8015020d0096009810902163cb2003cf27000e045200bc01302c600940b29293002e008c060803b037a4e32039c2ff002501ae79380250212042c84881071e5a001a016c01302fe019478480250059013e2038409004a030c0b34035842a375a00cc00300ca00d2009c04f002600ac00c801f00d600cc03980810956016c62d82bd182d01ce0398c5a8103019404d8d2280e70cb41378a0d157e3962035c01f009e28e400f804f003201ac4b2406d8056016c035864c80c34af414c94bd1fd9013e00c801f009e289c0158b93026a016c6ca841f00d6255c02980f500d9013e00c801f00c2049c0018071021a013c039814700ae086a027c0710056007c4a0804f14810186009801f00c202044a080530056290409a805b16c20194086803b148a550c2a98ec2810300ac0398053010204d402d80f51b2a107c0364081805600cc0528c6480e700ac4b6813500b656b46ca841f00a601b66b6953d1d460a747ce8e6280c300ac00c8061148201ae0b4805326720162030c1690056007c027c13500b656b485d803180a6232a017c0531ad9004e00f803100d600ac255805b009e000401d8b33268a565499f801300c22904017809113c101ae00f802b00da01ac51c406d803e00ec0358a41026a016c09f841f0526014c00f8d95006200047558e0b2a6a35b475195e305f207d40fe80d502d21e42035c019006201ac1498291018a009c202406b80d6026c14c805313ea2fdcaff406b865a4a547cb8e0c806300c400c804b83220654025406180b604d44f089b8809f013c0308039026a05d465f40619482331c13d8b9c809f028c15e825b1481012e93481e2808f12ac02d809300c22aec09a8abc80634ce400cc0310032000ca84807100060c8c2034031803201c400f8231000600ac0238033001e00c45ec832310b2012c6b29047252a586c04c8d4c8063000c0158011802200c2025c07100060c8c201400f80e208c483a925d00da01acad6804f016a005c02d95bb1b4211840074047803201c48858019008e01c40019187051a03141fa403d84de00f40fd8e58808f006400f802b00e208c45ec803100060042018c0710956193402d40198056379c018801f014245740158047009600640c8804500b63654039841f052501de04a8c5e80e754f494a8081010d011609a92428033028400f8047009600c400c80450002016c09a8be715ed012e03b85bd00e632946f24047814200cc089801f00620064000804500b604d457b8c290242271a022c01f006200ac4ea9073033500c600f80a122ba00ac1188035006200ac01a81391bca01cc022894d1f96379403980471a8601144a6804b005604d41d2805b01ae36546ee8367043d006600f8293052202dc6dd8019270502a609c82310232586c6eb40a1a2ba014c0508af115f2))) (q (ReplayFast.packedGroup 4 0x364a680070649002e02980070002005c00580030299002e015803300b9001e003800f0026000400b802b001600445b0800c8023004c02d801102ba080c105851b0282015400a4021802601f41b686aa8023004c006c00d06da1814009807d08aa39a2006c01300fa029c006400b800e003c00080170056004c1b7801103fa441c02d800b0c9a018435080208017005c015800f0002001c005801100260dbc2ff81fd220e016c02c8ea3056a3b1a008c03100a60042010c32d007900464a0801316e200ac9ad801107fe58b42ef91330042365403692af06590086217803c8023004428d400b8042005c009800f000e002c23b802b00fa2dfc25984ab16c207f42e280e500ce3bdc0ef4021800e004c010836f09f6004c003807d00420dc419f80891326029c1b7800f26b6016c0008017005639a488b901b0a3600cc00e9129252a00a47d480cc8043182c00b400b802601f419e8fc707aa4d32003c00f002e00ac00980070956107c5b081fd07a24d6c01082891b2a008c277800a8047004c04294510b8a2814479818c8043005c0158007083e2d841e8800f0026008ca3d4007801e004c000801700a609d4010966d004651d4a3d8341192250fc4c391750006001a011c4fb04124012010c00f00264d6c00b807d0d6e1aec00d84ef07ba) (q (ReplayFast.packedGroup 2 0xdb400b836100210006007800d000e000401580150006006409c80a90012012402b803f026a010c09340158036003c00680070462004c000807d0a36005402b8d4d250a499c131801d1aa5005628d801b002e001c0158a41007213948118013150e027c2164011801a001c118800100b22a2a007c033002d) (ReplayFast.packedGroup 1 0x37803b003e004c002800b002601f400080030d6e13c473480c30041000e00580130002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37944 : (runProg 6 (evenMask 217) (s37944,get4 s37944 0) p37944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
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
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h52 h64 h84 h90 h96 h98 h99 h100 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s37944 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z740 71),Z5044,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 Z1808 99),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u99 Z2651 99),Z7233,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z247,Z3973,Z247,Z247⟩,⟨Z940,(R Z5201 u90 90),Z940,Z940⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5656 u100 100),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2878,Z7618,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),(R Z4485 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u99 Z2230 99),Z5820,(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u108 Z3117 108)⟩,⟨⟨Z578,Z4862,Z578,Z578⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R (R Z5431 u32 32) u96 96) u100 100),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2444,Z6888,Z2444,Z2444⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z785,(R (R Z5084 u84 84) u90 90),Z785,Z785⟩,⟨Z1894,(R (R Z5606 u32 32) u96 96),Z1894,Z1894⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7322 u28 28),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨Z296,(R Z4176 u84 84),Z296,Z296⟩,⟨Z1023,(R (R Z5239 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2058,(R Z5696 u100 100),Z2058,Z2058⟩,⟨(R Z2927 u118 118),(R Z7694 u28 28),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z459,Z4639,Z459,Z459⟩,⟨(R Z1203 u32 32),(R Z5366 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5849,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,(R Z3263 u125 125)⟩,⟨⟨Z615,(R (R Z4905 u84 84) u90 90),Z615,Z615⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5474,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2489,(R Z6922 u28 28),Z2489,Z2489⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3808,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1922,(R (R Z5622 u32 32) u96 96),Z1922,Z1922⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7445 u28 28) u98 98),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4380,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1074,Z5285,Z1074,Z1074⟩,⟨(R u57 Z2102 57),Z5736,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3019 57),(R Z7762 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z496,(R (R (R Z4755 u32 32) u84 84) u96 96),Z496,Z496⟩,⟨(R u121 Z1277 121),(R Z5384 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6726,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3353⟩,⟨⟨Z651,(R Z4949 u90 90),Z651,Z651⟩,⟨Z1592,(R (R Z5514 u32 32) u96 96),Z1592,Z1592⟩,⟨(R u121 Z2541 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3608⟩⟩,⟨⟨⟨Z166,Z3858,Z166,Z166⟩,⟨Z878,(R Z5176 u84 84),Z878,Z878⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R Z5638 u32 32) u96 96),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨Z2854,(R Z7528 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4443 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5326 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5786,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3057 121),(R Z7846 u52 52),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z541 u67 67),(R (R Z4829 u32 32) u96 96),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1373,(R Z5402 u90 90),Z1373,Z1373⟩,⟨Z2417,(R Z6837 u52 52),Z2417,Z2417⟩,Z3413⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4987 u32 32) u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),Z5552,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7132 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3722,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z748 71),(R Z5063 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R (R Z5594 u32 32) u96 96) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨Z2657,(R Z7254 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z272,Z4068,Z272,Z272⟩,⟨Z958,(R Z5207 u90 90),Z958,Z958⟩,⟨Z2036,(R Z5669 u100 100),Z2036,Z2036⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7650 u28 28) u52 52),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4511 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),(R (R Z5354 u90 90) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2269 108),Z5832,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u108 Z582 108),Z4868,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u30 Z1449 30),(R (R Z5435 u32 32) u96 96),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2451,Z6892,Z2451,Z2451⟩,Z3498⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3775,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z799,(R (R (R Z5102 u32 32) u84 84) u96 96),Z799,Z799⟩,⟨Z1899,(R (R Z5610 u32 32) u96 96),Z1899,Z1899⟩,⟨Z2735,(R (R Z7354 u28 28) u98 98),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4204 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1050,(R (R Z5243 u32 32) u96 96),Z1050,Z1050⟩,⟨Z2072,(R Z5702 u100 100),Z2072,Z2072⟩,⟨(R u57 Z2945 57),(R Z7738 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z467,Z4671,Z467,Z467⟩,⟨Z1224,(R Z5372 u90 90),Z1224,Z1224⟩,⟨Z2308,Z5857,Z2308,Z2308⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨Z625,(R Z4914 u84 84),Z625,Z625⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5492,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u128 (R u108 Z2499 108) 128),Z6941,(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,Z3550⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3826,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u65 Z849 65),(R Z5140 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,(R (R Z5626 u32 32) u96 96),Z1928,Z1928⟩,⟨Z2826,(R Z7467 u98 98),Z2826,Z2826⟩⟩,⟨⟨Z334,(R (R (R Z4424 u32 32) u96 96) u100 100),Z334,Z334⟩,⟨(R u30 Z1078 30),Z5292,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2119 121),Z5747,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),(R Z7803 u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z514,(R (R Z4771 u32 32) u96 96),Z514,Z514⟩,⟨(R u30 Z1293 30),(R Z5389 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2401,(R Z6769 u28 28),Z2401,Z2401⟩,Z3372⟩,⟨⟨(R u30 Z655 30),(R (R Z4966 u32 32) u96 96),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1598,(R (R Z5518 u32 32) u96 96),Z1598,Z1598⟩,⟨(R u121 Z2548 121),Z7024,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z3862,(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨Z897,(R Z5186 u84 84),Z897,Z897⟩,⟨(R u7 Z1987 7),(R (R Z5642 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2863,Z7558,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4451 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1129,(R Z5336 u90 90),Z1129,Z1129⟩,⟨(R (R Z2210 u35 35) u44 44),Z5794,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3069⟩,⟨⟨Z546,(R (R Z4833 u32 32) u96 96),Z546,Z546⟩,⟨Z1378,(R Z5406 u90 90),Z1378,Z1378⟩,⟨Z2425,(R Z6843 u28 28),Z2425,Z2425⟩,Z3424⟩,⟨⟨(R u7 Z710 7),(R Z4995 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,Z5565,Z1724,Z1724⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z7146 u98 98),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3738,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,(R Z5070 u84 84),Z758,Z758⟩,⟨(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R Z5598 u32 32) u96 96),(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R (R Z1843 u35 35) u44 44) u52 52)⟩,⟨Z2693,(R Z7267 u98 98),Z2693,Z2693⟩⟩,⟨⟨Z288,(R (R Z4125 u84 84) u90 90),Z288,Z288⟩,⟨(R (R Z967 u67 67) u84 84),Z5215,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2045,(R Z5678 u100 100),Z2045,Z2045⟩,⟨Z2911,Z7675,Z2911,Z2911⟩⟩,⟨⟨Z436,Z4551,Z436,Z436⟩,⟨(R u71 Z1175 71),(R (R Z5358 u90 90) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2278 108),Z5841,(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u128 Z3243 128)⟩,⟨⟨(R u108 Z587 108),Z4876,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1487,(R (R Z5439 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2463,Z6898,Z2463,Z2463⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3782,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z807 u96 96),(R (R (R Z5116 u32 32) u84 84) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1905,(R (R Z5614 u32 32) u96 96),Z1905,Z1905⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7390 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1056,(R Z5250 u100 100),Z1056,Z1056⟩,⟨Z2080,(R Z5706 u100 100),Z2080,Z2080⟩,⟨(R u121 Z2955 121),(R (R Z7743 u28 28) u98 98),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z479,(R (R Z4738 u32 32) u96 96),Z479,Z479⟩,⟨(R Z1232 u96 96),(R Z5376 u90 90),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5868,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3319⟩,⟨⟨Z632,(R (R Z4924 u32 32) u96 96),Z632,Z632⟩,⟨Z1571,Z5506,Z1571,Z1571⟩,⟨(R u57 Z2512 57),(R Z6972 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3568⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨(R u65 Z856 65),(R Z5146 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5630 u32 32) u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2830,Z7490,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4429 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u30 Z1087 30),Z5308,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2126 121),Z5755,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),(R Z7811 u98 98),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z522,(R Z4794 u90 90),Z522,Z522⟩,⟨Z1358,(R Z5394 u90 90),Z1358,Z1358⟩,⟨Z2406,Z6795,Z2406,Z2406⟩,Z3378⟩,⟨⟨(R u30 Z666 30),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1603 u96 96),(R Z5529 u100 100),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2560,(R Z7036 u52 52),Z2560,Z2560⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z913 u84 84),(R Z5191 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2007 71),(R (R Z5647 u32 32) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2868,(R Z7586 u52 52),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4459 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5342 u32 32) u90 90) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2219 108),Z5803,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z557,(R (R Z4837 u32 32) u96 96),Z557,Z557⟩,⟨Z1389,(R Z5411 u90 90),Z1389,Z1389⟩,⟨Z2429,Z6869,Z2429,Z2429⟩,Z3430⟩,⟨⟨(R u7 Z719 7),Z5009,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1728,Z5575,Z1728,Z1728⟩,⟨(R u99 Z2642 99),(R Z7170 u52 52),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z779 u32 32),(R (R Z5078 u84 84) u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1879,(R (R Z5602 u32 32) u96 96),Z1879,Z1879⟩,⟨(R Z2713 u100 100),(R Z7290 u52 52),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨Z292,(R (R (R Z4139 u32 32) u84 84) u96 96),Z292,Z292⟩,⟨Z973,(R (R (R Z5235 u32 32) u96 96) u100 100),Z973,Z973⟩,⟨Z2052,(R Z5686 u100 100),Z2052,Z2052⟩,⟨(R u128 Z2921 128),Z7686,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨Z452,Z4607,Z452,Z452⟩,⟨Z1189,(R (R Z5362 u90 90) u100 100),Z1189,Z1189⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5845,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,(R u128 Z3247 128)⟩,⟨⟨(R u108 Z592 108),Z4888,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5452 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u108 Z2485 108),Z6911,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3801,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z811,(R (R (R Z5120 u32 32) u84 84) u96 96),Z811,Z811⟩,⟨Z1914,(R (R Z5618 u32 32) u96 96),Z1914,Z1914⟩,⟨Z2761,Z7422,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4320 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1067,Z5260,Z1067,Z1067⟩,⟨(R u57 Z2086 57),Z5719,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),(R Z7756 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z489 u90 90),Z4748,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u57 Z1239 57),(R Z5380 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2334,Z6713,Z2334,Z2334⟩,Z3337⟩,⟨⟨Z644,(R Z4943 u90 90),Z644,Z644⟩,⟨(R Z1578 u32 32),(R (R Z5510 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2524 57),(R (R Z6993 u28 28) u98 98),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3575⟩⟩,⟨⟨⟨Z162,Z3837,Z162,Z162⟩,⟨Z871,(R Z5161 u84 84),Z871,Z871⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R Z5634 u32 32) u96 96),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨Z2848,(R Z7512 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4436 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1105,(R Z5319 u90 90),Z1105,Z1105⟩,⟨Z2145,Z5776,Z2145,Z2145⟩,⟨(R u121 Z3047 121),Z7834,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z529,(R (R Z4813 u32 32) u96 96),Z529,Z529⟩,⟨Z1368,(R Z5398 u90 90),Z1368,Z1368⟩,⟨Z2411,(R Z6816 u52 52),Z2411,Z2411⟩,Z3385⟩,⟨⟨Z689,(R (R Z4983 u32 32) u96 96),Z689,Z689⟩,⟨(R u1 Z1666 1),Z5541,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7085 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3882,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z924,(R Z5197 u90 90),Z924,Z924⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5651 u32 32) u96 96),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2874,(R Z7592 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4467 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u99 Z2223 99) 108),Z5813,(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,(R u108 Z3105 108)⟩,⟨⟨Z573,(R Z4848 u100 100),Z573,Z573⟩,⟨Z1393,(R Z5416 u90 90),Z1393,Z1393⟩,⟨Z2439,Z6884,Z2439,Z2439⟩,Z3445⟩,⟨⟨(R u7 Z725 7),Z5019,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1736,Z5585,Z1736,Z1736⟩,⟨Z2646,(R Z7200 u52 52),Z2646,Z2646⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),Z5046,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R (R Z5591 u32 32) u96 96) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨Z2652,Z7235,Z2652,Z2652⟩⟩,⟨⟨Z268,(R (R Z3997 u32 32) u96 96),Z268,Z268⟩,⟨Z942,(R Z5202 u90 90),Z942,Z942⟩,⟨(R u71 Z2023 71),(R Z5661 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2888,Z7624,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z421 65),(R Z4487 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u99 Z2232 99),Z5821,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3211⟩,⟨⟨(R u108 Z579 108),Z4863,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5432 u32 32) u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2448,Z6889,Z2448,Z2448⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z788,(R (R Z5085 u84 84) u90 90),Z788,Z788⟩,⟨Z1895,(R (R Z5607 u32 32) u96 96),Z1895,Z1895⟩,⟨(R (R Z2718 u84 84) u100 100),Z7338,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4185 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1044,(R (R Z5240 u32 32) u96 96),Z1044,Z1044⟩,⟨Z2059,(R Z5698 u100 100),Z2059,Z2059⟩,⟨(R u57 Z2939 57),(R (R Z7695 u28 28) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z461,Z4647,Z461,Z461⟩,⟨Z1205,(R Z5369 u90 90),Z1205,Z1205⟩,⟨(R u108 (R Z2294 u100 100) 108),Z5850,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨Z620,(R (R (R Z4908 u32 32) u84 84) u96 96),Z620,Z620⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5479,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u128 Z2490 128),Z6926,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1923,(R (R Z5623 u32 32) u96 96),Z1923,Z1923⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7450 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4412,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1075,Z5288,Z1075,Z1075⟩,⟨(R u121 Z2112 121),Z5740,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),(R (R Z7766 u28 28) u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z499,(R Z4758 u84 84),Z499,Z499⟩,⟨(R u121 Z1279 121),(R Z5386 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6738 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3355⟩,⟨⟨Z652,(R Z4951 u90 90),Z652,Z652⟩,⟨Z1594,(R (R Z5515 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u121 Z2542 121),Z7003,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3609⟩⟩,⟨⟨⟨Z178,Z3859,Z178,Z178⟩,⟨Z879,(R Z5182 u84 84),Z879,Z879⟩,⟨Z1977,(R (R Z5639 u32 32) u96 96),Z1977,Z1977⟩,⟨Z2855,(R (R Z7529 u28 28) u52 52),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4445 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5327 u32 32) u90 90) u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u108 Z2166 108),Z5788,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z3058 121),Z7847,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z4830 u32 32) u96 96),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1374,(R Z5403 u90 90),Z1374,Z1374⟩,⟨Z2418,(R Z6839 u28 28),Z2418,Z2418⟩,Z3415⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4988 u32 32) u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),Z5555,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z7134 u28 28),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z749 71),(R Z5065 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R (R Z5595 u32 32) u96 96) u100 100),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u99 Z2658 99),(R (R Z7255 u28 28) u52 52),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z284,(R (R Z4069 u32 32) u96 96),Z284,Z284⟩,⟨Z961,(R (R Z5209 u32 32) u96 96),Z961,Z961⟩,⟨Z2041,(R Z5670 u100 100),Z2041,Z2041⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7662 u98 98),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4523,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),(R (R Z5355 u90 90) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2271 108),Z5834,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z583,Z4869,Z583,Z583⟩,⟨Z1461,(R (R Z5436 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2452,(R Z6893 u98 98),Z2452,Z2452⟩,Z3500⟩⟩,⟨⟨⟨Z35,Z3776,Z35,Z35⟩,⟨Z802,(R Z5106 u84 84),Z802,Z802⟩,⟨Z1900,(R (R Z5611 u32 32) u96 96),Z1900,Z1900⟩,⟨Z2738,(R Z7357 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z314 7),(R Z4260 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1051,(R (R Z5244 u32 32) u96 96),Z1051,Z1051⟩,⟨(R Z2077 u100 100),(R Z5703 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2946 57),(R (R Z7739 u28 28) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z470,Z4683,Z470,Z470⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5373 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2310,Z5858,Z2310,Z2310⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨Z628,(R Z4916 u84 84),Z628,Z628⟩,⟨(R (R u30 Z1521 30) u32 32),Z5498,(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨(R u128 Z2500 128),(R Z6949 u28 28),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3827,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z851 65),(R Z5141 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,(R (R Z5627 u32 32) u96 96),Z1931,Z1931⟩,⟨Z2827,(R Z7481 u52 52),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4425 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,Z5296,Z1079,Z1079⟩,⟨(R u121 Z2121 121),Z5748,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3030 57),(R (R Z7806 u52 52) u98 98),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z515,Z4778,Z515,Z515⟩,⟨(R u30 Z1305 30),(R Z5390 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2402,(R Z6777 u52 52),Z2402,Z2402⟩,Z3373⟩,⟨⟨Z657,Z4969,Z657,Z657⟩,⟨(R Z1600 u96 96),(R (R Z5519 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2550 121),Z7026,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3620⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z3863,(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨Z909,(R Z5187 u84 84),Z909,Z909⟩,⟨(R u7 Z1992 7),(R (R Z5643 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2864,(R Z7564 u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4453 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),(R Z5339 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2212 u44 44),Z5796,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3071⟩,⟨⟨Z547,(R (R Z4834 u32 32) u96 96),Z547,Z547⟩,⟨Z1379,(R Z5407 u90 90),Z1379,Z1379⟩,⟨Z2426,(R Z6845 u28 28),Z2426,Z2426⟩,Z3425⟩,⟨⟨(R u7 Z713 7),(R Z4997 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1725,Z5566,Z1725,Z1725⟩,⟨(R Z2635 u52 52),(R Z7147 u98 98),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z765,(R Z5072 u84 84),Z765,Z765⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5599 u32 32) u96 96),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2694,(R Z7269 u98 98),Z2694,Z2694⟩⟩,⟨⟨Z289,(R (R Z4128 u84 84) u90 90),Z289,Z289⟩,⟨(R (R Z968 u67 67) u84 84),Z5218,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2047,(R Z5679 u100 100),Z2047,Z2047⟩,⟨(R u128 Z2912 128),(R Z7676 u52 52),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z440,Z4579,Z440,Z440⟩,⟨Z1177,(R (R Z5359 u90 90) u100 100),Z1177,Z1177⟩,⟨(R u108 Z2281 108),Z5842,(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u108 Z588 108),Z4882,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1490,(R (R Z5440 u32 32) u96 96),Z1490,Z1490⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6899 u52 52),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z808 u96 96),(R (R (R Z5117 u32 32) u84 84) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1908,(R (R Z5615 u32 32) u96 96),Z1908,Z1908⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7401 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4311 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1058,(R Z5251 u100 100),Z1058,Z1058⟩,⟨(R Z2081 u100 100),(R Z5707 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2956 121),(R (R Z7745 u28 28) u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z481,Z4744,Z481,Z481⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5377 u90 90),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5869,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3326⟩,⟨⟨Z635,Z4927,Z635,Z635⟩,⟨Z1572,Z5507,Z1572,Z1572⟩,⟨(R u57 Z2515 57),Z6976,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3569⟩⟩,⟨⟨⟨Z158,Z3831,Z158,Z158⟩,⟨Z859,(R Z5147 u84 84),Z859,Z859⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5631 u32 32) u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2833,(R Z7491 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4431 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,Z5309,Z1088,Z1088⟩,⟨(R u121 Z2128 121),Z5759,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),(R (R Z7815 u52 52) u98 98),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z523,(R Z4796 u90 90),Z523,Z523⟩,⟨(R Z1363 u28 28),(R Z5395 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2407,(R Z6796 u28 28),Z2407,Z2407⟩,Z3380⟩,⟨⟨Z679,(R (R Z4980 u32 32) u96 96),Z679,Z679⟩,⟨(R Z1604 u96 96),(R Z5531 u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2570,(R Z7043 u28 28),Z2570,Z2570⟩,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5193 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5648 u32 32) u96 96),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2869,(R Z7588 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z386,(R (R Z4460 u32 32) u96 96),Z386,Z386⟩,⟨(R u7 Z1141 7),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u99 Z2220 99) 108),Z5805,(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4838 u100 100),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1390,(R Z5412 u90 90),Z1390,Z1390⟩,⟨Z2431,(R Z6872 u52 52),Z2431,Z2431⟩,Z3437⟩,⟨⟨(R u7 Z720 7),Z5015,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,Z5576,Z1729,Z1729⟩,⟨Z2643,(R Z7172 u52 52),Z2643,Z2643⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z780,(R (R Z5080 u84 84) u90 90),Z780,Z780⟩,⟨Z1885,(R (R Z5603 u32 32) u96 96),Z1885,Z1885⟩,⟨(R Z2714 u84 84),(R Z7292 u52 52),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z293,(R Z4145 u84 84),Z293,Z293⟩,⟨Z976,(R (R Z5236 u32 32) u96 96),Z976,Z976⟩,⟨Z2053,(R Z5688 u100 100),Z2053,Z2053⟩,⟨(R u128 Z2922 128),(R Z7688 u28 28),(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z453,Z4619,Z453,Z453⟩,⟨Z1195,(R Z5363 u90 90),Z1195,Z1195⟩,⟨(R u108 (R Z2290 u100 100) 108),Z5846,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,Z3255⟩,⟨⟨Z593,Z4893,Z593,Z593⟩,⟨(R (R Z1498 u94 94) u125 125),Z5457,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u128 (R u108 Z2486 108) 128),Z6912,(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3803,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,(R (R Z5619 u32 32) u96 96),Z1919,Z1919⟩,⟨Z2764,(R Z7426 u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4369 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1070,Z5261,Z1070,Z1070⟩,⟨(R u57 Z2089 57),Z5723,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),(R (R Z7757 u28 28) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4750,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u57 Z1248 57),(R Z5381 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,Z6716,Z2336,Z2336⟩,Z3341⟩,⟨⟨Z646,(R Z4946 u90 90),Z646,Z646⟩,⟨Z1579,(R (R Z5511 u32 32) u96 96),Z1579,Z1579⟩,⟨(R u57 Z2525 57),(R Z6995 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3598⟩⟩,⟨⟨⟨Z163,Z3839,Z163,Z163⟩,⟨Z873,(R Z5163 u84 84),Z873,Z873⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R Z5635 u32 32) u96 96),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2850,(R Z7520 u52 52),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4437 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1108,(R Z5320 u90 90),Z1108,Z1108⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5777,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3048 121),(R Z7835 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z535,(R (R (R Z4826 u32 32) u96 96) u100 100),Z535,Z535⟩,⟨Z1369,(R Z5399 u90 90),Z1369,Z1369⟩,⟨Z2412,(R Z6819 u28 28),Z2412,Z2412⟩,Z3386⟩,⟨⟨(R Z699 u94 94),(R (R Z4984 u32 32) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5547,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7097 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3883,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z926,(R Z5198 u90 90),Z926,Z926⟩,⟨(R u71 Z2018 71),(R (R Z5652 u32 32) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2875,(R Z7594 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z398 1),(R Z4471 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u99 Z2224 99) 108),Z5815,(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,(R u128 (R u108 Z3114 108) 128)⟩,⟨⟨Z574,Z4849,Z574,Z574⟩,⟨Z1430,(R Z5417 u90 90),Z1430,Z1430⟩,⟨Z2440,Z6885,Z2440,Z2440⟩,Z3446⟩,⟨⟨(R u71 Z733 71),Z5020,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1738,(R (R (R Z5587 u32 32) u96 96) u100 100),Z1738,Z1738⟩,⟨(R u99 Z2647 99),(R Z7205 u28 28),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),(R Z5059 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R (R Z5592 u32 32) u96 96) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R u99 Z2655 99),(R Z7238 u28 28),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z269,(R (R Z3999 u32 32) u96 96),Z269,Z269⟩,⟨Z943,(R Z5204 u90 90),Z943,Z943⟩,⟨Z2030,(R Z5662 u100 100),Z2030,Z2030⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7633 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4499 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),(R (R Z5352 u90 90) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u99 Z2233 99),Z5825,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3231⟩,⟨⟨Z580,Z4865,Z580,Z580⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5433 u32 32) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2449,Z6890,Z2449,Z2449⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z795,(R (R Z5087 u84 84) u90 90),Z795,Z795⟩,⟨Z1897,(R (R Z5608 u32 32) u96 96),Z1897,Z1897⟩,⟨Z2719,Z7340,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4201 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,(R (R Z5241 u32 32) u96 96),Z1046,Z1046⟩,⟨Z2070,(R Z5699 u100 100),Z2070,Z2070⟩,⟨(R u57 Z2940 57),(R (R Z7733 u28 28) u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z462,Z4659,Z462,Z462⟩,⟨(R Z1207 u32 32),(R Z5370 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2295,Z5851,Z2295,Z2295⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨Z621,(R Z4910 u84 84),Z621,Z621⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5480,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u128 (R u108 Z2497 108) 128),(R Z6936 u28 28),(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5126 u32 32) u84 84) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R (R Z5624 u32 32) u96 96),Z1924,Z1924⟩,⟨(R Z2771 u125 125),(R (R Z7451 u28 28) u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4421 u32 32) u96 96) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,Z5289,Z1076,Z1076⟩,⟨(R u121 Z2115 121),Z5741,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),(R Z7767 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z500,(R Z4762 u84 84),Z500,Z500⟩,⟨(R u121 Z1280 121),(R Z5387 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6746 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3357⟩,⟨⟨Z653,(R (R Z4953 u32 32) u96 96),Z653,Z653⟩,⟨Z1595,(R (R Z5516 u32 32) u96 96),Z1595,Z1595⟩,⟨(R u121 Z2544 121),(R Z7011 u98 98),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3610⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z3860,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z882,(R Z5183 u84 84),Z882,Z882⟩,⟨(R u7 Z1981 7),(R (R Z5640 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2858,(R Z7530 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4447 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5331 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z5790,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨(R u121 Z3059 121),(R Z7848 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z544 u67 67),(R (R Z4831 u32 32) u96 96),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1375,(R Z5404 u90 90),Z1375,Z1375⟩,⟨Z2420,(R (R Z6840 u28 28) u98 98),Z2420,Z2420⟩,Z3417⟩,⟨⟨Z705,(R (R Z4989 u32 32) u96 96),Z705,Z705⟩,⟨Z1715,Z5559,Z1715,Z1715⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R Z7135 u28 28) u52 52),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z751 71),(R Z5066 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,(R (R (R Z5596 u32 32) u96 96) u100 100),Z1831,Z1831⟩,⟨(R u99 Z2659 99),(R Z7256 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z286,(R (R Z4071 u32 32) u96 96),Z286,Z286⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5210 u100 100),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2042,(R Z5672 u100 100),Z2042,Z2042⟩,⟨(R u128 Z2909 128),(R Z7664 u98 98),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4527,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),(R (R Z5356 u90 90) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2272 108),Z5836,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z584,Z4870,Z584,Z584⟩,⟨Z1484,(R (R Z5437 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2453,Z6895,Z2453,Z2453⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z805 u96 96),(R Z5111 u84 84),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1902,(R (R Z5612 u32 32) u96 96),Z1902,Z1902⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7360 u28 28) u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4261 u32 32) u90 90) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1053,(R (R Z5245 u32 32) u96 96),Z1053,Z1053⟩,⟨(R Z2078 u100 100),(R Z5704 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2947 57),(R Z7740 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z473,Z4711,Z473,Z473⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5374 u90 90),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5864,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z629,(R Z4917 u84 84),Z629,Z629⟩,⟨Z1553,Z5501,Z1553,Z1553⟩,⟨Z2507,(R Z6961 u28 28),Z2507,Z2507⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3828,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z853 65),(R Z5144 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,(R (R Z5628 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2828,(R Z7486 u52 52),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4427 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1081 30),Z5300,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2123 121),Z5750,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3031 57),(R Z7809 u98 98),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z518,(R (R (R Z4786 u32 32) u90 90) u96 96),Z518,Z518⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5392 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2404,(R Z6783 u28 28),Z2404,Z2404⟩,Z3375⟩,⟨⟨Z663,Z4970,Z663,Z663⟩,⟨(R Z1601 u96 96),(R (R Z5520 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 Z2551 121),(R Z7029 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3633⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),Z3864,(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5188 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z5645 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2865,(R Z7568 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4455 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5340 u32 32) u90 90) u96 96) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2216 108),Z5799,(R u108 Z2216 108),(R u108 Z2216 108)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z548,(R (R Z4835 u32 32) u96 96),Z548,Z548⟩,⟨Z1381,(R Z5408 u90 90),Z1381,Z1381⟩,⟨Z2427,(R (R Z6846 u28 28) u52 52),Z2427,Z2427⟩,Z3427⟩,⟨⟨(R u7 Z714 7),(R Z4998 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,Z5568,Z1726,Z1726⟩,⟨(R (R Z2638 u35 35) u52 52),Z7158,(R (R Z2638 u35 35) u52 52),(R (R Z2638 u35 35) u52 52)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3750,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z771,(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),Z771,Z771⟩,⟨Z1871,(R (R Z5600 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2697,Z7278,Z2697,Z2697⟩⟩,⟨⟨Z290,(R Z4131 u84 84),Z290,Z290⟩,⟨(R Z969 u67 67),(R (R Z5222 u32 32) u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2048,(R Z5680 u100 100),Z2048,Z2048⟩,⟨(R u128 Z2913 128),(R Z7680 u52 52),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z443,Z4587,Z443,Z443⟩,⟨Z1182,(R (R Z5360 u90 90) u100 100),Z1182,Z1182⟩,⟨(R u108 Z2284 108),Z5843,(R u108 Z2284 108),(R u108 Z2284 108)⟩,(R u128 Z3245 128)⟩,⟨⟨(R u108 Z590 108),Z4883,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5441 u32 32) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6900,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z809 u96 96),(R (R (R Z5118 u32 32) u84 84) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1909,(R (R Z5616 u32 32) u96 96),Z1909,Z1909⟩,⟨Z2757,(R Z7413 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4317 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1060,(R Z5256 u100 100),Z1060,Z1060⟩,⟨(R Z2082 u100 100),Z5711,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2957 121),(R (R (R Z7746 u28 28) u52 52) u98 98),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z484,Z4745,Z484,Z484⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5378 u90 90),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R Z2321 u61 61),Z5871,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3333⟩,⟨⟨Z637,(R (R (R Z4939 u32 32) u90 90) u96 96),Z637,Z637⟩,⟨(R Z1574 u32 32),Z5508,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2516 57),(R Z6980 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3570⟩⟩,⟨⟨⟨Z159,Z3833,Z159,Z159⟩,⟨Z864,(R Z5149 u84 84),Z864,Z864⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5632 u32 32) u96 96),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2836,(R Z7499 u52 52),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4432 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1090 30),(R (R (R Z5314 u32 32) u90 90) u96 96),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2131,Z5773,Z2131,Z2131⟩,⟨(R u121 Z3045 121),(R Z7816 u98 98),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z525,(R Z4798 u90 90),Z525,Z525⟩,⟨(R Z1364 u28 28),(R Z5396 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2408,(R Z6804 u52 52),Z2408,Z2408⟩,Z3382⟩,⟨⟨Z680,(R (R Z4981 u32 32) u96 96),Z680,Z680⟩,⟨Z1605,Z5539,Z1605,Z1605⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7058 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z915 u90 90),(R (R (R Z5195 u32 32) u90 90) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2012 71),(R (R Z5649 u32 32) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2872,(R (R Z7589 u28 28) u98 98),Z2872,Z2872⟩⟩,⟨⟨Z387,(R (R Z4463 u32 32) u96 96),Z387,Z387⟩,⟨(R u7 Z1143 7),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2221 108),Z5806,(R u108 Z2221 108),(R u108 Z2221 108)⟩,(R u128 Z3102 128)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4842 u100 100),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1391,(R Z5413 u90 90),Z1391,Z1391⟩,⟨Z2433,Z6875,Z2433,Z2433⟩,Z3441⟩,⟨⟨(R u7 Z722 7),Z5016,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,Z5582,Z1734,Z1734⟩,⟨Z2644,(R Z7192 u28 28),Z2644,Z2644⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z782 u32 32),(R (R Z5081 u84 84) u90 90),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1888,(R (R Z5604 u32 32) u96 96),Z1888,Z1888⟩,⟨(R (R Z2715 u84 84) u100 100),Z7295,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨Z294,(R Z4172 u84 84),Z294,Z294⟩,⟨Z982,(R (R Z5237 u32 32) u96 96),Z982,Z982⟩,⟨Z2054,(R Z5691 u100 100),Z2054,Z2054⟩,⟨Z2923,(R (R Z7689 u28 28) u98 98),Z2923,Z2923⟩⟩,⟨⟨Z454,Z4623,Z454,Z454⟩,⟨Z1198,(R Z5364 u90 90),Z1198,Z1198⟩,⟨(R u108 Z2291 108),Z5847,(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3256⟩,⟨⟨Z599,Z4899,Z599,Z599⟩,⟨(R Z1499 u125 125),Z5461,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2487 108),(R Z6915 u52 52),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3805,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5122 u32 32) u84 84) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1920,(R (R Z5620 u32 32) u96 96),Z1920,Z1920⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7432 u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4371 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1072,Z5265,Z1072,Z1072⟩,⟨(R u57 Z2095 57),Z5729,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7760 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4751 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1274 121),(R Z5382 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2339,(R Z6723 u98 98),Z2339,Z2339⟩,Z3351⟩,⟨⟨Z647,(R Z4947 u90 90),Z647,Z647⟩,⟨Z1590,(R (R Z5512 u32 32) u96 96),Z1590,Z1590⟩,⟨(R u121 Z2535 121),(R Z6996 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3603⟩⟩,⟨⟨⟨Z164,Z3840,Z164,Z164⟩,⟨Z875,(R Z5172 u84 84),Z875,Z875⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5636 u32 32) u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2851,(R Z7522 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4439 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1114,(R Z5323 u90 90),Z1114,Z1114⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5778,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3055 121),(R Z7840 u52 52),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z538,(R (R Z4827 u32 32) u96 96),Z538,Z538⟩,⟨Z1370,(R Z5400 u90 90),Z1370,Z1370⟩,⟨Z2413,(R Z6827 u52 52),Z2413,Z2413⟩,Z3388⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4985 u32 32) u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5550,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2590,(R Z7118 u28 28),Z2590,Z2590⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3884,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z935,(R Z5199 u90 90),Z935,Z935⟩,⟨(R u71 Z2019 71),(R Z5653 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2876,(R (R Z7595 u28 28) u52 52),Z2876,Z2876⟩⟩,⟨⟨(R u1 Z402 1),(R Z4472 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1149 7),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2225 108),Z5816,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u128 Z3115 128)⟩,⟨⟨Z575,Z4852,Z575,Z575⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5418 u32 32) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2441,Z6886,Z2441,Z2441⟩,Z3449⟩,⟨⟨(R u71 Z736 71),Z5037,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 Z1802 99),(R (R (R Z5588 u32 32) u96 96) u100 100),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2648,(R Z7217 u28 28),Z2648,Z2648⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R (R Z5593 u32 32) u96 96) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨(R u99 Z2656 99),(R (R Z7249 u28 28) u98 98),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z270,(R Z4049 u84 84),Z270,Z270⟩,⟨Z954,(R Z5205 u90 90),Z954,Z954⟩,⟨Z2035,(R Z5665 u100 100),Z2035,Z2035⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7649 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4509 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R (R Z5353 u90 90) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2234,Z5827,Z2234,Z2234⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u108 Z581 108),Z4867,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1447,(R (R Z5434 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2450,(R Z6891 u28 28),Z2450,Z2450⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z797,(R (R (R Z5089 u32 32) u84 84) u96 96),Z797,Z797⟩,⟨Z1898,(R (R Z5609 u32 32) u96 96),Z1898,Z1898⟩,⟨Z2731,(R Z7343 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4203 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1049,(R (R Z5242 u32 32) u96 96),Z1049,Z1049⟩,⟨Z2071,(R Z5701 u100 100),Z2071,Z2071⟩,⟨(R u57 Z2941 57),(R Z7736 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z466,Z4663,Z466,Z466⟩,⟨Z1212,(R Z5371 u90 90),Z1212,Z1212⟩,⟨Z2306,Z5852,Z2306,Z2306⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨Z623,(R Z4911 u84 84),Z623,Z623⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5491,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u108 Z2498 108),Z6940,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z847 65),(R (R Z5137 u84 84) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,(R (R Z5625 u32 32) u96 96),Z1925,Z1925⟩,⟨Z2825,(R Z7465 u98 98),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4423 u32 32) u96 96) u100 100),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1077,Z5290,Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z5744,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R (R Z7768 u28 28) u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z503,(R Z4768 u90 90),Z503,Z503⟩,⟨(R Z1282 u90 90),(R Z5388 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2347 u125 125),(R Z6754 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3359⟩,⟨⟨Z654,Z4959,Z654,Z654⟩,⟨Z1597,(R (R Z5517 u32 32) u96 96),Z1597,Z1597⟩,⟨(R u121 Z2547 121),Z7022,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3611⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3861,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z883,(R Z5184 u84 84),Z883,Z883⟩,⟨(R u7 Z1986 7),(R (R Z5641 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2862,Z7552,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4448 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5334 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2189,Z5793,Z2189,Z2189⟩,⟨(R u121 Z3060 121),(R Z7852 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4832 u32 32) u96 96),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1376,(R Z5405 u90 90),Z1376,Z1376⟩,⟨Z2423,(R Z6842 u28 28),Z2423,Z2423⟩,Z3422⟩,⟨⟨(R u7 Z707 7),(R (R Z4990 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,Z5564,Z1723,Z1723⟩,⟨Z2613,(R Z7136 u28 28),Z2613,Z2613⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z754,(R Z5069 u84 84),Z754,Z754⟩,⟨(R (R (R Z1839 u35 35) u44 44) u52 52),(R (R (R Z5597 u32 32) u96 96) u100 100),(R (R (R Z1839 u35 35) u44 44) u52 52),(R (R (R Z1839 u35 35) u44 44) u52 52)⟩,⟨Z2661,(R Z7266 u98 98),Z2661,Z2661⟩⟩,⟨⟨Z287,Z4080,Z287,Z287⟩,⟨(R (R Z966 u67 67) u84 84),Z5214,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2044,(R Z5673 u100 100),Z2044,Z2044⟩,⟨Z2910,(R (R Z7665 u52 52) u98 98),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z431 65),Z4539,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),(R (R Z5357 u90 90) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2275 108),Z5837,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u108 Z585 108),Z4875,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1485,(R (R Z5438 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2454,Z6896,Z2454,Z2454⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z806,(R (R (R (R Z5115 u32 32) u84 84) u96 96) u100 100),Z806,Z806⟩,⟨Z1903,(R (R Z5613 u32 32) u96 96),Z1903,Z1903⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7375 u52 52) u98 98),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1054,(R (R Z5246 u32 32) u96 96),Z1054,Z1054⟩,⟨(R Z2079 u100 100),(R Z5705 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7742 u28 28) u98 98),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z477,Z4727,Z477,Z477⟩,⟨(R Z1231 u84 84),(R Z5375 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5866,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R u128 (R Z3315 u96 96) 128)⟩,⟨⟨Z631,(R Z4920 u84 84),Z631,Z631⟩,⟨Z1566,Z5502,Z1566,Z1566⟩,⟨(R u57 Z2509 57),Z6965,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z854 65),(R Z5145 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5629 u32 32) u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2829,(R Z7488 u52 52),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4428 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1082,Z5302,Z1082,Z1082⟩,⟨(R u121 Z2125 121),Z5752,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),(R (R Z7810 u52 52) u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z519,(R Z4793 u90 90),Z519,Z519⟩,⟨Z1341,(R Z5393 u90 90),Z1341,Z1341⟩,⟨Z2405,Z6788,Z2405,Z2405⟩,Z3376⟩,⟨⟨(R u30 Z664 30),Z4975,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1602 u96 96),(R Z5521 u100 100),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2556,(R Z7034 u52 52),Z2556,Z2556⟩,Z3635⟩⟩,⟨⟨⟨Z194,Z3866,Z194,Z194⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5189 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R (R Z5646 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2866,(R Z7578 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4456 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u99 Z2217 99) 108),Z5800,(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z551,(R (R Z4836 u32 32) u96 96),Z551,Z551⟩,⟨Z1388,(R Z5409 u90 90),Z1388,Z1388⟩,⟨Z2428,(R Z6847 u28 28),Z2428,Z2428⟩,Z3428⟩,⟨⟨(R u7 Z716 7),Z5005,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1727,Z5571,Z1727,Z1727⟩,⟨Z2640,(R Z7165 u52 52),Z2640,Z2640⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z776,(R (R Z5077 u84 84) u90 90),Z776,Z776⟩,⟨Z1877,(R (R Z5601 u32 32) u96 96),Z1877,Z1877⟩,⟨Z2703,(R Z7285 u52 52),Z2703,Z2703⟩⟩,⟨⟨Z291,(R (R (R Z4137 u32 32) u84 84) u96 96),Z291,Z291⟩,⟨Z971,Z5229,Z971,Z971⟩,⟨Z2050,(R Z5684 u100 100),Z2050,Z2050⟩,⟨Z2914,(R Z7685 u52 52),Z2914,Z2914⟩⟩,⟨⟨Z450,Z4595,Z450,Z450⟩,⟨Z1183,(R (R Z5361 u90 90) u100 100),Z1183,Z1183⟩,⟨(R u108 Z2287 108),Z5844,(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u108 Z591 108),Z4886,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5442 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6909 u98 98),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z810 u96 96),(R (R (R Z5119 u32 32) u84 84) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1911,(R (R Z5617 u32 32) u96 96),Z1911,Z1911⟩,⟨Z2758,Z7418,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4319 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1064,(R Z5257 u100 100),Z1064,Z1064⟩,⟨Z2083,Z5715,Z2083,Z2083⟩,⟨(R u121 Z2961 121),(R Z7754 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z487 u90 90),Z4746,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1235,(R Z5379 u90 90),Z1235,Z1235⟩,⟨Z2332,Z5872,Z2332,Z2332⟩,Z3335⟩,⟨⟨Z641,(R Z4942 u90 90),Z641,Z641⟩,⟨(R Z1577 u32 32),(R (R (R Z5509 u32 32) u96 96) u100 100),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u57 Z2518 57),(R Z6982 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3572⟩⟩,⟨⟨⟨Z161,Z3835,Z161,Z161⟩,⟨Z866,(R Z5153 u84 84),Z866,Z866⟩,⟨Z1954,(R (R Z5633 u32 32) u96 96),Z1954,Z1954⟩,⟨Z2847,(R Z7502 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4435 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1103,(R Z5318 u90 90),Z1103,Z1103⟩,⟨Z2136,Z5775,Z2136,Z2136⟩,⟨(R u121 Z3046 121),(R (R Z7817 u52 52) u98 98),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z526,(R (R Z4800 u32 32) u96 96),Z526,Z526⟩,⟨(R Z1365 u28 28),(R Z5397 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2409,(R Z6808 u28 28),Z2409,Z2409⟩,Z3384⟩,⟨⟨Z683,(R (R Z4982 u32 32) u96 96),Z683,Z683⟩,⟨Z1659,Z5540,Z1659,Z1659⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7072 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5196 u90 90) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),(R (R Z5650 u32 32) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2873,(R Z7591 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4464 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5345 u32 32) u90 90) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2222 108),Z5812,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u128 (R u108 Z3103 108) 128)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4846 u100 100),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1392,(R Z5414 u90 90),Z1392,Z1392⟩,⟨Z2438,(R Z6881 u52 52),Z2438,Z2438⟩,Z3443⟩,⟨⟨(R u7 Z723 7),Z5018,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,Z5583,Z1735,Z1735⟩,⟨(R u99 Z2645 99),(R Z7194 u98 98),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z783 u32 32),(R (R Z5083 u84 84) u90 90),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1893,(R (R Z5605 u32 32) u96 96),Z1893,Z1893⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7297 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨Z295,(R Z4173 u84 84),Z295,Z295⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5238 u32 32) u96 96),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2055,(R Z5692 u100 100),Z2055,Z2055⟩,⟨(R u128 Z2924 128),(R Z7692 u28 28),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z456,Z4635,Z456,Z456⟩,⟨Z1201,(R Z5365 u90 90),Z1201,Z1201⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5848,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,Z3257⟩,⟨⟨Z609,(R Z4904 u84 84),Z609,Z609⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5462,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u128 Z2488 128),Z6920,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3806,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5123 u32 32) u84 84) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1921,(R (R Z5621 u32 32) u96 96),Z1921,Z1921⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7434 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4376 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1073,Z5266,Z1073,Z1073⟩,⟨(R u57 Z2099 57),Z5733,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3018,(R (R Z7761 u28 28) u52 52),Z3018,Z3018⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4752 u84 84) u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u121 Z1276 121),(R Z5383 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6725,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3352⟩,⟨⟨Z649,(R Z4948 u90 90),Z649,Z649⟩,⟨Z1591,(R (R Z5513 u32 32) u96 96),Z1591,Z1591⟩,⟨(R u121 Z2538 121),(R Z6998 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3606⟩⟩,⟨⟨⟨Z165,Z3854,Z165,Z165⟩,⟨Z877,(R Z5175 u84 84),Z877,Z877⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R Z5637 u32 32) u96 96),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨Z2852,(R (R Z7523 u28 28) u98 98),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4440 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1123 u94 94),(R Z5324 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5784,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3056 121),(R Z7842 u52 52),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z540 u67 67),(R (R Z4828 u32 32) u96 96),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1372,(R Z5401 u90 90),Z1372,Z1372⟩,⟨Z2415,(R Z6829 u28 28),Z2415,Z2415⟩,Z3390⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4986 u32 32) u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5551,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R Z7129 u28 28) u98 98),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3885,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z938,(R Z5200 u90 90),Z938,Z938⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5655 u100 100),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2877,(R Z7596 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z415 65),(R Z4477 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u99 Z2226 99),Z5817,(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R u128 (R u108 Z3116 108) 128)⟩,⟨⟨(R u108 Z576 108),Z4856,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5423,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2443,Z6887,Z2443,Z2443⟩,Z3469⟩,⟨⟨(R u71 Z739 71),Z5039,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u99 Z1805 99),(R (R (R Z5589 u32 32) u96 96) u100 100),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u99 Z2649 99),(R Z7225 u52 52),(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37944 ok37944)
