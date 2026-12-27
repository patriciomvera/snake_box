import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s17780 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 8634103159368411021388) (lf 548883) (lf 548883)) (node (lf 12953575585) (lf 882796791798988838) (lf 12953575585) (lf 12953575585)) (lf 107598678076773038304280612) (lf 3252619)) (node (node (lf 1812127763) (lf 792721503199559712) (lf 1812127763) (lf 1812127763)) (lf 57729796874249) (lf 136905372803273) (lf 14630871130)) (node (node (lf 15235080355) (lf 8191120055436793167880) (lf 15235080355) (lf 15235080355)) (lf 1777875) (lf 1007715) (lf 1116987273641295900)) (node (node (lf 12819226791) (lf 7969885235038023893014) (lf 12819226791) (lf 12819226791)) (lf 990912328639266970) (lf 3391763) (lf 9150666019036560490540))) (node (node (node (lf 1630343) (lf 9150666042126304673878) (lf 1630343) (lf 1630343)) (node (lf 15235375299) (lf 891809488611885104) (lf 15235375299) (lf 15235375299)) (lf 108203214782563847118798886) (lf 3539325)) (node (node (lf 48930482233353) (lf 5682272789415183171592) (lf 48930482233353) (lf 48930482233353)) (lf 99739700883462732043010058) (lf 130857656139946) (lf 128649974218776)) (node (node (lf 7046750245) (lf 8191246156226359771144) (lf 7046750245) (lf 7046750245)) (lf 119311441748167) (lf 7986798647) (lf 1117004865827602460)) (node (node (lf 864788446912544912) (lf 7305703374689027883040) (lf 864788446912544912) (lf 864788446912544912)) (lf 53332690001951) (lf 3391789) (lf 8486403099391829803072))) (node (node (node (lf 42334217805837) (lf 136354475212896) (lf 42334217805837) (lf 42334217805837)) (node (lf 1630279) (lf 8191327255104513048646) (lf 1630279) (lf 1630279)) (lf 9076870068535266394310) (lf 100064618266652)) (node (node (lf 2214846487) (lf 8559982879317617229832) (lf 2214846487) (lf 2214846487)) (lf 120960038027460) (lf 62129856929839) (lf 981894675969933336)) (node (node (lf 129204227498147) (lf 7969669056758351577100) (lf 129204227498147) (lf 129204227498147)) (lf 66526963769431) (lf 16712130777) (lf 15704342556)) (node (node (lf 16577454263) (lf 1071944679627030560) (lf 16577454263) (lf 16577454263)) (lf 53332689952801) (lf 3342667) (lf 9150666030031676768320))) (node (node (node (lf 1302663) (lf 136355146301546) (lf 1302663) (lf 1302663)) (lf 57729259987013) (lf 7584161893) (lf 900825487650652224)) (node (node (lf 53328528793625) (lf 891787497707962376) (lf 53328528793625) (lf 53328528793625)) (lf 53331750412361) (lf 13577312605488510992464) (lf 1080987063388209176)) (node (node (lf 96768634470540) (lf 8560009908611962896406) (lf 96768634470540) (lf 96768634470540)) (lf 16711885001) (lf 17249018097) (lf 8412634126500250615852)) (node (node (lf 4362575917) (lf 1044931877552914468) (lf 4362575917) (lf 4362575917)) (lf 6913040483) (lf 3457381) (lf 8634103157169387765832)))) (node (node (node (node (lf 1597579) (lf 126457528238156) (lf 1597579) (lf 1597579)) (node (lf 1153027620231053472) (lf 972868784883367974) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 127558718603460) (lf 3449251)) (node (node (lf 30238650343447) (lf 1044923082735419424) (lf 30238650343447) (lf 30238650343447)) (lf 128106595147913) (lf 1117024664621465800) (lf 1117019160485757030)) (node (node (lf 6778363941) (lf 7969786148149640167432) (lf 6778363941) (lf 6778363941)) (lf 14832836805) (lf 111830139851395718072385586) (lf 963875879145439260)) (node (node (lf 7583703087) (lf 8560262110191096102934) (lf 7583703087) (lf 7583703087)) (lf 6241869853) (lf 3195163) (lf 109963377180726))) (node (node (node (lf 109960827576454) (lf 123159932829786) (lf 109960827576454) (lf 109960827576454)) (node (lf 55530505183301) (lf 8191327243009885143088) (lf 55530505183301) (lf 55530505183301)) (lf 135805726957799) (lf 105562176487448)) (node (node (lf 1269787) (lf 6493929528659879837704) (lf 1269787) (lf 1269787)) (lf 129206375243971) (lf 7315742821) (lf 1008900880973791256)) (node (node (lf 3288637449) (lf 972852292208951304) (lf 3288637449) (lf 3288637449)) (lf 119311441649815) (lf 16712130743) (lf 1026940568519524380)) (node (node (lf 3691405331) (lf 8560081971703559094304) (lf 3691405331) (lf 3691405331)) (lf 123710025162911) (lf 3178813) (lf 9150503900445091135552))) (node (node (node (lf 94567664820362) (lf 8855491123045232099428) (lf 94567664820362) (lf 94567664820362)) (node (lf 127007486189767) (lf 8781695123058330501190) (lf 127007486189767) (lf 127007486189767)) (lf 9076870068535266164902) (lf 125353654517788)) (node (node (lf 6375596055) (lf 7010483398720960593928) (lf 6375596055) (lf 6375596055)) (lf 120960037978252) (lf 132507192090799) (lf 1053952271081603096)) (node (node (lf 15771984035) (lf 6494001588452941152268) (lf 15771984035) (lf 15771984035)) (lf 66526426882073) (lf 1153058410315186392) (lf 100067101294636)) (node (node (lf 135802505322663) (lf 8560289137286418513952) (lf 135802505322663) (lf 135802505322663)) (lf 12986944727638820388896) (lf 3359063) (lf 8412634141893413404744))) (node (node (node (lf 1695903) (lf 74775045734408) (lf 1695903) (lf 1695903)) (lf 44535120453641) (lf 8121098345) (lf 963880280480464968)) (node (node (lf 53328528744465) (lf 1044909887320260616) (lf 53328528744465) (lf 53328528744465)) (lf 62128917192777) (lf 141303419363505) (lf 1053968763756265496)) (node (node (lf 3154468903) (lf 972859988789985302) (lf 3154468903) (lf 3154468903)) (lf 104576584825608357357961290) (lf 17248952513) (lf 117659287601196)) (node (node (lf 1564735) (lf 999907975236206628) (lf 1564735) (lf 1564735)) (lf 15504023779) (lf 3424615) (lf 9150620998433449492552)))) (node (node (node (node (lf 2483134469) (lf 131955086458956) (lf 2483134469) (lf 2483134469)) (node (lf 13356277955) (lf 8560262118987189125158) (lf 13356277955) (lf 13356277955)) (lf 15571132612) (lf 3187075)) (node (node (lf 84023517546408279781031942) (lf 108859906195526) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 972888033719779464) (lf 109412288176133265261609034) (lf 16643981319)) (node (node (lf 88859811120685952352403462) (lf 7305793433487435923464) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 120960776290500) (lf 16510632146) (lf 1080969471201902620)) (node (node (lf 7583834161) (lf 972865486348124192) (lf 7583834161) (lf 7583834161)) (lf 15101305051) (lf 3490077) (lf 123157516910646))) (node (node (node (lf 221195) (lf 131956025983066) (lf 221195) (lf 221195)) (node (lf 13758931139) (lf 7969885260326791331908) (lf 13758931139) (lf 13758931139)) (lf 135805324288167) (lf 123154362794008)) (node (node (lf 18143888236557) (lf 7969669054559328321544) (lf 18143888236557) (lf 18143888236557)) (lf 8043708269824413548682) (lf 7584194637) (lf 900825483422728216)) (node (node (lf 1333122667527847972) (lf 8191327221019652587528) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 9076798002144061571270) (lf 1117028512710705334) (lf 1035951066443415580)) (node (node (lf 34638307581975) (lf 7969876233336327274528) (lf 34638307581975) (lf 34638307581975)) (lf 8265145767599913156766) (lf 3473729) (lf 119859653066816))) (node (node (node (lf 1187979) (lf 131956697071716) (lf 1187979) (lf 1187979)) (node (lf 7896134315035445444742) (lf 8560289168072744091736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 66527500755045) (lf 864791193073483830)) (node (node (lf 14966595743) (lf 720650712538939400) (lf 14966595743) (lf 14966595743)) (lf 7449862223) (lf 1080995317913796782) (lf 13690830872)) (node (node (lf 26941055131661) (lf 8560054939110678544396) (lf 26941055131661) (lf 26941055131661)) (lf 66526426767385) (lf 1007709) (lf 8412580083304722071596)) (node (node (lf 16711688375) (lf 91264834125860) (lf 16711688375) (lf 16711688375)) (lf 123709890961569) (lf 3440987) (lf 9150548940839411433544))) (node (node (node (lf 3288604689) (lf 792710508485935116) (lf 3288604689) (lf 3288604689)) (lf 48933703852101) (lf 136904835916005) (lf 1008923973335646294)) (node (node (lf 105563922088080) (lf 7305658325498614562824) (lf 105563922088080) (lf 105563922088080)) (lf 5839151123) (lf 132507124957360) (lf 16107044888)) (node (node (lf 7449468967) (lf 8191102048734865047574) (lf 7449468967) (lf 7449468967)) (lf 122610379350171) (lf 3227907) (lf 8634103141776224976940)) (node (node (lf 12819292319) (lf 999917870841004068) (lf 12819292319) (lf 12819292319)) (lf 15772475619) (lf 3457387) (lf 131954818023496)))) (node (node (node (node (lf 581639) (lf 123159664394326) (lf 581639) (lf 581639)) (node (lf 13624729795) (lf 7969786166841337839658) (lf 13624729795) (lf 13624729795)) (lf 57731273252903) (lf 3416479)) (node (node (lf 963870386419851398) (lf 6272523563778688778248) (lf 963870386419851398) (lf 963870386419851398)) (lf 1044953874296242312) (lf 131407411962027) (lf 109955994845208)) (node (node (lf 1035927981061849222) (lf 8560172030501967134728) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 48934106488855) (lf 8121147495) (lf 1008916274136809500)) (node (node (lf 106114751766673) (lf 7969741125347505913888) (lf 106114751766673) (lf 106114751766673)) (lf 15101305037) (lf 3457321) (lf 9150666024534118629430))) (node (node (node (lf 1269899) (lf 126458870415456) (lf 1269899) (lf 1269899)) (node (lf 125907840344261) (lf 8560262135479863541828) (lf 125907840344261) (lf 125907840344261)) (lf 127008828350631) (lf 196615)) (node (node (lf 85837127663781805736280076) (lf 7231817306008113594376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 42336231399437) (lf 7315497005) (lf 1080969471201902616)) (node (node (lf 10994466657705893576714) (lf 8781695088973470040072) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 9076798002144061472918) (lf 1693419988264583256) (lf 15033171996)) (node (node (lf 11437512784544503578646) (lf 8560181050895361425440) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1004422578034032798) (lf 3211591) (lf 123158187999296))) (node (node (node (lf 1695889) (lf 131956831289446) (lf 1695889) (lf 1695889)) (lf 8486466157489704943750) (lf 8121032807) (lf 1008906381149601846)) (node (node (lf 12819095703) (lf 8781370829800298774536) (lf 12819095703) (lf 12819095703)) (lf 14966972615) (lf 62129856913489) (lf 14630469656)) (node (node (lf 90673421238059478307602444) (lf 6125039690877872898070) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 136904298930391) (lf 761917) (lf 105564659515436)) (node (node (lf 1556650) (lf 1071947978161569828) (lf 1556650) (lf 1556650)) (lf 1153045214564941984) (lf 3490145) (lf 8486511190180933402696))) (node (node (node (lf 11879456909) (lf 999876091345354764) (lf 11879456909) (lf 11879456909)) (lf 48933166948361) (lf 136904835915977) (lf 14362435670)) (node (node (lf 123158188531856) (lf 8191102041038283653128) (lf 123158188531856) (lf 123158188531856)) (lf 14698602707) (lf 958547) (lf 1008900880973791260)) (node (node (lf 16040468655) (lf 7969786155846221561878) (lf 16040468655) (lf 16040468655)) (lf 120410684874907) (lf 3162383) (lf 126455380754476)) (node (node (lf 1441187619047702560) (lf 7305703377987562766374) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 15772442787) (lf 3441009) (lf 119860458373196))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855464088253328293964) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 17248559295) (lf 891803991053746214) (lf 17248559295) (lf 17248559295)) (lf 107598678076771388835266596) (lf 3375481)) (node (node (lf 10109185075051814371347) (lf 792721503602212896) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 57730333745161) (lf 1117024664621465828) (lf 1035951068658057312)) (node (node (lf 15235113123) (lf 7231916385199915925512) (lf 15235113123) (lf 15235113123)) (lf 14832787653) (lf 1007699) (lf 11543085084)) (node (node (lf 16040452263) (lf 8191246163922941165590) (lf 16040452263) (lf 16040452263)) (lf 1810525) (lf 3227927) (lf 131952938975276))) (node (node (node (lf 1122313) (lf 131955757547606) (lf 1122313) (lf 1122313)) (node (lf 8338874188302428700867) (lf 7969885249331675054128) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 108203214755541699262988326) (lf 3383707)) (node (node (lf 1261056276323049494) (lf 5903633718300100444168) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 120410416455883) (lf 130857655943338) (lf 131948911755288)) (node (node (lf 3288653833) (lf 8560181037701221892104) (lf 3288653833) (lf 3288653833)) (lf 119311441748119) (lf 7986667575) (lf 13690830876)) (node (node (lf 1080969475564880044) (lf 792721500716531744) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 123710025195735) (lf 3457325) (lf 8633977051981774651456))) (node (node (node (lf 80999653353768227677749252) (lf 8855473108646722584676) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 98531217821735768159698950) (lf 8560262136579375169606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9076870068535266394278) (lf 109960223064092)) (node (node (lf 6375612447) (lf 720650709586149384) (lf 6375612447) (lf 6375612447)) (lf 112713499443340) (lf 110620845065368920025317422) (lf 1008916274136809496)) (node (node (lf 15772000427) (lf 7969714092754625363980) (lf 15772000427) (lf 15772000427)) (lf 53332287348761) (lf 17249018089) (lf 1117024657037197340)) (node (node (lf 12282290327) (lf 8191327234213792120864) (lf 12282290327) (lf 12282290327)) (lf 53332287299617) (lf 3391821) (lf 131954281152576))) (node (node (node (lf 1433735) (lf 136355548954736) (lf 1433735) (lf 1433735)) (lf 40136939708425) (lf 66527500738633) (lf 963875882433953856)) (node (node (lf 35736342732825) (lf 74772159692808) (lf 35736342732825) (lf 35736342732825)) (lf 53331750395977) (lf 13577312605488510992432) (lf 1117015860944044056)) (node (node (lf 11611226252) (lf 765694402843934742) (lf 11611226252) (lf 11611226252)) (lf 136904298930377) (lf 17249018081) (lf 8633995055385167888428)) (node (node (lf 4362575901) (lf 107757508788260) (lf 4362575901) (lf 4362575901)) (lf 7181475939) (lf 3539301) (lf 8855464086054305038408)))) (node (node (node (node (lf 1597603) (lf 8855491109851092566092) (lf 1597603) (lf 1597603)) (node (lf 5033746499) (lf 999890383050244134) (lf 5033746499) (lf 5033746499)) (lf 15571132642) (lf 3473785)) (node (node (lf 47832447000599) (lf 96765278027812) (lf 47832447000599) (lf 47832447000599)) (lf 128107668906181) (lf 1117024664621449416) (lf 15436144742)) (node (node (lf 6778298373) (lf 8560081958509419560968) (lf 6778298373) (lf 6778298373)) (lf 1810649) (lf 2023651) (lf 1026926274868150300)) (node (node (lf 4362477613) (lf 8560289131788860375062) (lf 4362477613) (lf 4362477613)) (lf 6510321741) (lf 3391773) (lf 112162400469046))) (node (node (node (lf 109960827576454) (lf 125358956118106) (lf 109960827576454) (lf 109960827576454)) (node (lf 55530505150469) (lf 8560262124484747264048) (lf 55530505150469) (lf 55530505150469)) (lf 131407277777095) (lf 109960223064088)) (node (node (lf 85232590831888008332066826) (lf 7231799291609604079624) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 129207314784459) (lf 7315742797) (lf 1116987273641295896)) (node (node (lf 7046832165) (lf 999873890375827464) (lf 7046832165) (lf 7046832165)) (lf 122609976631495) (lf 16577781975) (lf 1117012562409111580)) (node (node (lf 1499191) (lf 8781442900588476366880) (lf 1499191) (lf 1499191)) (lf 122610245099727) (lf 3350935) (lf 112163071557696))) (node (node (node (lf 112159850864778) (lf 9150639028225121796196) (lf 112159850864778) (lf 112159850864778)) (node (lf 127008023060679) (lf 999917870841004112) (lf 127008023060679) (lf 127008023060679)) (lf 9076870067985174806694) (lf 131950455947292)) (node (node (lf 10805829787) (lf 7231844327605877866504) (lf 10805829787) (lf 10805829787)) (lf 7449747535) (lf 132507192058063) (lf 1080973869248479256)) (node (node (lf 8633859947400709554314) (lf 7969741114352389636108) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 66526963769417) (lf 1007723) (lf 7379562415175108132908)) (node (node (lf 1107989974220062870) (lf 8781650066171335786528) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123710025212121) (lf 3424599) (lf 8633995070778330677320))) (node (node (node (lf 1695919) (lf 675616918174089228) (lf 1695919) (lf 1695919)) (lf 57730333745223) (lf 7584161865) (lf 1008916276754251848)) (node (node (lf 53330676293657) (lf 1071931485487136776) (lf 53330676293657) (lf 53330676293657)) (lf 53331750363153) (lf 141303419314353) (lf 15435874328)) (node (node (lf 4228243499) (lf 1044917583901655062) (lf 4228243499) (lf 4228243499)) (lf 104576584825608357357961242) (lf 17248821441) (lf 119858310889516)) (node (node (lf 12953575599) (lf 118753162035236) (lf 12953575599) (lf 12953575599)) (lf 15772459235) (lf 3457383) (lf 126457259802696)))) (node (node (node (node (lf 1105927) (lf 136353133035596) (lf 1105927) (lf 1105927)) (node (lf 13624713411) (lf 8560289140584953397286) (lf 13624713411) (lf 13624713411)) (lf 1892455) (lf 3219847)) (node (node (lf 100066162565254) (lf 122054045843536) (lf 100066162565254) (lf 100066162565254)) (lf 1044945627757707400) (lf 109412288176133265261609002) (lf 16644104312)) (node (node (lf 127005875298467) (lf 882780299124572168) (lf 127005875298467) (lf 127005875298467)) (lf 1761367) (lf 991349) (lf 1116998268757737500)) (node (node (lf 7583703057) (lf 999887084515000352) (lf 7583703057) (lf 7583703057)) (lf 1810651) (lf 3522845) (lf 125356540198966))) (node (node (node (lf 352267) (lf 136354072559706) (lf 352267) (lf 352267)) (node (lf 125907840311491) (lf 8560181070686570725444) (lf 125907840311491) (lf 125907840311491)) (lf 128108608413863) (lf 126452897726488)) (node (node (lf 33537319477275) (lf 8191029983444245594120) (lf 33537319477275) (lf 33537319477275)) (lf 8634004080183119200394) (lf 7584194605) (lf 963875879145439256)) (node (node (lf 1333122667527847944) (lf 8560262102494514708488) (lf 1333122667527847944) (lf 1333122667527847944)) (lf 8191327264458147414166) (lf 2039929) (lf 1053965465221333020)) (node (node (lf 65425170161687) (lf 8560172043696106668064) (lf 65425170161687) (lf 65425170161687)) (lf 1008928926708973726) (lf 3506497) (lf 8412724209487914467392))) (node (node (node (lf 1187975) (lf 136354743648356) (lf 1187975) (lf 1187975)) (node (lf 8486430125394151096454) (lf 8781695136252470034526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7047274597) (lf 900819990092513334)) (node (node (lf 10671579287) (lf 7969714090555602108424) (lf 10671579287) (lf 10671579287)) (lf 13893198023) (lf 1080995317913600174) (lf 1008923970718318616)) (node (node (lf 24741897609229) (lf 7969786150348663422988) (lf 24741897609229) (lf 24741897609229)) (lf 15101272279) (lf 1007677) (lf 8486367059599694495788)) (node (node (lf 2040001) (lf 972868784883023908) (lf 2040001) (lf 2040001)) (lf 141302345441441) (lf 3473755) (lf 117661166649416))) (node (node (node (lf 5436219409) (lf 891789700288266252) (lf 5436219409) (lf 5436219409)) (lf 57729796874309) (lf 128108608659657) (lf 1035945571099918422)) (node (node (lf 123156108132496) (lf 7453232278088559411208) (lf 123156108132496) (lf 123156108132496)) (lf 1761491) (lf 140753663541424) (lf 16643981336)) (node (node (lf 11879702699) (lf 8560036930209727168534) (lf 11879702699) (lf 11879702699)) (lf 122610245066955) (lf 3482023) (lf 8855464070661142249516)) (node (node (lf 864796144030826654) (lf 1044953867785797668) (lf 864796144030826654) (lf 864796144030826654)) (lf 15504007363) (lf 3506539) (lf 136352864600136)))) (node (node (node (node (lf 1122439) (lf 125358687682646) (lf 1122439) (lf 1122439)) (node (lf 14161600707) (lf 8560081977201117233194) (lf 14161600707) (lf 14161600707)) (lf 61029808365639) (lf 3441021)) (node (node (lf 18143619768329) (lf 6493884492663606050824) (lf 18143619768329) (lf 18143619768329)) (lf 1663051) (lf 131407411765419) (lf 117653515763736)) (node (node (lf 1035927981531652230) (lf 8781532959386884407304) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 52232641372183) (lf 8121147479) (lf 1117002666804314140)) (node (node (lf 132504104607917) (lf 8191102054232423186464) (lf 132504104607917) (lf 132504104607917)) (lf 1810637) (lf 3522857) (lf 131953610063926))) (node (node (node (lf 1400971) (lf 8855491120846208843872) (lf 1400971) (lf 1400971)) (node (lf 15369576645) (lf 972886377069412422) (lf 15369576645) (lf 15369576645)) (lf 135805726941383) (lf 1105944)) (node (node (lf 10478164998020038606860) (lf 7305604282303086018568) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 44535388872717) (lf 1957999) (lf 12885426200)) (node (node (lf 10994736874783047434250) (lf 675616912335618060) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 9076798001593970114710) (lf 1693419988130267224) (lf 15301640220)) (node (node (lf 11437512784544503480342) (lf 8191264183819008819232) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1843297) (lf 3227975) (lf 125357211287616))) (node (node (node (lf 1302667) (lf 136354877866086) (lf 1302667) (lf 1302667)) (lf 1646665) (lf 7047274569) (lf 1035927978913873974)) (node (node (lf 14966579351) (lf 747672307484622856) (lf 14966579351) (lf 14966579351)) (lf 16040714439) (lf 62129856913457) (lf 1026943867054456856)) (node (node (lf 97318390292621) (lf 6493974572352735019030) (lf 97318390292621) (lf 97318390292621)) (lf 136903762043081) (lf 14020074998952721350716) (lf 8265042159511796252716)) (node (node (lf 1556634) (lf 972870983906312228) (lf 1556634) (lf 1556634)) (lf 1153045214564909216) (lf 3514795) (lf 9150593976835685220424))) (node (node (node (lf 10805715081) (lf 1044912087619141644) (lf 10805715081) (lf 10805715081)) (lf 57729259970569) (lf 136905372803301) (lf 1026940571136852058)) (node (node (lf 2885984291) (lf 8560036922513145774088) (lf 2885984291) (lf 2885984291)) (lf 14430134467) (lf 1007735) (lf 1026915279751708700)) (node (node (lf 11745452199) (lf 8191147084731138834454) (lf 11745452199) (lf 11745452199)) (lf 999920078253867210) (lf 3211535) (lf 8855491092258906521644)) (node (node (lf 1441187619047604256) (lf 7969786164642314584102) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 8634112179769926238370) (lf 3457393) (lf 8412724216084984234060))))) (node (node (node (node (node (lf 1597575) (lf 9150611993433217990732) (lf 1597575) (lf 1597575)) (node (lf 12953460897) (lf 7969885243834116915238) (lf 12953460897) (lf 12953460897)) (lf 107598678076773038304034852) (lf 3408249)) (node (node (lf 30238247673875) (lf 87969185267744) (lf 30238247673875) (lf 30238247673875)) (lf 128106595147973) (lf 1080992019110461640) (lf 15033491552)) (node (node (lf 124256223805603) (lf 7305703361494888349704) (lf 124256223805603) (lf 124256223805603)) (lf 1810643) (lf 811091) (lf 12214255644)) (node (node (lf 16040583343) (lf 999881586957221910) (lf 16040583343) (lf 16040583343)) (lf 6510321755) (lf 3424537) (lf 136350985551916))) (node (node (node (lf 4899151881) (lf 136353804124246) (lf 4899151881) (lf 4899151881)) (node (lf 1613893) (lf 8191246178216592326704) (lf 1613893) (lf 1613893)) (lf 131407277777123) (lf 126452897726475)) (node (node (lf 1261056275853262856) (lf 675614713312362504) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 129206509478091) (lf 129207784521898) (lf 229400)) (node (node (lf 7046832167) (lf 8781541966586139164680) (lf 7046832167) (lf 7046832167)) (lf 122610110881943) (lf 16712130791) (lf 1008923970718318620)) (node (node (lf 1080969475564880016) (lf 7969786161343779700768) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 123710025195727) (lf 3522861) (lf 9150485886046581620800))) (node (node (node (lf 81000834017446539126980612) (lf 9150621013826612281444) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 118210990497987) (lf 8560289158177139441734) (lf 118210990497987) (lf 118210990497987)) (lf 8781695141208057757862) (lf 112159246352412)) (node (node (lf 2080595991) (lf 6125039683181291503624) (lf 2080595991) (lf 2080595991)) (lf 120960038027404) (lf 132507192090855) (lf 1026930672914726936)) (node (node (lf 11745452195) (lf 972854491231846412) (lf 11745452195) (lf 11745452195)) (lf 66526426882121) (lf 17249018073) (lf 16107044892)) (node (node (lf 16577388711) (lf 8560262115688654241824) (lf 16577388711) (lf 16577388711)) (lf 12986944728738600517712) (lf 3457357) (lf 136352327729216))) (node (node (node (lf 1695879) (lf 720650715424620552) (lf 1695879) (lf 1695879)) (lf 48933703852103) (lf 8121032805) (lf 12885426183)) (node (node (lf 53328528777241) (lf 972852292208590856) (lf 53328528777241) (lf 53328528777241)) (lf 62127843418185) (lf 13577312604388730732592) (lf 15033171992)) (node (node (lf 11812577420) (lf 792716001010810902) (lf 11812577420) (lf 11812577420)) (lf 1117015867454570696) (lf 17249018049) (lf 9150503889449974857772)) (node (node (lf 4094009373) (lf 108857020432420) (lf 4094009373) (lf 4094009373)) (lf 6778806307) (lf 3359079) (lf 9150611991234194735176)))) (node (node (node (node (lf 106663500660870) (lf 9150639015030982262860) (lf 106663500660870) (lf 106663500660870)) (node (lf 5570617411) (lf 1044926379995037734) (lf 5570617411) (lf 5570617411)) (lf 127558718603460) (lf 3506553)) (node (node (lf 47832446984211) (lf 792724801734443046) (lf 47832446984211) (lf 47832446984211)) (lf 128107668906121) (lf 1925227) (lf 15704580202)) (node (node (lf 1368103) (lf 7969849198544423469064) (lf 1368103) (lf 1368103)) (lf 1777861) (lf 2023635) (lf 1035933474257109020)) (node (node (lf 7583703085) (lf 747685501624156192) (lf 7583703085) (lf 7583703085)) (lf 6510321693) (lf 3440925) (lf 117659958689846))) (node (node (node (lf 13422895238) (lf 126458467762266) (lf 13422895238) (lf 13422895238)) (node (lf 112713432342723) (lf 8781695110963702595632) (lf 112713432342723) (lf 112713432342723)) (lf 131407277777063) (lf 112159246352408)) (node (node (lf 14698143899) (lf 7305586267904576503816) (lf 14698143899) (lf 14698143899)) (lf 129207314800843) (lf 7315742765) (lf 11543085080)) (node (node (lf 7046733833) (lf 1044909887320621064) (lf 7046733833) (lf 7046733833)) (lf 118211661586583) (lf 16577781943) (lf 14630469660)) (node (node (lf 34638307680279) (lf 7305793446681575456800) (lf 34638307680279) (lf 34638307680279)) (lf 122610245099679) (lf 3408193) (lf 8634040102376557953088))) (node (node (node (lf 112161729912970) (lf 128658162139236) (lf 112161729912970) (lf 112161729912970)) (node (lf 127008023044291) (lf 1044953867785797712) (lf 127008023044291) (lf 127008023044291)) (lf 1908841) (lf 229383)) (node (node (lf 10805829783) (lf 7305631303900850290696) (lf 10805829783) (lf 10805829783)) (lf 7449731147) (lf 132507192058031) (lf 1117002666804314136)) (node (node (lf 1417261) (lf 8560036924712169029644) (lf 1417261) (lf 1417261)) (lf 53332287234073) (lf 1007707) (lf 7896071249239915102252)) (node (node (lf 1581239) (lf 8781695102167609573408) (lf 1581239) (lf 1581239)) (lf 123710025212065) (lf 3490135) (lf 112163608428616))) (node (node (node (lf 7600842271574581133446) (lf 720652914045222924) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 48933166964745) (lf 8121032777) (lf 13422878792)) (node (node (lf 123708011454623) (lf 6494001586253917896712) (lf 123708011454623) (lf 123708011454623)) (lf 1728595) (lf 140753663541480) (lf 1080992560946429976)) (node (node (lf 7449468971) (lf 6494001593950499291158) (lf 7449468971) (lf 7449468971)) (lf 104576584825608357357895706) (lf 1157561459784024256) (lf 9150593961442522431532)) (node (node (lf 12953575583) (lf 122052099571748) (lf 12953575583) (lf 12953575583)) (lf 15369789635) (lf 3391851) (lf 128656283091016)))) (node (node (node (node (lf 188423) (lf 119861129461846) (lf 188423) (lf 188423)) (node (lf 14161584323) (lf 8781650069469870669862) (lf 14161584323) (lf 14161584323)) (lf 61029942616135) (lf 3375485)) (node (node (lf 117658348609670) (lf 5534653800828964536328) (lf 117658348609670) (lf 117658348609670)) (lf 8560262138234951729288) (lf 109412288167125515646877738) (lf 16644137080)) (node (node (lf 819750800901554310) (lf 7969876220142187741192) (lf 819750800901554310) (lf 819750800901554310)) (lf 52232775721031) (lf 958565) (lf 12885426204)) (node (node (lf 132503030849709) (lf 1044923081459793952) (lf 132503030849709) (lf 132503030849709)) (lf 14832853197) (lf 3211559) (lf 126456051843126))) (node (node (node (lf 614411) (lf 125359358771296) (lf 614411) (lf 614411)) (node (lf 15369543875) (lf 972885277557784644) (lf 15369543875) (lf 15369543875)) (lf 131407143526599) (lf 131950455947288)) (node (node (lf 51129505521677) (lf 8559964864919107715080) (lf 51129505521677) (lf 51129505521677)) (lf 8634058124478159274122) (lf 7315693645) (lf 1026926274868150296)) (node (node (lf 1333122667527831560) (lf 8560289124092278980616) (lf 1333122667527831560) (lf 1333122667527831560)) (lf 9076798002144061571222) (lf 13872496543863466164312) (lf 1080987063388209180)) (node (node (lf 65424633159703) (lf 891800692518862880) (lf 65424633159703) (lf 65424633159703)) (lf 1008928926708908190) (lf 3522881) (lf 8634085138372831739968))) (node (node (node (lf 1302673) (lf 128658296356966) (lf 1302673) (lf 1302673)) (lf 8486466154191170060422) (lf 66528037642343) (lf 963870384875814966)) (node (node (lf 12819095707) (lf 8191075019440519381000) (lf 12819095707) (lf 12819095707)) (lf 14966972619) (lf 1080995317645164718) (lf 1117010363385823256)) (node (node (lf 26941055082509) (lf 8560081960708442816524) (lf 26941055082509) (lf 26941055082509)) (lf 14564384969) (lf 893021) (lf 8633941012189639344172)) (node (node (lf 16644571318) (lf 999890383049900068) (lf 16644571318) (lf 16644571318)) (lf 1153045214564942040) (lf 3490139) (lf 119860189937736))) (node (node (node (lf 9731940489) (lf 76974068989964) (lf 9731940489) (lf 9731940489)) (lf 44535120437257) (lf 136905372803303) (lf 1117010364392734806)) (node (node (lf 123158188531870) (lf 747672310303211528) (lf 123158188531870) (lf 123158188531870)) (lf 1794259) (lf 140753663492272) (lf 864785690750451740)) (node (node (lf 11879702695) (lf 6494019608349008805910) (lf 11879702695) (lf 11879702695)) (lf 122610245066907) (lf 3514795) (lf 9150611975841031946284)) (node (node (lf 1581121) (lf 1044957166320730148) (lf 1581121) (lf 1581121)) (lf 15504007331) (lf 3342703) (lf 117661435084876)))) (node (node (node (node (lf 1237127) (lf 126458199326806) (lf 1237127) (lf 1237127)) (node (lf 15235342531) (lf 882802289357127728) (lf 15235342531) (lf 15235342531)) (lf 61029808136231) (lf 3473789)) (node (node (lf 48930482233367) (lf 7969624018563054534664) (lf 48930482233367) (lf 48930482233367)) (lf 58829174317131) (lf 129207851638955) (lf 125351036682264)) (node (node (lf 3288653861) (lf 891787498379329544) (lf 3288653861) (lf 3288653861)) (lf 103367511432038939215151174) (lf 8121147447) (lf 13422362652)) (node (node (lf 132503030833297) (lf 8560036935707285307424) (lf 132503030833297) (lf 132503030833297)) (lf 1826911) (lf 3195179) (lf 136351656640566))) (node (node (node (lf 1663115) (lf 128657893703776) (lf 1663115) (lf 1663115)) (node (lf 15369609413) (lf 999907975236288582) (lf 15369609413) (lf 15369609413)) (lf 135805726941351) (lf 196619)) (node (node (lf 10478164998020239958028) (lf 7969687068957837836296) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 100344827939109294114947084) (lf 62129856929895) (lf 918844280247222296)) (node (node (lf 11745468587) (lf 6272568601973985820684) (lf 11745468587) (lf 11745468587)) (lf 1777753) (lf 17249018103) (lf 15435874332)) (node (node (lf 12819292327) (lf 972865486348484640) (lf 12819292327) (lf 12819292327)) (lf 53332690018385) (lf 3342663) (lf 126456722931776))) (node (node (node (lf 1433739) (lf 9150666053121420951658) (lf 1433739) (lf 1433739)) (lf 44535120453701) (lf 66528037642341) (lf 1116992772206690358)) (node (node (lf 14966841503) (lf 765686706262540296) (lf 14966841503) (lf 14966841503)) (lf 16040845519) (lf 62129856716849) (lf 1035951066443415576)) (node (node (lf 96768634470540) (lf 7969714098252183502870) (lf 96768634470540) (lf 96768634470540)) (lf 15101272265) (lf 2105565) (lf 9150485875051465343020)) (node (node (lf 12752076954) (lf 1044928579017981988) (lf 12752076954) (lf 12752076954)) (lf 1153045214430691488) (lf 3391845) (lf 123158724870216))) (node (node (node (lf 11879456905) (lf 82471627128854) (lf 11879456905) (lf 11879456905)) (lf 57730333810761) (lf 132506789388489) (lf 1117012563415990362)) (node (node (lf 2886000675) (lf 8781397851398063046664) (lf 2886000675) (lf 2886000675)) (lf 14698569923) (lf 974947) (lf 1035922479140667420)) (node (node (lf 12819226795) (lf 8560081966206000955414) (lf 12819226795) (lf 12819226795)) (lf 999920078253867162) (lf 3244303) (lf 9150638997438796218412)) (node (node (lf 1441187618913386528) (lf 8560081975002093977638) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 1876069) (lf 3482023) (lf 9150593979034708475980))))) (node (node (node (node (node (lf 1335435) (lf 125358016593996) (lf 1335435) (lf 1335435)) (node (lf 17248559281) (lf 8191246172719034187814) (lf 17248559281) (lf 17248559281)) (lf 128108474425541) (lf 3424633)) (node (node (lf 47830433718291) (lf 972865488697360416) (lf 47830433718291) (lf 47830433718291)) (lf 110514274869385) (lf 1117020816129425608) (lf 15033171979)) (node (node (lf 6778298403) (lf 792708306576998408) (lf 6778298403) (lf 6778298403)) (lf 1728709) (lf 811059) (lf 900825483422728220)) (node (node (lf 1450033) (lf 8191327228716233981974) (lf 1450033) (lf 1450033)) (lf 6241869901) (lf 3490073) (lf 9150485880549023481910))) (node (node (node (lf 9664798854) (lf 9150593986731289870426) (lf 9664798854) (lf 9664798854)) (node (lf 55530505150531) (lf 972874282441506864) (lf 55530505150531) (lf 55530505150531)) (lf 128108608643271) (lf 100064618266648)) (node (node (lf 1261056276323049480) (lf 6124994647185017716744) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 120410282221763) (lf 7584194667) (lf 864785690750451736)) (node (node (lf 7046750217) (lf 8191264170624869285896) (lf 7046750217) (lf 7046750217)) (lf 135804250415303) (lf 16712130775) (lf 14362001436)) (node (node (lf 1080969475564863632) (lf 8191147090228696973344) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 123710025195679) (lf 3359031) (lf 109964048269376))) (node (node (node (lf 112711552868493) (lf 126459138850916) (lf 112711552868493) (lf 112711552868493)) (node (lf 127007083520195) (lf 8781650087062056714310) (lf 127007083520195) (lf 127007083520195)) (lf 9076843046387410583718) (lf 119855827861532)) (node (node (lf 4228112411) (lf 6493974564656153624584) (lf 4228112411) (lf 4228112411)) (lf 990904631520952460) (lf 132507192090831) (lf 1035937872303685656)) (node (node (lf 15772016811) (lf 1044912086343516172) (lf 15772016811) (lf 15772016811)) (lf 48934106505241) (lf 16712016089) (lf 16643981340)) (node (node (lf 16577388695) (lf 8781623044573571514400) (lf 16577388695) (lf 16577388695)) (lf 12986944728738600517664) (lf 3490125) (lf 8265060189303468556360))) (node (node (node (lf 1433759) (lf 74774643081224) (lf 1433759) (lf 1433759)) (lf 57729796874311) (lf 7047258185) (lf 12886007872)) (node (node (lf 53330676293661) (lf 999873890375467016) (lf 53330676293661) (lf 53330676293661)) (lf 62128917192781) (lf 141303419363561) (lf 15301640216)) (node (node (lf 7449485359) (lf 82468741087254) (lf 7449485359) (lf 7449485359)) (lf 1794139) (lf 17248952545) (lf 112161729380396)) (node (node (lf 1423172670715166748) (lf 972886377069330468) (lf 1423172670715166748) (lf 1423172670715166748)) (lf 7181492323) (lf 3408231) (lf 125357748158536)))) (node (node (node (node (lf 872488965) (lf 128656551526476) (lf 872488965) (lf 872488965)) (node (lf 6644359235) (lf 8191327237512327004198) (lf 6644359235) (lf 6644359235)) (lf 15369781444) (lf 3539321)) (node (node (lf 84023517438318590189256710) (lf 1071953476190060592) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1044953874296258756) (lf 61030076604459) (lf 16107233392)) (node (node (lf 6912663591) (lf 8191210127429340741640) (lf 6912663591) (lf 6912663591)) (lf 1810629) (lf 1859795) (lf 1053947873035026460)) (node (node (lf 62126769446957) (lf 792721498568949792) (lf 62126769446957) (lf 62126769446957)) (lf 6241755165) (lf 3473693) (lf 119858981978166))) (node (node (node (lf 106507) (lf 128657491050586) (lf 106507) (lf 106507)) (node (lf 13490495683) (lf 891820483728162884) (lf 13490495683) (lf 13490495683)) (lf 135805324288199) (lf 117656804573208)) (node (node (lf 119857371897994) (lf 675614716265152520) (lf 119857371897994) (lf 119857371897994)) (lf 129207314768067) (lf 7584194661) (lf 12214255640)) (node (node (lf 7046832137) (lf 1071931485487497224) (lf 7046832137) (lf 7046832137)) (lf 135804653068487) (lf 16577650871) (lf 1026943867054456860)) (node (node (lf 30239992635415) (lf 882793493264105504) (lf 30239992635415) (lf 30239992635415)) (lf 1008928926708973774) (lf 3440961) (lf 117660629778496))) (node (node (node (lf 81605370723245044590002182) (lf 9150666049822886068324) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 127008023109831) (lf 1071984262045827152) (lf 127008023109831) (lf 127008023109831)) (lf 62129454243941) (lf 1105948)) (node (node (lf 12819112095) (lf 7453205256490795139080) (lf 12819112095) (lf 12819112095)) (lf 6375989319) (lf 1080995317913796814) (lf 13422362648)) (node (node (lf 26941055131685) (lf 7969759128750899150860) (lf 26941055131685) (lf 26941055131685)) (lf 66526963769369) (lf 1007725) (lf 8265006130714777223212)) (node (node (lf 2039991) (lf 792724797103849508) (lf 2039991) (lf 2039991)) (lf 141302345490649) (lf 3359067) (lf 8265105225299742343240))) (node (node (node (lf 1187857) (lf 720652914447876108) (lf 1187857) (lf 1187857)) (lf 57729259986953) (lf 132506789404901) (lf 13422911560)) (node (node (lf 123708011454609) (lf 7231871349203642138632) (lf 123708011454609) (lf 123708011454609)) (lf 6107619411) (lf 1153054011731804336) (lf 15704342552)) (node (node (lf 4228243495) (lf 7969741119849947774998) (lf 4228243495) (lf 4228243495)) (lf 104576584816600607743361050) (lf 3195139) (lf 123156845821996)) (node (node (lf 12819292335) (lf 127550328799268) (lf 12819292335) (lf 12819292335)) (lf 15369789603) (lf 3441003) (lf 9150666034429723279432)))) (node (node (node (node (lf 319495) (lf 9150593984532266614870) (lf 319495) (lf 319495)) (node (lf 15235326147) (lf 8781695105466144456742) (lf 15235326147) (lf 15235326147)) (lf 61029942616103) (lf 3391869)) (node (node (lf 117659959222406) (lf 630578717038575624) (lf 117659959222406) (lf 117659959222406)) (lf 1044953874296258696) (lf 131407411962059) (lf 94560953008152)) (node (node (lf 1035923583015338118) (lf 8191237149027105013768) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 52232775720983) (lf 2023543) (lf 918844280247222300)) (node (node (lf 132504104607919) (lf 6494001599448057430048) (lf 132504104607919) (lf 132504104607919)) (lf 1843421) (lf 3408169) (lf 128655075131446))) (node (node (node (lf 1155211) (lf 8634112177562782056544) (lf 1155211) (lf 1155211)) (node (lf 13758963909) (lf 1044942872669454404) (lf 13758963909) (lf 13758963909)) (lf 131407143526567) (lf 136348502523928)) (node (node (lf 10478164998020239958042) (lf 5903651732698609958920) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 44535388921925) (lf 7315693613) (lf 1053947873035026456)) (node (node (lf 1400875) (lf 8781650052977196253192) (lf 1400875) (lf 1400875)) (lf 9076770979996205891734) (lf 1693419988264583272) (lf 1117015860944044060)) (node (node (lf 11437260579116744491030) (lf 7969885240535582031904) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1008928926440472734) (lf 3547567) (lf 8855446067257749012544))) (node (node (node (lf 1433745) (lf 9150666050922397696102) (lf 1433745) (lf 1433745)) (lf 8486466157489772093574) (lf 7584161895) (lf 981884783385329718)) (node (node (lf 14966579355) (lf 8560009900915381501960) (lf 14966579355) (lf 14966579355)) (lf 16040714443) (lf 1076488969238724782) (lf 14362001432)) (node (node (lf 90673421238057828838834188) (lf 8191327223218675843084) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 16711885015) (lf 892989) (lf 9150449846254446313516)) (node (node (lf 12819194011) (lf 1044926379994693668) (lf 12819194011) (lf 12819194011)) (lf 1013431976714764448) (lf 3440993) (lf 8412724213885960978504))) (node (node (node (lf 10805715085) (lf 972854493581082636) (lf 10805715085) (lf 10805715085)) (lf 57730333745221) (lf 132506789404873) (lf 14362402902)) (node (node (lf 1008911880453079184) (lf 7969741112153366380552) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1728707) (lf 958563) (lf 900814488306286620)) (node (node (lf 12819243183) (lf 7305703369191469744150) (lf 12819243183) (lf 12819243183)) (lf 122610245001371) (lf 3178765) (lf 125355869110316)) (node (node (lf 1441187619047702576) (lf 1071984262045827108) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15772442819) (lf 3375473) (lf 8412697194487219961932)))) (node (node (node (node (lf 1368199) (lf 128657222615126) (lf 1368199) (lf 1368199)) (node (lf 14161633475) (lf 7969876242132420296752) (lf 14161633475) (lf 14161633475)) (lf 108203214782563847118798918) (lf 3506557)) (node (node (lf 48929945346057) (lf 8559919828922833928200) (lf 48929945346057) (lf 48929945346057)) (lf 58829979623499) (lf 130857656139978) (lf 126450682527768)) (node (node (lf 2617548809) (lf 7969885227341442498568) (lf 2617548809) (lf 2617548809)) (lf 103367511432038939215151126) (lf 7986798679) (lf 1026932871938015260)) (node (node (lf 132504104607889) (lf 8781397864592202580000) (lf 132504104607889) (lf 132504104607889)) (lf 53332690034775) (lf 3244331) (lf 8265042170506912530496))) (node (node (node (lf 1155085) (lf 131956428636256) (lf 1155085) (lf 1155085)) (node (lf 1026932878649893058) (lf 1044943972181082182) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 135805189808295) (lf 1138712)) (node (node (lf 2214846491) (lf 8191047997842755108872) (lf 2214846491) (lf 2214846491)) (lf 100344827939109294114897932) (lf 62129856929871) (lf 963880277192015896)) (node (node (lf 11611234467) (lf 6493929530858903093260) (lf 11611234467) (lf 11611234467)) (lf 53332287348809) (lf 16712130793) (lf 1080992560946429980)) (node (node (lf 12819292311) (lf 1044923081460154400) (lf 12819292311) (lf 12819292311)) (lf 53332690018337) (lf 3195211) (lf 128655746220096))) (node (node (node (lf 1695883) (lf 131957099724906) (lf 1695883) (lf 1695883)) (lf 48933166964805) (lf 62129454227529) (lf 12214919222)) (node (node (lf 1318945) (lf 792708304429416456) (lf 1318945) (lf 1318945)) (lf 53331750412365) (lf 62129454063665) (lf 1053965465221333016)) (node (node (lf 11812577450) (lf 8191075027137100775446) (lf 11812577450) (lf 11812577450)) (lf 16711950553) (lf 2097372) (lf 109962706092076)) (node (node (lf 1392794) (lf 972874282441244708) (lf 1392794) (lf 1392794)) (lf 1859683) (lf 3424613) (lf 8486529204579442917448))) (node (node (node (lf 11879587985) (lf 747685507328426016) (lf 11879587985) (lf 11879587985)) (lf 48933703852041) (lf 136904835899593) (lf 14630838362)) (node (node (lf 11476983971) (lf 6494019600652427411464) (lf 11476983971) (lf 11476983971)) (lf 14564352197) (lf 974899) (lf 1053936877918584860)) (node (node (lf 16040452267) (lf 7305793441184017317910) (lf 16040452267) (lf 16040452267)) (lf 999920078253801626) (lf 3326223) (lf 128654404042796)) (node (node (lf 12953575601) (lf 8781442903887011250214) (lf 12953575601) (lf 12953575601)) (lf 107598678076773038304280644) (lf 3359091) (lf 123158993305676))))))
set_option maxRecDepth 524288 in
private def p17780 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe5c2af4b35872e2bb2599c39706212cc6188850f08112cbe17a8aa8965b05f40f94b2b85ea0c42594c21904a52c9e2b0855e964b1524285840a9647158c2af4033895200ca590c47d08112c7e2b583d4963b159c1ee4b1b8b0217c42494b19847a103a58bc5670abd2c561f5849e96270e54155837a9623164430a4b0f844a0c42586c23b08112c2e1f7800c9613183429c4b078ad2157a15ec2e709620af2582c3ef07da0032581c2f506f5023e0ca808e96032b0c0fc4aff8286128257ec58d0b26181c57dc55b09f614e257cc3eb08152af655e853495ef050c0ec4af586c22a62579c035005e2bca019c03500662bba579c2e7057902e607380b895e3181c29c4aef87c6124a576c56b0abd163e2e2858e95d700dc03b806c95d30e541c04ae787e2127a1d5c3ab05f20dea1bac375015d0f6e1f884d287af0f6c2ae83d686470c8c1bd4ae581a6024a571c2f907220e8c1bd4ae180fe08140784adf81ba0eda56ac3f915a910d621a843b0a21167610e821b0a2105ae019816b0b392b76103855e95b713ac2af4ad981b6024a56bc3eb08112a160bc81a094fb019c0784a798736157a0f6c1ed00d9298e1aa82f31551187616e861c8c470fac252462185b20942215c42b04b1187e005823e8c3b061426a461b8422096230cc21104a5185e06c80928c2316d42ad460994e6090a300c55b0b6a07e210ac217042a14422ffc18503e517f62a38488808b00bc02245f5804229e2199c333066905be0b78a628bd31134542449584fe29f2249c54b092912462a584928807152c248436d8a9a0db21b4c54d06d1090e28a8402815700c405540198032090a088c01702210a8601a82a0827700cc09d45378a2614da1b7c54d06dd14ee289853a880b145420243ff8a2a0ffa200c5150801177e30485e88b9718242e545858c1216122edc6090bbd170e30c85fe8107186404145b78c32170a2d0c6190b41162e30c858a8007180400145798c2215e22dac5b70b6916962db85a48b3716dc2cd45938b6e164a2ecc5db0bb117562ed85d48b9b176c2e645c78bb6171a2c8c5db0b2117c62fe85f08bd717f42f545c58bfa17122f0c5fd0bc1142631185088bcb188c2f245ab8b5617d22adc6210ab5185630f855a8bff185c2ad45a98c2a156a2c0c61d0ab515c630d855a8a1317fc28441e78b52079a041c5810105000e2b880029583007c560436b8a9a0daa552c52515492a5601d8a94952300ec5484a998ac22a62158c03d0561013601b804c822b007c08a42b3807a0aca08cc01f0231045e00f81168237007c08d414b8076052a129c02104a5026600e8098809700dc0254097803a025a04ac01d012900ae00d802a815f00e405742558042095212bc02104ad0946010825088eb149423a4a71843229c2049c01d01252b561fb800c8b4717f42d14ad38ace13d2066c01d019a024a568c56b14b52b3e1e883d387a6157a12cc02104b12ace06883b88c270be41c045c18b5617022cec59d027516fe0bf84d68aef006c55940458aee01122dcc5b90c2616fa557c03b02e601b22c1c0250db1023e0ce806c809f013c2c1808e856b00f415a4a63818e00c404081b1012115fe02c81a4808715dc02141b38afe013a0d6c1b3035a298a3e1c18b0f8515e62bc804e8adf000c0278aaf0add2b360bc84d68b7b16ac2de45778aee013a2bdc57b009d2b2e56181fc959301e40d0436b870a0bbc1cf836a958f0e7c41a4139806604e2562c1e1031607f203dc01b00f52b0e30385ae958305d408a4abf8a6e2af62ad86050c32185a2ccc5fd0b31009e02a8061004d2aee2eb83c68c0f18243034ab988a2298255bc07700912ad603a80488bf7007406c85fa8b3b013c557859c956701d40134091802a013c2c1809094c714242ad8a630bfd2ac6309859c8aef15e430885768afb15f402745bb8c0216ea2c1c5830c0215f2024c037009116263098588955f184c2bd4aad80aa0682537c03d14dd17b630c85ec8bf706fc049402d803600b22b9c5730bf501ee03d802695570b641dc4aa9846e2a9e1cd8310820304042884aa586c22a8e23c854895430e3407283c688eb158423a45a78c46169a54fc1e301ce07e229cc5130a712a761ca855e8373022c0dc45878116028a2bac5750b0d173e31185ce88eb11d42a44a9b80fe068254cc4810a91172631185c8952f067c0cb806c952b040c0bf814a9527148c1a1808b063d2a460bd814a951f0d7c2b18548951b0e5415582c08baf181c30485d69517006c03e802694cf08645334a89807a0b4c10c82b4950f109c2884a85950a24a4133891e950b29f4496826b12392a0e2b1856709152a0602a8059076929fe02c806901e529f613e8265124529ee01082530a560942014c01b00f600a253cc25314ef109c217851094eb017c032800c94e7156c2ef86090c350cce295833300420b4c1294a7180420b4c1284a6f85aa0ad2536c4ed09ea05e416e806c94d70e641624a698a16143c19a40f98036009a07ac0f900aa03d2533c03d05a60ac219cc3390a1a0cca1d9c0d101e203cc2b583cd0abd0ebe1d98069075d07de2ad81f70c2e18642d64a658a3a0d3c29c4a638c461852530c5130a6e100452fc6050bbb18642ee4a5d8ab6168c2fe861c94b70e642af4a598a26146c1a4853894af0bdc0064a55821e04c229ac5130a69) (ReplayFast.packedGroup 6 0x13c18688ef1156246c45c817101ee00c2027c06100ca0edc1898063003e007400d88b111ee194445e852f02de07cc486403180c6018400d801300620204062816f009e15ec0488589035602ac0f980e5119103f6498891705fe0df2002c08900ca018400f801d0036004c00283b5126223e4459893702e2107407e88bf006203140d985bd0b56130c24682b5124e0b34189836481fb019403083b501120d9400d801f11f224dc20e8021003a03f40d88111067614bc295865a8223008400f801d0a1a143c22581cb0cb503f6030801b003e23e449b841d02e201940318021003a00140eb81f3120206ac29780fd02220cec2ca850f0276128415a892683a30974134806500c2006c0e88309122d074613281d10c5201940308309876a08061c9855e811308042a3808883a30c242af408984020d5c31d820103a218c41e1808b06c202221e1c1d107860802318c1d100c2074c02980f7040218c41b086608c630194030801d076e257a1e1c3610cd1074603081d100ca0edc1e1462b896e2de2044c1cf0ca5021604480850add0f0e010801b078629141408920878709a413389348403074c48781cf00c2014c07b86310c560f0c00f801d130e283c4e18127013619845288479040118c61e1801b121e24c2315c3c303a2243c314c021003624c41348a408c4f008400e82691302026c4db43db8c620ba431a43c383a618a41ed812303a209fc0e7802100360f0c313809f0c5625c4100462780c2014c07b8063003a257c4ad8627034a2a6433943c38786028431843db8c52074403080530042007400d81cf01ee256445688a304ca0f0c33083db12e311e414b495983a20184029801b01ee256431883c3121e23524acc06100a603dc31480630042006c04e88d50c4e230c339811d052e12040d288c68c53074403080530042007c00e801b01ee25c43138673052e12043148959114e02744624959803e007404f80a112b118a60298063034a018407b801f0c5218c431a83c30322265a4b8c01f003a006c47c89711336027c1e18630930b06440fe49838042007c00d826504fe23c220bc11d023e24220e8c1d10c4e105c32846738caa1962328c06500c2008400e83b70ca20ed2335c96911ca026c4c84663803e007400d88f712de026c4cc46598cb2198c338834d0cd1198e1a183470cd51966318862b067e18ba32ac021003a0bcc19b462780ca018429383b683a3105c525801d03a226121edc659021e1a0a100cba70c4d074601081d1063228f20e8c01d082e008419c801b0ce2260c1ed893103a2198c317806100a6006c07580f711a9074600e801b116607443178655013a06c410088d487b7105c4c1801d00420ce40328063003e262c0e8862f0caa009408786690ce611d42928479088e0f6c224498b803a105c01083390ce2198c4c5862f00c2014c00e80eb01ee257a4c5c01d082e008419c86630ce2018402980f70c5e03ac04f89c2930700740108339003e006c50788f912e2027c317490f80ca0184010801d076e0ed4293865185f20cda20bc41700ca01841ab83b6882f194431d801b0a8e105c49581d3121e026c5d0490f804200744c5898312be09bc330441780c2014c20b46518c760194030805306b60edc2a38651082e294a328c1d3039e018403283b7142a018c0f98651148e06c600e801b116606c44874a47942a007452381271315294e00e801b11aa257c523c06100a6026c0e980f7174128560308053003e007400d88f912e2026c4cd841783a603da20ac4171426281c20a8a14882f294c5228417148d294e20c841d14a5194632c80eb0ca11986335862b01d619825d3c10f0c652e964628125118d2e8e093812f132d2e8600f801b1336235409389c8956304a446b49d193a2049c471448f823e24b209dcab1091e04ea220c49b093a11025cfc50f02092e7653a825297370b6c1294b999352048c4ce4b9780d2016407b4b9580b2015c26b4221840207620b4c2210a2104460b4811097270e5415183aa972303ac580853a971f0c341644b8d8be2174a5c5c6050bba0ffa5c4c2f3170f14bc2884aa986c22aa25c2c3e307fd17160f285c497070aac1634b7b87d22dea2e2c4b9008216042e282be970314bc1984b7f896e0784084818b02b104c62f1859b02612df62ed85f896f711cc2044b79821210125bbc00702292dd626284ee96e70fa42054b71806e00ec0b14b6f86ba0c42578caf10ae1184e02f805b007a00e430983b706fd2db61f1840096d311a429b4523807a00e41c98b688373148c0dc4b6b853e124a5b4c2f507011096212851096cf16042f083fe96cb05845b1c05d00a20692309c03d0072184a5b0c5730b012d7e28985350c0a2d762ee85c30a0210025adc17b01fe045a5acc2d90be92d5e081851096ab144408181de859b0b34105841d0031013e040804e877f0efc1e1892a96a701fc067806c96a30b6c12b4b4f94ae2d025a6c4af16712d2e52f8536865f0bec197821d0a2106ee00e81ba96930f8c12141f783c2063c0fb4b4789c613fe2b9860a8377008419c41b7836e13fc0dd4b4582ee07ca5a1c5d90c29013e00a804e96830fcc59fc52d0a212cf602c805709a52cee0cc804702c12ca616c82568b1f0b4c59441a7871e079402082bf0b1e02ea0d1c1a700ae068a59cc3e1080115962b2855e966f)) (q (ReplayFast.packedGroup 6 0x12d44054509894e12ac254880289a3147c28d885a899f14bc2968254898709a4027449f8fd612f43f64019803217a224ac07d0349024600c892d092a24ca00cc091003111ae23584690fc90cae1958aaa80eb01d4025444985ea0df2222c511042a0f6e1fa800c87a715a4279433b81fe2a4201ac2d500690c761fb82a9093d0bfe03f80f085d7133c03584d085c7050c0af42cf896a0ffa150c51907c22e2c29b416f823a23120b3c8fb1216047447440e996860f2206fc1670af1030e0fe83c90bb216ca055c18f03c207f2027c04f04ea09ec51f404f945e0a045194013872a0b12002c51b063a1734584400182de0b8c06f80050042006c05583d3000224741e08684800305bc17182eb009e151c12d830b000a0e74010801d01be0d94180833b0a560a8405583d30626030c226833d003e006c16782ff000209741e088ef123610743414001803e006c00988f510ce21a4497841d0d0618cc344862501d20002150c06500c60a821e9c02100360f0e46588d104ba2332175c02100360bac488891d04e6248a175c2cd1232097449640ab80c202ac06fc2e302de013c010801b01be0e5c17583d311990bae1cb801b05d60f4c46542eb84ba0e5c00d83d311a1037e171816f009e001412d802100360e5c17589110786248c2a380df073a0f642b381d08787008400d83bd84e62472175c00502de0b8c17f831b05d50bfe00e801b1156097445742cd84ce0b32175c67706a6013a064c60b0a75030e00e801b0186032445142e3804a18ea106cadd15b60b82022c171008905be186804e8113146c29c404f841a0014010839701fa05bc171804f011105be1cb80fd003605bc136826504be0c3c489416f803e0bac134816e841b001400f801b07860bfc106890911ee0474472420d877a08341ce81bb04b60c5432c81bb07b50ef6010801b0bd20e740dd801d123a247c4568923077a0c5c33883db87aa150c33a83510c5d0bfe01082ff01120f6c13f812314410f6e01080890246288a1e5c26b04ee24421e1c0210036157c10382e109d6083400c85e912450836010801b012217a4106826512590efe1df8a31050628ca1dfc27904f6290a184c26304de09b451c409184da0242175c39d0376007400d88d3125222c41e0831b0ce10b8e1ce81bb0042007400d88cd123e0efc45683170ce10836010801b0bd224ca048c26904de2932002c0050122083417182eb04d2098c136855f061e28d217fc26d04d2007c5048123144d0bae0028091041a0b8c010808905d609fc08f89e485d7008451d8275041e28c2171c56b0ace0b8c175802105c2288413f8a2285d7159c2b5826904da0b8451342e3803e0b8c134826d02462822171c1230111083604880050042006c171891f01122474138891111c2083c2b5856705c20832171c01b05c624a412e8915061e23942af801f003623dc2b5856705c2047448442e38036007c132825f11ea244c471820f0ad6159c170811d120d083e187855e836b248c12f89188123024400d820f036a24ac12e830d122d0b860318053034906d60da8004841f024400d8021000a06d4490420d823a2412048c005012206d61e783cb0abd06be4d68269135d0246010801f0122281c08f89e8812309a400f8a0b023e27b2002c0050d09013e08f804e8113008400f8a051306280a027c9e704fe279200cc01904fe0a04521401994760a0c51f4001883a05c42be85bb00320004107820d012206d40d785350a12180a002c3bb009e0014010801b01122472166c26112250226002804f0112006c47141b387c612a42004089809e022209dc50f0a160cda044c005011201940318021003e006c47a81b30bd224a4496834b0276097c3448913061e107449782a189aa082e273855e8367006c002825b01120c344898261061624b40d9890715b60746245848907d2103a0d9c01b003e047447a404f800a007c027830d03660744131811f14010746010801f023e280a0d9c0050366098c01089e48367013c186800513c506c61f083fe809f013c1368005003e05be4f5811f1411013e044804f000a008451d413b86960cfc33a852b0ca904461318a36806311242858444800b00c413a827f000a008400e863b01fa189c186897f013626b207ec0610157014c07940818556127a018c0890062013e1a5834d0c6d00d61bb83b480630084002801b00c2014c01880f3119900c601080050036247c018892304e60c344884031803600140108089123e096c1b2831305c20b8c17580350042006c48f830d061600c431680e50c8900c600d8021003a22b406f801f11e2248403280610582157c2b484e7076a24941b3837702e200c445d403585d20f6c072864a800b0ba4347800504ce09a400d8265126609741868918800b09a4132825b01120194030801b000a0edc1b28930800b0bac17182e104ca09a40e8856909ce13ac12d82e9000a013c040836700c2014c00f801d0036004c47c88a711fa23b41bb816711e600d410582a10b8206cc06080f71189020617c80ab06ee0202055c06300c2008400e801b126e0cec20e852f0a5607cc0d8865a81030c4c1b3806100a6006c07b808111b2233c10582cd0b720a82040c63b01d6199a027c25b05d20bac170826504d209740e8855d0ad2139c002836700ca0184029801f003a006c07e83b70626) (ReplayFast.packedGroup 6 0x60e0c1811a9743036404c4b538ac62d4a5cec3970ace16aa5afc45d095e14545af84fd09f619c25ccc39b05912e461f88442971b0abc1bd4b7b8be22dea32cc513071e078c32c480d909612d44064b8b820204625c2c2591402002c0e2811892b7269c4d0831b12b52e0e1f584a088930e4c2244969813625a21e2c38b07892c8611d8b2096fb17b45bdc491026e057a5bcc569033613ba5b7c3010a212db611d8b7a816f078c05b4b538a4e2d4a52fc4a914bd12462548490948b0e6c5224b5d89522e122e0c38b0b812cae1c98b2a969f002c5a74085802a0212477c51511dd2d5628a8b5c96a70d642a44b4d8a360d2429a4b01960214da490c455124122ce45984ec9697019c03484d2858f00dc01e82c695b30c2448a8ad912652d2619b8af30669133626684f088130fb411a84088c8b0174322443d887a14425a1c52d088d14161c5850496730fbc205465180ae19424d6c52f13592cb64f98933023e284250ccb9509e5276e0ed80cf0bc9254e26284a0929f00e401d81de876b2e542784035876a00d43bd4945928a28644a9815313bd25164a2814f02aa253a4a2c94502a2276a4abc9f112ae055451441a180a201740d04b1b80fe03da585c2f9170d2c260358b0882f305cc0bc84a081a7034c04a4aad80ce2ab2542cb9515092c2602c81a095fb066c0b24a4b80aa292a4bfc97f07012bee0c284d695e70b641294af18a261962577c3eb081d2b6e15382c095b3098448f40fb81f60e02566c3ed081d1f3e22c87ea86970d2c3e74acb8ede1dac1cf8768958722d418d8922957b1b641cf86d6924312c44904ab98a6e2aae28d8519103907b60f581ec95330b6414b4a95866e2b641984a9181f20a5a53ec07b052129ce02b805503e52996108825494bf0f8c2014a558a5a110a529c5250ac60d8c5514a4b80b20ee2282c5130a09291e295851107b70fcc1ed4a45846e0b02520c827001928f61a486e4919f0f8c25488ce819303242004a2189522852467c465119d1df625b84a90ef903262f080c8942b14d452f8b6c8ee7178c2cd8a5486b7149c1ad8a988ee31dc425384ad09521dca248c3e30921282e5aa817c94131dec1db4a0796fa1392502c3e70a4212f4501c10f08411d8e5c684028ec3085411f45cb8ec21d8a1b5c2ef073e172c1b54a018b3a09624f6c335066e0b641da49eb80b20eda4f4c2030abd279e0c8874a93cb0bec12282229163078407588b10ab5278e0c684e2935b0bec288499185360b024c5c0a903b517de0de81d88bcb077c59681da8b3f17942fb41398a96218207dc2d50565000e07d80030b3e04e24c1c3e9167d17462a585d092e306f44b8498185460b024bfc2d5076d25c619d81d88f2b147428c879492bf144c57841dd807200ec0ee434b869e0d041a586be8f9f257c1a483510f9d257e36183450da525663078afa8933076424c8510926f0fbc288492f87de0fa45ce492b85e60d5c188484985b609423bdc0dd03b517462a6882e8b9717442e58a928ee31dec25984af0ee11dee42484b70ef502de1c680b6924f0bbc1b448278a5a0fd4288473780f20122395c72b104e0e2439b472b870a0e34395417d83be076c0be814a924b0e6c58349218a262af2135c27d04ee09ac517491b94be14d248bc39305ea0c44109823e8173010405c490f8f5601043ac490d8a561442485c1ef03b11fee3fd838b071a1c7a3fdc7fb071e1cba482c52d0889240648087ff071e1ce2480c38b071a1c8a479c5290a2123c62548b4b170923be25b85c291c70fbc20748e18bb616ba46cc13703bd233e0848a609193077c33a80ae917f149c28848bd8bca180a45dc3e10a322ae245ccb0b081522ce56684f4916316d456248af85f22e021bcc3790a2122b603f8a7d034122ae03c84f090d300fc05e46a18a321a820b4c21f02d120062b0847b09d91d8625487608ec7200425b84b50ec520063b884b910011d8625684ab0ec1219e52e815690bb039c300480b895612a440248038a361eba36dc3e908de102a35ac03f02c91a8622885368d1312d4150468384320b4c159467583e20762339c1d901aa02ba338ca73080116262c483388cd3016415a464381ce038c36d46318c621c2a313c06903e5175e07386a0878f0f1c2eb85348b9f000433645a983a21042282c51b0c4d13e6565853889ef12a4577436f8a0a13dc27c8493171a0dba282c5a90c86173c282466184722dea32dc0d3015d19662e186050a75195607380bc85d32c4405e40e985d203a2048c0f90521006600c80908ca72b0c29b43d98ace0f62328c06701ed192e2eb853a8c8b018c00643d383360f4a321c54b163518d6257855a8c67129c427463181ca1ad2317c0010c8518b628a862c816f039c05b462d8a9612a41f18b1a8c532174257884a82ff05fc269462786822bc22e2c38f0b8918961a78b9082d7144c57e40c7818e05aa150c45105410efe5d18b98834f12e40d342cd84de0b32184c309077d17a61ca8b828b9b05dc5a945c189622bca2dec39716dd00d606b80348b7712a45a445b9889e2d322d9c51314c90dd606b83748933126454a45058a0a0dba1e2c2e7078916ae1ae83d48b2b181c29b4589970203322bec355062115ee2298109096e2ce22bcc175023513fe27284ff0a75147e06e83b48a13142428f84b1095e200228fc5091092))) (q (q (ReplayFast.packedGroup 6 0x2f4416b8afe81832b0c49a40bf817e22dc06088a0900b0fe40a084a08fb7144c55f413b873e1f4a00bc13b14d1005600a801712e508b6116892e8efb0c4c1a587db06861b323bac143170502de05b838d16210b1602482c48ecb1d9440284b90ee91d9625b84b50ec912b63be8775095a212a42eca0d0895139617384e48f6b00341fc8b888e67119439d46e187d61442158c2d7056104ee579813a89bf0bcc59944db871a2172211c5190845136626c89a309b6270226cc4df09b226aa36fc40f050a102a35cc04b02b9175e2eb87b50e66038c36f46a38dc21ae407386a296071c1c07587188f1b14743c64adb8a362052567c267178129be2b48200945f066c0af498187262c0a490c009169d0dbe28c892085ab15341b7403585aa00d24acc51312b102e60f080b881fb2b3c07e492f872a2b6a15ec38b057924761f6892e91130e544c0437181ae0dc2436c37714dd21964328bc504da099412f891290cb2194436827904e22472436ca2f04fe2442432c86d1461175e2eb80e501d61c3a2ebc5d70d6d192e1a7864b15410a364328889051a221a061c0e7018523fe1c588fe968f149c1ab85489577022c2004a5d8ad2067c23e84f481132aec0444a3b8532186c14b496386c22cba470c57b11c22b12270c4b109c124fe1cb80da927b2d1c29b490587c2280a436c86d1475162642d8863097a2182199c1e500820e3c52e81588427258c49f893c819b0bd4291835307462b8c0dd821306660f5c0668589120a163a502c17b023606040ec421788ae2812082c149020903560bd81d903be060406a81f281b70bcc188823f042e0844198833701b62e2404945f981d61d2a2efc5f90bbe280a50ac34114292bee1a0808894831fcc3ee83410fa525d656a84a4864b0c94069445d88be11743f9489d8136027444e442d822604120c1c42d030508e611c841092c700fc49f896302aa25d2506c59d04a127de2b8850107fd27be2df8afb03b127565a08a4093a312d4255884c91eb2c1420740cb819602ba03bc0770095231e2ce8254918711943f3436b8f121f743e9836b0fa905be461816f118e047c4cb416f825205ba461c98f1186048c4c648e7960a103246fc14302c5138617384e0918b0e6c593448f8ace296a1e0c3c1142e27dc08f89388783237c47e812d13b104be247812f118a049c1e089d0824f275409388e6825f04bc096812111f20f0447a448f891e26544fa83c113dd123e2478a0d023e26741e08a12941b235c1e08934891f123c5064441909e215c533844092ab15a40cd84f492a31404530467f8aba0b22200c53b014615d430640c988ca042425b818b080203242f185b50b362b14050813482a31a0428c882d0a36205433f851702a100a601483dc82a30d4c17984451665053e0a88955128e053c4a8491f94fe0eda436cbc504ea247a174c86d10de0ba2433c1e5097201041c7886697a7119441a4bd1828612925e7c1c1040607ca2f4c5e90462286e00683f90292277615584a482a71574160415182a2286c0a989e082a305540a889dc979b0bac26a82d709492f2e108825086e30dc40574bc98202045a21fc56709d910f621c843f0a2110de21b843c978f015c02c84d48853033c17f421f85aa087a212c42908492f165e2891504d228d25e2c25d04c624a2350c4b7096a1d9a211c6a1117a108a193c32706421442211c3e1084524fe5e28153029e24fa5e2c93b02a225925d2c52f0669030e0f1838d01852e4605681da91db13145c848eb83be03540ec43bf877e2e9446b48df8242049c47548db825e23164c68127118504be09681211189031606288ed025e236c06288ed025e237a476c0c5025604b409088ec91b7049446d417982f213242774bc3898e2dfe0b383b6816b02d45bf46f783c2078c37b4bc184d2097448c4bbf84e628ea4e7c07d00552436179890c91ff0b9c1e448dd853e18b244dc567166d22661ae8b1c8ec70e6c11e82c686d30a7c255876306d107de25981f6857f010415f4161806e00ec0b0404f889a09bc027412f824e04bc09689ce912f226446e8897029e226a46ec15102a6237a44cc89911ba055447f491b8a9612ac1c785c288c7118c28d891b16b92ef6396838d10512eee006813f03b12ee61188ada976f00ec01e8622976b050c1718bb382c62ec603c804a975f152c253895e975b07941c685c2960314745804abd957a1b9250fc52d0395280e2908a02940f060c2bc84ee89330dd424c49fd830e2dea1b9c1090365087e10f83730569275e09f81de914709d450f477b940e10120b3c0d70ef503160b380c50246047c4f040c593ae04a44fe40bf818a02fc4514bab872202ba1bcc37903bd254e28e8b6890af0fc44a9457d85e615f2427c4c515cd210e427845908ca11a4421484f90ae213c22b884490af114c23088569753119c4274b7796ee01b24b4c56b072e0f72454c8a90142026c4bc48a9975222a2452c8a5014225a25d4c09d12112296472809d1149004608d8117038a0402007c00f002223a2398c367015d026606d80988d3f1cc434f80eb0e192e9e0ad81048d670fa4238840a82f703fc0bd811484330b4c10c82588d371acc07580e70d351ace35980e50e1117f62fe87b90d76039438a45fd8bfa1ce407186e48bfb03ac07386a485170a2c2fe442388a2108a5d1c2ab15d1) (ReplayFast.packedGroup 6 0xe4c2a587ed160e1e9c3f3855303d2075c44d8b2710ae1f743f987eb08a21894367414783b615343ea854b0fda00840ef844901ba0e4c17a8381055a2c1c0a3849d030a2c2c0f94185962e2b7a032c00117460aac0eb8974804315343ea854b0fda0194010866f034e0a2c00082f507260fac57b8623162a0e040a4814709320b7400684d5087608d411140218a9a1f5417a854b0fda19bc3f3826316262e8c054871d062600fc010806103090c4e00085e884c71fc43e682630fba0b9c3e680650a961fb457b871d0ebe0104026887484c700043e6854d0faa0e4c17a80650a961fb433781a7074e0e8c3e98af70e3a1d7c020826306be0254188861f009a21dc435800d0632084443942638f9a152c3f680650e3a2bdc3af80410fce262c010c7f108ba15343ea839305ea15442a785010aa6098c19e8311044a02ec01083fe84c711743f9855109f6154c29a86050b1602ea0d3c54d0faa0e4c032854b0fda19bc13181d8830b0aac2528081028e144416e852509a901962a587ed0a9a1f5403281850626037417a82e1034e0fac28885270a4a0edc30e82ad16290b8618f81d71745069e2a687d507260bd418980dd030a1f7403287f10a961fb433787cd05ce0ddc48b83110702089438e80a900c2069c17043778fba0d5c367871d123e0394442431f8556277425183f10c390c4e0c287dd00ca1fc42a587ed0a9a1f540fd87cd05ce224c17a83930892260405681d70626245c1f58b830aca23cc2ff431386ae1f4c538809511220c6c43e42e197a21d7a0fdcb130a1e0b820c2c0650a9a1f541c88b2280cb1fcc0fd818500ca07ec3f9854d0faa0e8c3e983490d9d01960fd87f300ca06163ee834f0d9d01960fd833d0a961fb42a687d507220bd42248981162602b40eb891700ca0f545c18185179d0bfe2a8854f0aa62a7c2da895883f707ec2a687d50402080c2b641fb8a9a1f540fd83a30fa60e743f8854b0fda0bd438e82ff06261f9c1f58775040202043af804d079e1f340208876862715343ea82f50fe6152c3f6866f0a0613ec22e85350c061724030831f0d9e144404581c10f110bfe06e854d0faa0e442a587ed0c3a06141f88437086a10945a18aed03e507ee2a687d50722152c3f6866f0e3a0bfc17a844913022c4c0eb82ad055e07ec03087cd17060de4402891714f61d7c02683530082034c3e9887910e60c6c43542ff800215343ea83910a961fb4337818505ea11244c080ad03ae0ab424b81fb00da2f34576882714e50b861ca82ab13ba075c1bf428b86ee076a131c14903f7000445b8b8d001906ee0008a1b047d03f6030851080cb0bd415586e1122d01860008ad480a708c4553401b82262952000c01b03a6000200fc38d16bd00761a48aba8037173c31d801d003e03f434281fb15f618342ba83410036014c34283930c8e195c072858680a72bec30685d90c0617241a0839f05de2a845498640803b007c18981fb003603f4342806500c2007431b865d0686022c1c9867d07620e7c1858986803f1a4c0fd80fd0d0a18ec33b865f0b6618342ec801f073a0d540dd401f869e2a84327401b81fa018402980f30d0a000400f801b15ba05bc31d80e50c9d083608f8a0e83f7073400040fd86ba03f44b4800081fb03f402983b281fb00042b585aa80c7098c4da40218bb61632000c0630042151c34980630042151c07e889903d20cf422680010cce14ec30785b5041a07ec33686670322018c07e84770d1d0836333863b01d61a14071802106ba18ba07ec0630042151c31d866701fa121c10680eb06ba1a12106c06305160834185802085170184029801f003603c40b740fd8516018c010847d003e006c07e82e102de0c2c10642e18c76199c071862e85171a2c03180210516151c241868f0cce064403180210a8e11345778693127a1a32010c2e100c2006c17f88e514fa008448442ff85fe018409183bf00432b8401042ff85c218ec030801f0cc6274c17f8a7d13f50b86170806100a603c2170c0210c76007c00e801b02de22a4050809d114a047445340218042173c3f482e08043173c031863b0cce01840298021003e006c34280f701d605bc148830f04190efe31d801f077e027c4ef811f13f50efe00f801d12ca047c4b64213912e251404f821280c70efc03082ff00c6007c00d88db91b62b3e4ca8ac391ae047c4ce40638cce18ec07586851136018a1dfc06315a60efa031c06300a6007c00d8abf834a03121dfc63b0cce0184029801f00361a1407b80eb077d115622a893c94fb007c00d8129023a23da49ec519094e12f449e4a43844a2caa512c4af0ab614041214979863625e22d5c3970b55248e1cb83d49133007c00e8a1f03a9211609488f68fd30e5c44c44c38292077a233c4c3108a119c3f444c388b6114c3f24111898624b40888a3e8987130c5678922942b11fc11d83610a92157459849c1940e043c47d459f842e167c271440d8a92142c20649378a162c323f7cb3902311f8e49b800c88d71fbc232846b08da1f8a3f7c9c117521fba4e0c46108d509861308bbe84bb28e4521825d14991f0e3e18782935b292c1eb4781831606443c0478d8a361e324d5c9ad00190c5e18c83171449268e28d8a14916f0bf400648a1939a26e420e899c81a30f7406883d486d30e1c1f384bd06d1212e53e8b1c85af)) (q (ReplayFast.packedGroup 6 0x1c2237fc0e5003903be077871503ca1d6237ec6fd0eaa079438746fd83c2078c37f46f78a1a140236ec73b03c61eea349c58b0b791a3e38a838f0f551a3600e88228c6f02bc2f24385929e0ec2126cbbd070a0e2439c406d849a01b22c5c22f001914e617f831088d3092c2958196874f0e9c0ec43ef900e0e3c39d402388d2008c31b823b07dd008e011846510a113e629c84f90c0a061c2c5886902c919f6349838f0d1919b61ca82c90582011c15181ed079d198e07283c88caf298c1cd8237148a0b2410c865683e7076447581f28c9f05ec0ec44e7815a059c1bf40238dba18dc27380228b9720d41a786e68b6716cc347870a89cf253c2268b21081219f221dc43b0dfa0784386443b83c607943a940238046131a0cfc52b04960d540cbc2f3152901b617d8a948047065c01183830c6e2db40cf843b0fd222b4036419f889a08dc52282c9156a0a4c54482f5009210d445541978c6e008c1c1894f089a2db4492843b00da0d740cb819f09ce0924548443b88ca1fea011c6db004503be0f181e10e05008e011800501db14cc0ea406d929e11341ae87e909e201ec14b82990876198a011c7330c9e18dc226871700460d743f48b9d01da03bc2788a9100da0cac21a4023924a172c33686f70a3a008a38bc637124a172c33686f70a3a08143f480238046257a37dc0ed0fd1193e0f2864e89cf15a458e80d109cd1bde00284650f2519b6232845c8c6f18dc33646e181ce2b1236ec0050a6611344aa81d48d3f08d400643bd8e3a0e3c3e642cd871a1c72027c04f059a0ef448846938e520e1c38f468f83ca1d42346c3890fed18de31b846d08d21fc2345c211003118de36d86368d072d6c34545e995c61a0c2f444598a9621521f7c94f089a112a002c00507de1162345c11702ea057a22cc46908b22162002c68b0009196e1f4865a8d1711345b946418afa0d541c9868b06690fbe22680050c822c841f7894f08120032345c0dd13d91a1634f80e301ce1b72320c6410cd908ce2088233076519f61f7800c8cef22241db466d88da1f3a320c6db000916ce0f081e30df505ae0b580bc800b0014263c4650b650c6626383188b671164423402397a60d3c01144cd88ca11b42d94005839a00121d2c73b0eee0104403406d8ad2253c2268391163e03441ee83a501de01b418c84cc8c7701544f544cb898a13b2011c4650dcd001631b861d000a11344a783db0a5a197448683af0fd22acc265843e800b1874296894f07b6197431b8667173a11345c4851105da0c0414782990482008c31186410a72183431d85fd0aea00140538abc8ccf14b44a7866387b6197e18385108cbb0bd4288465b85fe2cfa0f7c1ef03e201b232bc5770525193e23287768c8f034c0ed46418a3618ee232881a8c5f0fcc0064381876e035c1c042638c5e098c3f0463788da230a317c26309561f22277c55d09dd18961a887d28c47188c40c834f0dad188e1a08a3c81130e14044461d88ca0b3a2f4c3a3115d0cce25c83328a0f076c06981ca88bb152c42642cf88d221420a9c2a902a50abe1578bd083730d3c07288fe81571c743f387f1095e1e2428e845d015600840dc87db07060e3457687dc83731fc422e85e90c0a177438e87e70f1219bc0f2875f0d9e0b3c3f581b903d2076c0ec8ae5027e050c17f87ed036600b421b848b02f61f4c04588b5023e25ca0dcc7e70f121fc422e85e90e3a07943af82cf0fd61b3c30185a7095e147430e8a6107be141c48681b90fa51876367845d0f1219bc01683db091624343e98097011606dc08f88b4859f182c2f5866f07c2085c50187ed09760b3a055c94f0f1200843f387f10e3a11743d384af03c617a40a3860f07060e3c1c485b50f9a1f5436780e3160202ac0f4875f17720f3a26fc35309bd17fe1c88aec88bb1f9c22e87f08bd314dc28e878885170a2c57345cf8cb6072a2e6c7730af5172608488ba81130d0404445b388b21f7a2c6c2f3086d161e18083db0a210e2e1c5838f071a1f1a1c5c71907161c5a2b2c05900d203c22a8c8a91349140e0af816300f20692280c50f10b9139e077806c89c7146c3ed44d581c62382000c001116d126600089aa892f00043f1445180021ed2225c00111cd111600088f487b700041ed44378002291a1ffc00113a90f3e0008bba878f000458243bf80022dda0f6c00103d90ece00088b88763000422243a780022aba1bcc00112410dde00085cc811f0004047431f80022baa18cc001152d0c4e0008a6c80db0004036400d8002003217fc00114ad0b760f180e303f90b3e0308afe81130e7c04442ad8dee1c1c0f2874a851729c42254263896a12a43e541a7837e2e820c2c573095e27f427141478a3a1f6a010c0010a9a152c33787d50fda00840c281a7055e00340a481d90002152c3f68021030a15343ea81470cde0e4c1f581a7055e00340a48b8309921c740568b070f4e07a40f9889b164e2c2c3ee8a4105fe1fca0d3c0010c462c540a4800d0402139c20441858a961fb42a687d50cde06145468231037506160a3818503b200042a687d5034e152c3f682af0cde052400641a78a9a1f540a3854b0fda06144c08af70ebe008442787eb073a1c7405487cd07262c1c3d382f50fce154427d850111362c9c3ee87f301ce02e4228858d078e176c19e8b0f059d06162a687d50042) (ReplayFast.packedGroup 6 0x2a6451d4647872e191c49146098a2a182216ac29f05a91a7e0a086168d2701dc1ee42758d4209d2345c00d042a14e2323ca4b0c8d0cbe075832e889713f421b442187c210821e1c74b0581054e4a7815300190cbe07186f884eb201c25c877684bf153441941af889606bc3ab417d8b1e2604579832f1651052e0be814b015d06be225825e80c70f0c0d7827500c519ae11b8b988297019c0a588ea86e314dc30283710fb5036657285e501b2076a1b8c8ef095e1e0a0b3c16706e217922a8c8250de6022c3ce427384e619ac0aa85508ce30bfc029800c8c9f26c44de827511a5191e06880f107b906c65ae81b10dd1189e2ce8a751401113e035862684d70bec45f42618a1a142c1114185889e061212fc1e30e01097612e826b04be28dc1328a3284bb09741308a3504ce28c212fc27104be28fa30bcbb302bd051e0a38792889707940f08712888b0bfc34944378a2a19c20a9c23102a629e221acae50c2e076a218cac710550df64bf837c885f2104419839f104902ae01680aa87d3167419b43cb86a624fa1d8ca490dc624e21d4c1e50e2d0c2618483a904f209fc50e43a9920e09c448143098f66242213dc49f02770bac1e040ab8276081c055830b0abd02ae09d8207041e09ec055813b040a081c0ff81cd03b60ea40ec817b06110ea61ee83d707522eaa184c20d05e60c441b88283825e1f7213dc2830276081c4a781d301560fa413d428383a6121c055827d929e163213bc52b150e2a52106c3b1041a0a0c13b827d122506d656c8309079606d21f6c58f17362c521d9c3f1121904ee59a813a876308341d8827904e224b21d8c91904fe28da09dc13b0c860ec40e985690916080c0e683b2876329e409dc94f03a6073405583ed076203cc09d830d088a10ba09dc3ed076202ac07981cd0862253c1e3840f061e074c583813a886302ac4a781d3039a10be2c68487082f046c06243ed929e074c0e680ab0aba15a4101813b061a07441d9c64f018904ee1798311086e12241d984890c3e04ea1d8c0ab05e608244a781d3086e09ec0628181002109ee243855f061e1112139c941113a250a106c7b5041a09cc13a8932841b24a413d8a4c815700b4055413b82320312055c0ab0ad2157c18780ab0ad2074c1f6813b160e02aa09dc94f0156111409d856903a60e5c1c983650f9a083456c87c707620bdc21a43b18ad213b2106c3af06ca04443e589f1025a24c209dc13b076202aa09dc1d302762cd419f413b929e02ac2228b070276074c4a7830b07260e5c24383af022227c4498830507b61444218820c87db2cdc19f43b18ad2083a09dc0ab160e0c3c3f1813b11c604ec05581d307620c1458343b1890e0fd421785108277074c4a783b1090e0fb41b2813b10c90fb644d80aa8763103c1f6800c81570ec42258417039a1a2c04b81d3061a2ce4235864701561e1c3e8808b12d61d44387812901421fa21d8c3b10897105c345869f039a025c005894f03a6112c235864701561e1c3f287d1011625ac3a88129021225f43ae81ff03b91a7e34581d311c6122a20bc4170d3e0c34187830703a61d8c00c833f14ca10f436a846b16591b563458b39082f1a7c1d8c30d061e0c1c0e9848915da0cfc4a783b115ba105a34fc68b0016253c0e987e1089611ac3f18773067e0e5c2b586d500311a2e3e7868b0d3d1fa64b0820512f91a7e3fb894f03a6073404b869f0fd11a2e40b894f0f9e1fdc345800c902f0c343e747f7929e074c34f848a8f9f253c0e981cd012e1f8422587e90fc2253c22587ce8fd311ac32380ab0f0e1f44045896b0ea204a408f897d158225ca3e7c2ff03a61f8c599833f0f9d1f8e0e9836506162bb23f0c1d303a10a2e262828a8fbf29c45a88b14830705ec0c18b828dab1b541ee47cf83a211ac3b9433f867e29023e6c1d308ce0d2e595834b0f97290408883af14a10d2e3b9833f86960cfa323c0ab0d99105e2188416834f069c32344a38942128c01e80608f932714499809b13111f1e42484ec8f6b28e451a82811229105e3da841711ca048c4ef47b593f621144e946d584a21b5453f47b39146289a3bac1e50e8110be21788648ee724cc51c8275149903ce02b806701e504ee217859d14ea2832088c7d502761f72027c04f022106d618481b48ec72c7c00c82d917951b8e1348a4e8dab0b6458f433f8dc60d3419f86d48dc71b8c1a38816893f127c3f84755908203943a34753825227fa3a8c097005a22d22efc5df09c10d8e1cb836316a60bcc293892b050a2a523a7c3c717110cae1cb8b330ace2e7442580d1065517a635683490ed100ce2f48b2f006519ee40d83490dcd19262918649071219ea3a6c21905811c3629b86050c0e1774386416d807600dc5b240cd94c600ce06684de800700cc52f84f702da000a3a5c21905211cd609f87338ce6077a07dc2f501f6112211cc47d04711cbe11d83ce8e5303943a743e987d2243238fc0e30c610216042812901491c5e1c68af08e2304a416e470f812e262234ec2ff027e2e7a321cb190ec60f1a318c71101d61cd2204cb71076710241d944cd8d3a190c31887b2815714cc0554467899a119a385c4fb0e15006e1fa801a88ff11fc49b470d8a2a27da385c54f12a1118e1a2846281730e3405c43cf96e211120eec1dd079d1a76385869d01d61cba384c74d03ca)))) (q (q (q (ReplayFast.packedGroup 6 0x17f411282290186253c10382170ba21ccc3ed855b15e204dc28c85930c4602f42c682b90c5a215210bc00505ea2cac1ff833d0bee2bc41c5887f023e0a32103c7390e821a942a58662818712d40db8005036208a40f3801d0bfa05ac07a894f176a085c026806105d22e2402082bb121e188c3af876f01861964094828c83cf06dc00e81e7040e0e3c1c3872d05ea07ec11282290b7a0ef2103c4b5000a06c4112822909be08ac10385d111921f6c09b851b15b6237440f422b8e821c9c2a584e283cf06dc25a801d04560e3c1c38bb50d1e1a9439682170e0622ec06481e70e7908ae1cb81b7096a001400e816b0362089411484df129e2ed458b8217040e1ccc3f1814906f21114312836e842f0424381420785ea2cac2de833d004219643d341fb800a00cc3a088f10a361c9a0f3c3df0a5a19720dcc3f1167d06de00e80ec8363144c38684fd09f62d9a0d4cbb50e8105662d2815883270bbc1b4418988a62412082c3f9020900ce1a9803281f70e4c07d410787ea10b2029c2f700a5038623f8a1481bf0bcc32040b78bc62892059c1e3016d029625489a2811b07d4342408585c207ea041c10902d501c60c68332806b0adc001401d806a197c00e844d098e008c30e84c516f100761678305039a00d44a78bb500e21e2c3ff88110da21c8c40780e5042e0074404807b8b1a1fd2038c2cf060a0734055829d0a6e18342ec80710e0a1e4435781b90f3501c632f8305006a2ed42848533059e081c4a781cd01560a7429b860d0bb20b9c30285dd010601c4311834f033e06c403d8217107101c61678305039a02ac14e865f0a6e18342ec82e7129e00d45da85090106182c2b986050b6e1774480814d03ea021404684e10b8213941e288ff05a20384072864d0e822ebc0f3807101bd0236299865f040e2ed43a2807b01ca1a32042c94f0a6e18342ba86030b4e18142ee8687107a20fc4788217036620e4042858d026e20640ec808b03d2029408f81b6810714dc30685d90c1615cc30285dd0a2618e431e86a50dca1bc437784e509c223c425e891b036606240c984bf044e08ac37581070b1a188c36b83c511fe0e84059856f03520bc4046808285cf2404403873b10a220d417386e6860b00d45da8304859f15ac05582cf00690a763ca819f0f19021611381070216254c30685750c0a17b427b8491053a0adc26084ff0326021219cc22908c506c6299865f040e253c28480ab039a067c1aa848303621cd42c583388363073421a80ab16561c4c112813f054206c41108757106e0d3c3e44207929e02ac0e6820703fe2a2c0ec817b027e157c34e858b06160a641488a77090509864a78137027e13dc006829b048e098203dc0ab039a197c299819f06aa120c03d8b5d044a0ce63c0816480f720ec39f86ed01ca0d3c03d89c4859f0e5c1ae8693059d0c165178afd160e012c18283d312aa016421285be859f02ac4a78445001604fc0ee81ff02b905ae385844b0fb500d60e6816b08ca00d40b5844d0046197c1678569099505ae01a865f166a02ac0cf80970f1a01340b582750c4614d430285dd0752105c21183390f161b4437f87228673177448085c90e0a0ce435245c983ca04245aa44238a261c9c084870b1759105e3ff87910dca206419cc08b06710ea63b787490e061ab437f876886730424315893b0576259a0b5c65f02d50c662b48477040200c201ac65f0a660ce44a780231086119c2b483190abe08043998435061e0c14185814900c200d407e43198df60c6219ccb350cbe09d4055833902d6105c084870b0b9220e4375873d069e0ea220bc6ad0e061dbc3a487670ef20394344801d044a15f43b4416b920209d441a87770dce1cec1d2834f01ca07940b54339809a09d421a85130aba0e4c18584170e6604dc371833902121c2c2e4880910ce1cf219cc6ad0e061dbc3a487790c96043c1ce8acb0846090419c46e3906a1e4c42386e7074a0d3c3714035801a14c412289e5006a0ce2195cb2b06551f9628987e50b8510fe01c803d06fd0c662b5844d129e008c27a8319087d140602c8b3d0a011d3e5db874e8c4b18941a483450d9d189631286d68fcb15343b547e3801a052439947e186ba0f721b7c0210fe20dbc3f5407d80fa05923e8c2ab17a10e2e010838b15e1165627d859481030aac0408bc705891f3e09f8616847302ac57e8a5d0472012a2e7c5cf03b517de5ad85f68cbf253c1e3865f081d1f3607a87c18bfa05ba32fc94f078e14cc3e08307167e197c20547cb8346031232fc23b0cbe12223e3c7ab01c61b4232fc02d039a226c187865f01ea17f42af81c509d605ba3e0c94f0a66075405587b5878e08ec2074127824e04b409088f88f67010449d4031898a215c427817b14ce00c23c3c55f060a03f23c1c0f901891e062bb82988ee711840d9476380c200ec30b47578aee2a2c0ae44db83c6136a3a8c7810f821e043a84663869e2bc2079c80b101901ee03d80f285cf0b9c1a786628ea306343ab474b8e5e12242044195832a13ca389c5230b162caa387c109086d085e4a988bd042d1be612d80aa830704640c18b388dab28444f98b2d023a2a2c51544178af2046c0c086d4813726544b5809b11d103ce10280f3082d1ba602089488dc7043c4a546d581e60822319c1430e6518a631484a90c651ad60c386b48d43) (ReplayFast.packedGroup 6 0x55413940fd832603f40da812c851b158c52d41b594ca00b4242830d003103f60558193025a00b40ea830f060e03f429e855e81fb2e2c07e81b484f707640bb81f2841f231c027412d815607540968541032612140168301118e2e2c07e804f036901f62bb807d005506d6242827a825b064c0da80ab03aa2cac096855d0a7a1cd4345412d965600b424280ab03aa15242868b3301ea0ebc14e81110bfa04b20dac02d012e121405581d51656083c28688c7151e06d407a8111075e1d7c09684cd0d9e0424452420f8156068c016848516662cac188839b01ea0ebc026829d0ebe0444367895702aa04b64c988d5025a27220c9c193061a02ac0ea820f08f61584592420f832602ac0ea820f08120c3c2a1855e841f02ac0d18193005a075410785430a7a102c287828c853b0834432853f118d064e05581d50326151c208428d971603120c9c0ab03aa064c2a1841083270a34016809701560754206853f118e21941e7840d08f61d7c05581a315de127c17580f5005a29e4595804d075e04444ab819302aa272a146c0ab03aa158c595864682ab028404e88a51152055444a41938d921b1c35f86c10d96064c35e427596060394071879e84bf0c041838290836f13644df89cd09ba26a2083c13f020d034618f816481870e641ae85ab018603440db83b884570e5c3f0422789662d844f1421f81c61c9210bc2250c11081e1bc800c83f70fdc157863283db0bac2c48a2c83cf114c42d41bb8eda1aac0728700836f016415282c483630b943bd41a984be2a3409c40db8726036a085cb570c2d037e1cd82c081b70bd41be40919502024206bc06700d2135a05ec2a90019023617f80fc81130c7425081490019020e25b870e803f007c076407b965e0d740444061828607ca019c1bb1519007e23280030156007c531878c803f000c00f85370c0a17b401988f1044a0e6c0308733026e264427b4061844a0292019c0bd000602ac5318033107a1d043cb86ef0dfe207a019c003073602ac11b801f058e0184046401f817a00cc00f80ab0006298c46783a8806713f427d851d0e921e443828033096e0e34387401f817a02ac0018a630c46036c00f807b00060224399814902a5007e04180890efe1d0441e885f0212007a041c0d70a6e181412680830fc9036e492800281af153c2aa837081870e6411b85ab06ba16f41ee821f156e0b0a05ecad1000501961ca861300c902964a780ab045a19b2032c2ab17a22bdc2878064811b050c57b82d7167607b2044c2ab05ea298c11b89811746035c33b40878f7a078c39e407b8eea1dfa01ac35d065500ce38281e50e91007623b89548007197c00188070cbe00740018033006a022403d87fb036e1eec002873b103620d40438505176a1172044c01d0cbe000c36e407b8cbe000c1f780030cbe022422e801d00f603b2044c65f00060fbc0db8005003a197c00180350066206c28d87db0a9a20ac5da8391162e01343bb83a5034621440c6887080f7001401a84e30066000c32f881a806b00cc001801d0cbe155c2aa80350f761cec13a881b106a146c073834109f100d625880030cbe226c4284033806a01ec32f8003003a03b4019845d0046022436e85cb15e1022600e80ed0cbe14bc1a9839703ce036a019c67d00661fea03dc0350cbe274201ac0350006007432f807b036e2e240468763011102365c483f70c921142044c0050b6606c439d877703160b743734087836220d4370877680f712e4001865f176a1dda01ac01d0cbe1eec001c07b003a000c3d581e30e45000e03d8559036e001400e808d000607840f180bd01de1c9c0d4864d0d4a146c1a48a2111e229640858229044e1814306871d0bda176404487390bfa10041e48087006902264a7835d088a1cd452181fa8007023403d81b7000a007405e80c301de05343df86bb0f721ebc38a86650c4617f45a680a50a36192c04484010c0a042c478839d0f62021c2f6822713020a6c00140c38186253c03d801d088a1f3c07740c3929e01ec0db808d0a66155c002801d0cbe00b405e80df040e185c44d813f06ca0bfc1ff80c3090e08941a542078a66122c10387a70452118c3d74207805a1eb43d186b704520d140128919061a24ca06fc6fd055a0ce438440bd80f600745da80ee811b01ec0db8557017a078c1798207129e0ffc2fb808d03ce037c11282a10e79037e1aa852f01bd079e5c4894f088a00cc081c1030e65023600e81b7000a01ec29980bd129e0bcc1ff852f0aae197c1e5848701ea1d840f38229054202344d941e780f602f40f1871c817b06dc297807b0aae007405e81e706aa253c2c685f70186089406fcb2b0b9e17ec06f420785e614bc4a780fc83cf06dc297807b0aae007417984df044a0e1406140bd836e01ec2998557000a007432f802d017a03d4179894f07fe17dc24380c304521c1c3d0879f0d62039456188ba81870a843de40bd836e14bc32f83ca80f706dc00280bd018601ec0f38723101e1ffc368854b069e1c5a03dc0bd003a0e5c0f3894f0f561c8c40786d10f8e2c5c4088985032216bc22a86071012296403d41e7836e02f4002801d176a1eac39186d10f8e1d9c0648ac509fa194a061c0bd0952030c40741b18a2616b42d785950b85030e32f8bb504e902f60f38901003a06dc0f380f5096a0014289816b0362)) (q (ReplayFast.packedGroup 6 0x81e3f8818d13cd08061ab836104c504ae0f1861105b9049632788d104f226ba090c201040d0476092811d132e04ac4ce411d824204744d44125931e26340928994840f1a5c35380e70d51080619787290de904ee2938215039e08fc462813b04ee12120e4c25b04c60d6418440b583c212dc2d080b516a906f62928aa283770e5c2c585388363001429b4195894e115c15b413188a6062c0848130830312bc22f8229036105c61f587df04d60fb209dc2f304c5030e1c780c2810b000404240ed85f60fa2069c4570bbd030e25c82be817f073c5298b5301f901862b0806109920652047ca0711f501e62558b6a80df096c22d8025005a23ea022c23714c616f41ae80c30cfe0bd40248ab71359003e007848b002a084c4c183070b51003e00a8213005a003c4a780c50087044c1034015842600b400784890bee0312007c0ab0346253c03381190426047c03c8163042602ac0d1894f027e003c245865b0911003e00781db042602ac0d18119129e019c08f8079027e050c021801500ae134c03f89cf05fe00340578003168208040be885b0b122d6c2b688a10762034a021c94f005f0e6c5c78670802b113400a400f815604644a780670426047c02b81a30286134c09f807900fe01bc0e081bd037e075c0c0800f002b1024235400f8156068c0a689cf159e003c3178442801f00544e7813b093e023c017800f008a1bc4012892d11f602fc46082cb02e2010a022c045004a03b2022c015125a23ec05f82cb05ca01120c0c94f0916074420384890a221264280411f83de0e9a076c6ef097a1baa06fc8270019037611d847315ad034e366871b01c62cd43d2408f928e253408f889e8067197c3f940018066000454e8567072a184c2b4856105ea2a9c546833d0c86023c1ff80df01ea0a6c15182a713de003406e82c9156a2b24278844d01a604dc19d80ed028b175c0b740ed81ea03b429d86050bda13dc266816e81db03d4256885b07ce124c2f785db02de06ec1b984cc81a703745648ab505ea07640e487cc811f2a742b082ac80672a742b383950c2615a42b082f500660ffc0ea4033872a2a742b3861304620bd411e8237006615a42b0848702fa023c4c082a313de13c44e781d501a603041b2801881a70c345c0408f846e08f454e8561090e0e542b386130462000417a80330ad2023c06940dd828a242a069c001072a0b141bd8b9501a5023e15582a3054e21b40478a0881a722ac076408f85f20eb415582a710da282c29785e480cb034c1928322802701e450c4001953a159c14e80dd072a184c2738001011e057a000c29d01ba0e542b38613002600040c08375008e01942b48b2711120eac16c82c309d608cc13d83ff01f2195c1868019018107260e48bc8859f1f1442080e70e8d0b0e0af829d872a159c309813f001a08c4497400195d2275c00040dd8546060401e829d011e03745c8429d854e00f414e815e83030e5421f82cf072a10fc1bf837b0a1e0bf400981dd001a075c1618181174d0b0e1ca837f06f60bf416142cf85460a9c22480ad011e0b0e0ee81d702bd030e1ae8b2f01850aee16480490cd2037a15cc59d06610ade25e81910b3d0abe1cc800284db146413642ad8ad20752058c381075d010e0588042807300e405781ef1726012a152c1cd003d0a860c681090b9904c6098857a82ff110c22382db02fd083e10786a2853b04fc00641fd81ce078c2da859303fa1ad432a426d8a421e720f9c567124506060c081bd03fe07ca132c29d04da234413288d284db09a413689bc853b26d4466827f136d0a0e1b383ae81db004c5358a8081af02ac07640c185062e5406b82eb16a212ec3e984d1090e119c3f5866f0fce1fb43f983e1095214dc53088cf0c161d7c2f5842116f6047c016809509d20c4c06042838fa6134424384670fd61f9c3f985370c1617ac01686250506127c2fb86d511360d92141c421021a0f02139c5f70a0d098e0e780fc849704b4511421381560752107c63101ca1c7c3db41b5800a05aa018c477088214b4018409f8862206a04ec09d013e235a040c3950fa202020c9cb6d0155061625e818482b30bcc11a8496816f14540c78159016d059e125852b15290556514812d862e25ec18a897680cf019c09640cb8196157a09ec13d03b104be34d86d2825b01540d2409981320f5207ec94f0156075407e85250b0e02ac0ea80fd0a4a0f6c288865d05fe11d405587330c6e05ec0a4806916961bda065c39102ce0f5c06589da823301ac2bf40fd929e00b405581d501fa15042a38119061a083a07ec0ab0232075407e8193053a231411f8a65042a14fc00c41278aee00ac0ce8164823302ac0ea80fd0ac204642af8397072604441d78a79005a185c0bd812d024e27d449a811f142504b605581d501fa15842af8a7903260e5c1c980210a7e1e1c131812d03d2076c054836b0d8a1a6436186b10a2a02ca096c7a700421f9c3ee871d0a2a136a08cc12d032602ac0ea80fd0ac20c3418788c50c3e0464345853f015600b40628aad161222b41ee83b7050504b605581d5025a15042a381930ebe00b40558a8f01ea0c045c580c5155a2c241db812f0f3e1f5c38c87d909aa1b0a096c0ab03aa025c07e875f005a158405588c51656013432380f50d9e04b40bd8579042504b601686cf025a2ab431b412d82de) (ReplayFast.packedGroup 6 0x133c0e5843d02260bfa018c4cf00620ca419081cb010e094c0358bc88063073c055808f005a00c412784870912226c2b280550cbe0b3a018c03104a5023e016820c810f0ca41938439143d00c653b8433065a287a014c10f032227e2012c0311066073c04380290ed61b643c78031106600943ea8a5308f21494359882910560d840098af5102a20c404b808b068611844c4408780521dac11f80290ed61e3c416810f0db202440188833004a1f5434080d90402004c40a808b12de0d0c0dd882880531e3c04887b1006220cc01287d5005202b4416810f026203844154031811e00c43b58067010d00c60188adb004a004c3ea4031811e20a4018865f1056119400f8537039a183430787b10aea16d436c834f01d6029c388872c8063023c340865f1056019c232801f0ed614dc302860f0bba06cc4178031106212bc2dc8a61105a0f7c2968511016b0bfc0898141173d00c6047882b00ce1dac23285dd036620bc0188a790ad21ec404788290e5a09340fe4031804a1f543fc8031096a22ec416408f8cbe20ac04782a50f61023e037883102a206445b4860f0b6a023a037c567055e157a012c06f04b602ac3d8883308da03b429d860d0aea1b64012872d01c6029a037c06f0d6603b412d882b0a2a02d441884af0df21ec41318201019a1cb412680f50bfa20a40f1888701d102d6056806f8b0620b422d806f04b6073c3c7810f106202ac3d88191026616642d8808f817a1cb2037c56100de1dac416845b01da096c0e7878f021e049c07e808f0a4e151c1798b8b11ed01be037882b105a116c12d81090af6178c2cd8135031603ea037c25b015601bc07788310db2009441680ed04b61ec40e7878f021e065441781830a8e00b447b406f816a1b64037882c81f702ac3d8406f821e06ac3f7806e81df1b64012882d08b6096c2b0847b005a02d40d589c081db0cf412d86810db20d441a68347106620a440a852709be03340ac882a819b2d4c26f83fd027502f616e86d8816b073c3c740298f6205340d18831005220a4259818b0db203ac12680f51102220c4584029831605340e7878f005220b422b82a1032a043c415882f03060a34396804d0dd21fe2014c6d90ac612cc52980bf0faa11342a38471004a20ac0848181026a1fe42cb83990bba00a42028225039102b61008474812302440e98832812306ac00f80878cbe20aa042c94f0f69020e0f0808281030794041404795ee050c0af88df03fe05dc0d28047176901de28a863480cb01940e7885a80cb019432f884680cb0734042843b00ee0014289873d0ef2062c0848065096e1c2c0b583330712202441680cd155602044678854810b000c39e81cd010e197c42380770a261bac07180850c0a183c2da81f903d22bdc4c2845910aa2164254848f000209342e140858dd6296400b881c81030004040850f0a1602141394077839a1ef2033c01f00ca12dc0a6810911761cf429681cd0e2a03bc0da824d0cba0f7c06486a480cb042400f800503ca12dc0b5838d039a019c302860f0b6a01943dc40678a6e13f43dc80c90dc9019605a8ac480ab015432782710249015613b88ca8027253c009822f14c6003434f8a6300aa01d45d8804b0e6a005c0cf805702362e545318003002608bc11d81dd14e6074c53784831086019202ac017002608bc531873501f6077409f80ad02ba07fc048401386aa2cac26f801705e6004c02a80770a4e2bd4033809301d901de00b81d500ab004c00b819f06aa074c0cd81990e96120c07c8298802715f45b88a630aba005c0cf82f309be0d54595816500ea012c148829900aa0914226809301da004c05e800c8027059403b800303a6216c025824100b20824136801314d2162436f885307c2107c2f38b7d10c103b60ea852713d902f600583f9028209e2048ca73168a1ae2032c58903da24e40918a16802f005c1aa852f05e60194188822f070a083c531827f0a5e0bcc05e8b8880cb005c1aa827f041e14bc179839707260c3c5b88b890e6a16341fd821d01220ae200bcb710a5e0bcc07680170202003200bc0ed16e2003415180650a5e2e24076829d05e60fd45ab80170b1e058c0af830b05822ec2151c0650a5e072c5c480ed00fa0a7426f8b7104fe073c1798337061627a400683f5054d03b65c4806500fa0a7426f827f039e14bc1f980ed06160a8c0e589e9054f17f407a848711b50a8e5c483f300161a0a14ecb710a5e0bcc1868337174a084457982f307fd01965b8852f05e6019410a800d16ae17ec0ec406596e214bc17981c30bf6173c0ed81d907262cac0328b5702d2003213fcb8916e20f1a05ec10b07f500f601e80bc84f3128415884a484ef193c13f8124841f0bcc5c383f707f22dc400640a1899a1184107409d8f920274050408387c2114c041406d8a5601b2115c56b045509ae08d806b170908fe0bd857902bd028645a80a112c1082628f8208847b0064532820c846715dc0b242318cbe19ec11982310c4608f4312833d047e0d2431f81ba847f19e40ddc735037508c61f1854b0462008c2f480830bd2188c1cb81e115da1aec1a487ae847b189419e8b2b047619ec19e8b2b044a0bd429182330046007c5ae83ff0bc2182c55c42338dde0d2440f4231846208cc1a486a507120d2436c423384621c9c1c488148463189419e8b2f0005))) (q (q (ReplayFast.packedGroup 6 0x18142f6839b039a157c07a84eb02be04dc5ad84f7028900a6008866b0aee0e6c11b82c7058200a40158311052202d4544402b86020ffa014c39b046e0b1c17a822d01bd005617a821913020b640584011802a0044022896305ea148c32181cd034603d401583ff0906210c4ca89a900ee2ac200ac001002300a4008866b148a0ad402c8048802300543358ab705ee01dc0e78029008a08dc5228a89052611dc0e680390e6e012402b801102dd005600a82f7001601dc0e7823714c62d0424182930c4e07140e687ca805319ac2bb808300fe08dc1cd82c10552298c55483610a1e097c01484a080ff020c11b866b0aee01fc0dc807d0526128c0dc823707362bbc105848280ff020c11b839b05820aa4335857714c6143c250830100fd020e11b839b0582127424d82c7011101fe12f802980520a6203ec2370736298c3a640778aee19aa033c225045200d40104061806203f2004c021015600240ea405587f2052426189dd0ce5013e0ef88eb02be058c0ce80af0002012a019c085006100a616d842a804300cc0108263015600c41ac85630195008605587a70fba00a4019871d00421acc3f3402181ce013c1c6802100c201543f84061930a16d403b4055815a00ca014c7eb0e3a00a4027c1e3009d00a638e80610fda00a40438033004200c43c480670fce145425485c30b5a179c04187f10ac2062425d80ab0f4e01f436782dd01c6157c03f818709de01540b7408380c21fb42548087004214542c081850051019e018878900c21fb401980670fe202ac0ca87a680c300c405580290066018402340298106023c1f5803300ce1fc4027875f031e12cc0f081f5010e104c01081a308ae00c43c4818302e2098c087888d0052149c06c822703ee14444b6841b05da06b2047c0330106019c3f8804f0ebe063c0f081f5010e104c01082eb093e115c11381a3111d020e04387e7009e0084041875e810f0e0c0198b23059a1f7203fc1cf01a901be2a4852704c500ce01987f30062007c3f3406b81ea21ba033c1d30d6601ac033847b10022be4542406b88f6158427a40678812019623e803108f608e40ea4015846a2b32002c0050a76005411881b10a32146c40e83f10cf2145c27e803101ba144440d81cd100602d43b480c90dad005600a8a630005017e41a80670edd010e3e1818d03221d62018c1cf001e00540558031008608c400486cf00be0d94032800102220ebc13a80f513850196001804280bf010c0e7806f001d010e0e78042802b09f400481cf00d60052018c03100be0ecc018c1cf001e253c018852d07e2215c03f851101fe0bfa018c1a700121f4c0e78015001e1b3c05585f7090e00c43ef80650efa0d9407a8275133226dc4ae841d0636271c5e189c280ff0fc4145406b8066121a02fc1cf002a1d3c243405581ea2a0c279404f81561e9a021c0090fe500662578515032204aa00ac01500aa010c01681cf001202ac44d804f0d062ce42338018809f1b3c07a827511b5010e0e7800f113600545b88009005a1b3c05580f504ea010c46d4015839e017c00a8567009e002436d87e7001201aa027c05f002a159c0e780090156013c08680330fce021c3d2875d0262216a035c0870fe5013e055802d018a2ab458d803911b5005602f802d039e002436780ab009e031400a850b0a5e14b40e3840b08ce03042af817915360c2c04e401581560024016804f018a2ab4584801500be073c367811f00fe236c035808f0f4a038c38d408f8db6157c157802a80d701ac016804f018a02ac58488b300bd01ae004804f005a03140558aad002a2c2408f807f11b6017c0e786cf15f223b42af87e700ca0e0c03582af00ce17e43ad406b80421e94041875c809f073c00487f3038600b400486cf0156001432f87e700d605d454d804f013501ae035805e810f019c3af406b92e22dd42fb405f839e002405581a3040e1fcc002865f13c21f9c027c1090ebd006600486cf039e02ac00b8365067e03d436a81c301390026016805f039e0064004889b009d018e0848852809f0744027405f80be0064004802d10c9017e0e78019001202ac1b2801701ea00b40318039859e197c01540319136122200cc0090156073c00c8667090e122432f889b059e02ac07a802d061a0992015c2cf0242019c2664019861a00b400480188037191408b401583420312004c009042200540158211099e00c402c82d30036015402f851100722e2412a405f929e0fd41e381cf090d006e01882db0422006c12a817d02062e2202ac1cf001d00e6237861f06060b12018c21104a609441798826805708440158059002e0942015c211006200ac33a40318062077c0ec8211129e0034083816300720952018c211005704fc00ac94f0019002600a800b0012086c1ff821d0932095c035811700d201640158b290b3a14a40558031041a0d941cb80f107b22afa018c015043a002410d83ff0b3a14a42078486802b253c00a805904a61634128401580aa00c44a781cf099e07bc00a805f04aa109c5b7405f849e0c8424b8486802b00c4055894f03de0b6c0e7805f049e005c58484f10029017e12a801b0019015601881f1011e00c40df84cf00aa017c5ac833480bf0bcc02ac0ab04a21884016805900be03dc2fe805480bf02ac07883d6806300c41288069012a00c4128805f04aa) (ReplayFast.packedGroup 6 0x15c00c801f008a034c03b4019839a01fc02a80e5021e267c4ec88fd040a1d4a005c00f003a011c001809b0016015c0558445045604fc110400b801e02ac0028077001e00740e6801301a2011c02483e3019602ac0058019026e04fc248858b0bde14e42c2833d004602b40514023877603340654019801e00741dd80130156001401c8047009207640ff815d007e012c31d80110536100c2f985c7057a01ea005c3bb001e02ac00280d10072004c00e80470092032c0e68053008a027c07283db0a2200640ec822103fe05742bb804b00b218ec00882b3001604540b74019802604fc2c5853904c20cf42f785f30b0a176405188ff0116023a007c019001e020405b8b16801f01b4054802300920064014800f0006076409b8083004a01dc2548086810700642478081801e000c28a806d0152008c02484a9013a015c02980b300f901b606c80188047020c00cc01900da050c011406d80320b8c00c814304f500660078001000601f4029801900f5009602981e300f9006604e8018802f02040014013802601b400b821280270214058806d0026000c06080250aa60202012c06d0026018c0368001000603041f080050026029404980bd09be2e7401282250a9a182205ec06d000603041f080050026029406280cf044a02f2067c2430bc616d401e807d01922b12062c06d01260314000800301820f840028013014a085c05e40c58ad21534068855e817b01b41aa8001000603041f0800500260294179831101a21534229843681630d5400b846881270d5400b82f302ce01b40098005018202140018483108601340498081800200f404080528127038c43d406d8a4e0d5c0e9801705e6065c036809306c6004c1ad80f503462e2c058892b0aba2d1c14487c081630a1414380c4812701b41ab80170a4e065c17980b10422024c30c40b186ae074c00b806d0a4e065c01680b105e624ac553855d168e12142ce85f500622c24067406d86ae005c293819705e6059c036824f017a24ac2ae85f5168d02f629382f3070902c6070852706ae005c1798197123a1442049c06901262d22018cb710216003200bc033039e07340018017039e02c400b81cf00c600c417980170a5e073c0008005014a02f40688b870afa0f7c11282150c12027404a8450817b00c41798017039e000400280a50a9a2e1c1ef8437129e0ffc05e407980f201da06cc02903b5035e475873103bd018e031803c804300844da89bf01ae2342010c0d901b6008446b40d9919a03644dc401181a20042071c07700a6010401e40df88a6216206ec057073e017a010c2670041036e134802081b30a0401040d784de0082012c3a3004903461c98024816f0e4401240af896e078405b40898bfe0092043c38705a9003e01981d48003021c002805307120094000800e810f014c1c78076810700a457b4065851e0974010404f847a0082017c9a912b6265c20c881c8053013c032803b027e056c01781430092152c09f81d70076226c01481e9003a075400b800d03e200cc0e080db0192000c05a8169004a0ebc057851501060a7c4dd40838112021c26d808280cb002444d801d028601242a581e9000a019400180b50a2a0342032c06516da05941da804a81a3015c03e84db00a500a600e84290051033e27982db002900a6067801d0ca20584067801d172e00a2067c5670abe0f341e881f2803b02ac517801d0286012200ec01f07a600742468b9500962bf200cc0190195000e0018852819b000c3aa40638006018a065c0030de5032600182ce8183000c42d40bd8006079a05ac00301e502c600181ae815f000c21740ad80061542053c0030ea102960018764813f000c2c4409d800604e204dc0030c51025600186948123000c348408f80062082044c0030f51021e00187fc8107000c390407f80061d0a03ec0030f8901ee001886280ef000c409405f8006209202bc00310810156001879880a7000c3a3404980062182022c0030f3900f6001878480730bd4012402b951608ca008c37b0049000e0088005000500a6067837701a1008e4858502803f0014055401590ca0a4401040118062035a002c005046e258c55482f7003d00160088237000a0d74029801e800b00140ea8015010a0044531842f0e5608dc399801f0016008c0fd8853000a0e6c2af8011004a08dc531820303b602a4160829b02d20db429885d30be20984430402382a6052a00fc39b058e003402a8735057500560028a630f1a007c00880150462008c29a8085013e18342ec8231106a1cec55086e6802b01540a94011800200a4597835d00f600443308853046e00540d4877100561e144208039071a1d1a01cc5150ae2176c08488630ee62182015c74703ca1e12014c07b0022198400a8771165e0d7419e80050046007c22e802b0ab200a439d402b804611743b8805f0e2e1cea014c14703ca1dda00ac237000a02940ea401180220214000848280232cbc1ae82370736298c3358577002a0a4a002c0110cd615dc11b8a63073600a41e1807d05260d741b082c10e5e120c0158005153a29bc27580f502be2d6c3e0402b807a082c4024005875e120c1cd82c1053600ac2af8b0709d603d400282cf11aa269c0948992800b0e6c1d78b0701ea157c275815f16b6001426688d5134e048c4cd402b890610bc04f8005800a)) (q (ReplayFast.packedGroup 5 0xfe2948000807b0d8400040398ac2000201ac0070f5d00ce23c8000804f001c0d140258a8e0002011c5450001007e1af80008037040400d401d800e028200cc00701e90046003800f01a90026000856306c2000c2af400783a60002001c55d0022004c0038003061e0a62003c0010aba00442a4850d0032001c1cb81d301ea004c29281a300c2038400b80f9178e17f40db89a90012214200cc0010aba004403780110aba13d454580010aba00442a48525002613b414b82db147500560d1804313c1004600a8027002a03e400080d103a6073c5398010802f00040e98042802b0c3c00a800101a200a40e9853f0aba06f400981cf140201a422780118e62076a007c1cf0001002623080de800f0c3c00083110aba004c00385490a4a00240158298801300b40274007802601840008311154e157400981bd0012012c03a8059002a096410e8007000100260008481062215740de8aa70c2e004c0e9816502e6125408c801504b20874003c53f0a21000e00085490a4a013a000c0010066001c0ea40018032001c000800f0079000600380090192014c01c8077029a0104008814d00c6001c00480c900ae014c0128001000600e403b84b50122007c28a86150c0216442e380170172030c16f801c8013002400c803f0069006600c8023007900660a68018807f014c01c8077000e003c01e804100c60e5c0008003003e08940578b1700f5006600c8039800a00a600980608047001c007401f800e01f200cc0070006145405381a300a601dc0318018803b14542c085e10b8a219c19986090b7601cc1f280c6802f014c01e80770082018c003807d0006145403380c90022062c1994011800e0134035400b80720042003c1cd015602140028013003e03044a78531002e007459a8483140a2ed4005800705d6037414186270829005e009801f0a62253c0558a05002e04140464017813a021400b80c0803f02ac002801f176a014c00f80ab000a01340118013010a025c01480030a2a02b403b803d00c601ec4358070805302ac0028318803f02ac00f8005010a000c04e80b50052014c01e80010a2a07942c086150b46164405d8109015223640ab4029803e008e02980ab000a00f40208076803f02ac00f894f0016001c00980dd0002253c17f8085000601241f180050b16003406b83db048e088c09b829b00f217cc2ea892700bd001e0038022803f004c2b580ab06ba0e5c04c8095015a111400f8023827e035c005401f80a602ac0028077010a013401e80630f65006644583328017003c00581eb0279002e007801d008e073406580490016064c044802b01820bac04f8a0507ce) (q (ReplayFast.packedGroup 4 0x4c01e8a3b00d21cc4003803d0002011c01f805303b5002e0038013001a002c10c8029007a0a5a006c009000e003416c800f009a0082007c007002600f4350400d80262dfa003c0250007000c000855e800b00041cb801f07b900060228023000201940098023008601140148001001a01040028307000e1442006c63b1521001e1ed8051152100160078039000a00a402083070046011411780090026025c00080430036009c00b804b006a001a002c00d005208bc0028041060e00c2006c00100520114011802b0529001e01789a0800301140118001002a004c007803900be01641358782800300a4042800f008a010c01c80010492001c01d803700a2016c02e805500ce0efc00c811c800f00a40428045008600e40068011000d0066013801d029e018a003c0270002047400e804f000e018a006c029048e00140078045008200e41ed800d0c2e05ec0a0817e801300a400480188003000401980288097092c0aa812d12f100060008018806b00d402b804b043d0056001801304b2186c17b8310800f04240038014800302fc0004067800e2d8a031c0070241017e003811880af001c0974055800e05b2029c007089d013e00384cc809b001c2fe404b800e1a6a024caa50001011e2a48000808b150c00040438ac60002020c53d0001) (ReplayFast.packedGroup 1 0x8003002601240304003800600240024003800e00f40014007805a004c030800b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17780 : (runProg 6 (evenMask 217) (s17780,get4 s17780 0) p17780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h82 h84 h90 h93 h94 h104 h106 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u90 (R u74 Z476 74) 90) 106)
  have u78 := (R u106 (R u90 (R u74 Z485 74) 90) 106)
  have u66 := (R u106 (R u90 (R u74 Z486 74) 90) 106)
  have good : Claims4 f s17780 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z5739,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u92 Z1638 92),(R Z7607 u104 104),(R u92 Z1638 92),(R u92 Z1638 92)⟩,Z2582,Z3854⟩,⟨⟨(R u1 Z398 1),Z6305,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1837,Z2709,(R (R Z4648 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),Z6826,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u106 (R u74 Z2166 74) 106),(R u57 Z2942 57),(R Z4935 u78 78)⟩,⟨⟨(R u71 Z1172 71),Z7274,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2346 u125 125),Z3403,Z5310⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5814,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z1704 65),(R Z7713 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2635,Z3879⟩,⟨⟨Z564,Z6748,Z564,Z564⟩,Z1893,(R (R Z2767 u118 118) u125 125),(R (R Z4747 u76 76) u78 78)⟩,⟨⟨(R u20 Z974 20),Z6866,(R u20 Z974 20),(R u20 Z974 20)⟩,Z2217,(R u57 Z3033 57),(R Z5010 u78 78)⟩,⟨⟨(R Z1229 u84 84),Z7437,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2408,Z3528,Z5593⟩⟩,⟨⟨⟨Z267,(R (R Z5852 u63 63) u127 127),Z267,Z267⟩,⟨Z1765,Z7827,Z1765,Z1765⟩,Z2660,(R Z4062 u78 78)⟩,⟨⟨(R u7 Z710 7),Z6777,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1971 u104 104) u118 118),Z2829,(R Z4841 u76 76)⟩,⟨⟨Z1056,Z6913,Z1056,Z1056⟩,Z2248,(R u92 Z3107 92),(R (R (R Z5053 u63 63) u78 78) u127 127)⟩,⟨⟨(R u92 Z1374 92),(R Z7482 u104 104),(R u92 Z1374 92),(R u92 Z1374 92)⟩,Z2463,Z3670,Z5650⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R Z5871 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1821,(R u20 Z2679 20),Z4422⟩,⟨⟨Z765,(R Z6799 u82 82),Z765,Z765⟩,Z2035,(R Z2899 u64 64),(R Z4886 u76 76)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),Z7200,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u106 Z2282 106),(R u126 Z3301 126),Z5262⟩,⟨⟨(R u62 Z1515 62),(R Z7520 u82 82),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u57 Z2509 57),Z3780,Z5694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5746 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1656 u94 94),(R Z7623 u104 104),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R (R Z2607 u118 118) u122 122),Z3861⟩,⟨⟨Z499,Z6343,Z499,Z499⟩,Z1854,(R Z2717 u84 84),Z4702⟩,⟨⟨(R u20 Z877 20),Z6835,(R u20 Z877 20),(R u20 Z877 20)⟩,(R u106 Z2173 106),(R u57 Z2948 57),(R Z4982 u78 78)⟩,⟨⟨(R u20 Z1189 20),Z7288,(R u20 Z1189 20),(R u20 Z1189 20)⟩,(R u62 Z2358 62),Z3443,(R (R Z5453 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R (R Z5822 u63 63) u127 127),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨Z1724,Z7727,Z1724,Z1724⟩,Z2644,(R Z3998 u76 76)⟩,⟨⟨Z599,Z6753,Z599,Z599⟩,Z1903,(R u62 Z2777 62),(R Z4777 u76 76)⟩,⟨⟨(R u20 Z982 20),(R Z6874 u104 104),(R u20 Z982 20),(R u20 Z982 20)⟩,Z2224,(R u121 Z3048 121),(R Z5030 u78 78)⟩,⟨⟨(R u57 Z1251 57),Z7442,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2434,Z3598,Z5606⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),Z5857,(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1797,Z7832,Z1797,Z1797⟩,Z2664,(R Z4100 u78 78)⟩,⟨⟨(R u7 Z723 7),Z6784,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1976 u104 104) u118 118),Z2855,(R Z4845 u76 76)⟩,⟨⟨(R u93 Z1067 93),Z6960,(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2252,(R Z3118 u122 122),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨Z1385,Z7486,Z1385,Z1385⟩,(R Z2480 u64 64),Z3716,Z5657⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6011 u104 104),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1825,(R u20 Z2684 20),Z4478⟩,⟨⟨Z776,(R Z6804 u82 82),Z776,Z776⟩,Z2047,Z2913,(R Z4894 u76 76)⟩,⟨⟨(R u7 Z1141 7),(R Z7211 u82 82),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2316,(R u126 Z3305 126),(R (R Z5284 u63 63) u127 127)⟩,⟨⟨Z1553,(R Z7549 u82 82),Z1553,Z1553⟩,(R u121 Z2535 121),Z3787,Z5700⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5751 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z1689 65),Z7628,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2612 u82 82) u118 118) u122 122),Z3866⟩,⟨⟨Z519,(R Z6635 u104 104),Z519,Z519⟩,(R Z1866 u104 104),Z2740,(R (R Z4729 u63 63) u127 127)⟩,⟨⟨Z943,Z6856,Z943,Z943⟩,(R (R u106 Z2183 106) u122 122),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z4988 u78 78)⟩,⟨⟨(R u20 Z1200 20),(R Z7407 u82 82),(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R u126 Z2377 126),Z3456,(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5836 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u106 Z1743 106),Z7799,(R u106 Z1743 106),(R u106 Z1743 106)⟩,Z2648,(R Z4022 u76 76)⟩,⟨⟨Z654,Z6760,Z654,Z654⟩,Z1919,(R u62 Z2786 62),(R Z4826 u76 76)⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z6878,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,Z2236,(R Z3069 u127 127),(R Z5037 u78 78)⟩,⟨⟨Z1358,Z7464,Z1358,Z1358⟩,Z2449,Z3617,(R (R Z5631 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5861 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1813,Z7849,Z1813,Z1813⟩,Z2668,Z4318⟩,⟨⟨(R u71 Z740 71),(R Z6788 u104 104),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1997 7),(R Z2873 u127 127),(R (R (R Z4858 u63 63) u76 76) u127 127)⟩,⟨⟨Z1079,Z6980,Z1079,Z1079⟩,Z2262,(R u62 Z3182 62),Z5241⟩,⟨⟨(R u92 Z1427 92),(R (R Z7496 u82 82) u104 104),(R u92 Z1427 92),(R u92 Z1427 92)⟩,Z2493,Z3737,Z5678⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6059,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1829,Z2694,Z4594⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z6811,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,(R u57 Z2099 57),(R (R Z2927 u104 104) u118 118),(R (R (R Z4902 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1148 7),Z7224,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2325,Z3321,Z5299⟩,⟨⟨(R u93 Z1591 93),(R Z7561 u82 82),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u121 Z2544 121),Z3806,(R (R Z5706 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5801 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z1698 65),Z7639,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2623,Z3875⟩,⟨⟨(R Z544 u76 76),Z6719,(R Z544 u76 76),(R Z544 u76 76)⟩,(R Z1870 u104 104),Z2758,(R (R Z4739 u76 76) u78 78)⟩,⟨⟨(R Z967 u84 84),Z6861,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2198,(R u57 Z3020 57),(R Z4995 u78 78)⟩,⟨⟨Z1222,Z7419,Z1222,Z1222⟩,(R u126 Z2388 126),Z3512,Z5506⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5846 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1750,Z7813,Z1750,Z1750⟩,Z2655,(R (R (R Z4045 u63 63) u76 76) u127 127)⟩,⟨⟨Z676,Z6771,Z676,Z676⟩,Z1931,(R u62 Z2792 62),(R Z4835 u76 76)⟩,⟨⟨(R Z1044 u29 29),Z6883,(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2240,(R (R Z3094 u28 28) u64 64),(R (R (R Z5041 u63 63) u78 78) u127 127)⟩,⟨⟨(R Z1364 u28 28),Z7472,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2453 u127 127),Z3644,(R (R Z5637 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5867 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1817,(R u20 Z2675 20),Z4342⟩,⟨⟨(R u71 Z748 71),Z6792,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2021 71),Z2884,(R (R (R Z4882 u63 63) u76 76) u127 127)⟩,⟨⟨Z1102,Z7189,Z1102,Z1102⟩,Z2274,(R u62 Z3193 62),(R (R Z5246 u63 63) u127 127)⟩,⟨⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z7500 u82 82),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,(R Z2504 u104 104),Z3762,Z5688⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6091,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1833,Z2700,(R (R Z4620 u63 63) u127 127)⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z6815,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,(R u121 Z2121 121),(R u57 Z2936 57),(R Z4930 u78 78)⟩,⟨⟨(R u71 Z1165 71),Z7244,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2339,Z3382,(R (R Z5306 u63 63) u127 127)⟩,⟨⟨(R (R Z1629 u28 28) u64 64),Z7581,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u121 Z2551 121),Z3828,(R (R Z5731 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5740,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 Z1639 92),(R Z7613 u104 104),(R u92 Z1639 92),(R u92 Z1639 92)⟩,Z2585,Z3858⟩,⟨⟨(R Z410 u10 10),Z6307,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1838,(R Z2714 u84 84),Z4654⟩,⟨⟨(R u65 Z856 65),Z6831,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u106 Z2167 106),(R u57 Z2943 57),(R (R (R Z4936 u63 63) u78 78) u127 127)⟩,⟨⟨(R u71 Z1174 71),Z7275,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2348,Z3425,(R (R Z5311 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5815 u63 63) u127 127),Z141,Z141⟩,⟨Z1706,Z7714,Z1706,Z1706⟩,Z2637,Z3881⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z6749,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,Z1899,(R (R Z2769 u118 118) u125 125),(R (R Z4748 u76 76) u78 78)⟩,⟨⟨(R u20 Z976 20),Z6867,(R u20 Z976 20),(R u20 Z976 20)⟩,Z2219,(R u57 Z3034 57),(R (R (R Z5011 u63 63) u78 78) u127 127)⟩,⟨⟨(R Z1230 u84 84),(R Z7439 u104 104),(R Z1230 u84 84),(R Z1230 u84 84)⟩,Z2428,Z3531,Z5594⟩⟩,⟨⟨⟨Z268,Z5854,Z268,Z268⟩,⟨Z1791,Z7828,Z1791,Z1791⟩,Z2661,(R Z4074 u78 78)⟩,⟨⟨(R u7 Z714 7),(R Z6779 u82 82),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1973 u104 104) u118 118),Z2848,(R Z4842 u76 76)⟩,⟨⟨(R u93 Z1058 93),Z6942,(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2249,(R u92 Z3115 92),(R Z5054 u78 78)⟩,⟨⟨(R u92 Z1375 92),Z7483,(R u92 Z1375 92),(R u92 Z1375 92)⟩,Z2472,Z3672,(R (R Z5651 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z5872 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1822,Z2680,Z4434⟩,⟨⟨Z770,(R (R Z6801 u82 82) u104 104),Z770,Z770⟩,Z2041,(R Z2900 u64 64),(R Z4887 u76 76)⟩,⟨⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z7203 u82 82),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,Z2285,(R u126 Z3302 126),Z5264⟩,⟨⟨(R u62 Z1516 62),(R (R Z7541 u82 82) u104 104),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u57 Z2512 57),Z3783,Z5695⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5747,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z1672 1),(R Z7624 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),Z3862⟩,⟨⟨Z503,(R Z6359 u82 82),Z503,Z503⟩,Z1858,(R Z2718 u84 84),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R u20 Z880 20),Z6837,(R u20 Z880 20),(R u20 Z880 20)⟩,(R u106 (R u74 Z2175 74) 106),(R u121 Z2955 121),(R Z4985 u78 78)⟩,⟨⟨(R u20 Z1193 20),Z7290,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u62 Z2362 62),Z3452,(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z5827 u63 63) u127 127),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1731,Z7728,Z1731,Z1731⟩,Z2645,(R Z4002 u76 76)⟩,⟨⟨Z621,Z6756,Z621,Z621⟩,Z1905,(R u62 Z2780 62),(R Z4782 u76 76)⟩,⟨⟨(R u20 Z983 20),(R Z6875 u104 104),(R u20 Z983 20),(R u20 Z983 20)⟩,Z2226,(R u121 Z3058 121),(R Z5034 u78 78)⟩,⟨⟨Z1341,Z7443,Z1341,Z1341⟩,Z2438,Z3613,(R (R Z5607 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u78 78),Z5858,(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,⟨Z1799,(R Z7843 u104 104),Z1799,Z1799⟩,Z2665,(R Z4110 u78 78)⟩,⟨⟨(R u71 Z733 71),Z6785,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u7 Z1987 7),Z2857,(R Z4846 u76 76)⟩,⟨⟨Z1072,Z6967,Z1072,Z1072⟩,Z2259,(R u62 (R u57 Z3129 57) 62),Z5235⟩,⟨⟨(R Z1393 u89 89),Z7487,(R Z1393 u89 89),(R Z1393 u89 89)⟩,Z2481,Z3719,Z5659⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6035,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1826,(R u20 Z2685 20),Z4486⟩,⟨⟨Z777,(R Z6805 u82 82),Z777,Z777⟩,Z2048,Z2922,(R (R (R Z4897 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1143 7),(R Z7213 u82 82),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2318,(R u126 Z3306 126),(R (R Z5291 u63 63) u127 127)⟩,⟨⟨(R u93 Z1581 93),(R (R Z7557 u82 82) u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u121 Z2538 121),Z3789,(R (R Z5701 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z5752 u63 63) u127 127),Z88,Z88⟩,⟨(R u65 Z1692 65),Z7630,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2613,Z3868⟩,⟨⟨(R (R Z540 u73 73) u76 76),(R Z6679 u104 104),(R (R Z540 u73 73) u76 76),(R (R Z540 u73 73) u76 76)⟩,(R Z1867 u104 104),Z2741,(R (R Z4730 u63 63) u127 127)⟩,⟨⟨Z958,(R Z6858 u104 104),Z958,Z958⟩,Z2189,(R u62 (R u57 Z2966 57) 62),(R Z4989 u78 78)⟩,⟨⟨(R u20 Z1201 20),(R Z7408 u82 82),(R u20 Z1201 20),(R u20 Z1201 20)⟩,(R u126 (R u106 Z2380 106) 126),Z3458,(R (R Z5498 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5837 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1744,Z7801,Z1744,Z1744⟩,Z2649,(R Z4030 u76 76)⟩,⟨⟨Z655,Z6761,Z655,Z655⟩,Z1920,(R u62 Z2787 62),(R Z4829 u76 76)⟩,⟨⟨(R (R u20 Z995 20) u28 28),Z6879,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,Z2237,Z3071,(R Z5038 u78 78)⟩,⟨⟨Z1360,Z7466,Z1360,Z1360⟩,(R Z2450 u127 127),Z3618,Z5632⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5862 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1814,Z7852,Z1814,Z1814⟩,(R u20 Z2670 20),Z4322⟩,⟨⟨(R u71 Z742 71),Z6789,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2016 71),(R Z2875 u127 127),(R Z4869 u76 76)⟩,⟨⟨Z1082,Z6988,Z1082,Z1082⟩,(R u106 Z2269 106),(R u62 Z3183 62),Z5242⟩,⟨⟨(R u92 (R u90 Z1433 90) 92),(R Z7497 u82 82),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,Z2499,Z3738,(R (R Z5679 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6075,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1830,Z2695,Z4602⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z6812,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,(R u121 (R u106 Z2112 106) 121),(R (R Z2928 u104 104) u118 118),(R (R (R Z4903 u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z1158 71),Z7225,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2332,Z3335,Z5300⟩,⟨⟨(R Z1604 u127 127),(R Z7562 u82 82),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 Z2547 121),Z3808,(R (R Z5707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5806 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z1700 65),Z7641,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2625,Z3876⟩,⟨⟨Z551,Z6720,Z551,Z551⟩,Z1871,Z2761,(R (R Z4742 u76 76) u78 78)⟩,⟨⟨(R Z968 u84 84),Z6862,(R Z968 u84 84),(R Z968 u84 84)⟩,Z2207,(R u57 Z3021 57),(R Z5000 u78 78)⟩,⟨⟨Z1223,Z7420,Z1223,Z1223⟩,(R u126 (R u106 Z2391 106) 126),Z3515,(R (R Z5507 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5847,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u106 Z1752 106),(R Z7823 u104 104),(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2656,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z677 u10 10),Z6772,(R Z677 u10 10),(R Z677 u10 10)⟩,Z1937,Z2825,(R (R (R Z4837 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z1049 u29 29),(R Z6903 u82 82),(R Z1049 u29 29),(R Z1049 u29 29)⟩,Z2241,(R (R Z3097 u28 28) u64 64),(R (R (R Z5046 u63 63) u78 78) u127 127)⟩,⟨⟨(R Z1366 u28 28),Z7476,(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2454,Z3645,(R (R Z5642 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5868 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1818,(R u20 Z2676 20),Z4350⟩,⟨⟨(R u71 Z749 71),(R Z6793 u82 82),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2022 71),Z2885,(R Z4883 u76 76)⟩,⟨⟨Z1105,Z7191,Z1105,Z1105⟩,Z2276,(R (R u62 Z3194 62) u64 64),Z5251⟩,⟨⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z7508 u82 82),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,(R Z2505 u104 104),Z3763,Z5691⟩⟩,⟨⟨⟨(R u71 Z365 71),Z6095,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1834,Z2703,Z4628⟩,⟨⟨(R u1 Z817 1),Z6816,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2123 121),(R u57 Z2938 57),(R Z4931 u78 78)⟩,⟨⟨(R u71 Z1167 71),Z7245,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2342 u125 125),Z3384,Z5307⟩,⟨⟨(R (R Z1631 u28 28) u64 64),Z7584,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2556,Z3829,Z5732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z5741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 Z1649 92),Z7614,(R u92 Z1649 92),(R u92 Z1649 92)⟩,Z2586,Z3859⟩,⟨⟨Z496,(R Z6331 u104 104),Z496,Z496⟩,Z1847,(R Z2715 u84 84),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R (R Z859 u82 82) u89 89),Z6832,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,(R u106 (R u74 Z2169 74) 106),(R u57 Z2945 57),(R (R (R Z4965 u63 63) u78 78) u127 127)⟩,⟨⟨(R u71 Z1175 71),(R Z7284 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u62 Z2351 62),Z3434,(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5816 u63 63) u127 127),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1712,Z7715,Z1712,Z1712⟩,Z2640,Z3955⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R Z6750 u82 82),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,Z1900,(R (R Z2770 u118 118) u125 125),(R (R (R (R Z4750 u63 63) u76 76) u78 78) u127 127)⟩,⟨⟨(R u20 Z977 20),Z6868,(R u20 Z977 20),(R u20 Z977 20)⟩,Z2222,(R u121 Z3046 121),(R Z5022 u78 78)⟩,⟨⟨(R Z1233 u84 84),Z7440,(R Z1233 u84 84),(R Z1233 u84 84)⟩,Z2429,Z3534,Z5596⟩⟩,⟨⟨⟨Z270,Z5855,Z270,Z270⟩,⟨Z1793,Z7830,Z1793,Z1793⟩,Z2662,(R Z4078 u78 78)⟩,⟨⟨(R u7 Z716 7),Z6780,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1974 u104 104) u118 118),Z2852,(R Z4843 u76 76)⟩,⟨⟨(R u93 Z1060 93),(R Z6955 u82 82),(R u93 Z1060 93),(R u93 Z1060 93)⟩,Z2250,(R u92 Z3116 92),(R (R (R Z5055 u63 63) u78 78) u127 127)⟩,⟨⟨(R u92 Z1376 92),Z7484,(R u92 Z1376 92),(R u92 Z1376 92)⟩,(R Z2475 u64 64),Z3675,(R (R Z5652 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5971,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1823,(R u20 Z2681 20),(R (R Z4465 u63 63) u127 127)⟩,⟨⟨Z771,(R Z6802 u82 82),Z771,Z771⟩,Z2042,(R Z2904 u64 64),(R (R (R Z4888 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z7204 u82 82),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,(R Z2293 u76 76),(R u126 Z3303 126),Z5266⟩,⟨⟨(R u62 Z1520 62),(R (R Z7547 u82 82) u104 104),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u57 Z2516 57),Z3784,Z5696⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z5748,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u1 Z1674 1),(R Z7625 u104 104),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R Z2610 u82 82) u122 122),Z3863⟩,⟨⟨Z509,Z6405,Z509,Z509⟩,Z1864,Z2719,(R (R Z4718 u63 63) u127 127)⟩,⟨⟨Z917,Z6852,Z917,Z917⟩,(R u106 (R u74 Z2177 74) 106),(R u121 Z2956 121),(R Z4986 u78 78)⟩,⟨⟨(R u20 Z1195 20),(R Z7398 u82 82),(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R u62 Z2364 62),Z3454,(R (R Z5480 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R (R Z5831 u63 63) u127 127),(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨Z1739,Z7732,Z1739,Z1739⟩,Z2646,(R Z4006 u76 76)⟩,⟨⟨(R u93 Z641 93),Z6757,(R u93 Z641 93),(R u93 Z641 93)⟩,Z1911,(R u62 Z2781 62),(R (R (R Z4783 u63 63) u76 76) u127 127)⟩,⟨⟨(R u20 Z986 20),(R Z6876 u104 104),(R u20 Z986 20),(R u20 Z986 20)⟩,Z2230,(R u121 Z3059 121),(R (R (R Z5035 u63 63) u78 78) u127 127)⟩,⟨⟨Z1353,Z7461,Z1353,Z1353⟩,Z2440,Z3615,Z5621⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),(R (R Z5859 u63 63) u127 127),(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,⟨Z1805,(R Z7844 u104 104),Z1805,Z1805⟩,Z2666,(R (R (R Z4117 u63 63) u78 78) u127 127)⟩,⟨⟨(R u71 Z736 71),Z6786,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1993 7),Z2858,(R Z4847 u76 76)⟩,⟨⟨Z1076,Z6969,Z1076,Z1076⟩,Z2260,(R u62 (R u57 Z3130 57) 62),Z5238⟩,⟨⟨(R u92 (R u90 Z1421 90) 92),Z7488,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,Z2484,Z3722,(R (R Z5662 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z333 71),Z6041,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1827,(R u20 Z2686 20),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z794,Z6807,Z794,Z794⟩,Z2083,(R (R Z2925 u104 104) u118 118),(R Z4898 u76 76)⟩,⟨⟨(R u7 Z1145 7),Z7216,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2319,(R Z3315 u127 127),Z5296⟩,⟨⟨(R u93 Z1582 93),(R (R Z7558 u82 82) u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u121 Z2541 121),Z3803,(R (R Z5704 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5795 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z1694 65),Z7631,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2619,Z3873⟩,⟨⟨(R (R Z541 u73 73) u76 76),Z6714,(R (R Z541 u73 73) u76 76),(R (R Z541 u73 73) u76 76)⟩,Z1868,Z2744,(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R Z964 u84 84),Z6859,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2194,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4990 u63 63) u78 78) u127 127)⟩,⟨⟨Z1212,(R Z7409 u82 82),Z1212,Z1212⟩,(R u126 Z2382 126),Z3500,(R (R Z5502 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5842 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u106 Z1746 106),(R Z7808 u104 104),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2651,(R Z4038 u76 76)⟩,⟨⟨Z667,Z6762,Z667,Z667⟩,Z1923,(R u62 Z2789 62),(R Z4832 u76 76)⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z6881,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,Z2238,(R Z3092 u64 64),(R Z5039 u78 78)⟩,⟨⟨Z1361,(R Z7469 u104 104),Z1361,Z1361⟩,(R Z2451 u127 127),Z3619,Z5634⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5865 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1815,Z2671,Z4334⟩,⟨⟨(R u71 Z745 71),Z6790,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2018 71),(R Z2876 u127 127),(R Z4874 u76 76)⟩,⟨⟨Z1088,Z6990,Z1088,Z1088⟩,(R u106 Z2270 106),(R u62 Z3191 62),Z5243⟩,⟨⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),(R Z7498 u82 82),(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,(R Z2501 u104 104),Z3739,(R (R Z5686 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z6083 u104 104),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1831,Z2697,Z4614⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z6813 u104 104),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,(R u121 (R u106 Z2115 106) 121),(R (R Z2930 u104 104) u118 118),(R Z4924 u78 78)⟩,⟨⟨(R u71 Z1161 71),Z7227,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2334,Z3337,Z5301⟩,⟨⟨Z1606,(R Z7564 u82 82),Z1606,Z1606⟩,(R u121 Z2548 121),Z3825,(R (R Z5724 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5810 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z1701 65),(R Z7707 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2632,Z3877⟩,⟨⟨Z553,Z6727,Z553,Z553⟩,Z1874,Z2764,(R (R Z4745 u76 76) u78 78)⟩,⟨⟨(R u20 Z971 20),(R Z6864 u104 104),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2210,(R u57 Z3022 57),(R (R (R Z5001 u63 63) u78 78) u127 127)⟩,⟨⟨Z1224,Z7421,Z1224,Z1224⟩,Z2401,Z3519,(R (R Z5508 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5849 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u106 Z1755 106),(R Z7824 u104 104),(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2657,(R (R (R Z4047 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z678 u10 10),Z6775,(R Z678 u10 10),(R Z678 u10 10)⟩,Z1948,Z2826,(R Z4838 u76 76)⟩,⟨⟨(R u93 Z1051 93),Z6905,(R u93 Z1051 93),(R u93 Z1051 93)⟩,Z2242,(R u92 Z3104 92),(R (R (R Z5050 u63 63) u78 78) u127 127)⟩,⟨⟨(R u92 Z1372 92),(R Z7479 u104 104),(R u92 Z1372 92),(R u92 Z1372 92)⟩,Z2459,Z3651,(R (R Z5646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5869,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1819,Z2677,Z4362⟩,⟨⟨(R u71 Z751 71),(R Z6794 u82 82),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2023 71),Z2888,(R Z4884 u76 76)⟩,⟨⟨(R (R Z1123 u82 82) u94 94),Z7198,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,(R u106 Z2279 106),(R u126 Z3202 126),Z5256⟩,⟨⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z7510 u82 82),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R Z2506 u104 104),Z3776,(R (R Z5692 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z6215 u104 104),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1835,Z2704,Z4642⟩,⟨⟨(R u1 Z823 1),Z6817,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2126 121),(R u57 Z2939 57),(R Z4932 u78 78)⟩,⟨⟨(R u71 Z1169 71),Z7246,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2344 u125 125),Z3385,Z5308⟩,⟨⟨(R (R Z1632 u28 28) u64 64),Z7586,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2560,Z3830,Z5736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5742 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 Z1650 92),Z7615,(R u92 Z1650 92),(R u92 Z1650 92)⟩,Z2589,Z3860⟩,⟨⟨Z497,Z6335,Z497,Z497⟩,Z1848,(R Z2716 u84 84),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R u20 Z868 20),(R Z6834 u104 104),(R u20 Z868 20),(R u20 Z868 20)⟩,(R u106 (R u74 Z2171 74) 106),(R u57 Z2946 57),(R Z4979 u78 78)⟩,⟨⟨Z1182,Z7287,Z1182,Z1182⟩,(R u62 Z2356 62),Z3437,Z5452⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z5821,(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨Z1718,(R Z7723 u104 104),Z1718,Z1718⟩,Z2642,(R Z3990 u76 76)⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z6751,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,Z1902,(R u62 Z2774 62),(R Z4771 u76 76)⟩,⟨⟨(R u20 Z980 20),Z6871,(R u20 Z980 20),(R u20 Z980 20)⟩,Z2223,(R u121 Z3047 121),(R (R (R Z5028 u63 63) u78 78) u127 127)⟩,⟨⟨(R Z1234 u84 84),Z7441,(R Z1234 u84 84),(R Z1234 u84 84)⟩,Z2431,Z3572,(R (R Z5597 u63 63) u127 127)⟩⟩,⟨⟨⟨Z289,(R (R Z5856 u63 63) u127 127),Z289,Z289⟩,⟨Z1794,Z7831,Z1794,Z1794⟩,Z2663,(R Z4090 u78 78)⟩,⟨⟨(R u7 Z719 7),Z6782,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1975 u118 118),Z2854,(R Z4844 u76 76)⟩,⟨⟨(R u93 Z1064 93),(R Z6957 u82 82),(R u93 Z1064 93),(R u93 Z1064 93)⟩,Z2251,(R u92 Z3117 92),(R (R (R Z5056 u63 63) u78 78) u127 127)⟩,⟨⟨(R u92 Z1377 92),Z7485,(R u92 Z1377 92),(R u92 Z1377 92)⟩,(R Z2477 u64 64),Z3677,Z5656⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6009 u104 104),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1824,(R u20 Z2682 20),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z774,(R Z6803 u82 82),Z774,Z774⟩,Z2044,Z2909,(R (R (R Z4893 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1139 7),(R (R Z7210 u82 82) u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2295,(R u126 Z3304 126),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R (R Z1521 u26 26) u29 29),(R Z7548 u82 82),(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,(R u57 Z2518 57),Z3786,(R (R Z5697 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5749 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z1675 1),Z7627,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),Z3864⟩,⟨⟨Z515,Z6529,Z515,Z515⟩,(R Z1865 u104 104),Z2735,(R (R Z4726 u63 63) u127 127)⟩,⟨⟨(R u20 Z926 20),Z6853,(R u20 Z926 20),(R u20 Z926 20)⟩,(R u106 (R u74 Z2180 74) 106),(R u121 Z2961 121),(R Z4987 u78 78)⟩,⟨⟨Z1197,(R Z7400 u82 82),Z1197,Z1197⟩,(R u62 Z2368 62),Z3455,(R (R Z5487 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5834 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u106 Z1740 106),(R Z7798 u104 104),(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2647,(R Z4014 u76 76)⟩,⟨⟨(R (R Z647 u73 73) u78 78),(R Z6759 u104 104),(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,Z1914,(R u62 Z2783 62),(R (R (R Z4812 u63 63) u76 76) u127 127)⟩,⟨⟨(R u20 Z989 20),(R Z6877 u104 104),(R u20 Z989 20),(R u20 Z989 20)⟩,Z2232,(R u121 Z3060 121),(R Z5036 u78 78)⟩,⟨⟨Z1355,(R Z7463 u104 104),Z1355,Z1355⟩,(R Z2448 u127 127),Z3616,(R (R Z5624 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5860,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1808,(R Z7848 u104 104),Z1808,Z1808⟩,Z2667,(R (R (R Z4118 u63 63) u78 78) u127 127)⟩,⟨⟨(R u71 Z739 71),Z6787,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1995 7),(R Z2872 u127 127),(R (R (R Z4848 u63 63) u76 76) u127 127)⟩,⟨⟨Z1077,Z6978,Z1077,Z1077⟩,Z2261,(R u62 Z3181 62),Z5240⟩,⟨⟨(R u92 (R u90 Z1424 90) 92),(R Z7490 u82 82),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,Z2486,Z3733,Z5673⟩⟩,⟨⟨⟨Z334,Z6043,Z334,Z334⟩,Z1828,Z2693,(R (R Z4512 u63 63) u127 127)⟩,⟨⟨Z804,Z6810,Z804,Z804⟩,(R u57 Z2095 57),(R Z2926 u118 118),(R (R (R Z4900 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1146 7),Z7223,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2320,Z3319,(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R u93 Z1590 93),(R (R Z7559 u82 82) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u121 Z2542 121),Z3805,Z5705⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5800,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z1695 65),Z7632,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2620,Z3874⟩,⟨⟨(R (R Z543 u73 73) u76 76),(R Z6717 u82 82),(R (R Z543 u73 73) u76 76),(R (R Z543 u73 73) u76 76)⟩,(R Z1869 u104 104),Z2757,(R (R Z4734 u76 76) u78 78)⟩,⟨⟨(R Z966 u84 84),Z6860,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2196,Z3018,(R Z4991 u78 78)⟩,⟨⟨Z1217,Z7412,Z1217,Z1217⟩,(R u126 (R u106 Z2386 106) 126),Z3509,(R (R Z5505 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5843,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u106 Z1749 106),(R Z7810 u104 104),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2652,(R Z4042 u76 76)⟩,⟨⟨(R Z675 u10 10),Z6764,(R Z675 u10 10),(R Z675 u10 10)⟩,Z1925,(R u62 Z2790 62),(R Z4834 u76 76)⟩,⟨⟨Z1023,Z6882,Z1023,Z1023⟩,Z2239,(R (R Z3093 u28 28) u64 64),(R Z5040 u78 78)⟩,⟨⟨(R Z1362 u28 28),Z7470,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R Z2452 u127 127),Z3620,Z5635⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5866,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1816,(R u20 Z2673 20),Z4338⟩,⟨⟨(R u71 Z746 71),Z6791,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2019 71),(R Z2877 u127 127),(R (R (R Z4875 u63 63) u76 76) u127 127)⟩,⟨⟨Z1101,Z7031,Z1101,Z1101⟩,(R u106 Z2271 106),(R u62 Z3192 62),Z5245⟩,⟨⟨(R u93 Z1487 93),(R Z7499 u82 82),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2502 u104 104),Z3760,Z5687⟩⟩,⟨⟨⟨(R u71 Z362 71),Z6087,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1832,Z2698,(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R Z809 u76 76),Z6814,(R Z809 u76 76),(R Z809 u76 76)⟩,(R u121 (R u106 Z2117 106) 121),(R u57 Z2935 57),(R Z4925 u78 78)⟩,⟨⟨(R u71 Z1163 71),Z7241,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2336,Z3372,(R (R Z5302 u63 63) u127 127)⟩,⟨⟨(R (R Z1628 u28 28) u64 64),(R Z7566 u82 82),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u121 Z2550 121),Z3826,Z5726⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5813 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z1703 65),Z7708,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2634,Z3878⟩,⟨⟨Z555,Z6729,Z555,Z555⟩,Z1879,(R (R Z2766 u118 118) u125 125),(R (R Z4746 u76 76) u78 78)⟩,⟨⟨(R u20 Z973 20),Z6865,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2212,(R u57 Z3032 57),(R Z5006 u78 78)⟩,⟨⟨Z1228,Z7422,Z1228,Z1228⟩,Z2402,Z3521,Z5591⟩⟩,⟨⟨⟨Z247,(R (R Z5851 u63 63) u127 127),Z247,Z247⟩,⟨(R Z1761 u66 66),(R Z7825 u104 104),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2659,(R (R (R Z4048 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z707 7),Z6776,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1950,Z2828,(R Z4840 u76 76)⟩,⟨⟨(R u93 Z1054 93),Z6906,(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2247,(R u92 Z3106 92),(R Z5051 u78 78)⟩,⟨⟨(R u92 Z1373 92),(R Z7481 u104 104),(R u92 Z1373 92),(R u92 Z1373 92)⟩,Z2461,Z3663,(R (R Z5649 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5870 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1820,Z2678,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z758,(R Z6795 u82 82),Z758,Z758⟩,Z2032,Z2897,(R Z4885 u76 76)⟩,⟨⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z7199,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,(R u106 Z2280 106),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R (R Z5257 u63 63) u127 127)⟩,⟨⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z7518 u82 82),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,Z2507,Z3778,Z5693⟩⟩,⟨⟨⟨(R u71 Z368 71),Z6299,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1836,Z2706,(R (R Z4646 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),Z6818,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u106 Z2164 106),(R u57 Z2941 57),(R Z4933 u78 78)⟩,⟨⟨(R u71 Z1171 71),Z7265,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2345 u125 125),Z3390,(R (R Z5309 u63 63) u127 127)⟩,⟨⟨(R u92 Z1637 92),Z7587,(R u92 Z1637 92),(R u92 Z1637 92)⟩,Z2581,Z3833,(R (R Z5737 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17780 ok17780)
