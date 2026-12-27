import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s39498 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 909831585313407038) (lf 90117)) (node (lf 15101075613) (lf 8412535038512355262492) (lf 15101075613) (lf 15101075613)) (node (lf 1597507) (lf 16643981370) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 1130494776270176282) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 614411) (lf 1116991672963498036) (lf 614411) (lf 614411)) (node (lf 12416589961) (lf 981879282807029804) (lf 12416589961) (lf 12416589961)) (node (lf 1495239061920104516) (lf 1035933474525855808) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507124760752) (lf 1130512370872401982) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1204243) (lf 112159515197516) (lf 1204243) (lf 1204243)) (node (lf 62125695672337) (lf 918833285130829876) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569923) (lf 981896876067078220) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 6272640657369000624136) (lf 3187075) (lf 3187075))) (node (node (lf 12416393367) (lf 954846689523875864) (lf 12416393367) (lf 12416393367)) (node (lf 12416639157) (lf 8855301946572114755638) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 1117024657037197418) (lf 15101305037) (lf 15101305037)) (node (lf 3244351) (lf 7969903249436533407766) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335431) (lf 10201653272) (lf 1071971067906293840) (lf 1335431)) (node (lf 12013838499) (lf 8486367050803601473564) (lf 12013838499) (lf 12013838499)) (node (lf 11953868503918561476612) (lf 1026940568519524410) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 66528037642343) (lf 138001058660388) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112711552966797) (lf 112159514787898) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532267569981440010) (lf 8855301941074556616748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 119860995244116) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 1130534361642156102) (lf 2023603) (lf 2023603))) (node (node (lf 46731190542357) (lf 1035947770391609434) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766673) (lf 864790092957876276) (lf 106114751766673) (lf 106114751766673)) (node (lf 9002984002601856041108) (lf 8855464092651374805076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227913) (lf 7305703361494888349704) (lf 3227913) (lf 3227913))) (node (node (lf 50029859659795) (lf 125354526933016) (lf 50029859659795) (lf 50029859659795)) (node (lf 16711622809) (lf 8486421108292781178934) (lf 16711622809) (lf 16711622809)) (node (lf 105785658223678075989245982) (lf 1130514566271811592) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3342667) (lf 828755800930730020) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 1026906486276390940) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 8855392004271011168284) (lf 11611185285) (lf 11611185285)) (node (lf 12027664488512300269574) (lf 126452293746746) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 69826572574823) (lf 1130525563401519142) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81605370723245044590002182) (lf 12886007872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 954857684774584364) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 123159932829786) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 6272523563778688778248) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136348821) (lf 1117019160754192486) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 98964502921268) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 125352782102614) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293463) (lf 8781650052977196253192) (lf 3293463) (lf 3293463))) (node (node (lf 10537361549) (lf 6641602571436743295004) (lf 10537361549) (lf 10537361549)) (node (lf 434205) (lf 1008906379203444790) (lf 434205) (lf 434205)) (node (lf 15101321425) (lf 1130514566540247052) (lf 15101321425) (lf 15101321425)) (node (lf 3318163) (lf 909818391173873702) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 94567328989228) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 8264952087519248678956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 12885934144) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436039342) (lf 1130511270421233712) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1140957193) (lf 14630871130) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 1080958476085968940) (lf 7449600047) (lf 7449600047)) (node (lf 132505178579089) (lf 136354743648356) (lf 132505178579089) (lf 132505178579089)) (node (lf 136905708437720) (lf 6125012661583527231496) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 100615985504407) (lf 6641602569237720039448) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437512784544503578646) (lf 1008906378532044854) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 8486529217773582450784) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 5682272796012252938260) (lf 3195179) (lf 3195179))) (node (node (lf 10671579287) (lf 7527082315773431414812) (lf 10671579287) (lf 10671579287)) (node (lf 96114251522628260181950494) (lf 1008911876090232890) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1876069) (lf 1130534358286712852) (lf 1876069) (lf 1876069)) (node (lf 3162479) (lf 909831590682116158) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 286727) (lf 3416479) (lf 8781650082664010203198) (lf 286727)) (node (lf 864778000343957648) (lf 918820090991296540) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 13356277955) (lf 112157300195386) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 1130507970409906202) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1663115) (lf 12214951990) (lf 1663115) (lf 1663115)) (node (lf 101166211170440) (lf 94565114003500) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912724082829) (lf 105561572851776) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 1130525565012131902) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 1026937272601968724) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 1026919677798334516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972254741) (lf 9150621000632472748108) (lf 48933972254741) (lf 48933972254741)) (node (lf 3252619) (lf 8191102041038283653128) (lf 3252619) (lf 3252619))) (node (node (lf 12416393365) (lf 83569997725720) (lf 12416393365) (lf 12416393365)) (node (lf 106115288719513) (lf 116560447045686) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832738461) (lf 1130480481410842632) (lf 14832738461) (lf 14832738461)) (node (lf 3178821) (lf 7010510430214329516058) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 1008889888743620632) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 116558702215196) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 1117012562409111610) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630363545429098538) (lf 1130517866685792292) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7527046286980976582794) (lf 119856096297018) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95668988559498) (lf 116559775957036) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449747535) (lf 14227947604) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 1130534361910591562) (lf 1859795) (lf 1859795))) (node (node (lf 99516071190675) (lf 1117012563684425818) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174817457) (lf 119858847760436) (lf 16174817457) (lf 16174817457)) (node (lf 52232775720983) (lf 1080980466318524500) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 891813890416492552) (lf 3244301) (lf 3244301))) (node (node (lf 85232590831888008332066826) (lf 136349643374616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3959775259) (lf 8412670160794827784246) (lf 3959775259) (lf 3959775259)) (node (lf 1008928926708908190) (lf 137997836943368) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244369) (lf 7305676356389798494246) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 94561892663303) (lf 10000343173) (lf 10000343173)) (node (lf 15369281669) (lf 1026906485403975708) (lf 15369281669) (lf 15369281669)) (node (lf 127007486173379) (lf 1117024657037197370) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030076833839) (lf 138001058709546) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695889) (lf 981890281211904064) (lf 1695889) (lf 1695889)) (node (lf 1062944631225090188) (lf 1035922479141011500) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 131956025983066) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 7453115184498247565320) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822230220957885309074) (lf 131948912394247) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557072917) (lf 8486529193584326639668) (lf 3557072917) (lf 3557072917)) (node (lf 53332287332377) (lf 136347898544214) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195163) (lf 8781343810401557757964) (lf 3195163) (lf 3195163))) (node (node (lf 990878240020267148) (lf 94568469331996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738356244511) (lf 8855473083357955145782) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013431976714764496) (lf 1130534357749841932) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490145) (lf 828759099868315690) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1630343) (lf 819754097556504628) (lf 1630343) (lf 1630343)) (node (lf 15503646887) (lf 819749694074175532) (lf 15503646887) (lf 15503646887)) (node (lf 113813212455107) (lf 9150539929242110165056) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856913489) (lf 1130522265537675312) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957257) (lf 15436177510) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 1080958477025542188) (lf 16040468655) (lf 16040468655)) (node (lf 1080978823360118928) (lf 136354877866086) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 136905573990584) (lf 7231817306008113594376) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 819742003801809030) (lf 7822194189957278826520) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 105015777091735) (lf 1080963973643714614) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275482) (lf 1035953265735155812) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178801) (lf 999900282278887444) (lf 3178801) (lf 3178801))) (node (node (lf 14966579351) (lf 8412526031313100505116) (lf 14966579351) (lf 14966579351)) (node (lf 105565935550638) (lf 1080969471201902650) (lf 105565935550638) (lf 105565935550638)) (node (lf 1603336999258325028) (lf 1130496975025029142) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408241) (lf 909834889216999492) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548899) (lf 3441023) (lf 909835983359918150) (lf 548899)) (node (lf 1008911880251703440) (lf 1026906483658801180) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 13624729795) (lf 1035944469373550650) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846534) (lf 1130517866014703642) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 42333143932933) (lf 100064618692662) (lf 42333143932933) (lf 42333143932933)) (node (lf 58827026571307) (lf 105564659515436) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724033677) (lf 119860458373196) (lf 114912724033677) (lf 114912724033677)) (node (lf 1666396739890462770) (lf 1130514570298343492) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013723795) (lf 123154631229526) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 98964502691892) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522401300) (lf 1035944469373567060) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3350935) (lf 7010528434717234380808) (lf 3350935) (lf 3350935))) (node (node (lf 12416393353) (lf 7822284261949826400280) (lf 12416393353) (lf 12416393353)) (node (lf 12953526453) (lf 125356540198966) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 1130493675550572552) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227975) (lf 8781415875692177211418) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 1116976279800709144) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 125354795368476) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276964839618) (lf 1080987063388209210) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175177901) (lf 1130496976098770982) (lf 16175177901) (lf 16175177901))) (node (node (lf 385041) (lf 7114014727) (lf 385041) (lf 385041)) (node (lf 26941055131661) (lf 125355869110316) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 14630469718) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 1130525566756962392) (lf 2040053) (lf 2040053))) (node (node (lf 117110136283283) (lf 123154631311456) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 12080463924) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 119853881704534) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 7453340364479616499720) (lf 3211535) (lf 3211535))) (node (node (lf 120407060603027) (lf 8486457120597125791768) (lf 120407060603027) (lf 120407060603027)) (node (lf 532539) (lf 1035927976699150390) (lf 532539) (lf 532539)) (node (lf 53332690018385) (lf 1130493675819008012) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424597) (lf 855785095410728998) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074117765) (lf 11543863340) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 85770363551772) (lf 125906229436549) (lf 125906229436549)) (node (lf 126457663250566) (lf 12885606464) (lf 126457663250566) (lf 126457663250566)) (node (lf 110621361578709332567638062) (lf 1130514568553513002) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1302663) (lf 105562445267008) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 9150566939844758159404) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395921) (lf 126458870415456) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712130743) (lf 5682272789415183171592) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 9329164394) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319140) (lf 98964503085108) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709622493337) (lf 1026940570264436826) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195173) (lf 7453250294686092181516) (lf 3195173) (lf 3195173))) (node (node (lf 6375596059) (lf 8412490002516081475612) (lf 6375596059) (lf 6375596059)) (node (lf 34638576148527) (lf 100064014712886) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181492323) (lf 1130496974890811412) (lf 7181492323) (lf 7181492323)) (node (lf 3424613) (lf 7453340383171314171946) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1188959098322862084) (lf 12080734260) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416508069) (lf 8043600165833586163756) (lf 12416508069) (lf 12416508069)) (node (lf 981897982156300426) (lf 1116998268757917760) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1657386792662138960) (lf 138001461477438) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 11879456909) (lf 16644137080) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 7527091336166825705524) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 1032298) (lf 5839167571) (lf 5839167571)) (node (lf 2007277) (lf 7969687068957837836296) (lf 2007277) (lf 2007277))) (node (node (lf 48929945346057) (lf 7084360455804573614104) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505322663) (lf 7527136373262611120182) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029609626) (lf 125352782151780) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391797) (lf 8191048005539336503318) (lf 3391797) (lf 3391797))) (node (node (lf 15100797085) (lf 810733703289798684) (lf 15100797085) (lf 15100797085)) (node (lf 105015575691422) (lf 14227767354) (lf 105015575691422) (lf 105015575691422)) (node (lf 1099008066820260036) (lf 1130511268676403222) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391859) (lf 936859785516154954) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335429) (lf 774702708119928856) (lf 1071965570348154950) (lf 1335429)) (node (lf 2885984291) (lf 105563585773596) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 125351037157434) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720617126) (lf 1130534358689366042) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000834017446539126980612) (lf 100064887291958) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831861283) (lf 8043645201829859950636) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707800064226900869260) (lf 131955086458956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007219) (lf 1130514570432561222) (lf 2007219) (lf 2007219))) (node (node (lf 7748434236364146507923) (lf 9329164374) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607919) (lf 8486367063997741006900) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311307415701) (lf 8412724220483030745172) (lf 119311307415701) (lf 119311307415701)) (node (lf 3547567) (lf 7969759126551875895304) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 9150449835259330035736) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 136351656640566) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451359) (lf 138001058430984) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195211) (lf 8191210137324945391642) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483101701) (lf 85771235573788) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499043) (lf 136349911810076) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 1117018059967332410) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080994217999302828) (lf 1130512369261789222) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 253959) (lf 131950724382778) (lf 253959) (lf 253959)) (node (lf 26941055082509) (lf 136350985551916) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 868438) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 138004682096744) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235077) (lf 125353654730852) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282405043) (lf 8486421107193269551156) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 1080987063388209238) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 7453367386077380771848) (lf 3326223) (lf 3326223))) (node (node (lf 981871590588432522) (lf 8486529178191163850776) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 532533) (lf 8265123229802647207990) (lf 532533) (lf 532533)) (node (lf 193520556769360) (lf 138001058463756) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490135) (lf 8781505954281794551846) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221798021) (lf 981879286095626284) (lf 13221798021) (lf 13221798021)) (node (lf 56628540203047) (lf 7084360466799689891884) (lf 56628540203047) (lf 56628540203047)) (node (lf 50032947060803) (lf 126456722931776) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192058031) (lf 138000118644778) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695903) (lf 13691347020) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 9150611975841031946284) (lf 4228243499) (lf 4228243499)) (node (lf 12396716473473078771728) (lf 15033417824) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 206716307161192) (lf 7305586267904576503816) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 84022336846697872777953286) (lf 6346382606463792283672) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098979476296204436) (lf 918834384642457654) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1117015867454554264) (lf 1080983764853407834) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227943) (lf 909828289194442764) (lf 3227943) (lf 3227943))) (node (node (lf 1302683) (lf 774704906270769180) (lf 1302683) (lf 1302683)) (node (lf 69823216672815) (lf 918839882200645690) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369789603) (lf 1130512368053829652) (lf 15369789603) (lf 15369789603)) (node (lf 3457383) (lf 8191327239711350259754) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1138699) (lf 1026919680415924276) (lf 1138699) (lf 1138699)) (node (lf 12416508041) (lf 11543199788) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921925) (lf 8412724209487914467392) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057660081) (lf 138003206307928) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940553) (lf 981896878281670732) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 819754095341912116) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 954875276960628812) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884563640414) (lf 7010501413119470108680) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10268893333) (lf 100065759117336) (lf 10268893333) (lf 10268893333)) (node (lf 9076626847213796245654) (lf 8265006136212335362102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 126452293779558) (lf 14832853205) (lf 14832853205)) (node (lf 3424567) (lf 855785094336987158) (lf 3424567) (lf 3424567))) (node (node (lf 12953297049) (lf 7527091322972686172188) (lf 12953297049) (lf 12953297049)) (node (lf 12953575609) (lf 15301640250) (lf 12953575609) (lf 12953575609)) (node (lf 1099008066820014244) (lf 1130525562327777302) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408249) (lf 1071978769453793374) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 8191327250706466537534) (lf 155653)) (node (lf 12953264273) (lf 819740901202378780) (lf 12953264273) (lf 12953264273)) (node (lf 4765294659) (lf 1032250) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365607) (lf 1130496975293464602) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1155211) (lf 100064886734902) (lf 1155211) (lf 1155211)) (node (lf 828759099600830600) (lf 1008900880973905964) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1495237412451287052) (lf 8855473088855513284672) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132506990543024) (lf 1130514569895690302) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1812111379) (lf 116557561380948) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446929) (lf 954862082686664756) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569875) (lf 981896877409255500) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 7010510420318724866056) (lf 3195139) (lf 3195139))) (node (node (lf 14563877015) (lf 83568655548440) (lf 14563877015) (lf 14563877015)) (node (lf 101717107974297) (lf 9150449851752004452406) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101304989) (lf 131949851967594) (lf 15101304989) (lf 15101304989)) (node (lf 3277119) (lf 7969930271034297679894) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597575) (lf 10201686040) (lf 8781650096957661364312) (lf 1597575)) (node (lf 15235063971) (lf 864776897476165660) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 1035947767908483130) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642341) (lf 1130507971080994852) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 6346382602072256233604) (lf 116557561364538) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 783720904639398026) (lf 9150449846254446313516) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 123159530176596) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 1130517869235929162) (lf 2056419) (lf 2056419))) (node (node (lf 29138736029701) (lf 119853881704455) (lf 29138736029701) (lf 29138736029701)) (node (lf 132504104607917) (lf 112162266251316) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002017000365523092) (lf 1026937271729553492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293449) (lf 7453277314084833198088) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 126454038577176) (lf 50031738740763) (lf 50031738740763)) (node (lf 9150449853405433594008) (lf 918834386655871030) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 123710025195679) (lf 1130517864806744072) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391821) (lf 7010555471708161441828) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483200005) (lf 1035913685531148316) (lf 2483200005) (lf 2483200005)) (node (lf 15369347237) (lf 1026906483659030556) (lf 15369347237) (lf 15369347237)) (node (lf 12027736546106338197510) (lf 131948912394298) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826572574799) (lf 137999850209318) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187979) (lf 12886040640) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 8265096202707324796972) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 125358956118106) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 6493884492663606050824) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136283269) (lf 126452897923174) (lf 117110136283269) (lf 117110136283269)) (node (lf 819754100241744018) (lf 8855419039062914973748) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332287348761) (lf 126450951569494) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326231) (lf 1071931485487693832) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 6715389547731715719196) (lf 86322065875085) (lf 86322065875085)) (node (lf 368669) (lf 1026920777712959542) (lf 368669) (lf 368669)) (node (lf 15101305049) (lf 1130517865075179532) (lf 15101305049) (lf 15101305049)) (node (lf 3375457) (lf 8781559997477323096102) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122439) (lf 1080958477897957420) (lf 1122439) (lf 1122439)) (node (lf 12282290339) (lf 8486313016404165951532) (lf 12282290339) (lf 12282290339)) (node (lf 99740291179273090748661770) (lf 954868679890862144) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317645164718) (lf 1130512369932877872) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288473613) (lf 15033491552) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 1116987273641803820) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353681) (lf 15301853284) (lf 132506252353681) (lf 132506252353681)) (node (lf 136905708437688) (lf 6272586614173472079880) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6715326495144419672198) (lf 774702702684110872) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512780695877238806) (lf 1026920777309962294) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 8855464099248444571744) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 7453160227091591118868) (lf 3244331) (lf 3244331))) (node (node (lf 12819095707) (lf 7822230220953321111580) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372719) (lf 1026926274868150330) (lf 106115691372719) (lf 106115691372719)) (node (lf 57731139018789) (lf 1130488178931875862) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244399) (lf 972881985465417790) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 286731) (lf 3359103) (lf 1071961172301643838) (lf 286731)) (node (lf 1008893188419813520) (lf 954848888547131420) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 13624713411) (lf 112158642372666) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 1130511268944838682) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155085) (lf 918834388870463542) (lf 1155085) (lf 1155085)) (node (lf 101166882275464) (lf 1080958476085575724) (lf 101166882275464) (lf 101166882275464)) (node (lf 112713566560397) (lf 1080969472141819968) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 138001460822078) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 1080980468130512980) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491191824) (lf 1035926877187293236) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531272257522516036) (lf 1035940072937799756) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3285391) (lf 8781397851398063046664) (lf 3285391) (lf 3285391))) (node (node (lf 14563877013) (lf 1080947480969297944) (lf 14563877013) (lf 14563877013)) (node (lf 136902151184567) (lf 12214517814) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 1130484879457419272) (lf 1826911) (lf 1826911)) (node (lf 3227973) (lf 7305658335394219212826) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 1026904287253135384) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 10469687324) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 119855223881786) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630361895557480490) (lf 1130525563267301412) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046286980775231620) (lf 123154631229498) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1417261) (lf 11543429164) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 131955623329876) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 1130525566220091472) (lf 1859763) (lf 1859763))) (node (node (lf 117108257235091) (lf 119855828156506) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174686353) (lf 123157382692916) (lf 16174686353) (lf 16174686353)) (node (lf 48934106488855) (lf 1080980467258097748) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293453) (lf 909828288926007304) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897477251082) (lf 10201579544) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 954863183674900534) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269275294) (lf 1130534357481406472) (lf 123160269275294) (lf 123160269275294)) (node (lf 3342673) (lf 7453250308979743342630) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074084997) (lf 94567328596012) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 1035913683316555804) (lf 99517413499013) (lf 99517413499013)) (node (lf 113263053914246) (lf 131949851967546) (lf 113263053914246) (lf 113263053914246)) (node (lf 69826438324303) (lf 1130507971483648042) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302667) (lf 1026926277485690944) (lf 1302667) (lf 1302667)) (node (lf 1062946280693858444) (lf 94566456410156) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092566125297862) (lf 136354072559706) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798647) (lf 7969624018563054534664) (lf 7986798647) (lf 7986798647))) (node (node (lf 7822230218758660702340) (lf 136348770959466) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1387137825643986964) (lf 8855464075059188760628) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426865689) (lf 8486511200076538052698) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277083) (lf 7010501415318493364236) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 7822194192156302082076) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 1035927978309894198) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 1130485979774369812) (lf 1859683) (lf 1859683)) (node (lf 3514795) (lf 855785095679164458) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 98965375107124) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 7084369473998944649260) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 981890277923536960) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856913457) (lf 1130525564072607792) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5436219409) (lf 1138794) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 1116987274044571692) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670224) (lf 15436071014) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2056411) (lf 7305604282303086018568) (lf 2056411) (lf 2056411))) (node (node (lf 819742003734659206) (lf 774702704563159064) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107859607) (lf 1116992771199549494) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 8855473108646722584676) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211569) (lf 1071957876316946452) (lf 3211569) (lf 3211569))) (node (node (lf 14966841503) (lf 8486313007608072929308) (lf 14966841503) (lf 14966841503)) (node (lf 105565935550622) (lf 1116998268757737530) (lf 105565935550622) (lf 105565935550622)) (node (lf 1603338648727093284) (lf 1130500273559961622) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3457393) (lf 936856486981271620) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 8781560015069509140550) (lf 77978150488493595035746308)) (node (lf 1008911880117485712) (lf 85769020981276) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 14161600707) (lf 116555346772026) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846502) (lf 1130522264061280282) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 42334217805837) (lf 100062672109579) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 7527136367765052981292) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886822541) (lf 125358016593996) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056437) (lf 1130517868833275972) (lf 2056437) (lf 2056437))) (node (node (lf 14161207443) (lf 126450683002891) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 105565196386356) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530437) (lf 116555346788436) (lf 119311307530437) (lf 119311307530437)) (node (lf 3449251) (lf 7231889363602151653384) (lf 3449251) (lf 3449251))) (node (node (lf 14563877001) (lf 864774697110732824) (lf 14563877001) (lf 14563877001)) (node (lf 106115288703129) (lf 126456051843126) (lf 106115288703129) (lf 106115288703129)) (node (lf 69825498701855) (lf 1130494775062216712) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260743) (lf 855785094605422618) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 83572212875288) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 126454307012636) (lf 11611185315) (lf 11611185315)) (node (lf 954875284410613892) (lf 123153758814266) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676941) (lf 1130500274633703462) (lf 15906676941) (lf 15906676941))) (node (node (lf 647185) (lf 9060565050) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 126455380754476) (lf 3020251173) (lf 3020251173)) (node (lf 7449731143) (lf 15033172054) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 1130534362850115672) (lf 2007269) (lf 2007269))) (node (node (lf 99516339658901) (lf 1080987065200279648) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 131953475846196) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 1117012562409111638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244303) (lf 8191210127429340741640) (lf 3244303) (lf 3244303))) (node (node (lf 711654513434574986) (lf 954846691000483864) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 483381) (lf 100062672371766) (lf 483381) (lf 483381)) (node (lf 1585320401457315920) (lf 1130494775330652172) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490133) (lf 972878685722574886) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221601413) (lf 918828891312324652) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 1080949680932519964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 119859653066816) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332299202606) (lf 1130517867088445482) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433735) (lf 1080969473014235200) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 981879285223211052) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 15033253984) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577781943) (lf 6272568599774962565128) (lf 16577781943) (lf 16577781943))) (node (node (lf 30238247673875) (lf 1117024658312331376) (lf 30238247673875) (lf 30238247673875)) (node (lf 1098979476296319124) (lf 1080962875072053300) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136904298930329) (lf 1035947768177016922) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227941) (lf 7010555458514021908492) (lf 3227941) (lf 3227941))) (node (node (lf 4228112407) (lf 8486276978811053899804) (lf 4228112407) (lf 4228112407)) (node (lf 69823216705591) (lf 1080963974583681078) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181459523) (lf 1130500273425743892) (lf 7181459523) (lf 7181459523)) (node (lf 3457381) (lf 855777394668585002) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1188963496839159814) (lf 954862086377865268) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11208532105) (lf 819749697295401004) (lf 11208532105) (lf 11208532105)) (node (lf 981896882577490058) (lf 8486484164185122619456) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1657386792662138928) (lf 138001998348358) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14026940557) (lf 1106046) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 8043600170231632674868) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 136355548954736) (lf 6107603027) (lf 6107603027)) (node (lf 1941725) (lf 8191047997842755108872) (lf 1941725) (lf 1941725))) (node (node (lf 48929945329673) (lf 98966247473176) (lf 48929945329673) (lf 48929945329673)) (node (lf 7010591510958326464662) (lf 7822284278442500816950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224362949183415074970) (lf 1080989263351119972) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3473717) (lf 8781397859094644441110) (lf 3473717) (lf 3473717))) (node (node (lf 12953313433) (lf 819740897981153308) (lf 12953313433) (lf 12953313433)) (node (lf 1581121) (lf 704570) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260004) (lf 1130512368188047382) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424627) (lf 999910180299456586) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1597573) (lf 810731505138958360) (lf 8191327257303536304202) (lf 1597573)) (node (lf 2886000675) (lf 7822284264148849655836) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 7114244154) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 1130494776941264932) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017453136398098442) (lf 105562444922938) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90067113590792198824411146) (lf 8412580083304722071596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132620) (lf 136353133035596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056439) (lf 1130517868967493702) (lf 2056439) (lf 2056439))) (node (node (lf 1220629) (lf 1008926172627337306) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 864790091615698996) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 8855446078252865290324) (lf 121510330671253) (lf 121510330671253)) (node (lf 3383707) (lf 8191120055436793167880) (lf 3383707) (lf 3383707))) (node (node (lf 32437673631771) (lf 116558433779736) (lf 32437673631771) (lf 32437673631771)) (node (lf 136901614280857) (lf 12214845494) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825364418639) (lf 1130507969201946632) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244363) (lf 8781505947684724785178) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630585349) (lf 10470088732) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 10470015004) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839556) (lf 125352782102586) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1957999) (lf 1130514568285077542) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 136348770959418) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 11543756844) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 16107044950) (lf 14966989007) (lf 14966989007)) (node (lf 8523817079) (lf 5534653800828964536328) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136316053) (lf 126450951569419) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 8855392017465150701620) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 1117015860944044118) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162391) (lf 7453376393276635529224) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 8855464059666025971736) (lf 1286173) (lf 1286173)) (node (lf 532525) (lf 8486484158687564480566) (lf 532525) (lf 532525)) (node (lf 15101321437) (lf 1130507969470382092) (lf 15101321437) (lf 15101321437)) (node (lf 3391835) (lf 7453376409769309945894) (lf 3391835) (lf 3391835)))) (node (node (node (lf 73735) (lf 1008900883859898412) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 98967589650476) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979623499) (lf 12885770304) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436235982) (lf 1130534359763107882) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695919) (lf 14228185172) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 1035922479409578028) (lf 7449468971) (lf 7449468971)) (node (lf 132505178595533) (lf 126459138850916) (lf 132505178595533) (lf 132505178595533)) (node (lf 206716307161176) (lf 7453160220494521352200) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 84023517438318590189256710) (lf 702645108646051864) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 954863182198292534) (lf 1499191) (lf 1499191)) (node (lf 136354006204568) (lf 119855224012890) (lf 136354006204568) (lf 136354006204568)) (node (lf 3260711) (lf 936849886958714892) (lf 3260711) (lf 3260711))) (node (node (lf 1302679) (lf 810733698726395932) (lf 1302679) (lf 1302679)) (node (lf 96111964126363120197550110) (lf 954868679756480570) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 1130514567077117972) (lf 15504007363) (lf 15504007363)) (node (lf 3391851) (lf 1071950177185366058) (lf 3391851) (lf 3391851)))) (node (node (node (lf 106507) (lf 1035926879670681652) (lf 106507) (lf 106507)) (node (lf 12416589989) (lf 918828887084318764) (lf 12416589989) (lf 12416589989)) (node (lf 44535388921869) (lf 8486529200181396406336) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507124990160) (lf 138003608961118) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1450129) (lf 1008918476045942860) (lf 1450129) (lf 1450129)) (node (lf 35737416622125) (lf 8855256909476329340980) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 8486457149184428113996) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640382) (lf 7305649318299359805448) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 101715094462613) (lf 819738702179123224) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 8412580088802280210486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853197) (lf 9150666050922397696102) (lf 14832853197) (lf 14832853197)) (node (lf 3522871) (lf 972878684648833046) (lf 3522871) (lf 3522871))) (node (node (lf 15100780697) (lf 7822239228152575868956) (lf 15100780697) (lf 15100780697)) (node (lf 12953575601) (lf 15435874362) (lf 12953575601) (lf 12953575601)) (node (lf 1892455) (lf 137998776467478) (lf 1892455) (lf 1892455)) (node (lf 3424633) (lf 130854232637544) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 972881980096708670) (lf 286725)) (node (lf 15101075609) (lf 864776894657544220) (lf 15101075609) (lf 15101075609)) (node (lf 5033730115) (lf 981896874993221690) (lf 5033730115) (lf 5033730115)) (node (lf 65428391780391) (lf 1130500273828397082) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1269899) (lf 864791193341919286) (lf 1269899) (lf 1269899)) (node (lf 101166882275492) (lf 1026915279751823404) (lf 101166882275492) (lf 101166882275492)) (node (lf 1495239061920055308) (lf 1035933475868033088) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 974947) (lf 1130517868430622782) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 981901276328181844) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 98961818337332) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 981901281160872082) (lf 8486511192379956658252) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3219847) (lf 7305658325498614562824) (lf 3219847) (lf 3219847))) (node (node (lf 119309428007063) (lf 981868287690752024) (lf 119309428007063) (lf 119309428007063)) (node (lf 136901614297269) (lf 864791192469504054) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832804045) (lf 136347898544234) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 972859989864153110) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 954846693215076376) (lf 1071975465952804952) (lf 1204363)) (node (lf 11476983971) (lf 8855301932278463594524) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 119853881704506) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076604459) (lf 1130512369127571492) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7526974222789667537028) (lf 9328836666) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95669055742090) (lf 864785694911365164) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436465223) (lf 125358553464916) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 1130525565817438282) (lf 2056403) (lf 2056403))) (node (node (lf 46732801155093) (lf 119856096428122) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833297) (lf 116560312827956) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834291348) (lf 8855473099850629562452) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178765) (lf 7969786148149640167432) (lf 3178765) (lf 3178765))) (node (node (lf 50031738707987) (lf 10201415704) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341803) (lf 918834387998048310) (lf 4228341803) (lf 4228341803)) (node (lf 123160269373646) (lf 1130522262853320712) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178833) (lf 855785095276511268) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 810742500255236140) (lf 4630814725) (lf 4630814725)) (node (lf 12148056197) (lf 8412724189696705167388) (lf 12148056197) (lf 12148056197)) (node (lf 12027736550504854511622) (lf 136347495776314) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 69826572574767) (lf 1130534359494672422) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302673) (lf 918839886428602432) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907620) (lf 8486457131592242069548) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972615) (lf 126458467762266) (lf 14966972615) (lf 14966972615)) (node (lf 8523800663) (lf 7010393326728413020168) (lf 8523800663) (lf 8523800663))) (node (node (lf 6641530511650192507012) (lf 126452293746699) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 981883683269722164) (lf 1482805) (lf 1482805)) (node (lf 66526426882073) (lf 126452293746774) (lf 66526426882073) (lf 66526426882073)) (node (lf 3490073) (lf 7969669056758351577100) (lf 3490073) (lf 3490073))) (node (node (lf 10537312397) (lf 774704901707366428) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 1026920779055136822) (lf 1564735) (lf 1564735)) (node (lf 15101305041) (lf 1130525561656688652) (lf 15101305041) (lf 15101305041)) (node (lf 3408225) (lf 8781623047872106397734) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1237127) (lf 1116987274916986924) (lf 1237127) (lf 1237127)) (node (lf 12282355879) (lf 9150395803058917769260) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233317385855918090) (lf 8412670166292385923136) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 1130514568956166192) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957261) (lf 15301959780) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 94566456573996) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670284) (lf 15435907174) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1121531563521802424) (lf 6493947543058389352456) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 711652314142883974) (lf 7084324427007554584600) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101717107957927) (lf 1035927976698921014) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 1026943868799320160) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260715) (lf 855785094202769428) (lf 3260715) (lf 3260715))) (node (node (lf 14966579355) (lf 810733700605444124) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372703) (lf 1035933474257109050) (lf 106115691372703) (lf 106115691372703)) (node (lf 1603338648727339076) (lf 1130493676490096662) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3285391) (lf 999903583229689918) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 8191327254005001420868) (lf 286739)) (node (lf 1008911880251736216) (lf 85767678803996) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 14161584323) (lf 116554004594746) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 1130512368456482842) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 24740957921293) (lf 981884783653765174) (lf 24740957921293) (lf 24740957921293)) (node (lf 101166882259080) (lf 1116987273641410604) (lf 101166882259080) (lf 101166882259080)) (node (lf 130305886871693) (lf 1116998269160849472) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 1130534361105285182) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 116557561708628) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333678096) (lf 98963160514612) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1531272257522515988) (lf 1080976069211586636) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293443) (lf 6494019600652427411464) (lf 3293443) (lf 3293443))) (node (node (lf 119307280490633) (lf 83571339903000) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416639129) (lf 119858981978166) (lf 12416639129) (lf 12416639129)) (node (lf 53332690034775) (lf 1130485978969063432) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162439) (lf 8191102050933888303130) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 1035911486507892760) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 119857237147676) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311429) (lf 1026943867054456890) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177957) (lf 137999715991588) (lf 16175177957) (lf 16175177957))) (node (node (lf 139275) (lf 126452897726522) (lf 139275) (lf 139275)) (node (lf 26941055131685) (lf 119858310889516) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 136353669906516) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 138002668781648) (lf 1728691) (lf 1728691))) (node (node (lf 99516339626131) (lf 119856096591962) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607889) (lf 125356405981236) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641372183) (lf 1026940568519524438) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 7231979435594699227144) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897410068490) (lf 7822338305145354944536) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 981884780365398070) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610177917086) (lf 1130485979237498892) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375445) (lf 8191120071929467584550) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221568645) (lf 864785695783780396) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 8855473069064303984668) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035941177349128326) (lf 136347898544186) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826438291535) (lf 1130511270018580522) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433739) (lf 1035933476740448320) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 8412697176895033917484) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 14630764634) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 8190984947447971807240) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957683957892) (lf 9060728938) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 1026919679543509044) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769369) (lf 1008926170412744794) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293467) (lf 8781397853597086302220) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 774704903586414620) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956087) (lf 1080963973644107830) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913040483) (lf 1130488178797658132) (lf 6913040483) (lf 6913040483)) (node (lf 3375461) (lf 891813892698193962) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9739988966106397196292) (lf 864790093830291508) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 100067101294636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 1026926274868330560) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856716849) (lf 138000521297968) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731940489) (lf 16107266160) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 819754092120686644) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898653840) (lf 16107044970) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056429) (lf 7453178234893030866952) (lf 2056429) (lf 2056429))) (node (node (lf 1253401) (lf 8043555118842196099096) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 100064014319670) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 9150621013826612281444) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244337) (lf 828747003898052630) (lf 3244337) (lf 3244337))) (node (node (lf 10671595673) (lf 810733701947621404) (lf 10671595673) (lf 10671595673)) (node (lf 105565935485086) (lf 105561572507706) (lf 105565935485086) (lf 105565935485086)) (node (lf 125909316706469) (lf 138001058545686) (lf 125909316706469) (lf 125909316706469)) (node (lf 3482023) (lf 999906881764573252) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 136348770959367) (lf 999907975907491910) (lf 1138821)) (node (lf 1335331) (lf 1080949679992553500) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 1080980466318344250) (lf 15235342531) (lf 15235342531)) (node (lf 1071983720075411622) (lf 1130525562596212762) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 80999653353768227677749252) (lf 100064887128118) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32438747488291) (lf 7822284272944942678060) (lf 32438747488291) (lf 32438747488291)) (node (lf 8707854109071898132676) (lf 126457528238156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007267) (lf 1130525565414785092) (lf 2007267) (lf 2007267))) (node (node (lf 12013756563) (lf 126453166162006) (lf 12013756563) (lf 12013756563)) (node (lf 12953460911) (lf 8043645206227906461748) (lf 12953460911) (lf 12953460911)) (node (lf 119311307530389) (lf 1080980466318360660) (lf 119311307530389) (lf 119311307530389)) (node (lf 3482023) (lf 7305676339897124077576) (lf 3482023) (lf 3482023))) (node (node (lf 14564139161) (lf 8412580072309605793816) (lf 14564139161) (lf 14564139161)) (node (lf 136902151184565) (lf 12214681654) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825364451415) (lf 1130496974085505032) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293511) (lf 999900282681540634) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 774704907143184412) (lf 872488965) (lf 872488965)) (node (lf 12148056227) (lf 10469851164) (lf 12148056227) (lf 12148056227)) (node (lf 1026932878448541828) (lf 125351439925306) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676909) (lf 138001058676774) (lf 15906676909) (lf 15906676909))) (node (node (lf 253963) (lf 7114014731) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 11543593004) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 15301640278) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 138003608305758) (lf 2007253) (lf 2007253))) (node (node (lf 117108525703317) (lf 1117015862219309152) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959857203) (lf 136351522422836) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 119855223881814) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260687) (lf 8781505937789120135176) (lf 3260687) (lf 3260687))) (node (node (lf 981871590655615114) (lf 8855392002071987912728) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 483373) (lf 1116992771199778870) (lf 483373) (lf 483373)) (node (lf 193520556818520) (lf 1130496974353940492) (lf 193520556818520) (lf 193520556818520)) (node (lf 3539285) (lf 1071957877524906022) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074183301) (lf 954857688331354156) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 6715425585324827770924) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 123158187999296) (lf 50033081294923) (lf 50033081294923)) (node (lf 110621361574202983892762670) (lf 1130522265135022122) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695879) (lf 1116998270033264704) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 8486529189186280128556) (lf 7449485359) (lf 7449485359)) (node (lf 12396716465226540220432) (lf 131956428636256) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2039929) (lf 7010438362724686807048) (lf 2039929) (lf 2039929))) (node (node (lf 30238650343447) (lf 131950724497520) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002839869819446395028) (lf 864791188308705334) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136354476007636) (lf 8855473103149164445786) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162407) (lf 855785093665898508) (lf 3162407) (lf 3162407))) (node (node (lf 6375596055) (lf 774704904928591900) (lf 6375596055) (lf 6375596055)) (node (lf 69823216705583) (lf 1116992771602710582) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504023779) (lf 138001058529300) (lf 15504023779) (lf 15504023779)) (node (lf 3506533) (lf 8781505956480817807402) (lf 3506533) (lf 3506533)))) (node (node (node (lf 10268844169) (lf 98965375336500) (lf 10268844169) (lf 10268844169)) (node (lf 12416589991) (lf 819749698637578284) (lf 12416589991) (lf 12416589991)) (node (lf 981897982089117834) (lf 981890278997311552) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192107217) (lf 138002266783818) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1187977) (lf 1138814) (lf 1187977) (lf 1187977)) (node (lf 16040583343) (lf 8264961099116549947444) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 16107159664) (lf 6107619411) (lf 6107619411)) (node (lf 137455329968348) (lf 6272631650169745866760) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1261056275853262868) (lf 810731501582188568) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9076653869361651925158) (lf 864791189785149494) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 1080990361923174502) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522869) (lf 7453250300183650320406) (lf 3522869) (lf 3522869))) (node (node (lf 15100797081) (lf 7084369465202851627036) (lf 15100797081) (lf 15100797081)) (node (lf 4362592305) (lf 14630469690) (lf 4362592305) (lf 4362592305)) (node (lf 1099004218327990436) (lf 1130514567211335702) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3252619) (lf 118759604682840) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 83572212318232) (lf 1071967769371410506) (lf 1138823)) (node (lf 11208532131) (lf 864776896133988380) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 8456421434) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 1130496975964553252) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 95118293082253) (lf 1105978) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 8486367059599694495788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 13691240524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 1130525565549002822) (lf 2023651) (lf 2023651))) (node (node (lf 29138736029715) (lf 1026940571136852058) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686289) (lf 8855301945472603127860) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 9150593983432754987092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178761) (lf 8781415865796572561416) (lf 3178761) (lf 3178761))) (node (node (lf 50029725442067) (lf 10201251864) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526425) (lf 918834385313693750) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 1130511267736879112) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260747) (lf 8781541976481743814682) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1409392645) (lf 10470121500) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436579) (lf 918820091662532636) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 126450951569466) (lf 1630279) (lf 1630279)) (node (lf 62129856929895) (lf 1130517866820010022) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647199) (lf 9060728890) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 8043699245025388494892) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 16643981398) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 5682227753418909384712) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626117) (lf 126453166194790) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 981883680853770292) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882133) (lf 1035953265466703958) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227927) (lf 8781541966586139164680) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 1026904286380720152) (lf 15944730714125) (lf 15944730714125)) (node (lf 532509) (lf 981884781439172662) (lf 532509) (lf 532509)) (node (lf 123710025179345) (lf 1130511268005314572) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473755) (lf 8191246172719034187814) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 1026915282369413164) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 7527082324569524437036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 131954281152576) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957436235950) (lf 138001058758704) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7600842271574581133446) (lf 1106006) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 8855473077860397006892) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353743) (lf 15301689444) (lf 132506252353743) (lf 132506252353743)) (node (lf 206716307046488) (lf 7969669054559328321544) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 84023517546408279781031942) (lf 7084252369413516525592) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 100061329965110) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007576) (lf 1080983765792981082) (lf 136354476007576) (lf 136354476007576)) (node (lf 3309863) (lf 999900281742016524) (lf 3309863) (lf 3309863))) (node (node (lf 1564831) (lf 7084360458003596869660) (lf 1564831) (lf 1564831)) (node (lf 96114251527134608856825886) (lf 105558888153146) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504007331) (lf 1130517865612050452) (lf 15504007331) (lf 15504007331)) (node (lf 3441003) (lf 1071953475720249392) (lf 3441003) (lf 3441003)))) (node (node (node (lf 221195) (lf 98965375500340) (lf 221195) (lf 221195)) (node (lf 11879620745) (lf 954857684640153644) (lf 11879620745) (lf 11879620745)) (node (lf 42336231399437) (lf 1026926275271098432) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124990128) (lf 138004682702958) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1712273) (lf 1035940071326973959) (lf 1712273) (lf 1712273)) (node (lf 35737416605713) (lf 864790088797077556) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916739) (lf 954875278302806092) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563509310) (lf 7453223270889304653832) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 119307280507029) (lf 864774695634288664) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653868811560468630) (lf 8486367065097252634678) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 1080990362862747750) (lf 14832853149) (lf 14832853149)) (node (lf 3391803) (lf 1071957876451164182) (lf 3391803) (lf 3391803))) (node (node (lf 12953297041) (lf 819740899860201500) (lf 12953297041) (lf 12953297041)) (node (lf 12953526449) (lf 868410) (lf 12953526449) (lf 12953526449)) (node (lf 61029942616135) (lf 1130534358420930582) (lf 61029942616135) (lf 61029942616135)) (node (lf 3449251) (lf 8781532989073698357310) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 8781623061066245931070) (lf 548869)) (node (lf 15101075601) (lf 10469457948) (lf 15101075601) (lf 15101075601)) (node (lf 5033746499) (lf 1035940071326974010) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 138001058578458) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1400971) (lf 12214919222) (lf 1400971) (lf 1400971)) (node (lf 96768164659336) (lf 1035922479140782124) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912724082885) (lf 1080969471202246720) (lf 114912724082885) (lf 114912724082885)) (node (lf 974931) (lf 1130522266477199422) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 1008922874092453972) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678124) (lf 1008905279020417076) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1744981) (lf 1026932873683042380) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 7453232278088559411208) (lf 3227907) (lf 3227907))) (node (node (lf 10268876937) (lf 1026904284635545624) (lf 10268876937) (lf 10268876937)) (node (lf 12953526455) (lf 112162400469046) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 1117024657439916144) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 1071939182069088278) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 83572212547608) (lf 1071978764487688286) (lf 1335435)) (node (lf 12013887651) (lf 9150449837458353291292) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 1080983764853276730) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630363545429098570) (lf 1130514568150859812) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7527046280383705464964) (lf 119855827861562) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 94569476931722) (lf 112161729380396) (lf 94569476931722) (lf 94569476931722)) (node (lf 6376005711) (lf 126458065109076) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 138002266128458) (lf 2056371) (lf 2056371))) (node (node (lf 46732801187861) (lf 1080983766665396314) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460881) (lf 12080300084) (lf 12953460881) (lf 12953460881)) (node (lf 52232775721031) (lf 9150621005030519259220) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 855785093397463048) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 131951596797976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341787) (lf 954863182332723254) (lf 4228341787) (lf 4228341787)) (node (lf 123160269373598) (lf 1130525561388253192) (lf 123160269373598) (lf 123160269373598)) (node (lf 3211601) (lf 828755801064947750) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 819749699509993516) (lf 9463472261) (lf 9463472261)) (node (lf 15369412773) (lf 8855464061865049227292) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821735768159698950) (lf 8456585274) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324327) (lf 1130500274902138922) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433745) (lf 105562445103168) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907596) (lf 1008900880974135340) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714439) (lf 14630600794) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 7305541231908302716936) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822122132367603810436) (lf 126453166358630) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187621) (lf 8412724202890844700724) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769429) (lf 131949851967574) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522841) (lf 6272586616372495335436) (lf 3522841) (lf 3522841))) (node (node (lf 14832345237) (lf 7084324429206577840156) (lf 14832345237) (lf 14832345237)) (node (lf 35738356244535) (lf 1035927976967716918) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272273) (lf 137998105378828) (lf 15101272273) (lf 15101272273)) (node (lf 3440993) (lf 8781650069469870669862) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1368199) (lf 94567329153068) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 810742499382820908) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385788735498) (lf 8855392024062220468288) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 1130517867491098672) (lf 1974385) (lf 1974385))) (node (node (lf 3288473609) (lf 15435874315) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 9150666019036560490540) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 131956831289446) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1121531563521802424) (lf 7010456377123196321800) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 819738705199775878) (lf 94568200896536) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015777091751) (lf 100062672142390) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 1117015861346893920) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309867) (lf 972878684514615316) (lf 3309867) (lf 3309867))) (node (node (lf 12819095703) (lf 8264952078723155656732) (lf 12819095703) (lf 12819095703)) (node (lf 864796144030826654) (lf 105560230330426) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603338648727339044) (lf 1130494776001740822) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3309935) (lf 1071961177267748926) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548883) (lf 3408255) (lf 1071964470836527172) (lf 548883)) (node (lf 1008911880251736208) (lf 1008892084880883740) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15235326147) (lf 1026937269984591930) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 1130514567479771162) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42333143965709) (lf 1035927979182309430) (lf 42333143965709) (lf 42333143965709)) (node (lf 1400875) (lf 94566456180780) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 13690912844) (lf 130306155323589) (lf 130306155323589)) (node (lf 679987) (lf 1130512371275055172) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 119856096297046) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333661712) (lf 1080962874132086836) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1531270608053633044) (lf 1026937269984608340) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3318163) (lf 828755799051681800) (lf 3318163) (lf 3318163))) (node (node (lf 119309428007061) (lf 105563317338136) (lf 119309428007061) (lf 119309428007061)) (node (lf 16711622839) (lf 123157516910646) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701915) (lf 1130488177992351752) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211591) (lf 8781397861293667696666) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 1080947482781679640) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 123155772080156) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 123152416636986) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177933) (lf 1130534359360454692) (lf 16175177933) (lf 16175177933))) (node (node (lf 253969) (lf 126453166161978) (lf 253969) (lf 253969)) (node (lf 3288703019) (lf 123156845821996) (lf 3288703019) (lf 3288703019)) (node (lf 7449731147) (lf 14228111444) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 1130534362313244752) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108525670547) (lf 1026943869671735392) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497320592) (lf 126455917625396) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 65426780905495) (lf 1035947767908483158) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 7305766411889671651336) (lf 3162383) (lf 3162383))) (node (node (lf 120407194837147) (lf 8412670144302153367576) (lf 120407194837147) (lf 120407194837147)) (node (lf 11584834533905444192282) (lf 1026920777310191670) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1843297) (lf 1130488178260787212) (lf 1843297) (lf 1843297)) (node (lf 3391829) (lf 8781415882289246978086) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000375941) (lf 11543830572) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 1035913684658733084) (lf 125905692565637) (lf 125905692565637)) (node (lf 126457193447558) (lf 116561118134336) (lf 126457193447558) (lf 126457193447558)) (node (lf 110620845065368920025317422) (lf 1130512369530224682) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695883) (lf 105560230330379) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 8486484153190006341676) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192781) (lf 125359358771296) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130791) (lf 8191020976244990836744) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822230220957885309060) (lf 8456585227) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 8855473082258443518004) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930389) (lf 9150593986731289870426) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178789) (lf 828755799320117260) (lf 3178789) (lf 3178789))) (node (node (lf 4228112411) (lf 8043555121041219354652) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956063) (lf 1116992771199942710) (lf 69823350956063) (lf 69823350956063)) (node (lf 7181475939) (lf 1130494775867523092) (lf 7181475939) (lf 7181475939)) (node (lf 3391845) (lf 101166479114282) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9739988966106397196292) (lf 12080701492) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637157) (lf 819749695953223724) (lf 11879637157) (lf 11879637157)) (node (lf 927853687049044106) (lf 105560230510656) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129454063665) (lf 1130534360165761072) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187981) (lf 16644104312) (lf 1187981) (lf 1187981)) (node (lf 16040452267) (lf 100067638165556) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 16643981418) (lf 1728595) (lf 1728595)) (node (lf 2056413) (lf 7674539163777948139528) (lf 2056413) (lf 2056413))) (node (node (lf 13745439023113) (lf 774702707247513624) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 105565330604086) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675162) (lf 1117018059967381604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309873) (lf 7010456384819777716246) (lf 3309873) (lf 3309873))) (node (node (lf 12953313437) (lf 8855247889082935050268) (lf 12953313437) (lf 12953313437)) (node (lf 864796144030826654) (lf 13690830906) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130307497435301) (lf 1130507970141470742) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359091) (lf 1071965575314260038) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204357) (lf 702645114081869848) (lf 8781650087062056714310) (lf 1204357)) (node (lf 2617548835) (lf 1116978477548388380) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 119852807929914) (lf 14161633475) (lf 14161633475)) (node (lf 1108012517094375590) (lf 137999044902938) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81000833945388945089052676) (lf 1116992772475125814) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831894059) (lf 864785692227010604) (lf 58827831894059) (lf 58827831894059)) (node (lf 8117504253868195217548) (lf 13691076684) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007251) (lf 1130534361507938372) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 136348770959446) (lf 14161240211) (lf 14161240211)) (node (lf 16174686383) (lf 8412580087702768582708) (lf 16174686383) (lf 16174686383)) (node (lf 117112149942421) (lf 1117009263874195540) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 7453250292487068925960) (lf 3514795) (lf 3514795))) (node (node (lf 7969822186296669536392) (lf 864774698452910104) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416622745) (lf 131953610063926) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451407) (lf 1130500272620437512) (lf 69825364451407) (lf 69825364451407)) (node (lf 3342663) (lf 7305766421785276301338) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 810733704162213916) (lf 1409359877) (lf 1409359877)) (node (lf 15369281699) (lf 131951865233436) (lf 15369281699) (lf 15369281699)) (node (lf 1026937276495052932) (lf 1080989262411497530) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906480301) (lf 1130507971215212582) (lf 15906480301) (lf 15906480301))) (node (node (lf 385035) (lf 9329000506) (lf 385035) (lf 385035)) (node (lf 3288703013) (lf 131952938975276) (lf 3288703013) (lf 3288703013)) (node (lf 14027448523) (lf 15435874390) (lf 14027448523) (lf 14027448523)) (node (lf 2007221) (lf 1130534363252768862) (lf 2007221) (lf 2007221))) (node (node (lf 99516071190661) (lf 123154631475296) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959873587) (lf 12080627764) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215052822) (lf 1026943867054456918) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293455) (lf 7305793433487435923464) (lf 3293455) (lf 3293455))) (node (node (lf 981870491076804746) (lf 9150539907251877609496) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 483357) (lf 100064014549046) (lf 483357) (lf 483357)) (node (lf 193520556818512) (lf 1130500272888872972) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359063) (lf 8191210143922015158310) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221666949) (lf 94567328825388) (lf 13221666949) (lf 13221666949)) (node (lf 56628540137507) (lf 810742494819418156) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829174317131) (lf 125357211287616) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507192058063) (lf 1130525563669954602) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433759) (lf 105562445430848) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 1026915280154820652) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298487312) (lf 136354475212896) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1693419988264484952) (lf 7231799291609604079624) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 47832447000599) (lf 136348771008632) (lf 47832447000599) (lf 47832447000599)) (node (lf 1098977826827436180) (lf 12214288438) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123159866671256) (lf 1035947769519194202) (lf 123159866671256) (lf 123159866671256)) (node (lf 3211559) (lf 882806691430170636) (lf 3211559) (lf 3211559))) (node (node (lf 6375858207) (lf 9150359765465805717532) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705567) (lf 12885426234) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789635) (lf 1130507970007253012) (lf 15369789635) (lf 15369789635)) (node (lf 3359079) (lf 8781541985277836836906) (lf 3359079) (lf 3359079)))) (node (node (node (lf 684626317392527492) (lf 981883684142137396) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879637129) (lf 864785690750566444) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 981890280339488832) (lf 1679437) (lf 1679437)) (node (lf 132507191877809) (lf 138002669437008) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456905) (lf 954875280517398604) (lf 11879456905) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 8486322028001467220020) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151171) (lf 16644030584) (lf 5839151171) (lf 5839151171)) (node (lf 69826438225983) (lf 6493992579054663139336) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1261056275853262856) (lf 8412526029114077249560) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9076653869361651925142) (lf 8043645207327418089526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 1117019159479009382) (lf 15101305051) (lf 15101305051)) (node (lf 3359031) (lf 8191120063133374562326) (lf 3359031) (lf 3359031))) (node (node (lf 15101075615) (lf 100066027552796) (lf 15101075615) (lf 15101075615)) (node (lf 106115691389105) (lf 15033172026) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074083391570215076) (lf 1130517865746268182) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375481) (lf 1071975470918910040) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204359) (lf 864774700667502616) (lf 8191327260602071187536) (lf 1204359)) (node (lf 11476967587) (lf 8412580074508629049372) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 1008926169741606970) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 1130500274499485732) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95118293049477) (lf 1138746) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884532267570048622602) (lf 864785693569187884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898083468) (lf 14227783764) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023635) (lf 138001997692998) (lf 2023635) (lf 2023635))) (node (node (lf 29139004497941) (lf 1035947770123173978) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686381) (lf 9150449850652492824628) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406036) (lf 8486529211176512684116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211529) (lf 7010555456314998652936) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 123155503644696) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711688377) (lf 8043699250522946633782) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 1130512367248523272) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293515) (lf 8781559990880253329434) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483134469) (lf 954848892238331932) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 8412670146501176623132) (lf 12148121765) (lf 12148121765)) (node (lf 56630687883331) (lf 1080990361923141690) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826572574827) (lf 1130522264866586662) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647215) (lf 9329164346) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 918828890439909420) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1032278) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 6051162634893771505672) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670533) (lf 1080990363735162982) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 1026919677798563892) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603545) (lf 1080989262411497558) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277079) (lf 8191264170624869285896) (lf 3277079) (lf 3277079))) (node (node (lf 10537361557) (lf 8855473066865280729112) (lf 10537361557) (lf 10537361557)) (node (lf 434221) (lf 981884782781349942) (lf 434221) (lf 434221)) (node (lf 15101321433) (lf 1130512367516958732) (lf 15101321433) (lf 15101321433)) (node (lf 3277151) (lf 8781541983078813581350) (lf 3277151) (lf 3277151)))) (node (node (node (lf 319495) (lf 1035922481624170540) (lf 319495) (lf 319495)) (node (lf 10847144912193109417990) (lf 8043591158634331406380) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979607107) (lf 136352327729216) (lf 58829979607107) (lf 58829979607107)) (node (lf 1080995317645164718) (lf 1130507971886301232) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187857) (lf 1138774) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 1035922480751755308) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353741) (lf 131956697071716) (lf 132506252353741) (lf 132506252353741)) (node (lf 136905775325369) (lf 8191029983444245594120) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 100615582834835) (lf 702645111867277336) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503578662) (lf 981884780365168694) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454554264) (lf 1117012562812010586) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3162411) (lf 1071933684510949388) (lf 3162411) (lf 3162411))) (node (node (lf 1826975) (lf 98966515908636) (lf 1826975) (lf 1826975)) (node (lf 96114251527134608588390430) (lf 981890277923356730) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1035953273856082082) (lf 1130525562193559572) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457387) (lf 891817192172601406) (lf 3457387) (lf 3457387)))) (node (node (node (lf 352267) (lf 1080962875944468532) (lf 352267) (lf 352267)) (node (lf 12416491657) (lf 94563771826220) (lf 12416491657) (lf 12416491657)) (node (lf 44535388872717) (lf 1026926276613275712) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085498367919390896) (lf 1130511271360757822) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14027202705) (lf 1117004867103031372) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446957) (lf 12080070708) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 981896874993303628) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 8191093033839028895752) (lf 3162371) (lf 3162371))) (node (node (lf 10268893321) (lf 10201022488) (lf 10268893321) (lf 10268893321)) (node (lf 106115288719541) (lf 864791191127326774) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305045) (lf 1117019159881777254) (lf 15101305045) (lf 15101305045)) (node (lf 3211583) (lf 8191210135125922136086) (lf 3211583) (lf 3211583))) (node (node (lf 15100780689) (lf 8264961085922410414108) (lf 15100780689) (lf 15100780689)) (node (lf 106115624272048) (lf 16107044922) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029942616103) (lf 1130493676758532122) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473785) (lf 8191246185913173721150) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p39498 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x438472d80b505ce39bc1568e2f0562372402880a305e239141ad83691bfa07040e28e19020a073402f8de104fe36ac0b7803701ce066e0ac806d0e76201438e40b5866a0fa485986eb03362b4c0ee833507da0bc41f480b521c2396c353869b078a37f41bc90ef071e0e343628ad112da1bec81b90328337066c19ac3f91cf9066e1f490b321c2396c56390e307da0bc41f48ae5151e02d40cd8ab10d4e1a6c6fe837921de0e3c1c0838d09ea2bac533896f0d7e40cc19a903d0fee43c640687eea1c71bac0f581e703c63adc6fe8e190ac63aa425f8ea10a5a2b2a870c08721c12b1e87183f3158e077405a86eb00fe43c475b90fd059a0bc41738e451cde017c87950fd87e60fc41ad836f1c8a017c10d82d704b61d54380876907f639bc87e8304a1e301fc87183f3158e077405a90c921e20fc41ad836f1c8a017c10d82d704b61d64384873301820fec87ec0df00ca39bc07180e71b9236ac87dc04721f305fc03b50f1a1921bac06680db059a0bc417390dd1c8a39bc70c805f21b2158c86880e321e23aa287bc48908e1438e8718ac6a1e311c475784891b912b1e0ee86eb158e3adc87883ed21eb036c2d650efa1de42fe0808105217d43c65638eb71bfa017405a86eb07e643c416682e705da39bc72d807f21e7434482a8eaea1e30774879506f811241ba563cdfd00ba077405a86eb2192165456380810ac6386404281b921c2040472d90ef07e643c4879c3f1070e39f2878c0850dd606d405a82cd05ce39bc86c80e303823722877c05d07d20fb41ad82cd05e2057472290ed8e82086c12d90eb8e1e1d72563c58f0b2a07743758ea90112438472d8ac714fe0ea470c81b5037200b423a90e981b608041f650e7901e1f6e40487daa1cb1d74060870f0e6d438e85983e8a1bb1bac86e50e185da0a9286fd0551d6d02d605a8e19039a37f473e90cf86d2273e1fc83e8816b072c05a80af0dd602140da81bf037607046f08dc9007a025439387050ed6072c05d80af139e0fb41f983fb060a39ba05cc0bb0172430e10d825a939f072c37580cd01b6437c38dc5ad1d6d066e375871b07d20fcc3f590c5219e033406b80db059a0bc417382ed1c8a39bc72d805f043601fc86180af060a1da4380875f0536437c75b85a921c238640d1819b0402273a870c6eb040206d286fc6eb03aa07446fe8e1921bb043c0dc50c387e61bac8688eaf20aa3adc86490d901c6039c6e48dab2186028c86dc1f900ed436618290d7818243563b490d3900a1cba868c6eb01d60c143b487010e5e030425184a5218d433e38d90cd83ba0fc2865c04f0145432637584b1095a431e75084bf1d51431606880d307e11fae06280c707e11c6e38d869b0d260e3c37147158e2a1faa861c6ed0d461a4c025804d0bed42de0768076a11b1aec37d87c3a06e1b5a38dd0b70a721bb437586a30d260f142f88ab9211a2adc33d84cd08da2ab455d8ab51d521aec22d86fb154e202c26f871b155e1f0c2c785b2a11b3ae4351869b0c422acc8468612a1831a8c34d82690c2542fe85d8e18a16f42cc85b50bd848e420a85dc6eb217302140dc50b79d6637f43758aab0a5214ac75b8ea103d642d626285aca0771aec81d50b386d239f21f5c6a30d36184a1f4c3eb01ae0fa2858c2f50cca03641f650af8dda0f8c194877b8cfa1a0c25e86648e331c643bd50ad8d620e7c37150ab876e2742854c50d214f1ecc36d87178e2e2002852d093213f427c40550a38d761bf2850c7f90ee320243b8509d8d6e427284fc71b0fee1b6a1c5c6d10d620e2c371509d86720d4a84dca9b07622a1284cc6b10dc5425e3f985b48dc31ac437050958d761b6a110c2210061424e36386fc8eef20343bb47f38f5e20243e247b782ae0d823d8c7f30d211de63fe87b08e8b1c5c3a247138e261de41b047ad8f5a0cb640687b686330cb418c80dc8bbf00ac01685dea123055c299508f8d461a54823508d8c4209a455942a385d60a8a845c5b309db1fec3fe87c689cb139406484eca1131acc2f886f30a39421e278850aa10b005c0168432897f022425f841108e9420e35b839106a14206184907f8eaa41f64028768a0f7032406c820aa0f301a4225507780c603d40c38076a0eb1e4c839c7e50e7d088e06780d50061088611082230d5d41c603484bf089541be2608474a0c3018c07e9060a0db03d40ed817f041141ae26480dca0d3160424d46e78d9e1b9a833c4a309ad0536016840d081e05341a686ae8b6f163c2db506581ea076c0bf820aa0c703d40319061832601da82fc56120aa416a109c581093d083610980c504191ba635886e8a0bb1e3440287a48b8b171437a505b9b42158c6d350598d6e091c2fc45bb83be082c2dd86f488db0224205846c8b4f12e40348409089916962d380d90b49415e25c84eaa0ab077c829c5c1097616a2828c06309721132827c06301f201da236c487096e11b2826c4b90895412e128823d00614126360854d0db5411e2c486f4a08b1b642f390438ff21f3e40487cea08318dc2c086f4a07f116c2b5503d8b9e1a4281dc6d920731bec81bc7f7206b203440550338d7e151436d4d39a066346c29e8d38a06715042a38d14a0631b0436d500989fa13fc0184fffa0123ffc3038fb6a05f0894175826c8acf163427a8566a05b31442a08c54a0572e2c814c541171d) (ReplayFast.packedGroup 6 0x17c88f80d70396078c702807d01821ccc38487591cda17fc12e821504360aa4723511f9592020c3f08e33016a45648ad8e4722ba034c06d914b223e450a8a5c21b22a20b7c02f86eb21ba38148af825d0bf6181c73184bf2296399406086250e621c143cc913d1cd6158c23384010899457e86e8e0522a20b7c02f87590e121ccc06081d1227a39aa8aec7e11c6602d4564915b1c8e086c041915922a20b7c02f86eb0d4e1a8c34d83ed07e20e1c1ad8ac701de0de412d80dd21ba1d6470287090e6603040e88e6b098a130430d8e631cca181c3128c3d0346354a8adc0830d4e1a6c17682a5057e0fb41f882a9070e006401080ef06f243e4141515980fa01fc7028e4721760bb48abc02b0551450e8a882df00be030439987090eb245541ad83f105da391c10d9142a2ab017c12d90c3042a391c17682a8a1d30d6c874511f8382447a8a9c2010b51452e37590dd1c0a07442d68e6aa28709742ff8e6c95932b24874c3e907f23972564c7e1016a1a8c34d81dd0c26450c7338e3322024384723821b05be017c1ad825b0eb21c2439987570e0a1e646db807b22a21bac353869b21d2030406f80e11b2e41548a58e6b06f237ac1c6838704fe084470f8e6d0b8e0ad42ff8e690a522b228a8c6eb095e12cc8a7ce65097e398a8a5d0dd1c0a019488090e11c8e36dc03d86eb20aa03f473584b5018203846cb817f2292452c1f1914d81ba00940b2514ba1ba1bbc83681c920ef012483b5149896a12dc25c8e651cc6451631284070ac6119a874c6eb21d2437470281d120aa39aa8a1ce3322024384723821b05be017c1ad825b0eb21c243998db700f6039425480c1039643a486e8e0503a2450c73550dd810a43728a1c05f00f612a416f87590e121ccc07280c103961d5c3828799227a13042628e651cc6189423d840708c544f637585aca1d3072c6f5911f03aa40f48748e6a8fc302d417887e1220244f48a281cb07da0fc41c3836f04d239741f981cb015e0b6c03f80670dd636e41589143060a1da43b587010e0a1d7c393914920aa03f489680dd207a06fc25b81bb012a001401e829d0c4a376a8a4c6ed0cfe2ba48a3c66d0cd63ab2574cadd15d22b828a2c0b5227a1f8488090e105e2019c0ee89cf07da0fc41b782691cba36e41f986eb0562450425084a9096a450c06e80fd040e16a4755514390ce2184323885e95d3191c574514180fe0ac40718008a27f12fc74e513d8fc2440487082f11c920d9c866513b820204144b68e02a273383425f8e0ea26f01b40018158a25f03ac254912e86170c2c060510d811212dc06e47e1a21a09c40ee87e0a26344c40604c839916321c3238c82a26b1cf4899c7f50e6544c639a9119a0e605623f0c2f101de4434041910b00ce02d41f683f101ba0fcc1b781c122320aac3f0512f818219b4185c7370616449e387876e8fc3128437686eb224e02bc05d911d223e0c143b487010fc244b482a84c5098219fc89781cd1bee37d433686251886068c6ac512f9c22383c706866d0c4a193c2fe8e16a25b44ac70a81d51bc544ae0e681d11bf1449e8938e5ca253001c2215127a24612840049127097209cc890512781ce1bb4375827304d2363c6cf91210cfa36a425b905f0cd617f46aa400985aa1bac18290d90ed2002402e80610e0237a46f9875f097e0a74892c6251be9448e03e807f1c05448607580e71b45446610e805101061bb435386a50d461a4c053911b06a604641298223084a17c2886c2f10106442c03380b50dda1a9c35282c5221a07741f683f107e60d9c1b780ef01ba070488d8119223239246f68e5d1c0e0b6c0e6807d0942020c35286a300ba436407580e71cee366402384b70972029c11184910835447e70281cd1bd5447670181cd1bd1446672e91191c41446e04181c5219544661568e48a22f1e64231511580da0304869d0d30e39444e296815ca22319ac72c510f8fca1d2a886c2f104c64332885c225055144262fd8446a20b0fdc1b383e886430d6c1f99106816b02d48598e6e816b0c8405a86ed05f20b1417689cf1cf942fe168805f0182436439983f30e120fa43ac835b04b50c860ee83208e77430c1f9835b07d10cd637590d121b23abc86490de86430c840b6910503823864886835b221236ac02d80b5058239bc15f8e5b059e0cd4380873b0eaa430c722836f1bfa42fc0e68158866b0c840b6910d220a02d41608e6f221236ac073805b057e396c16782ab0d4e1a6c38e876900da442c182803707e637841f6818905e20de2190d10d06b6441405a82c11cde44246d580e700b60afc72d82cf06420cd41f6820905e207147228de1218600dc3aa87010e3a01b473e816f06d237f20e0c1c12079443619a83e8a217016c0b6817900da00dc6f0510984fe39f2883c30520fe096a882c0b521664402881c8070e91440637682c70596021c17690fe864302d437680c3018a031c1f6832101de0b1c16590ff843e0aa2874c1dd0dd616b487485a4a1fb11dc37584bf091612247508e971d5e100c8718eb721e713042d650ef900a1e32871c4a500c20744060872f0e661c0438487a50f22134c2c68440a18b201c39850b383ba0b9c1fd83ec816b02d473e503d8dd62b4604281b4958f1a9c34d806500ce0de486240b5816a273e0ee896f87f20fb24b6c1e3217502d64e780c7019a)) (q (ReplayFast.packedGroup 6 0xbb415282a907e208cc1b4828481f3079c04e8e6121ba02d405682d50fc203e44918625222e38044a48e40a22f01fc02f821b0e16420614e87571a9b201c3b04949816a1f84056809d03ce03e449186250dd61a8c34d85630c26354a491c07f03ce398437584bf21ba01947078e3b1d4a074410d84b5217e037c07380e31b4243ec6e04593808e01da07cc07f1cc21bac25f90dd05aa0aac15682b101f219b433582ff0602164c7078e3b1d4a074402f870b096a439232ad1330eb1164e37584af0c4a25242c9805f2102248a2c9c4af0c4a252403f916b0b261c243ac870b1c85164e04186eb0e661f8c060865503a2164c2cc8dff1c22353463a805101e60804051494980fe37147158e411d56020c028805f01e6029c385847709221d5c74a8705080a445a07cce6121ba0b5407c84af0c4a193c3f187090eb2252472090e980be1c2a4a4c6ed0cfa1bac4a48d590e1642062b18e0081f30ac415682ab00fe398437584bf21ba0b546e08e0f1c76389c752805f0e16014425a81d10eae1d6438287090e921ccc3f180c10c9e03ac14980f91d453986262913c81f3020c37584bf21ba383c07984b9014644f40dd8ea503a2069c081911b1bb5027605680f9055e0272321c2ad055601fc8ac82d50dd619b4335918106020a4c6bc8d531cc2190c0798add210203040d18e16a103020c03f91590e621ccc38287090f321d643858e391c76386c203846300a243a2730c07f22b238f474d8e110e1612cc8ba875893a739846ba409da24e03e403f87e122b21a6c351861b03ce437405a80ad05aa1bb404e8e0104361c2c3aa87570e021c143b48761053a18947078add0cfe3844075866d22b5027637680f913a6449c03f87e122b21a6c351861b016a02b4840867f22da461c8a3809ca29718fc6ab409d8106079c86e82d50dd629346ba8d55187e35f404e917f0142192c890847101b6452a8c3c07f0dd63a8c8bb8e3b01d619b410d90bf1aaa068c61f508181f2449c3f091590d361a8c30d81e721ba02d405682d501e62b74840916d230e29348bf8adea30f19ac753516d8c4a0ea461e50818dda19f256fce3b1b421c2c073908093a7449c07c807f0fc21a6c351861b03ce437405680b50dda1bac5678a8715b62b7c8b982990c4a192c33f80f315ba38ec70781a3033e42fc4e980e722fe417a893c1e7015a02d4375916d224e12a425a84b31d36415474e516d80ca037c07380e31b1205fc03b801702c9449e88080f90fc21a6c351861b03ce437405680b522da449a8b9cadb15be18fc574516da2b2079c86e82d50dd641548b582b1156545ae03f8db31b5e37148b9870a81f31f848ac80b5015a0b5407c916b1c62393c6ca84b301ce45b48bc8db4a30b1cbc4028724a2db03e48b6517b80a6029a8b5c08705da0a948b5910081f3019407c808705da0a941549101003203b487c40f98fc21a6c351861b03ce437405a80ad0dda380c8bd80f922fe444433e8a4ca307020c02380a2a303310431f8c3c949b1bac6aa8c3f033e29328bfc06521f245f63778047009207228bdc0b50fc21a6c351861b015a1bb433f8e530cda339a8bcc035225201c412e871d00221c043c6844295bb12dc56e5177895e12cc74c51758e12068c8b747118f2e03043888738a2531d543ae87010e1e1c743ca9128a2db1f848b5808322b21a6c351861b03ce437405a80ad05aa38c47278d950966039c8b680f322ea036c56e8e51080e110c3c687950e021c3c38e875d00e2001412e517583ce4374701912300ca0fc406e835b0976097c72b91738eb207448b8c70922df1ccc060516d8dda19fc8b4516b8106079c17682a507e20afc1b48282a2d3448416a86eb2246380c7278e531b2a12cc3368d55187e068c8b3c0c10e5e1ccc38087090e3a1e44894d12900e1459606084430e66458e3fa8790a2c30bb4724514b83ce43741f683f107e60d6c18687690e021cbc3aa80c104be452a8afc2bf054945763ae87c10f29449e03f91590d361a8c30d82d50dda19fc8a491270e161d543ac87010e121da4399915b0cda3a6c7088eab09660744060515b9aea30fc1498308a24f01fc16a8e3d1c023904254866d03a235d461f80c105261cdc8938308a2b3017c0308e38a29301fc16a86eb229212a43368d751aaa30fc14983090ed21c04397875501821c2c8a5c1a31c0145263758e3d1d361c2c259875d0e1e1e54221840721e63a8a88fc25d219f08541544ac9a19e39ea385c21b04b902b63f080b51592447c06f870b00ca43ec05650f780ca43e2056ce3303ce456c723821b21ba381403280df015a020c16f805f0dd6365c0748e67219e41541418e6b00a243dc382875722aa09741ad85fb0c0e0fc473180db08a143de04191510ec21e648a48add1cca18942b1829d08ca0aac874c477014d2b7604186eb21ed1c2e88f80df015e2b2405a87e11c660b7c02f8deb03ba456c723821b15ba365c0e090e91c0a096c082875b0e161cfc0ac816d02de39746e983f91ad307141044add8fc202d456481dd22b6447c06f8e5d008e38cc723821b0106454416f805f0dda1a8c34d869304fe19f43098e6d1c3e17cc16285ff014e09743ac87090fc635a4733866915ba193c730c293187d35a624884891cc239942f186251ad1450e203852d088d447e5648083016a45443f08e3305be) (q (ReplayFast.packedGroup 6 0x1bb407c873b22e644cc16247e380c61bac25f8ea70e7619ac574910101da164a39dc2ab055a438472847058b8e0842327c0e701c6448456e8d888c87027405a80ad0fc2190c73c8de68c871f8405686030d3602d437586a30fc612fc30d86430dda19f439d46438fc21a6c35186eb016a02b4301864307d20d6c04e864f00ba1f8c25f861b00fe0b5410d90c30eae1c143b0829d0dda19f48cf87eb05fe3a7c3038d748fc71bb4351869b1c7619f430987eb1d4d193e8888dc700ba0fa41ad80b505aa1bac351869b011212fc30d8d4301b60bb423a8e311c9e00b4259860712da320449d825f223a1d6438487330fc60304181864e9a871bac25f808907da03640f58475005e0aa46a18e30a2231bac6fa8de901120bb415483ed005e036423a4643813a1f8432191970c86180c04e87e1016a1bac351869b1b8e12fc30d9111226638c2888c6a70d360fe41bc91610dd612fc04483f101b207ac23a802f0552350e7278e570c0e14b46a14dc7a2663942321c60307f239d43f0809d07f208cc06d80cd07e602d405686eb08ea00b44b68e350d361a8c37584bf0c360a3c37686430cfe133456e9055225a371c2448e9d096a45026e3c28f096645046dc464385aa371c6f986071aea445c32182b11b59371e14782d51ce6381c2598607039a45046ba91170c8636e2244c6eb011212fc2388dbf09123a6a39dc6eb1c76390c25f866b1c7217f46ba46038c060fe439d91752222086c05a862500be020405682d50dda0fa41ad90c30eae1c143b0829d05fa0c0433e8c868e7702d4888862522a6180c8ba84af010202b416a87e12332072c0e6873b05620fe437686a30d3619f4309919f05fe35d42ff8dc70382385a8cfcc8119061904644473b8436017c14e875f0ec21c0438287690eae1cec182519b873a0e341f4519984360abc85f5111816a02b404e8081095e45d430191532332466c88890e12276017c16a87e10dda1a8c34d81dd139e0fe406380db07d20e3410481bb233e07040df8db51ba20ae470e827f0cfa184c72c8d950cd617fc0b789bea33f0204375911d1c06030439887050e9206a42b1919d8b5a395a8cdd0e101be039c0718d951b6a018c0c88592a2234384888919b2239444602f82d52222435a8cdd0e103c642ec0848dd1207a06ec02f82d507f207041f48db506b600f404a87250e4e1c0438287550ed6097c184863d0c822b928ccc60322ea017c05a84af0102027405682d50dda0aac8809199058a09fc72c8d950cd6039c86b81cb038244728ccc09d0fc244ca8a9d175016a027405687e122a6465e8998de8a2a7189473cc6ed0d461a6c33e86131bf61fae33585ff1ae9180e04e8ded0fc2027411980db03ba1a6c353837907d2180c0e681d50dd6381c8a98e7a8c071f8404e823305da033434d86a706f20fa41f981dd0fd645d405a84af010202b416a86eb1c9218948a08db90382381c082860320aa39ec2b1919701ce366402390611cf214a469851978436017c85f80c105560ab43988e210e0a01443a480a3232b06ec0d44603816a1f8404e823305da39243129175095e020405682d50dda19fc73b80eb0cda180a8c9c2ad1b612f365e88bcd0c822f1a8bac7e122ea38d28c8c03700d9463e37581cd03aa38047209153a2a640f28bac0b50fc202b404e91331c6218941fc86ed0d461a6c33e86131c8619ac62183b1190544ce17682338d4e1a6c0ee89cf06f20fc204ec7e10466027207cce3b0c0e3a6204ec09d0fc203e48ba91331c7546364038726a1af435c18451338fc202d437584bf2265462e07580e3231338f456e8db2a30f2b7433f5175816a027407c86eb0bfe45d425f8ea6a2eb02d48b6c6070bfe3a7a301c21b00be1bac6ac8c430c06068c38080c10ed21ccc186870907e61d641f490f186b6430a183c6eb1c02383c30384bf1c1903e60f390dd013a1f8405a80f91c0217fc70b40f9816a03e40f3809d0fc20c1c878516b8dd603ac82a8e3ca1e318948788e411cc244ce71c85fd1c8543c62b190658dd6331a302d17f20c90c1e05a80f903ce4374891809d015a0abc18346038e5e1d7c06081a30541159681a87cc875b3a6c7308eaa860f17fc30186050436017c31282d50dda1bac14e875f0ec21c0438287690eae430c1ad83e907e60c1c3208ae51ab6311c16282430aca0eb41158d710bce1a4487887cc92930ea461240f983ce4374891809d016a02b416a87e10dd638c4701805f0c0e393c25f8e611292394472b84af03a2158c060872f0e621ccc38087050e121da43a487990eb203e4899825b06b60fa41f9830d22b7190431e8d5aa2670aac37586071c9e12fc72884af0dda003400882170352119c2308e1d037618f432380931aba24b46da867f224f03cc87dc051014503e602f84af05aa030439887050f321cbc3808769217e0c24008863d08cd02760f390dd016a02b416a87e10dd6027425f8e6101f208cc7188e571c06394425a89238102252402f81e71cc2395c0e889230182436439983f30e120fa43ac835b04bd252603280df01ce038c6ca90fb1b69248e0f38e611cae158c0e8808100be437415589230182037c07380e31b2a36d48bf918292470aac040805f0e621ccc38287090e921e643ac825f04ba0d6c00680110fd60fc40d48461019a06ec23b8093015236d2119c1e7010e) (ReplayFast.packedGroup 6 0x1a6c86e908304ea0df463e8c810636321e57283d314e5320664083c707a63222640cbd107962dfa63ed083064e3a2c1d88ae38d461a4c13d86ed0be62b8c13a869b153e31f418f8311190e18747168c8095c70c6c1cf832915c22b5c3118ae2a107437419386a70d360ddc841831b15ca44cc53950838d4e1a6c1bb832721062dfc644913387a639c2841c6a70d360ddc1938e7107960f1c5e843278d4e1a6c6238a89063e0c6c1888c4317ce42cc19390dd21060ddc8d150839886311c34986a70d461a6c376827504f60df42f98b67186a0f34745861d187a38b63098617098e1982193cc470d261a8c3768e09079a2d9c703827b071e385c2f98c450c4630d217dc32721660bea193c2fb076a311c34986a70d461bb41938e091c0e09ec6ff85f3186a08bc586908307022f9c458c3cd16cd1dee1378374864f311c353869b21ba1dec1bb8b67064e462c5f34327916622dc3758c25188e1bbc376831506520c9c0ec8c43036a070406e8201185e163c73d84bb0982126c73b84cf18111dee34986a30dda09ec2f98c3507762f9c1cf8391065231145868e2d18850bee1da8c470d261a9c351869b0dda25bc89990dd234a0bec72f877b17ce0f345b3837d070209c45868e1f0be608bc61a477b855645cc72390dd1bd6397c8d2838716ce076489d835d04e238ca17dd1a505f62f9c1c883bf16190bee8d290dd188e1a9c34d86ed05fe310c17d83cd16ce0df413482650ef50bee17e82fb055645cc86e88b5116237bc7259191055a0ac471b8e231b76086c13f81c30542366c6eb8763224205bc3fa872100d9469686e8c470d4e1a6c1ff837717ce468e5b3918b879a39c2899ce071c0a0ed44b78e09116e311c15586eb2266031c06b80db231637fc15682b91c0636bc15382ef0032386405380a30dee38542d491a318860bfc1008be6a3471bb426f867ea3170ed44b78e091c0a44cc45b82ab04e209fc6c780e72316380406d8e091c0a0b4c45a88b1188e380c17b821b23430a843b187610fea201c3ac876b21861c2c1e685fb23370c34333865aa2670b4c1da88b5116e22c462382ab054a380c15691331bfe363c13880e71c02385c10d82a10ec61d843fa88070eb21dac861870b079a17ec2ff830d1c324666333865c92df44744b789cf1c0d25be88e81e3215e25bc72e51978d8a164437e5193a16202728c8c27104ea388c1568e5ea31f3a0c2578e8ca2e702148b9518b843e0a9a8bac1e307e145ce15382a50056035c85d5161842a0a9a8a9c03b00e138b611786231c5944ee14783fd03821c246db82b51c3d44ce140827f1c0a0ab46ff50dd83c243720e1c0850dd6070a890c0850dd600d401b8dbb1bae070e08481c3036d447617a911985ce0272857c1e321ba1a9c34d82f9013a0bd44b783f107da42bc1bc511381de446a405c80d1016428a82dce030c4a383a569d05b1b1d166625084c3097a13242cc90d901d63aac75185631c2116660d185991c292afe3758ae515a62b2c55f852d08b63a62866c6eb0dda41542648e798d0619826b4c2f9013a0bd48668d691cf20be456386a70d360de4145828501ea05fc0258076a2231a8c34d91018c2e1992865c2cf05a238c273cc2f9013a0bd473c81dd07e242be13490af0cb942fe02e8e571c9e44ec0ea91129d3f101c0094e7987d209a48584603896212b43014dc783ce0da41f8496d821225b26bac0c50196432a6b4cd6905ea273a6b5c65d0cca199c250830a9ad30be404e464da232017c39a875b0182193413047098e12464c6da4d438dd6394425f8e4e95d3021c17682a505520aac10a90be95bf0fcc18649d380be430c12f86071c9d26fe060893b8caa430a3f5cde91ba236543f1c16f02b11c3e07380e31b111c2615c82b11c391c063fa87208c9f017c8c846438c4a38ea301ce3b097e38e21fcc05d018244d40ae40ad8dd61c0204ec7e1016a1bac05682d5013a180c3218e3b1bce462c04484bf00ba38e4259864f0fd638c403f83f907d20d6c0ee89cf01b611d4016896d1c02073408280c10e661c2439e815d0e0314b42d68e4087f3190c3f086031c7602d4056809d07f2193e37584bf1c7212cc6f3805d23160b54353869b06f20fa40ee823307e6036c176918f1c62450403f8db301822b743978e3d0e0219b43b4830c8c87027405a80ad05aa1f8437586a70d36017c321837907d208cc06680db05da193c25f8475005a10044b687e31be637a425986070e161d74387879508851f8e89186eb097e0fcc02f82d51c9239cc703821b0966181c0e6825d22821d646dc870915ba1ccc73b873b81d60302327c6430c0639d2321c05f0c86180c04e80b5015a0b543f086ed0d461a6c39d827f0cfa184c3278ea70cd617fc4e782ed1ca2274c56f464f84fe1bac25f916d0c9e45cc880823f15ba451c61f83b3169d193e37584bf22da1fac32782d50fc619ac8c082931cb11f8e8cd805f1afa26fc4e9864b1b2a393c6f4816f1ba245e40ee89cf07f236d40638d688e77190c301809d015a1f8405a86ed0d461a6c33e86130e76389c71687eb0cd617fc1628e1d13a645ca39dc6a30d261bb42f9828723361f8c39d87eb058a24ec335863d1cb20ab48b9493b81122ba415682b91c9e36d472c860701da011c6b580a70bc6122c72647eb81121bac17682a9005e11d406c896e8e77)))) (q (q (ReplayFast.packedGroup 6 0xa9401782ab08ea38ec2b18c771c6a0ff471980e721b1063e02a834f031e05128e2c05b23890f6e1d583da8793035c065821504360f22225c4090895471e2d785a4a38b00e403651c38bf619928e0ce5b057638ba8dfc6651cdd46f602d9114a3770b641678e5e916b016c45a51b981b2035c25584af1d3a3adc8dbc60f0cc946d63128ea4838700d401b8db30386373a301c6eb0c0546ce1708e5aa3630364065805b0dd6389c25f84751c4a10042968440a35f38b472482711c39442606c80d701a2032c3758e83097e11d4740802f080214b4884826ca35b14b460e51ab9c5e09c473e419b80b644dc3e0875d04b60034002819aa26f016c3918741226d46a625a90c88cab195412f51a78dd62efc1e58b5ea34b03041ef87350fca1e0a8d1c2bd1b59464637584ad096237d425f8df2a317397c1ae8deaa2eb0b9c8ba50c5802603048628702a2771cdc14d87678f821d9a87fce1f1c8e021c87f513385d21992897d12f1c310aee10f82baa25f0eac72d511788ea39923c5c7f50f15442e1718e30a1a71e143cb42bd81060af415250a9a30a0302841c73101814206174867aa0fb391c1d58e5e9c5b021c17542bb810e0aec1534d8387fa0dda6bccbc907a635f2643c05b01c2321a644c16f1ba9321e04a806f0e021ca2640c10502b131161d5829a986b078c617c2e707d92f3e03f829a977b0ee4586c3b116192d4632b86a30d361bb430884b90cf52b9637682cb05922b8e17182a895c30ecc1dc8be68efb20243be4ad78f561cb63c2872c92df1f0439542c1810603c416090fa929f42cc70242eb844a0bac154470d8ece004c3e0870c919f37e437b8dfc916b434c03748b18cee1982448c4f30a9642a238bc7170f6513b627685b48ff71aec36c47bb901e1ee640487ba8f5f1ff43fd476b9c1243746f745999bda0c9e86e8e0685f71ee43e58812824720243d7411d85f60c9c4b78123023906d637680dd0cc203cc34141238b32048c86e8def00ba397c37581d9037206d40e0802b005a04240dd8dbb1bae01ec071803d012a1c9c3928807100a1cc43b5875f11220aa406d82cd05de11d41848e8d1d0619b42578e85018241540ea8e88912336ec03d8e5f1c960b3c14e821b043238dc71182711ce10f261548e4a824743742cc86eb0d461a6c37681230792224445a83ff073e0e440ec81b9036a07040158201058e0b2c15482710486036c17786130b5219f445888cf11621bac1e98bbd179e2f045e18bc7179a163c30f902691631bac6238c25188a30bc61a8c3d0b1e187c75a43c98b321a9c34d86ed06fa0ddc132910b04e20e1c16283c882471664353869b0dda0fcc1e4889306fa0ddc132910b15ad04764b78e0902460474449c3f3190222c4623411d85f625bc704812311220c9c70282d30dda22d41ff811d1c06448c4a782c51c0209fc10d8d8f053a039c3af907d06090476193896f1c12048c45a83ff0722047470282fb05d60bbc7008e1900be2b8444988cf87662d42449c2d30dd60f4c1eb86f71126385489790551c21048e08e83271c0a25bc70482d305f61a9c34d835b04ca38041ba805f070e048c1778e191c0a0b4c3758ae107ea32241eb86f71c2a415470888cf225d2b8670c8e050dd61bb462386f71c2a4154708867f129b19b462143c995122b941e58a9e8247017c701912304364204861411d92de382419382fb129a380408e812307fe0e1c1e4494d9c121664885894f129a2a2457283cb153e0e1c1ff494d8dda25324a7ce090dda22444a6c2c504e2381a45acc8117cd22466438a8882470bec193859912de095408e83f307fe0e1c1cf839d02451666376808701060b1c43043c98dd6076c0ef81f71bc638541ae8bd1177a163c5e0412380be0c9c702896f1c120b4c17d86eb02460f244488bd111262ef463e8755100a1da418280df01d60374708859920aa386437b8e148793048c1938e0512de382416982fb0dda0f4c1ae8ae5129a36146f1816300560aa470182c5222e090c70b861f1ae1048e1938e0512de382416982fb0dda2a244598b67188a0d746f1816300560aa470182c5222e090c70b861f18690476700805f064e38144b78e0905a60bec37586ed15c60f246238c25151222dc45a8be7079a2d9c63e8e070eba1d641c0838d0f821fd458689890e1a1d8c14f8e03055200bc10a821f059603bc10481c5014237342398c0902460474707845900250f26571896f15c2019470083271c0a382417d86a70d3632041ba838d0792037c073820922fe363a1e4cc8106b6017c1698d7907960f244a88c7d0eba1d543e088050e6e1da418486671b06253c0604d838942037433080fd1c3212a47084c7d80be31f26bcc05f11a20c143b687f50eb231f6861825b219e380a571c96f03b62b867008e090d4e1a6c6f1837d06ba32045b3496f864e25ba56dc75904b52b5e13882c494e70fdc703432785f642cc19386930d4e1a8c34d86ed18fa3824539831f0636320456b83cb1b062b6c1ba826f04d2385c2f98d790c3a35c256dc6930d461bb413d838f1c2e17cc6c286231ae12b5e1938c7d1c1229cc18d8c8106220c7c353869b15ae09a41ba8ae31c2d2b5e32e919f1c3129ce63e8e09064e1a4c35386a30d361bb457283cb07a62a7c5398329070e2b841ba826f04d2385c2f98adb0c3a2b5a63ec3270d4e) (q (ReplayFast.packedGroup 6 0x12fc23a8e9d0802110a8eac6eb096a12cc0ef8c74a3a712fc75251c99c5a448c0e581df1c123a240ed90e51bde03040828731100e1d24884856323b544260e590e501821ccc3fa87910dd63a0c88484bf06b63a048d2c52d07f145de8bb8ea109563aa20f4ce8903d237ba8d1cadd1d0546460028070a28346ec1698e4aa1ab4354060400183b6000289fd1231c0644e610d8788a1f71bac25684b12271435686a830ca1cb1bac25684b11d06387625f8e8099030c7c1524c7d98fa0b7c1708e3698fb391416e8e8c98eb44fc7524bb98ac639925c2c61308a12a661d38c2a92df1bac7258e510dee158c6ab49498c0e1c2a185c60708850b063128c248003077c00081d90396035c065805b1bc6379c6fc807d058246441858de9055200bc4a48dfd05be25bc3c480e701c2468c6f5496f81b203442fd8607089a37ca4a4c00103b2378c0ef8df90196036406b830b1bd2379c1529191058201f40e5805b0cca19842fd83c90f120b4418f8dea8f13439412e430b8002077c6fc91911bce0b040ec8de300fa072c06c80d700b60b5c1858dfd0cca19842fd825d0eba1f0439b80c10793039c0748deb0cee37da185c0011bce0b5c0ef8df9232207646f186eb061637d42b183358c4a2522185c2c103b2378c03e81cb01b2032c02d86eb097e11c423a8df308ee00b400d84010816181c6f8803b08861e343c78791100a201c3fa87890e061ccc21080130182141c08180e11b9636b46f68189038a051a160c0d70196085410d82a91bd10006353869b02a20c2c8e483c9078a0d741be8001066a2a6407081df06ba25bc082835d05ba036406b80cb00b62d5c1d583df04be096c2fd8215042e199415490ff1c3a396c6da86f7058207bc5c243df83961bac3ae87590f821fd43a0878102ba0f7c2c8859518ee07dc5dc4a9986ba0004082807d05ba072c02d81df12de2a6410b825b0eba1d643e087f50e6e1d043c080c102ba166c1ef496f9cf639ac1fe8c7712de2d5219ac30b23920f241ae81510d4e1a6c1e2837d00020b7402d80e718ea0cd40ef8eb700fa0b743758c7d1cae0eac5af8b6d23a62d9a63ec1cb01b2035c06586eb05520a9401782ab08ea43642578ea4866b016c16e835d01ce31d4000807d03b2072c06b80cb16ae0cd437b84b523490cd619a912f05560a9263ac0d901ae199433085fb0cce1c8e8eb825e80030b740ec81cb01b2035c06591cd18fa1d743aa87590f8220143fa87370e461da43c083df0dee3864330866700023814073830c8003036406b866103b2072c02d86771c2203a425380c1000201c254cc0d716ae0eac87f8a9907fa31dc5c2819f0b1e27d40f88b789533392415d8e20879307648ec8e0906160f240a886a70d360df406b81df23aa472402d8c811ce243ec8a08e8d1532462c07391dc9533036406b86610cca032c37586a30d36185c25f8e830ac62f7c63a831f054a2a641498e4aa2830764704807d079205440e580d700b61bac16f84b52282462c8cf825d0eba1f0439b8795018247840708e831b76158c15e8c7523bf1894725519f8bfe3a2a8a0c2df00b6039c060872f0e6620143fa87690eb20c3412e86670c7a17ec8cf50fb83b2382403e83c90396031406b80cb00b607bc1fe918b01ce0b448ee8e8d096a436415582a51c9645041568dbb21f6388a8eec2d101b2035c33286610bf6199c12e91d7a0fe0c328e4c15103b2035c8e481df23ae08cc70451d781ae05448e491d50616036406586a70d3647641be8c8123ba0b4416b82df23ae462a8eec3c9020a016c8ef825d0eba1f043ca91e11d06158c8ee51e181b2032c37584bf08ea3a04200852d0962111a8efc0d901ae03442fd86651d1a181c2288e80a3bb01f40e5874d23b70ef40d447f190121fc43484c818792041403e81cb00b61bac8ed825b0eba1f0439b8741190205740b8852d1d0e3a0425f8e83095a158c0608bbf01d2164474285c71771476e06c80d701960b4416b82df1cbe475e7258e8d23ae0a928ecc15101ae08ca8ebc31f0cc147561198e88a3930c2c0a886a70d360f141be91c8a3a7072c06c80d70dd6474c12f875d0f821cdc060845d0c963a9475b84bf2221474e06c80d70bf6191c3328eb692df01f416e80d70196016c1d5819f1cae0aa415282bd042a0aac6e2825b01c200d404a896f0eb9474610d83ab239f0aac14d51cd83be38528e4c35d234d2b6e3fa8adaa34f2d5c1e58b9a861705440ec80d901ae032c37586a70d36380411981df06fa38dc720830b131a158c71d84bf08ea38e4017852d055238c41d58b5d079a30724c6c6eb234e0f1c1e68c2a8617077c720860301ae05441198e370d4e1a6c1be81d91c0201f40e580d90196016c375898d1c8a198433391c91c620aa4152802f055611d471d856318ee0c8c71980e705a60c2a63bc6eb16ee31dc1e98bdea393077c72080d702a208cc71b81d91c021bac1d591c917da2f7c2ca8bdca393035c0a882331c6e0b6406c898d1c8a198433381df1c82180c0f791c91c66472e1fe8e34a3930764700807d03960314065805b01ce0c2c15582b1055a36cc87d8e1a931b077c72080d702a208cc71b86a70d360df40ec8e010dee472471883ab16da2fb40f9898d02ae30728e4c1df1c82035c0a882331c6e1bdc170860303b2380403e81cb01b2032c02d86eb0552) (ReplayFast.packedGroup 6 0x392c74682db01821cc440387991b7a45147414dbd83b2000471691230f56072c02d83d907a23a3472582db0182036406586eb1aeb11d48ea840b1cfd0f663d583d1001207640008e2d2246072c02d91b301821cc43998735100e1fd43f287490ec21e443df91f903b6077c46783d91aea069c8fd800d0206041414d8dcb055609bc8898de5056a36b26bac1df03b6000471681d901b2032c02d86eb225e0eac8e48de91cae3944296847508021102467d1230dd635d461581ad020a233a6bad12f075637a472b86f70a5a16821ecc1bb03b2000471691230f56072c02d83d1236603048fc81df03b60f6439987f50f221cc440387610e9200240cf91fb1aea36f41378df1239e0aac14d91b1043237928e7c0d9018a032c37786eb0dda028c054801b00a611d424a4df19be237248648dac9b7b022c0de8df11bc243246e54d75839600040ec8e2d224600243d583d12366016c06091f903b6077c8fd91e707b21ccc3fa87910e62201c3b080d901961bbc37586ed04de48048f691cf23de46c41558d751b7a47ac24d51b183b20004716912305360a7c10c8e2f1c5618948d85201806a07640008e2d22461eac0e5805b07a246cc8ffc0c123fb1cbc402871d00e147ee72d8de92192395a8fcc3d103b2036406586eb23c211d48ea840b1c1547de23b8470a3eb05bc03751f388ee134a8f8c16f02b5473e6f48dad1bca35d410c91cea3df036406280cb0dd611c40528dc10ac637128f6c0011c5a0f448d987ab03b2448c0e58057009e479c6de51eb881611d28f3c05b2359475e02d803300e137c66fc8ddf1b8a04140de81a687b30f446f891e103b2000471691230f56072c02d91b301821cc440387610e92475c1d591e707b2076c0ef8df91d4a041431281a723d30f0c14f51e787561bac0ed91e50dee37f4754852d0ac6305a8f2c6eb185630742b191e38a5a37d28f0c0011c5a07648eec11d20b638628edcdc11b92158c8ecc62508cd475e6f881d9000238b489187ab0396016c1e891b301821cd43f287bf1cb6380c72891c98396076c0ef8de91cae14b437b85630b4146ce16c91b29be31eac1e881d9000238b489181cb01b2032c02d86eb08e2121c6f88e5b1c9a0b848d6d1d5018137c63d583d103b2000471691230396016c16c80c12392475474b8e0b0dee0eac0ed91ad1be1475639788050e3a016c8a951c983b2000471691230f56072c02d82d901821cbc402871d03be46568a98e948f570f4425984b107b3077c75b43d18012036406b86610cee0f4425884a503be3aaa1e8d1950012036406b86610cee199c33285fb03b2000471691230396032c02d86eb0f5647241e88445088614b4200840708ea076c6fa43d1a246072c06c80cb0dd61e443c987f50fca1ccc39f80c105b2380c72981db09aa37a423b81050a5a11c40ae8e5107b20f442b18c2aa393016c06580d90396000471681d92246035c33285fb232a1eac00486610cee199c0ef8e571d560b6426c80c10b5e1ce4869805b0dd6110c20385a523ad1eae37587a90f561fd43c287910e72110c0608401080e0b648dfc4751ca14656004800103b2465470491051c0d465600480d901ae198433b86670cca17ec0ec80011c5a448c0e580cb00b61bac8a881dd1d0a076c6f781050a5a11143c6878f0f26201440387e50f4a1d2439f84d509b2056c23b85af02da11c47388e8307fa158c8ca820ca2a3077c0ee8e88a22f441473d40098012445c0ee8e5ea22f000400480d901ae445c8a88e6f236e398c25881df1cd5445e0008e2d0012391c16c81d91c0a0eac89181cb01b2035c02d86eb01821cc440387490ec2445c73184bf1cca46dc73791af8c4a0a8414f800d0786069a8d5c2d90756003c00881ad08be0a8288bc1d9000238b489180091c8e0b640e5805b01821ccc3fa879101b2032c3758e6d2356110c2008407222d46ae06c80d70bf617f48df50c98a5a1bdc60e400983b2000471691230396036406b86ed0012199433085fb0c1e199c34184cd21920b4c0ed81df235644240ec80011c5a448c16981cb00b6030439888070e9203647068e9d1c9e37cc1d58105035a435c2b182b109123a628d5c6ed0d0613340008e2d03b203648d78e0d1d3a393c25683ab1d32122456e91aaa35f1bb434180011c5a076425884ab239a395c75283ab15ba37148d5c2c722cf0ac453c510980b6459a864c1df0012000406c80d70cca183c2fd81d91c5a448c0e5805b03b607746f791411d023a2429684b10e221112004c1d9000238b489181cb00b61f848a0800903be38247468e4b1d12076c8d58def018204143989109100e158c3a483a9035900268e480011c5a1f848a090c9001246ae25791d48013077c00087e11c5a45048e490c903b2448c0e5805b01821cbc402876900121bdc72b8e7b04e24764715400983b2000471691230fc245040e5805b01821cd43f2878303b647241ee80091bd20eac6f1400983b2000471691230fc245040e5805b01821cd43f2878323920f7439788050ed21c740ed90c90dda002472491af04e200e4162830500da1c240b791131ba100260ec80011c5a448c0e583ab023a0a4c00450c983b2000471691230396016c72d81df1d6e4324060872f100a1da48d591d9855a0c128e4c05b03b200043f08e2d22820fd48e451d781b2032c02d86eb1d4a))) (q (ReplayFast.packedGroup 6 0x1c8c74482f51d3f371c73d49bf9d5601f42518e9f1cae0b5c4df4e9f9d56128c03e8087054a2ba418d8e6a8e4701f400086ed0756395c04382eb05de0a9490182a91c823a9410a821f05ba38ac01c87231d5612f4903472380b603a42518789018217ec3988665100e131c3818e9f1d391c1e032800100b61bac2b190e30e0e1eac17a83f107da0d6c1b783f3241212f490786610cca12fc33386770bf638ec73280e705a21c8a904c06521c61c1c3d582f50002158c37786eb0dda47f404484c308e211d406e840b01de127a383c06521c6158c0d2819f034601f4000805b0dd610f425892092416133425e920f23463a0c0708035011211c423a84770802025c39487270fea201c383873100260a54060520f897a1a8c34d82f507e219941b78616a417158c03290e30dde1bac37691fd0112130c238847508ee1004205849f0116482c16682f51d66468a905c6ed0ac647f404486eb098611c437784750816127c0328001241547f674182f523f9482603280010dd6482425e90651ca2392c044847105ea1984906c4e101b9482603280010dde1bac37692090112130c238920308ea392c20582f5093e482e07780dca413394474182ed23fb371c73a50e38ac6068c03e80010dda0eac87183d1010e0bac17782a50552085410f92031d3247f425c92078cc2037433b920581e60b2a901c08705de0aa401786eb098611d28fec05b1d323a8c71d84c701d2129c16e91fb8cca47862fd8788a1c70eac2b1819f034601f4000805b0dd610f425883c9099a03f425e90651ca21c34044847101c200d406e8477012e0b3485443c98962158c03e80010dde1bac37681e90112130c238847508ee00bc200840b093e0f240778eb301ba0bbc72941e980b63944751808705d60bbc07481e8a0cb12f4351869b010e0bac17791009d6701f46dec0e921c50f2616682d301ba0aa40788e4683d30aa471d821f05ba389c004c0c1007247f2000c0d701b2076400480e701c203a40008e051b5e384456e88b123c1000600480e901c2039c00080d901ae1bac0ee81df03d212241e491b923f636f47448ea51d6e0eac1604dbda3f60f2400480e101d203640f4848903ba1bac8328c2518563acc37b8dbc9d670f2437590651856035c06c80010012039c07481e92372076c6fe8eaf182e14a42c88eb30b8e307a832c1dd01ae0364000800901ce03a40f491b923f60eac74680e109123a0c31283c920c947ee06b80d90002002407380e903d246e41e481df03ba38b43758e4b1cae396c8f7c6f7199946e633091b71cc619dc74d43c983d2077c06b80d90002002407380e101d20f248f381dd0f5612248dc8ea50dee38b41e883ab180546e60f481df01ae0364000800901ce038407483c923ce38b41e881dd0f560eac5dcc62517f90f2633091b717723a6a0f4c1df03ba076c00480e901c2000471686eb079207a48a291fb0756309460b8c2b2402189437b91b923de37e2900ceb70a5a37f28fdc6eb1d1237bc7468e851b7614b456e8dbd1a6145163758e4b1bd2395c72d852d0dee34d20f4c3c903be076c0ee800901d2038407380011c5a1c348a291a3075647bc8dc856303d239aa8f7d1e5219247b66e28add1d5547966e48add1d5d46e67548ea50dee47920f4c0011c5a002407080e903be1c340ee91a30756076c8a28105079202c40ec9123080e158c75b862503d209bc71551a39d123a146dd8563234545168f58dad15ba37da386ce571b6a394c2b18add1ca10f260ef81db03ba002407480e7000238b406c80d70dd619841e483d90e1a46e433b907d228a39aa8dcc6eb1d0a3aac1d591458a5a305a386c0011c5a002407380e901b2035c33083d903be07740708bb91d0a0eac3864bb98cee36dc7358add17711c360ed800901b2035c33083c903be03a4755852d17e50f6672386771ca507a602d803904321c3415040098002076406c80d70dd607a40048e0d097e46dc8f0400983d200240ec80011c5a448c0e580d901ae016c8dc81db03ba077c8d8914501821cc440387490ec21e648fd91b723da06a48f783d8a3db1bac8fd84bf240647e490091eca3f337f48fc8e8ca40737a4900c105076e06b28fdcdf31c9e3a048fcc105075606b28f7c1a9035604141d58deea3db37bc6fa91ab23b147268828e488e731ce406051b983d200240ec80011c5a448c0e580d901ae016c37581db03ba077c3d591b107a245141d580c10e621cd440387e50e921d843c191b9239212fc8f391eb23da04140d351ed875647a475286f7077a0f728f4c3ab0c4a47a28f5cdf90ac637d28f3ceb70ac6431a8e4c2751ce546e60ec80011c5a448c06b80d903d207748d881cb00b600240ef914501821cbc40287a501961bac33091b70cce19dc74e8e9b0ac613548fb8e98a36346c416c82db1d0246dc74651b19c5a392c72791b7236545463fa87069be346cc6f8514581b2035c375914523523a748dc91d2a28b19848db86771d3a129c74d50c78dd6431a3d5c6eb1d023a2425f85631d050f466a185631cad07a60ec80011c5a448c0e5805b07a21eac0f48e191c0647e416d80c09b7b189474143d9820a37a20f4c1e907b20f440008e2d0dd607748a88e4b1d1a36f46f7852d1d0618942b18d309be3392c16d8e8c83d30f643d583d103b2000471691230396016c0a881e703d2) (q (ReplayFast.packedGroup 6 0x1d7e32d8667055e435a0d0c1a51d5603a4000805b03421984333875f1cae45ec05d81cf22563a241f883ed21660d6c1b783f31cd6390483fc30d20fe430a8bdc6650bf6069475284a301d201f402d917b1d1247f490d8e9d236e390416b9138a437128c02d8407088545ee33285fb094603a403e805b05b203043988733100e1fd43a487610f221d648d58e9f1d3a46dc3858e409d3f016c221475f8cc200043768087054a0aa401080dd064a1a0a0d0c1a51d4a3aac06780c9098e3a74203917b1d12068472b875f1d3e44aa90cd0c30eaa44a490bc8050bf61da46de865c8ebf00041f681a51d4a101c25180e9003a01f402d91fd088617ec32e86670ebe0b3c735921387ee39ea3afc4a301821cbc3988805100e1e943b0875ea3fb3a9425180e900fa016c3c887f50e66030416789bfa16639aa0d0c00107e20d6c1f68eab01d201f402d82eb0552390410a821f1c5600e4038871d100a1bfc00981a1137d45ee0d284c71d3a101c06480cf094603a400e807d00b6073c0da8e5705b2030439787310e66201440387f50f4a1d843c884430bf61974333875f89aa11dc22d847908f60a7c74a8dc50b2f0aac8bd41b580b60bac1548e41043e0b740048e2a834b01f40e881a5059a0ba417982f5036a1eac72f8e37235a3a2a0dac1b5099a069417782f305d20b3406d80cd0ac6074400e807d0dd61d7c25f847115ba11d42008e91242a165c26f92128b2f016c32d85fb23fa38e42cb8e62a3fb016c258917123f9485607380e11b6d47f602d879108853a462b181d100fa016c3868d4301c200d425891fe8ebf0bbc17982e9059a036c02d8e511cca38ec073821b0b2e196475391ad1d32169c748803b00e21c74402875f237f0abc14d51ad81ce12c430091088b2f086c32d85fb04ba1e243ac85970fea312c3b1878105360bfc1ee41b5834a0bd416680db019a158c37581b50f563a0c742847108ea11dc2008eb2836b069417982e9059a036c066856303a201f402d86eb036a47f425f847108ea11dc200840b237e17ec32d8667242a399c74d8e9301ce12c48d6521583a201f402d80e9094e03043978805240b1e9426a51bf83a201f49028e671d36039c8df520583a201f402d80e9094e3acc89c8e38a3fb016c7518e651c7603a4253821b079303043c4872f0bf6201432d87690cce0abc18441b5834a0bbc069856303a20f220d2c56303a201f4000805b034a06d425e86610cca199c33b85fb0e0e438c7418e511cca0fb407382cf07e60c343b6876f0fea1f043ac87370e16030471d84b1236e3a62871c6eb240906d600086ef0dd61bb487191fd011206d2909cc030b1e2fda8fed0e30cc206942b18e8321661bb434150e3834a438c2b181d100fa000425084c709863a6474191fd1d460fc48f580e906b6041429683f9059e483e8598e64a1c7158c0e8807d00021bac37690e30cc2483c044920308ea392c01183ed06321a0a907c0011d063a8c72883ed01d2129c04382eb054a38ec1918ae91cc9438e03e8001019e12842618e831d4639441f680e905d60a9471d8ae9063639920d2c563003a000437581a5099a12f433086650cee17ec38390e3232248160448475004648328c8c001097a198433b870701fa464406e806700d244428c8ce650dda484a871c56303a201f46a1870d07b212c407082d322111c1e04382a9004248120d2c0010dde1bac37681a50112130c0dac47108ea008c0da41a5834a0b64907856303a2007403e805b23d63a8c08280e9094e030439787310e66201440387f50e3a1e943a487610f221d640d387070cc2199433385fb24223a648db8e3b06ba086c13047079d4603a406780c92322438c14d41a58ac6074403e86eb034a1c1c04484c3004611d2907c563003a00043768065241e12f43308677240a48347288e6501fa0374909c0831b820b1c158884aa41b1bac044920d08e148163768087054a0aa406e821f2409483e032801d00021bbc37586ed0e0e0b649078089098611c423a81b581ba102c0da849ea41f158c0e8807d00b63a8c07484a701821cbc39988050fea1e943c88759241e198433286670bf6484474c91b70e1638ea908c4a701d2016c26c858d0889483e03e85631d4603a40e8805b094e030439888070ec21d2439788050f4a1c740328001019e03248c8829b21c6069c0808003241701bc904c16d02c9464602d9190a1c706ec37786ed0556438c05180a900a61252871cea3094e1bbc376849b1b82024c605858f09a51c1e2b181d100fa069490183c98792350a0d2cea3094e07a200ec1a3034a1c1c00e80d305ea1c8c744401d803a3a244e78e7a9b7b199c186401d87561c8c72b8021003a0aa2383c19f034601f402d90e31b7a133438382cd05d20bd417791a31c96439472f80e1006a0ac485480948e0f36f425e80010dd61984383808908e211d4270920780460372383cdbd097a19942fd86610cee438c2b18707034601f47418e6501ce08cc71691b71ca23a6416791bf896244226ded0e300fa1bbc37586ed237e0224261847108ea11dc200840b093e022c90382cd05ea468c6de87aaa40f1bb48df80890dd6130c23886ef08ea102c24f8023000203740dac0f1036946fe87185631d060bd44e78e74a1c7158c37583ab21c6008400e802301a6035415491be8e0f06940d180650e0e) (ReplayFast.packedGroup 6 0x31045a8c6011d71292e04486eb0b2a163c22084d3080211dc2394781803a1e045258e2d244a392a525c01d0f0230748d481d100fa2d4452582cd05da0b8c3d58e371cbe181c528c0e72211292e5a8801d0f0230740d080010e1a292c63e82d505be0fb47198a4d87ee38d2525c6eb01120aa4017847308ee11d425b82a505561a6c25f86a30c3646a40e8807d00b61bb4060872f100a1c943d291a121fa122c15e80a10cfe29442c78a4b149a135c71e86071d35292e31f86412302067c5254c1d816a3a325a8c7810dd6068425f801d2352074403e805b1cb638c472582df183a1c348b88b50983b007472d8e3105be0f440d080890dd6036c238847508ee10047598e9096a31cf400083f106b642fc6f48dc71c911e060d08089003a46a40e8807d00b61bac3c080db059a11d42058b511c5a0b947268e470076039c8ff4b5183420224375878101b611d401782cd16a20b8c1538c1d243f039c0748c33a42a2b747334c1d803a1a6c37581a1097e1a8c30d808908ea102c23891a903a201f402d80c10e5e201438e91d50dee29441d38c47188218f462584df1866163460e4a518dde1bb424f867f014229440cf8c47188218f462551d580b6454c74b4b51803a2d4472d4781834200748d481d100fa016c375870d0f0238b48d980c1241e11b48ea8e4ca41f38b472d86f7074e294e37584bf0dda19ec90e470d8112000406f80e701c203a438682a90042037425b8e67057a370a3c0c01d078a31f434d86eb034212fc351861b011246a40e8807d00b61bb4060872f100a1c943c086f716a20a9415482ab005e11d423984b708ee294c0cf8c47188218f4625867f057a43f48d0c0350131294e23b82ab00b6030439788050e4a1a6c351861b0dda026c87e82bd014219fc528ca5314a218f452750fd9b6636fc82ec60722112d4637b801d0d361bac0d084bf0d46186c1e88e310c0e0e9c6204781811201f400086eb1cb60a9415482ab005e087c2398e2f08ee43f401c80991b9106862b181a12442158c5a88e5103420b3400e8ea92352074403e805b07561bdc3c082e51cca039c06087350fca1e0c56dc3f507b91e0600e85631d521bdc5a88e510756068416680d303a2000471d821b0f020d6c82e478180b60f8456d878096a3068416680c701a6033400e85631d5246a40e8807d0002016c17682eb05c63a0c71d8e650dee039c06087310e6a201c3f287490f062d441f083dd06b60d741f991eb1cea06041048163037604040d34b518342158c17683a71d0506868d0801d0ac63aa48d481d100fa000402d81a11ca20b6c5a8922b1d06483c06087310e661cd440387f50fca1d843ac8783244a487a907c0e7241d48ae72883ab0dee22fc45e922781fa03725a8c01d0ac63aa40d08e5105b646848d481d100fa016c25c92270182039c73290b31d060eac37b8b51243948a61fe8e7496a312e474c8b511d4e17f46205227803a158c75481a11ca20b6c8d080010e661fd43ac92271d060fc41ad920d244a38ea913c7370f821f9c75482db23520eac37b84b91d323aa490e86670ca6488e2fe8ea6a43b311c351869b189618f48fec6111881068600e85631d5246a40e8807d23fa068490e51fd81ce038473282bd1b81468600e85632352074403e800100b63a8c07491fd059a030439a87e50f06488c72891a12443447474151a181a6158c7518ea90dda0eac37b91a105ca48828d0c56323423aa2911cea31d521bb417682e31d0619fc73286f70cda0e9c62551fd8ac63a8c074801d1d5246a40e8807d0002016c8fe921d1ca20b6c06087310e661cd440387f50fca1d843ac8783243e019c9118e83244b42cc3f052239d463aa437683ab0dee22fc06e80fb244319fc732866d1895487e16d80011c76487c74183f106b6483290fce3b04360b6c0e8807d07561bdc14d83bb07b9487602d808705d60aa471d8021005e085416f87890bf6113407c51fd8ac63a8c074801d1d5246a40e8807d0002016c265843d0342394416d80c10e661fd43ac91fd0f560fc41ad920d1c760d9c73a520d80b6430a8fec5631d523a8c37683ab0dee19ec62586691d4d46861d581d105b61bdc1f0835b0ac638ec82ec35d23d639d40d2c18102d1068606a80cf003a158c75491a903a201f4000805b05d60aa471d802b042a087c16f8e27018200e43978733100a1fd438e875900da096c0b6835b02c60fc48f5835d1d05007603e800100b61bac00e81a50342022425f84c308e2480c23a8e9d08ee395c200840b1d2a00ec82e8eab15ba37140709195059a0ba41798e6b1c820ac410d829b00e21c043b151958112130c3758475004645ee9068660a0bb01f402d80e9094a417416682f51d12073c8ff505d894a03a433086650cce17ec26a905d1d3d06860d2801d00fa016c75281a1097a45ec16682e905e60bd41778e6b1c823a2472b80e70436073c8fe8e9d232a11748d08c46a32b016c06087890e5e17ec40285a70e3a46528fec4ab0f12180475a517b834212f40d28ea5003a01f4000806b0cc219dc73587071cae45ec0e7912b1d12371c1f8836f051545ee16780e70cca17ec02d83c91d3a46dc720821b0e161e243ac845d0fea1d8c15043c981ce12ac88441a1834a3a9403e805b1d5603a425181a101b60b3417482f305ea0bbc7358e411d12395c10d81cf0791))))) (q (q (q (ReplayFast.packedGroup 6 0x116456d870d1d121e04564912a8f033adc3c082db096601f402d821b1867181c3c4470d95b601f40e783ab0e192b6e07080e923d91c3675b82db0dd612fc74e84b30112016c060872f100a1c943868e6b221222cc7558add096e292c6e248b38dda1334336867f189622b63238c428e1b1bac25f8eb71d3a12cc16d805b01821cbc402871d0e661fd43c887590e1a1cc440387610f4a00041728e8d1d5622b474f85fd1d6922b616d80890dd610040088473054211dc529863f09a91c3675b82db1d3a12cc000805b0d461a6c720861b0436181c13088ad08860d6c1ae80071bf201bc0b6816888b300740d08eb70dd60f7425f8e9d0966022403e8e5705d6390416f86070e1a116474481cf11651c360d08e5707ba039c38682e31cd522ce37584bf22123a721eec01d03423adc03e80010d461a6c75283dd01be039c07080e91cd6371475590b301063a2415e8e570c4a0eac4598adb05ca037425c8e9d0c223ad42fe8c3c95b7039c73580e11b8a0af472b80b11d6e390410d82a10ec61fd43ac8adb0bfe3ad256dc0b100b61c2a4dfce411d6e1a8c34d8e9d0f07186c231c60718790af617182bc87bb068475283dd08c63a223c0ce41222e1f82231c01d0342027400082e724260fb222cc00100b6021c17582ed21c2390415483f107da0aac16f821506b60fcc12d8755100a1da418289be87bb00740d08eb7095e01f402d81cf05c2030439888070e921d841ee8e2d1cae18941d591e9054200340d343dd803a068475b84af00fa073c02d82e101821cc440387611c820f7472b86250756086c15043dd8342390400e8eb7095e01f40e7805b05c2030439a87e50f060f7473584590cce19b47558781018e036c2748477074e2b6c25780c10e62201c3cc863f0c82118c00887888f03021c000805b05521c1c10a84b90f12181c74e445985c2030439788050ed20fd418643dd810e1cc440387030e5e201439281a100fa016c17182bd054a0aa46e282ab042a00d4185d1a1012a11640cec19d0025068600e81a10f020c2c1ee8c3301c203a491291a298671e0400e81a106160f7460e82db011246a40e8807d00b61bac060872f0e661cdc40287f50f821c943d287910fce3a443f08e5f0f5619447428e4d2345292e1588c328ca3292c33683e10ca13a4600e91a900fa07443c081a106160f7460e82db00b6030439987f50f221cbc40287a500020b9474683a91d221bac25f9207188e48ac1f0c08900b61bac8c4863d07c14626044805b0dd64622748ce85220a39da1f0c4d909aa163423b8441080211ca1eec1d100fa0eac1f082e5243e022437583e101b611d420082e505b20a3c25f91a900b61bb40608e910e5e1ccc39a87370dee20143fa87e50f821e943c887830fce47cc1ee921d15ba0b1c54791fd0ca63a7c17f8e62a3fb1bb4623863d0cfa312a1f0c6eb097e0f8407080e923ca1bdc8fe80e90002022403380df01ba12dc37584bf1d3648862fe8eaca3fb1a8c34d91fc87c30b641f08e910dee300a90ec6ed0cfe399c8a38c4aa3e7311c37584bf011246a402d86ed099a19fc625863d0cda398c8c4ce9f088a10042c69119a3e611ca748d1a905b2016c06087330fea1e4439788050f4a1c9437584bf0dda3a847378e91099a292c33f8c4b0cde3ae2748c0890dd647947578e4d856212dc619d1f723410f868d4805b01821cdc3e087e70dd612fc00086ed1d1a0f8437b8c47186618f433d8c4a9867194c333921c87c3000474691a900b6030439a87e50f061ccc3fa87910e5e20143d2871d00ce1bac25f8ea11d5e292c1f0835b221217ec136821d1c5e22f601c807086171e040d0801d117a393418580e701c203a48d182e718650c2e00e81a10f0222f472680890dd6036c23a8401059a46a40e8807d00b6030439987f50f22446400e8c1d00b61eac1858e369c9b022437580db08ea1004166869b097e1a8c30d828f2352074403e805b078a0eac17b8e4d01820384074848923ca1bdc62086072311393634d86a30c36393437b8c41188e18f418b8c4a9c9b1ccc3fa87910d361a8c30d91a900b639147508e4d0b2a110245ec1a1117a3a4407380e101d2468c8598c329d231e0400e88bd0dd6068425f8e91244246a403e81d1183a0b6c02d80c10e661fd43ac8949013a38da910c09d1d013a4600e91a900fa07443c088bd183a0b6c02d80c10e661fd43ac87910e5e20143d2869b0dd6068425f86a30c3600047468e91240e0ea46209221245742cc74052218c0e42cc71b52078dd612fc0008a4b22e33a041f683f71ce53a467488e9aa1c70004526ce37149a0fb2759c35b07e13a3604486eb1d193a4616d800100b638f4742821b0c0e0fc41ad8260917b00740d0878103a201f41d58e910dee311c34d86eb097e1a8c30d8c410c7a312c37680011d6622f433f4eb3896e438a45ec6f7188e1a6c37584bf0d46186c620863d189622f404480010dde1bb4759847108ea037487190fd881603c424f4eb38dee311c34d86eb097e1a8c30d8c410c7a312c37684b70cf53a4674880e101d24792748ce4504360b6434d86eb097e1a8c30d80892352016c060872f0e621ccc40288070fea1c743d287610f220a6c7488e6f23aa0ac42058dc9091611ca748c6eb097e3a8404491a9000239345258eaf1d1b12dc07f920708e9292e02d8a4a9c9b) (ReplayFast.packedGroup 6 0x3040d19169188e19046214eb38002016c73280f922912ee639987f50f221cbc40287a50dd6486c3038e330b4a19b48f64a4d816600742608a4d17723a0c8828e7497733acc059801d099230745dc819c9d670ea40ce4a4d816600740ce84c101b600047598a4d1d060fb41fb8e74949b0074264869b098a1a8c30d80b3183a036c0008625187a181c5264eb3816600742648c1d033a0b6c26084a101b601f4000805b0346030439987f50f221d64871821b0c0e486c1308eb31d05067600e84c9016606748e48e2d0fc2392a8e4c01d099212ec376819d0cfe02cc60e84c509420664351869b0c36302c18581a322d2181c4598e32a2d3460461f430b86160b5616a82df1c65302e02d806b1c8e38c43039168833b02cc0ce8e2d2392392a0cec0b3003a132460e84c1098a12ec06d80cf00021a8c34d861b033a302c3d391e5057a42cc72551e5816642cc6dd47a78dde1bb4045847b09361e9a605ce5101f23a0c152918107da0c8c61f47a79812302c3238c06833b02cc00e84a101b601f400081a3033e1e9c14f819d057a392c1f683f71c910676059801d0992307426084a11b6a06746d947a7816600742648c1d098212847288e3b033b0b7c0ce429f806a11ec04b8727100e1e9c8af40b3803a0004375829f01d202cc82a858b07591e0e25d84c51d3502ce00e829f01c203a491a808301ce48cc91883ab01be0004351869b087a02cc91b82a10f06479430d8add1c7a181c5fd523780ce0b9406e40b3803a130405952358dd641546e14783887a1bac15090551d463abc3128782a4671bac82a8e66a4631bac82a92219b860af472952139cb60af46e442a18d461a6c90940b3853e03a407080e70166007402d84bb238e3a8c7338dc3080e0af472982a1100e1e3c910844285431d243b082a08f0710f4351869b0f0638f2749c2f31cf105ee04486eb098211d42058401005a008c82a82d900fa000402d8e3d1d26086c01d80710e3a201437f87550026430c081810506b637746fb816302f639da14fc6eb003a0004879829ea45f022437584750816008c23886ed05ca3a3406e80f104250a7e00e80010dd60a7c25085aca45b0bcc8db4db18d461a6c17486651cc2185a14fcdb105b2073c00e807d0002016c37580c10e62201c3a48761053e48b415090b51d3148b614f801d00021bac915d21f0b59489637580010b5216bc17990cd05ca0be48dc86610cce1362911c05b23c147ee02d91faa43f13142648ea0a43b0f0c14d429f9b620b6403e81cf00b6030439888070e921d8414f82a100fa073c02d80c10e661fd43c8872f100a1c748d792231d3d46be02d800700e144e607c913885430eac16c81cf00fa46ba14fcdb107560074376921d05420a7c75484c905e619848c88682854336c416c807d039e016c06087330fea1d641508e3b0e161804753521d9b620b6403e81cf00b6030439788050f4a0eac00e80010dd64874172829f1d52132433091910b52199c75191ed8b5e136214fcdb105b201f40e7805b01821cc440387610e5e20143d2871d0756007400086eb23da457c23b845b08f6475c45b829f0b5a0aac06484c9014e372290ec43d003a1a8c34d82a11d521324909c2e922010a866d882d900fa073c02d80c10e62201c3b0872f100a1e941d5801d23da0004375915f08b60a842d6821b099239128f6c0010dd616b48e3c4bb09923aba8afc6eb238e134a6d8c01d22be36c28d1c6eb08a6350c25290551ca5457e375800121e536c600e800107ba468c8af82e1039e007403e800100b61bac06087330fea1e446d88e2d1ca247b487ad0f5240f000489e50f59c5a12ec729921b0bfa39626d8d15f05c2073c00e91e9033a36c400e81cf00fa43d28f9c0010dd642d471c50f585c2016c06080010dd643d48f94e25810e1ccc3fa87590e5e20143b4871d05c2000402d8e63240e0aac153802b042a087c12d8e2506b60d748e28df302da058a903c2e10dd60c2433691fda0aa3a6a8f9c08700021bac15282a90556085410f90b50e5e20143b4874f05c2398c712803904620ee41824db185c2073c185c07d00b6030400086eb061643d445ec0870e5e201438e805b0552087c45e8e1a8617021c02d80010dd6181c2d680db055208543c4419d810e01f402d80c1003a000417182bb057a0a9415482ab042a06747308e990e62201c381872f100a1c9403e805b1c4a36fc01c830a833b01f402d80c10e62201c381872f100a1c946d88039186638ec6d98407033930ce02d8c329b631cc440387030e5e2014392807d00b6389c6d88407006a06760ce8094a3d30b8403e81cf00b6030439987f50f2200043758e511c6247a48f6d0b51c9d47a600086eb0c0e486c8298e52a2bf00741ee800122be468e7309176a2bf396c04382eb078a31f40e7807d00b6030439788050e3a447e043800100b61bac0388035007216b46e48e2f01b6457a88bc7330fea1d6439788050e3a396c04382eb1c8a0f1463e800100b647041718217238a0aa412d816d004200ac1ad835d02c637f2748ce4d1d32393c25190651d35393621e84ab094a39448328ea295b70b4c16e8e3295931bb417786610e0e1a0a3c0c05b1c72393c04382ef223d0f76375800107b907a621e8e5120ca07a222cc6eb07bb13242d641a186ba0fe200ec6eb003a06841ee84bf1d3a)) (q (ReplayFast.packedGroup 6 0x1e4422181e98c023ab2011c02303d2128490341e983d238dc01180010dd616b400e807d098a13242608e81183a3a0c3038407243648d48d0c78f1b63201c3cc41e9804600040f484a1094a12a42518db1218d07a601180010dd607a42d6515f810e0b8c06e505d811211c2222c05b088910fe1d588a883d3073c011801d00fa016c26284c9098231f4060872f0e62201440387a50f3207a471c8e3b1c8a101c8d0915e83d301f40e7805b01821cc440387990ec21cbc402871d0d36132435184c50c36130406a801d087e3a640f48e8fa35e118221fc07d039e016c0608731100e1d2439788050e3a007400086eb087e0eac0d68c230202000c082860700de48246fe443f80fa073c02d80c120ba445a011c01d00fa016c3758023087e47847478e891c6e3a040e88069097e3a0c91c8c7d183a030439888070f3246ac91a523980020ba43308665064a17ec72582d72475478637584a7094631d2747c43f00460074000923d18fa3a3c92051d181f60372747c07d039e016c74780c0a357100400891e108993a3e37584bf0e62201c3cc87490e5e201438e81cf003a01f402d91d123560eac61581ab035a06ec001806f02da3a3c8ec92389d1f00047478e7ca3571bac25f8731100e1e6400e807d222e47bc8d54e8f81f63a3a920c6eb0d461a6c74e8ea10c361bdc6ab8c2b1ab624ac31e83ab1aba393c91fc2e3064948f600e80010dd60a8417486610cca01a42fd8325247a1e5c718523d839e01f416e923b80b6030439788050e3a01c40028788864b021c152832501b910fe011801d00fa016c37584a1087e3a2474081d1097e131c7418c7d183a030439888070e921e6491a800f035a0edc0d45235a3b21184725847b057a36ea21fc4a10046007403e805b039e10fc63e80c1246a38fa91cc6f71d4946ae7528e5708c20af423d8dc49d2f1cc440387610e92073c03e90c7222e46ac74b4a998dee2a6291ac6eb097e1cc44038799003a474474b91ef039e128406d80cf003a01f491a4e978e62201c3cc8749039e128406480cf003a01f4863911708c20eac23b847908f606ac74b8dc90376014c0525235836a3a948ec8e56a3a31cbc402871d235d3a3e1fe82089c7f036c067801d0dd61a8c34d8e9d1d42186c37b8c2b1ab6355c1d5863d1c9e32046ae443f839e128406d80cf00fa130c2638e991c720b74060872f0e62201440387250e921d843cc81e908c2001c8d58e4f057a0a946df82ab013107a616e80c9019e01f423b847908f63a3c6df82bd00a6393c8e880a68047007403e805b0dd61a8c34d843d094a07a41508c7d0c36008c7448e37183a074430380c11aae354c39787330c7e20143fa87a50f2213642c88444804710f40f482a118fa129400e807d0332000402d86eb0d4e1a6c0e780c10e621ccc39a88070fea1f943a487910f7e111407d843f011211d4011802d01ba0b8c467816b02ca06041ba443f8e661fd43c88731100e1e6434d843d0d46186c252801d00fa10fc74f8e3f01f2181c23091a1a3b211ec88cce31057a36ca71fc01d0dd6445c3cbc3ab17e910fe3758407087e3a94754872d8dee355a222c43d0882111420084071d6603e475441e9894a10f400e807d00b61bac351869b03d23a2471b81d10e5a307463e861b0c0e03046ab8d530e5e1ccc31f88050fea1e943c884d90b221112396c4a5003a01f402d84c31d06101c396921b0c023a2a396c78f0f22201c3fa87990e661184060847b05ae1c8e6dd82bd1c9507a6252843d099a01f4000805b039e07a463e84cb01821cbc39988050fea1c743d287910e461e5c396816d02f201bc00380371d3e37843038dce8e5b035406786eb02ca1cb401685af22311e5e03e81cf00b6030439a87e50f7e1cc4403874901b6033c00e8199119e48040da82a90a5a08546198de68e471ccc3fa87910e62201c3a4872f100a1e9438e81cf0192033c252801d00fa000402d86eb08821004003800f08e601bc0d4847702da06ec26985af041507a60e780db01aa033c252807d0002016c0f4872301820b6416e8e411c6214b429382a91bce38fc015818302c91c8e0f484c3039e036c06a84a5003a000402d86eb0e5e1cc43998805100e1fd438e87a50e921e440598e9f0bf6197433384d9033a16bc396816d00de000c5fa8ccd0b221c8a396c0c901aa1a9c34d816904220ff41ba41e98986073c06d80cf094a01f402d8dfb01820b6416e81e91c62101c15e82a5088236cc155879708f61cb48d04dfb80b61cc439988070fea1d243c880b3088106760ce86011c8214b46f3419d9d6a14b46fd40b3839e007403e800f080e06b41d581e8803b0074059819d01ce03a48a490b3246547b63759054a3cb030489a815aa3931bb473cc2f51cf1067600e86eb000206742d651498dd64522880c6a30d360b3488051718802101c7598ea2a2934154742510586de0fc2871c6eb20aa42cc7424eb38dd62b1e0448474949b2b1c06e419d8166007426284c9033a3a0404e800101b602cc00e84c522e20676059801d099212ec0ce8e85013a000406d80b3003a12ec0ce8e8507da0fdc73b419d816600742648c1d098212ec376819d149a19fc75987e11d06397c312866d0752310a759c01d099212ec3768a4d0cfe02cc60e819d05b6130426284a100fa066402d86a30d36186c75986251772) (q (ReplayFast.packedGroup 6 0xb04917ce6118e543d633b84a105ca10f425584b121c63a348679176a1c71bac7558ea3245e16a233bc4a10dd6129425484a323c2431c2d4922d245e3a621ecc67707b2073c85990e3159d0f6685983d90cee008c1728e2d00ce0be400e80010f0646e491e923521ea483a91ece85183a03fc746923f01b943d637590f4a41f1bac72d8e4b1ca61bdc07f892d01b91e0e3c18d751d3e445c8fd9171058147ee74284b91d0145c637583ab0dee30aa88bcd751d5e12e47504e9f9ca612e47274d75897a131c74d43d9a16619dc01182e51c5a007403e800100b635d41ec8df101821cc44038799222e48f403e805b004638b417286771aea0f646f880c100ce007400086eb1d3e43d61d58c2b11521bdc06e80ff1d5d0f6617c805b0cc2199486783d90bf63a148b882d922c935d633b80231c5a01f402d8d751c3a37c406090f51d0a12ec74450f58e62201c3cc86771c3a008c716801d00fa43d438684bb0982471c8fe8ea29c3b132425e8eaa9aeb19dc01182e51c5a007403e800100b635d46f880c10e62201c3cc8e1d222f392c7428c1d1d1a47f47414e1d80fa016c0608731100e1d843a4801d1d3e0eac70e4e9f803a1bac54c91169aeb01f425e8e851d3e394a33bc0010dd619dc6ba90b3236316b45674d75a16619dc01182e500fa000402d8d752362030439788050f4a47ec90792351d123984740523fa2163a0a91ace2d003a000437592258b5a0b063758e9d1cae3adc25f83ab05823a92907d22d244a3a728fdc0231aea38b400e86eb241e48d48fd520f8cee008c1728e2d00ce007400086eb245a3a0472783ab115247426bac6771aea483a91ec731100e1e640118e2d00021bac91cc5ad0e1b007403e8eb71cae1c348fe8ea4a41f008c71692071d12007437587978f2e395a6bac677004638b400e807d00b61bac9078df101821cc44038799246a392c60e91fd1d0602246ba52358cee008c1728e2d00ce00740cc80010dd603ec06e88a9125a1bdc897520f8cee133401182e500ce007400086ef0dd61bb490780fb01ba020c0448dbb09363a0c90ec47b11f1483e01182e50cee19942fd8067003a01f4000805b0dd603ec06e8089115224b405983d5018119de85986769ce7131c73951fd880e4762829c441001e101c0ae8df49d2f1bac6158c1f0b22305a33bd0530cee073c56784c51d0119de82980231c5a19dc00e86eb1d2e47ee7258e81183a12fc19ac3351d053a5e0118e2d0cee37c403e805b0182414c266801d0dd61bb474b91d323f60eac6128c2b0c7e19ec61351fb9cae131472751d38dd62a62829c02320a6073c8e95053804638b433b8df1003a01f402d80c120a61cc4403879923f63a2460e84c11d06101c91a51fb804638b433b8df100fa016c0608731100e1d2439788050e3a414c00e90f50756477e0d6800300e143d67168e5709821ccc3fa87911c5a445c87a8e50a0a719dc011905323a709d47385053899a10f42c584cb003a1bac3cb84cd241e008a33bc0231c5a007403e805b0992131c56786771d02393c74fc3ab05b2030439888070e921d8470ec1ab035a003490e4acf839e0744744467780fa016c56780c10cee387416c8e709c3b008c71686771c912b3e33b84c30992008c1728e2d0e5e02cc40285fb0f4a197433384d91cf6130c7248e710e9f00743758dfb07561644615467784ea008a059c7330fea1e4439888070e92486c74f80b31d05008e85980228cab19540604023803a000437580230cee3a1407f874f0942433c8c78acf1c391d3e01186771d0a0004375874f20a63a223a7c0230cee3a1407f801d00021bac0e8874f219e30745678e8100d212fc741910b01ba0b8c19a8e4aa2171bac04391df12492b3e60e8e370dd61a8c34d843d0c0e186c48f89211aa6308c6ab80dd0c7e0b8c6aa8e4b06260a4c56750cf85d222c23a7c0230cee3a1471b807d00b612dc25c84bd1d063a0463e8c1d080e181c8b246778046007400086eb0e9e12842d6867698e71bac8fe467789421bac33b91a91d6e12cc25791d3248119de25086eb05420ba433084bf0cee3aac2568ea28e9f1d3c0119207003a1bac351869b019e036c25d84c5099213048e387831c7a3a8c30d86071aa6308c6ab8625079618fc8f48c731aaa3ab619182a48e9f073c011801d00fa0004375874f1d5a433c7208e3d1c8a1bdc07f8c2b125624b406e83ab2215433e0e7807d00b6008c3a78ead18fa03048fd90cea2bf3aac72b80ff22bd47ee034807d039e3ab45c2c6a30d362e12867cc7d003a000437586a30d36186c92090cf0c0e247c6a98c231aae0eac37b863f1cae48fc6aa50cf8e62201c3b08749039e007403e92389d5b000415082e90cc201a433b83251c7a394c16e821b23f51d3e0e78023003a01f402d86eb019e036c7568c7d01821cbc40287250e3a1d3c8678e3f09723aac75786f718560eac729922105760aa415280351c520064015821505564714118809502da0d1408f81bb028a3772867c01d0dd61a8c34d843d0c36433c72091ef1c89433e0e7807d00b6030439987f50eb2036c067801d0dd648f43038c231aae0eac1e986f71cae433c130523d839e01f402d80c10e62201c3b08749003a48e688b83ab235f086c8d5d21d03553ab60e7802300fa016c26184bd098e3a8c71e8e9b080e0b7406087330fea) (ReplayFast.packedGroup 6 0x1da43ac80b50bf6197433390d7061a0aac4c682a506b6430c72740b59c72016c38587808167008c03e80010dda397c73181cf098e2b249168e471c662b6c10d92230d06196a004c4cd0046007437586a30d361bb421e80b30cfe00243f080b50c361db41ec8e330c0e01ce8a58d528013002400086eb236202cc0398e2d1be2007401184cd0dda19fc2cb800900fa016c37580c10e5e1cc440288070f4a1e643c68c1d1c9619b48fe892709aa47dc741478d816601cc7168df100fa016c0608731100e1d2439788050f4a1c7400e8023099a1bb433f8597001200043c6879787561bfa3c6c6eb1cb619b46ae84d90dee16bc2d48e5680e7133401186ed016619fc004843d003a01f402d86a30d3631f430d80730182073c60e876d1cbd01ce21e869b0d46186c63e84cd0dda19fc00086eb0e5e1ccc40287f50e3a1e443ac84450b5a1d3c3b6920100ca01ca3b6c66d07b101ce000805b1c8a48040388073000a05b412d835b02d11d3e21e869b0d46186c3758e5f1c6639bc73587438dee181c6ab40b38012133401186ed1cf2008c26680090e42000437591b101651c863768e9281670024011807d0002016c05991bb01821cbc3988733100a201c3fa871d0e921e443ac86ff075638dc91d90c300e201cc2fd835b000e05b4332844101a6055c0b48dee82fb01f402d80232376030439888070e921cbc402871d051e007400086eb20fa229c0d681010006041403792091bd502ce011817d01662b6c1688e36816705f4004807d00b60304187920305de470c059430f80fa016c06087330fea1d6439888070e921cbc40287690e3a00747188e4b247601c42fd8003000a196c0d6825b0cce0f1c186417d8046397c723920305de0f7488d8e6a80131334011801d0dd61bb40048e2d02fa1f8433f8597061e073c5678c1d1c96130433683a99d0618946ac430f803a008c0048e2d02fa1f846f8807d00b6030439787310e66201440387f50e3a1d243c8830f07521bfe00e807d00b6477a2cbc6eb20fa39bc6128c2b091718fc613430f899a1bb433f86eb1c96391c72d866d1aba356437b86471cae486c2608e5082fb002406d8001099205f45679105225505f626184c9001238b406d8023003a000402d86eb02fa0fb41f883f306b60d9c1b781b5061e0b3c1858d31052e305a187c02300fa016c06087330fea1e4439e9053061639ec18791e2861739ac2968dea836b10f472b8e511bd2101c85f852d0e86434c220417d8986132406480db019e008c00e807d00b605f48dd80c10e5e1cc40598805100e17ec38e87a50e9219748eb866709b2135423b81b51d4a3a2423d83ab1b8a06ac0dd80a4836b1ccc3fa8791003a016c375874f1d06101c87a844082fb130c26480091c5a036c011801d00fa016c3758e4b1cae391c1698dfa801310f42668023003a1a8c34d86ed001219fc30d81b502fa073c60e83d90cda0c2c72f43d98dd635746ac86471aa90c2e02d8e3307b2181c894417d8046002404e8023001206d40be828f00fa016c060843d0d361a8c30d84cd0dda19fc245830b1c8238dc72284c107562ee407c916889170a3c01181b5003a0c2c71b91711c890c2e03e805b01821cc440387490e5e201438e801d033248ec03886070006307489781ac85ab397c8b88e6e836b31f416a80b482fb1bb401180db019e06642668009036a0a94154821f059600bc21e807d00b6030439788050e3a1e940be848b09960c2c88f448b8dd611cc23b848b09aa19b48ea41b5887a1a6c351861b0dda19fc6058e5a82fb38cc87f8e6f042e30ca004c0db0046000402d84c9001202ec0e88acf1c8239ac1f683f107e60d6c0be92191cad05f606d80cf05520a9410a82ab220d002626480db004601f4000805b00120fc41ad817d1c8239ac16880c11276165a0bec02302fa0a3c0da90cb05ae38ca0dac17d0002036c00483f106b60fb41f984c3004601f402d80c10e661fd43c88759036a0c3c9068e3a861f01f402d80c10e661fd43c88731100e1e6439788050f4a0074203921b08ce17ec32e8d6b0cce0a4c26c85af1d2d06d606d805b1cca101c2208e5d0a5a371c6f5417d81b6000400483ed07e6130c067802300fa016c0da82a9054a00ac10a821f0556165c0be82d11c76386c01c80710e3a1c8440287f50f1a1db490d830f0bf646620bec0db01aa008c03e800100b6399487f8407007201c438e88050f1a1bfc22080130a5a149c0818deb1cd2374c0be81648b2f036c067800107da0fcc0da82a50556016c06087330fea1d6486c83d98002036c1f8835b019e455471941b580b6391c71882d1018248ec90b872e8013132406d80cf003a01f437580091d1206d43cb40098986036c067802300fa016c2cb83d90552087c88d8e371cbe388c1688008a237008c00e807d00b61bac56d8dfb81821cbc0598dfb100a17ec3d2865d0cce136487ac5911999165e26180c901b6033c011807d00b646ec060872f016620142fd87a50cba199c26c84d50e9e11dc7418e5f08f611e486b8dbb0b2e39fa1ecc0c901b6008c03e805b1c8e392c71882d3018248ec39785fb100a197438e87690cce01c41848035006e0aac6da911b1ba1008e00e80010dd60be401180671c5a0b941ec84a10cee43d48dc91a9246a307425790e301fe0374496864b124948d68d4801d0002)))) (q (q (ReplayFast.packedGroup 6 0xa9c15590d680e70074003830f127601f402d8c7d01821bac0398e451c6211b490391ef1c8111b606d88bc80e700740118007061e1bfc34d86a3087a186c49d807d00b631f406087330fea1d6439788050ed202d4000878d13a6021c38380c700e6199c86b830d05562634153835b042a096a039c69b0d4610f430d801d0dd611b4303807307b111b600e8023000e1bfc03e805b01821cc440387990e5e201438e86eb23aa11b475484070f2d274e21e86eb1cb6274c3038c2307a6355a3c6c01d0046001c18786ff0d361a8c21e861b127601f402d8c7d01821cc44038799016a033c06d84bb096e1e340bec2a902fa0a923c6ce5b0e1a181c4b746ff8d361a8c21e861b0dd61bb471e867f1d5e181c0398d54861f001c49d802300fa016c37f830f2376030439788050e3a1e345dc8e811c6e086c91185a722a639fa5dcc07d00b6030439888070ec21d240038d75016a007437583ab185622a40d681ab001a06ec14d82ab05620ab4605805b01821ccc3fa87590e5e20143b490c324460f348cd478d800e24ec03e805b00460c3c8dd80c10e661fd43ac872f100a1da437f8d75016a007471e8e850436430c911835b0cb626346de430f800e24ec37f8d75004600041878ac91c950c3e003893b0dfe35d405a802305a61e34187493b839e452456746ff8dfe24ec01191bb016a007403e805b0dd6030439888070e921d845dc8e37075622a40d681ab001a06ec14d82ab05620ab4605cdb3224e386a5dcc7330fea1d6439788050ed212f402d90c30e160d6c2fd86010cb6199c186898d1d1524ee01191bb000e01f402d8e3d1d0a086c0e781e90f111bfe21e80b50dfe12f483291011c96073c187479788c211dc27446ff816a001c71e8e531d0a0b7404382ef05520a940e7817d842a0aac49d40b5804602d40be809c8b2f0bb4383417d816a001c0118e6700fa000402d84bd05ea1c1c1f886651c8e0d6c2fd817d237238cc8f682d71cd6074432a417d80020bd425e866507e21a8c34d843d0c2e0d9c72e40b5800e008c733807d00b6397c0e780b51cde0b8406087350e6e1f943e087bf0fce05f473184b900d2397c73782e1039e007400092071cd60b5437b8e470b3e1c1c1d4c5af018e415c33386530bf611420bec0231cbe073c05a8007003a05f4733874f0976481a05ac0231cbe073c05a817d9c5a05f472340b5800e008c73384bd1cbe073c00e807d0002016c56d8e3301821cc440387490ec22b24723907d235d001e00384a50952128c8f083dd218d02ce1d5835d16bd0026375914e800f008c059809d099a008c37680b30cfe002400e80010dd602d42cb80071c5a0ea437f878124491bfe05980071c5a37c403e805b003a002426680230dda19fc05a83a9039e030439888070e921cbc402871d03321bfa003c59700021bac8d880b318fa02d426680230dda19fc004801d00fa016c0038c1d1c6e0ea4336876d010e17ec86b878905564582003c0b318fa01f402d80c10e5e20143b480b5099a008c376867f003a1bac003866d1aba309c055c3cb0619001e3cb8087016631f403e805b01821cbc402871d001202d48638e4500e201f402d80c10e62201c3cc8749003a00cc0038003000a00d423081a91276372423b81bb055602aa3cbc0b318fa1bac05a8597000216b43cb4597816a133401186ed016619fc004801d0b2e38b46f883a9039e2ee21d4c6eb183a3a04725866d097e0ea25dcc07d00b6030439888070e921cbc402871d1c5a133401186ed016619fc004801d03322ee426282c123a61bfa5dcc6eb1d42393c33683ab184d165e05a84cd00461bb4059867f001200742cb84c5159e1bac00e80090166133401186ed0cfe02d42cb84bf18fa036c067807d00b62ee460e8e830cda356486b862505560a947254bb9803a002405984cd00461bb433f8597098a036c067879705520a9410a82ab127639143c08e40927701f402d80c10e661fd43ac801d21b2096c1ad898c8f2f01f402d80c10e62201c3a4872f100a1c7426680230dda02cc33f8009003a066416087810dff44bc37f47818dd619b437b8d5c8b2f1a8c34d8ea10c361db205ac4cd00461bb4059867f001200743758e5f1cc639bc2cb84bf1cca1e049038e6b0dee02d40e7807d00b60b8406087370f821f9c39a87e50f7e1cc440387990e5e201438e801d0dee167c32984cf1d1d1e06011808705d638cc17081cf003a01f402d86eb01b613141548e6b042a1bdc3c480b59ab618f46ae40b380121334011800101660bd41f880b50e420d9c73940b5804602d48e4800105ea0fc41ad807d00b613242638e391d3a0b440e88ae9018224ec72740b59cc6131c8e440b380121334011801d00fa016c05980b51c5a1c848a084c9098e2b3c7408e4f01820eac39888070e921d840d6800d237d02d626680090166000437580b52362002426680b3016a008c00e807d0002016c37587811d0238dc25f8ac905a23a0c72580c104361cc491188070cca196c3a48799019a031c33390d705560ac41568dbb1c46014405380a308ee06ec232829303551e0626680230dda1a0c3c0478d80022b223c0c07d00b6133400480b305a6030439888070e921cbc402871d0f2e002426680b3016a1984177830e816b007403e805b019e036c26484c7159e38e474082dd01821cbc39988050fea) (q (ReplayFast.packedGroup 6 0x1c375918f183a3a2425f84b318e502f605a800f094200040bd80bd00ce48b4179919508ae3a042558e8288af12843308001232a007437583ab23223094454845701ba138460240bd801e128400086eb017a4394232c5ad1d1102f60bd86eb20aa1194375801d016a0eac453817b001e008c0008e41017a2d7c1b5835d07fe37e4244c39d02d102f61d5801d1c8202f405f807d0002016c353869b06b60dd48618387071a1d743e0874d035603f40dd820888cb02d41d5801d0dd630ac007859b182d0f763e082090e9a06ec0d543ada2923a221d4c2b1150105ee05a800f000e00043758e8502f63a6c25f8ea3095a0eb20bdc023001e12843908007095612c4751817b1d550dae4c68c76816b003c0038001016a46a406981b5096612bc917830f8dd631d20dac6eb21bd06961c6837481a7003c8d480070dd63abc75584b3095e31cc25f8ea2816b003c0118001015602d46a184ad07ba395a05ac4b11c9a468c72b40ab89422b22039ce671c8e0bbc383400f8046003c039809c8023394c176801080e7003c05a80070046000417a83f100e60b3c05580d3097a1994134800f05ea008c003800107e202d403982cf0156034c25e86610cce0fb41f9807d00b647b472081d121a9034e1ad807d1c7a0dbc3908df71aea387408281cd234902ae05a8073059e000400782f507e20d6c1f683f3000e01f402d90c30eba1d543e088050e6e1da4060830d03a2199c70e866080e7000400782f507e20d6c05a80070046016c00884bd232a165c03991b706de44f40da8e4e80e702d40008023000e003c17a8011097a165c33285fb232a39441f8835b00fa066402d86a30d3638c48f6861721961954491912c802300041f8835b07da0fcc02d8e53010e0bac87082a91c7a0aac10a82d1220d003e05a80070046007403e800100b61bac49d80731c5a45040608731100e1d243b087990156034c18781a51d0a307474084bf1d06442c31291d908ca003c008847703520a740dd82ab056236ec07980a8834b1e0c8a0893b00fa1bac1d58c25115206b40d581a5001a040c0dd829b05560ac4156848906d645c431282c11cc23a62187c0d30156001c49d807d00b602d401180731c5a45040608731100e1e6439788050e4a0074375830f1d0a30748fe8e8301122b7425b8a4b1b750c3e06980ab000e24ec03e805b016a008c0398e2d2282030439888070f321d843a4801d00021bac1d588a9035a06ac007800d020606ec14d82ab05620ab40d2830f06d645c491c436b9bc2372471780550f190c3e375801d075622a4615807d019212ec25b870d23b61bdc0518de100aa38ba0d2c6eb18563094376867f09163aba069c0ab000e02d401180731c5a007400086eb0dda396c7258e4901a61e0c2d682c10dee19f472c866b1ab9034e06980731c5a001c7298e4b015624ec03e805b016a008c8a080c10e6a1f943df8731100e1d24033801d03320004375830f20aa0694467430f9c5a1bac1b585ad2289034e0398e2d000e394c72580ab1cb624ec03e805b016a008c8a080c10e62201c3cc801d0dd612ec54c870c8157001c49d807d00b602d401180731c5a45040608731100e1d843a482f30156034c74284bd0cca48b42fd91091d01034e1798067000e008c00e807d00021bac1d588a9035a06ac006810303760a6c15582b1055a034c25e91950cca03748c885fb01e648b41e48dbe81a737746e18e290e42015406480a281570bcc7168e53097a199491685fb2212393a039c007127602d400e807d00b61bac1878c7d01821cbc3988733100a201c3fa871d0ed21d243b087990eb201cc06980ab1d0a3a0471b8c1d097e3a0c38591d90bf610142d38e7e81570074003828f0f0631f449d807d0dd60eac61281ad001a0a6c1588489015605f63218e448157001c49d807d003a0eac0d6800302021bac4538c2b0002016c861870b00da0d6c055816d02c647e2069c073000e24ec03e805b061e31f405a8023003a000437580d31d0a3a048fd8e371c9601a425f87071d06031c228808701821cc440387990bf61e2410a8011054e1184155847721ae199c27440d380e6001c49d807d00b60c3c63e80c10e6e1f043f387350fca1efc011801d0002034c7228e391c6247cc71e80690972390438386f70752167a069c073000e24ec03e805b061e31f4060872f100a1da405a8023003a1bac3cb88bd010e05f437f80d3018e036c2fd894913a602ac6ad863d21ae0aac226802f054d02ae37586470c8202ac61249d38e6a1f943df872f100a1da400086eb0d4e1a6c7128e9d0dee356c2cf863d0b5e0c341f9898d06fa0dd40c082109293114475048bd80e60c3c0038023003a000437582f71cb6350c727878308a601a48f482c10dee24b491347978dd61bb4729867f1d5e1bfc2fd915b07b11bfe04380c10e5e20143b486550f120d6c10a898d054e0aac182417d810e05f405a4073800e24ec03e805b061e31f406087330fea1d6439888070ec21d2439788050e3a02d4011801d087a1bfc0398797075638dc4a48c1c8f2f1a6c351861b003a01f43758c25185622a40d681ab1846003408181bb0c8e0a6c6f091d505560ac402b8dc90f1b03cc05140738d360c3c351843d0c3631f4003893b016a007403e805b0dd601cc71b8e4b183a021c3038d530f12355c10a863f08db) (ReplayFast.packedGroup 6 0x5ec03f82d901821cbc402871d0911067600384c900e6130c25080cf016207a42cb82e900021bac0ce80bf1c1e3a9403f82d921ba06e46fa81010a5a34d460b82d587a60fe20cec19d1c5a001c26480730942035406781e90b2e0ba4000805b0dd60b5486e81b90056040408483dd0bf6486c007879305b21f9472b8de91ba21cfc2d3c52d23e10f76353869b04da09d41bb42d5833a38b400384c900e6128406480cf03d2165c1748e0305b20044007847708f211ec2fd8e0b1b5e1974029831f014d067600384c900e6130c25080cf03d2165c17480010dd6067471d80bf1c1e3a9416e807f05a9067600384c900e6128406782e900021bac1ee90dd037200ac154819d05b2166e16e8e30833b101c04081e90b2e016c00780c10e661fd43c8819d08810f7600384c900e612840f485971c020b7400783358c02385a058c1e90b2e0ba400380010dd602c470480850372007c8e880070ed638243758085000206e40848dd702de448408e805b0942130c26484c71d063a2419a8e80816307a42cb82e9000e000437583dd0162115e70880df810a06e400f91d0816307a42cb83dd000e000405880df245a3834042845681bf0ba40f4859707ba19942fd80df05b20a3c003811d00b61bbc37586ed054212fc2cd808501063804707849b0946116c450890107ae44fa2cdc1e90b2e0f74150806905d200048e840b185d207a42cb83dd0cc2199c33285fb01be0b6403f800700b61bac252920700e60304058872f0e6620143fa87a50f22484426a8e151d4a11dc04284708b2f001c00080e101d2370c0e08e1087bb001c2648073098e130c25080cf01be0b6403f81e905d2000402d86eb01821cbc39988050fea1c7439e848907ba384470e90dd037237dc0808109091714b48f88ddc8913001c000805b0dd6383486e81b91be604246ec845f806e47d21eec0070002016c37580b11c1e3a9486e81b91bea0404084852d23e2376a16ad0dd037237d4080835d2349037e0f482e9000e000416a80df1c5a394c7018677010a0f7422bc0fb246d0f760038e0321ba37a43758085000206e40848dd102de00dc08e805b0986132426380bf1cae05ec19ac45f00df14b4037844105d743bc38e41e9897a433a05ec00700021bac7048e4b010a02f206fc2d505d2001c00080df054219943308069087a17ec1928d431ca638c404084a305ba3984039923a81bf0b541748007019e130c26484c701be05ec05f807305ba07a216ac0e101d248820f4c08109420ba4003805b01821ccc3fa87910162384470e81e921ba450c6fb417b800e00043758e0d017a393a06fc00700021bac70080bd1c6102fe00380010dd6383c72880bda2ae06e2058c007023a116c008407383a6075c6fc90dd1c290046040805b001e03042fd872f0cba20143339204801f016c04087112435001e000800701be039c074800f002248547338083013a007617a84bd139e2932008d0b3001f001c07480e7003a003c039801124660b54735401180e6000400e800701ce0384074800f00221bac351869b0162019c1728e8d017a307491e8e83097247ec3128e8b0c2217f46a940bd8002007400380e701c203a4007801101620b94746807301be1bac1d58c25115248dc25d80bd22e246d205ec001003a001c07380e101d2003c00880df01621bac454923709721a4c351869b0dda09bc13a85f31d7218443718c211846187c61440b180e6000400e800701ce0384074800f00221bac0588dbb183a2b7419a40b59c6e307437586a30d36186c74086071aa502c63758001000e037c00e8073075622a445380e9001e039c0708011051e02c406e8311062a2a041dd8bde81631bac6158c250d461a6c25c87830c36308c32380ab96a23912039c001003a001c07380e101d2003c00886eb00e648549198e5f1cde391c0418e6b05d61bdc3a7892b1cc612e4228800701ce01cc00792150106391c17583ea80e7000400e800701ce0384074800f00221a8c34d921324621c8c03980671c5a0b9472b8e8d241e12e43c18e590c2217f44b74073800e038488c80e92462003c9098001003a037c37586a30d3601cc055924100d2457c37b8d5b125a037418b8d5d0c7a184c6ab40ab8dd61a8c34d843d0c0e186c48f8d570dee457a039c001003a001c07380e101d2003c00886a30d3612e430d8e3f0c0e1bac66240118dd61a8c34d8e671d0a3abc91083ab22e230946158eab0c4a191c7518c23097e1304871861a801f003c25e90cf000e039c00080df242a020c375801d01d201cc72f83ab114e03741798e3300220dac5af83ff0912462a011d1030f1d0046000800f097a433c00380e901ce01cc72f83ab003a1bac06f92150106229c06e82f31c6602bc058807d00b61a9c34d835b06fa0dd4861838703020f743ae400f800e03a407080e701be007400086eb1cce3a146e1922105d20eac04188a701ba003c13a8e76801f131c6ba86eb0d461a6c71e81e90c2e308a003c023016a027405a800f0942001c011800105ea0fb41f886650cc20fcc1ad8667002202ac8ca8269017e47b405e80d30c063902069c05b20fd02f673284ad1cd502ae011800f016a12848e4401185ea12840008073015600448ca8e51095a47b472b40b5801e007437580b5017a46a4069817b07563094615864b21bd05ee00780bd2352))) (q (ReplayFast.packedGroup 6 0x1c08e805b00e60c741f08d43061e38ec6fa8ddb04361bdc1ae816f16da0564149873f14ea1f94189875b17a618f413043e18dd6021400081b90212040486e8007023a016c04084af0c4a38c46e88de902de0d740ac873f0fca1cd406080e107bb07046da431d800e01cc3758085000206e4084810121ba016c72d8eb70dc601fc8d4873f0fca1cd41f080c085c3001c0008e0d01aa01a404382e3054a0c7406e417b8072000437585ad0d3601bc351843d0c3631f401c80070002016c375807302f6114c0448475005a100485d8e191c2a0c1c25986f7088625143c887f50e660304070859715ba36ba0bdc69b00de1a8c21e861b18fa00e4003811d00021a9c8bb817b07ba437406f837d05c605f403f84450c4a03e47528df50dee0b82222c6eb010a00040dc810121ba001c0398dfd240239141ae83f907c3038424443dd8d361a8c21e861b000e00047088e191c02385406a80ff0dee181c04382e3128603720bdc06f087a45dc003807318fa00e408e800100b61bac353869b01d205ec04290dd0372037c1be810102120b8c0be83e100fe030439987f50f221cf422286e30a5a44920bdc0e9087a45dc0038e191c02383c303800e81bf1bac06f40d5800e477201cc007023a000437580db007205ec71680d5222e3a7c31287111d3212e475140d581b603540378e2d0dfe437437580cf000206e401583dd0d461a6c21e86108dff001c08e80011c223864746905a82f7001c01c865300e6036c067806f023a00043758c7d02f6445c37f90dd037200ac080810905523a7c31287070e2312fc7468e9a8e0f19dc2cb84b91d311bfe70884b91c19194e06d80cf000e047400086eb0976471c2608e111d4606e4312802b0552394a0bdc69b00de1a8c21e861b0072036c003800102f63a347578e111c7a3aac30390dd0dee37dc170c52d1a8905ee003807300de31f406d80cf023a000437586a70d3605ec86e81b906fa00ac0808109055219dc070817d091218940e08dc082fb1a6c351843d0c36395c18c82e082f7128406d80cf000e047470c8e011c1e416c04082bd055236bc10a80e1186500e606d80d5019e01bc00380010dd61a8c34d817d02f601cc37f8e2d236600e486e81b9005604241ee8653097e1842329c5fb1c5a46cc003807301d2128408e805b0e0e01fc060872f0e6e20143e0871d0fce1c44312830f1d4e1bdc33486528e2303a402d8dfd0e1b117c6f047078dda133433d8e5b1cae396437b866919e91bfe003817d02f601cc0378c7d0dfd05ee06d80cf000e0474000921f1cc213040bd86251d311bfe07484a101b6033c000805b0dd600e486e81b90056040408482a90cee114c25f8d431c7237cc6ec807f06ba05bc89846778942001c08e805b0cee01fc06087330fea1cf437186251c7637d422b8dda8dc7016c6fe8de108ae391233bc4a101b6033c02d806b017e38c46f4808106ba030489a87ea807303a425080db019e001c08e805b0dd6383470c84bf20b6383c15d82bd054a02046ff8daf0556030401c847b230a0262326c0e90942036c067805b001e02fc325cdf51bb6190e03f819d806e05bc88a417d8d3601bc0ce90dd0162035437580cf000206e401586a3087a036c30883dc8163036c06786eb000206e401582a90212040486e8007023a1a9c34d837d016213040be84cb83a637f46fa81a18c4a37a20bed1b301d21284003811d00b6068418c807f01821ccc3fa873d02fa016c3038dfd1bc2115e1ae87e2834310f434d86a30c3603a425080db019e016c0078ea91c7602fc6fa8ddb043601fc0d040b1a1ba1a9c34d837d087a1a8c30d80db019e1bac00081b900560aa48d98109020200b481e81bb01d213342508007023a016c03984cb08e611dc1f080b1228a01fc060872f100a1c943d284d509a616bc74b82930136115c31e84898382372222bc6eb1aae164469743e1800e01cc21e869b0d46186c8d9805b1d6e395c7208df91bbe01fc303821b03430d740b7864d179502c68d980e9000e047402d80b1063201fc060872f0e6620143fa87a50f22134c1f0858d1bfa068472243199cb6181c71840b1887a1a6c351861b236603a402d82e100fe02c2170ce5b1c6237a416ac6f706ba2f2a0cec4cd000e047470c819d1c5a380c82d84c11c2a1bdc1d28a52833b001c70c82e1087a03a4250811d0dd61a8c34d861b1c02181c16a905b098238540ce872c85ab001c02d82bd22f236ba0cec0071c323804303843d0d361a8c30d82e101d21334250805b00e6132c70a86f7128a02c6060872f0e6620143fa87a50f224622037c00700021bac17481e90b2e02c470480850372007c8e880070ed638243758085000206e40848dd702de448402d84a1098613242638e831d123a04203806e816307a4174800700021bac0ce8457033a02c40f4800700020f5424482d505420c6473091e085ab0ba416a866086330ba40ce86610cca17ec05881e90b2e001c000805b0d4e1a6c15080691cc20c9418c807306d60df486e8e0105ba44fa244c2e90cc210f416a82a087ab1bbc37586ed010a020c0448daf0936487470742d580020cac91b419d816207a42cb800700021bac06784a1098613240398489033a384470e8ea321ba06e40408df7020214b469a8c1707aa0b52244c007099201cc26384a1019e07a42cb82e900b6) (q (ReplayFast.packedGroup 6 0x38347008e030076039c038871d100a1d5419a870a800b001c08e800f000a38b406a90dd0996003c0028e2d01aa1bac04280010372042401c819d21ba46cc02d80111bea376c728803702de01fc45a80c1094246a42d68ea48023003c0028e2d01aa1bac04280010372042401c819d21ba46cc02d80810022030425084ad095e1c6a008c007023a38b40c2805b0e5e201438e80110c4a117c6e840118e5e201438e805b0e190016008800f0072001c00086eb18fa01b486e800503a601cc85a8df2800b00e4007801118fa01b43758085000206e4084819d21ba0f240078c7d0072004403690dd0d4e1a6c1be806f000a12b425784a3036a3aba002d17301021bac042800103720424080819d21ba016c060872f0e6620143fa871d0e7a1b8c0b980050386379c8fa8dce800b020402d80c10e661fd43ac872f100a1da439282ab000e047418490d90c7a26343c4825f08b6001410b835d0132379415f8dac82e7016c6f58dd308ae38ca037c6eb010a00040dc8109020243741f0870680db001c0008e1901aa38147078e0d1c020204257806d1cc201ca036c0e7010e001c08e805b01821cbc39988050fea1c743b4875900da378c1ae865504b618f410a846c80db039c0438007000201b40158107054e0aa46e682ab018e193c184830502da05cc33683f31c261c14708406d80d2021c003805b00de47140368dff006600ec10f80310812382a037c00100d24822008c00f0072001c08e80111c5a035486e819d099603543758085000206e408490dd236610f48bb805b02f601bc3258e5080df1bac00085ad2366016c04080c10e5e201438e8007023a43743758085000206e4084903d037612ec329806f053e1894244417b81aa1bac04280010372042408090dd087a45dc003811d00b605ec04080c10e661fd439e81850342189490091f11bc1068602d8dd10b4e395a0c2c1a11bf905ee02d8e511bea376c752807f02de14b48f240ad9cca391c3128e6e8023003c01c800718fa05ec008807305c202c432940118072003c63e817b0dd6021400081b90212040401590dd033a06142d6800f18fa00e40bd808521ba06743758001037200ac0808109030a10f48bb805b088a030439987f50e7a02b4007803918fa05ec86e84450dd6021400081b902021a9c34d837d033a10f48bb8011062645cc155831c888b1a6c21e86a30c3602047548df51d4a03e42968912863b10f434d86a30c36016c22290d921ae181c8c083c70ca90c4e732918b1bd60c2c04083f8802305ec04290dd033a1bac00081b9005604040848185087a45dc02d801102fa0c7403f9138830b036c154867682f710f434d86a30c3645dc00386eb0dda38647028e0f1c02181c0bd807320aa19fc70891690cda0f5c6be417b8c0e02040038a511c09003e01c80070002003c0bd818500ce1c84179922d1c1a02149134185801e0b8400780010dd616b401c800f030a021486e8001033a1bac0dc801f021213641778adb00b60c4c71881c31bce373c720807f02de180c88a43138072003c0bd8185010a4374000819d0dd606e400f810909b20bbc0168adb08e2066c2268313043601fc02d85fb24461c2c256875d1bf2377c3e0835d02de44da26cc0010dda198406e80fd0d05066e6f9819b1bb111c66e8819b1bd1061656d800700021bac7078e010b5a001c0008ac91c06086c0408e0501ce016c0398e1521f6488c3af417b801e00e400086eb030a02140dc801f02f61c84179922682f7003c0c290dd05c200e40ce86eb010a00040dc810915b605ec1778011079338ec189cdf51bb6066e1ae816f03350b8600380010dd616b4039419d8002070490a4011880e12ac0408adb0dd6021400081b90212040486e805b01821cbc3988733100a201c3fa871d0e061cf43ac8011033a02b66f38dcf015a47c20cec6eb010a00040dc81090202437402d821b002600dc6e5835d218500463758085000206e408490dd1ba237a40088e30830b003c01c80070dd6381470782d30102061439082f30cca17ec1e4905500e5061601c80071c0a000437585ad000e380404082d300e638548d68e1682f710f4888400f8072001c000805b0dd6033c06d84a1097a1324263859700e6003c86e81b90056042415482db02f63a646f98dd9010206720bdc03901b6033c3758001001e06e401582a905b6042486e8007099201cc25e817b0bf6061216dd1bb2282391a0c2c64d1ca63a8c733807f079105ee37680df8d061972037c59700b6374422f8de8802305bc327400f800e132403984bd0b2e131c25080c901b6033c000805b1c0a383c7088e151c1a0b4c0408011001e101c060847708f211ec2fd872f0e66382c6d7865d100a1fd402980a70cce1e943c882ab09b211046b585af0b6214b41f98e131bc608440c28e068073001c08e800100b61bac03780391c121dac60e80850372448401681091bae05bc06f807f05b618947418475094212dc26085971d12075488a40df807202f41718e4a807301bc00086ef0dd61bb401c817b1c5a0b9406f86ff01aa1334044847108ea43f491b417b8072001c00086eb02f60b8404484bf08ea383401681b885c305ec0378c7d0072000437586a70d360b8486e80df06fa16b4189470780b637f472d8e4503a60d7487686e286270b8c3758085000206e4084810121ba) (ReplayFast.packedGroup 6 0x126c22d888a812f37a437580391c9e395c2968563175901b604b806d23b902c618b80dc81570eac0558625188e1bdc4df40ab8d361a8c30d8ea11d6e158c055406d812e01b405880ae817302e47448eb7075618944df40b98d361a8c30d85630f0602ac05a8625183902ae37583ab22e202ac61140af80021bac351869b1b26366c6d08dab075618946128ad31cc2186c2318d9e812f01b4032800105d203ec04b82a101ba398400a80b9015e363a05cc0fb21ed02be00086eb15a610fc6cd409781f60ba400086a30d36131c04b8d8f017202ba04bc4c901f6000405d80971b4e02bc1fe8e7a817703ec0008da1245202be8bf906c812f01b40079123012e201c3c78757016202ba05cc329016f185c32e40b182fe0194353869b02d20a041ba40af8ac6131c8ac84c9094207a403280010dde1bac6c98d9b1b3e0eac2038c2b015e307c2e4818321e205a2057c5910881025e2b184c70992128406780fb03d21bbc3cc800502fe025c7428e81080e118423b847b1b76011c05390630636172410840978992025a002c7610e92158c00080051b35025e3b087490ac600161d58005235501be37587350fca1efc8ce80011b2a394472d84af1c06392c37b85630b3e16bc302406d800236541408e488023396c351869b1c9e186c18c896e801f003c16c82d71c6d003e2cd8e4a8017363c1408e06800f0a6c002c00d043606b471d85631c81000600290b30016001c002800100d9002e002800f215e001c00280b10fc20004007808505e2019c81e83ed07e207f406e84c906de002c6f581d51cd5003e002800700020bc41f8836f1c5a002c375912d01aa42cc008400989921c82003c00500021bac0038089001243740dc802d08ea036c1194009801e001e0038009000a027400290dd05ea08ca003c009001602bc05d8005000e000402d8e011c0a01bc04390e105da0aa415583ed07e20854190406f800e383c00580af0176001400080d51c060bd41f683f107e60d6c06980b90cce1d74330865d0f8212f426385fb0f2a384490d8e0c80731324150400b800a00040058039016201b603687e08073002c04480010dd601bc0dc802d08ea036c01c406f8016003e0048005000e380470282d1001e0272005c005001601bc859819c80170014005800105e20fc41b78e2d012e02f481e896d037602c40e080bf215e02dc003811d1ba6391c6db803702de0a4464340bf9bd60b3c6f440bd800a001c70182cf129d025e002800b00020bc41f6806700b61bac04b8085207a06e44b6810103fa037425080bd018201fc04080be817b001400082f107e20d9c1ad805b0e661fd439e80bd1912056205ec00500020bc41f88367000e1662058d0b30009025e002800b00020bc41f88367000e381a005c0050d4e1a6c005806f21ba067461a917507ee0de2037c0e7000a001c4a7400b800a002c166806f21ba08ca037c00500020b341f680071c020b445398e0480170014005911d007343741198004801700240038e051c1e380400584ad094638548f68e108017001c7078081000a000402d80c115d21ccc06a8e030fea0bd43ac90f107e10026002800700021a9c34d82e707da0fc41fb832706f10016003800100b61bac01c80051c12397c3b5808521ba06e40ce802b005a040408480091d0612fc23a84731d02036c25084c3096e130423b80bd055237c460e8e8900fe07540cd80c08013001c002876b1c121bac0428001037204246eb816f00720674890811d0102002471b8e2d1c960b6c3128c1d001646f40ea8e890023132482a872080171284255922d1d0100260408007000a1dac70486eb010a00040dc81091bae05bc81e81bb00720674890864f0e3e201c393800903aa3a248a481c11b7611ec04b40098072001472f80070ed638243758085000206e40848dd702de0674327871d100a1cbc168808100b6030425084ad08c9001601c800700021bac002800b00ce38b416d806d00221bac25f808908a6001c000805b0dda01bc86380091c1a350c07381b900fe00b423a8473094212dc260847701823a6c33f830f0e5e19b43c086f7100a351c3d2858d09ad01be37580890002016c058806f207a06e40ce802d0202042423a8473094212dc260847702e605ec0cd80c100fe01ec1ee419b80b61cbc39988050fea1e9439e819b1bee122c755419b8cda13520bdc05b1cb637f43218de082e706ec003811d1cd637ac1858dd31c8e39bc37b90c9006e05bc03f8293190e2b2c0508db680df001c000805b0dd638146f191231c32039c25980c10e5e1ccc39b88050fea1f043d287910fce01bc7598401088214b42d68e148163001c000805b21ba38148918e1901ce12cc060872f0e661cdc40287f50f821c743d287910fce01bc759802d0816382c01d920a80df001c70c84b31c0a039c37684b70982384433f8e150ca21e02036c06709860bcc8bd872080171bac00280070002002c008d0f300e5002e01c8adb0dd6001425f808908a6001c000800b0012383471c80e721ba06e4084819a801700e40028adb001e1bac04480010d4e1a6c00590dd03720df40168475016212dc2608df71c7a3abc755835d0dee14b45db400b95b6003c229800700b638647028e01060e12cc073923b2252002c12e400f8dd612fc003800100b6130c9018eb3005a102c85d8e0b1c0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c0ef8038812f0c7c8e740398d4e1a6c04b837d03d201b421e800b01b2034437786ed007202f41b583d102de0eac05d844b092902f606c80d70cc207a40f78323239d00e637786ed0336126c05e83ab017605bc1ae8038817b1bac7298e311b6a0f4423d835d173d02ee3758b6716be116c5ac406d80da02ae00080be80db1a6c00580d905421a8c30d80d701961a9c0558e3b1d5203e40ed806c8157002c0ef86a70d36025c1be800b01b20a8406b80cb015600440bd82a4812f076c005406d86fa37d41ae8b65178e2f2c1d583cb0c7e39445be8ead179100e68e5836a8023004472b400b807200040054039807201b404382e30552008400086ed012e366c60e80f701ba02ec21e8e6101aa0fac3d591fb0cf63a2c33483d8817701b414780970e460aec711803f1c6e017c01c918f183a3a0c03e8c7d010e0b8c15482151d02101c30380bb1bde04140e680130e06201c398878f0182450c07283ac8177000405e8d9a812f01f401c806d010e0b8c1548021054a0aac15e82bb051e1a9c34d86ed039e025c21e8e6101aa02ec05e837d07d619ec0738ea71c763aa4751830f0cd217fc37b8d7c81cf1bb433d86ef0936066c073819d02de0d741ec8e3d0cd2390a0cec1b5179a191c31e8bd281cf39141ae86eb1d5e484c8f3847b173d02ee00080bb1b41035607f84b901b902f6036808705c6039c15440bb800236ac2578d9300be02f204bc1cf00fa00e4036808705c60aa401086a70d461a6c30d80d506fa068411980971c7637d475480f906ba02ea04bc6ed0dde0af424d808705760b8c15282ab0552008403e81cf012e1a6c351861b22b20854147819d05220a7c1408e34853f1bb4377849b06ba37dc6d68df308f61e9c30383d31a150a4615e828f036a0a7c88c82911c7906d637581b517750a7e3038e9b1b7e0a4623d8ba30c8e2e920dacbc708b62e820cec07d1bfa3abc90991c11d4204140ce41a18d4e1a6c03e81cf01aa0df401c86a30c36068471d8df51d5203e416a8ea4834301b404382e3054a00e403e81cf0d360354353837d02f705ec0b781b482f71a6c351861b0dd605ec7228e391c82390c2b185fd177505ee375817b17762eb48b692011d4105ee2b18eb722da02ea04bd17722b200046d080bd0466025a06ac69b007245dc8ac806d010e0b8c154802b00420a9415582bd05761a9c0d0823301aa05ea119c0ff097603720d0c03900da021c17182a901ce025e34d86a30c3600043758d931b56367c56987431b4d00e6036808705c60aa415e80010dde1a9c34d86ed03d2126c04b84c9098e00e470a8e0d1c12383c6c78e011c2236bc073847b06fa378c1ae852d173900e60368097098e132437686ef057a07a424d808705c60aa414780010dd600e46cd8e831d0a1c8c7448e8101ce11ec2b18def0a5a33fa04bc08705c60aa401083250cc100e603e809703d201b404382e3054a0aac15482bd05760a3c8ac80391d2205ec07381a11c7637d474c8ea31b823a9416e835d020a070e29680e507f1068601c869b0d4e0df48ac807d057a07a404382e30552085415282ab0576066c08281a10ac606d618d836a83433aac74e8e2b1b8a0676203803f08f6039404c801322a21ca20cdc6ed0dde126c37591eb1bee36b423d8c051a060f4c5cf417b800202f46d040e780560084353869b01ab0a041ba816a817b00046c98da31b22362416e803f08f6039405ad0a9013101b6351869b00da025c8ee81cf159e3a0c71b8e4b183a3984312861b1d0202d430381a31879025e05e8e09012e01ca05ecacf012f398401c406d800201b404b91dd017a035405f86a70d360df437583ab01ce38ec6fa8ea906ba2db437b90b51d4905ce3e0874102b9039e1d5843d0d4e1a6c1be86eb01ce05cc0bd8c25030a18941ae8e4482f710f407386eb0b5a05ba0b9c6a70d360df421e84c502de0b041b5917107fa39f20b7c56323d60d7472040e787561bac5af8b670ac618949158eb681ab000406a80bf817e366a06ac69b012e1a8c30d80bd23ba1a9c036837d0756035471d8df51d5203e41ae8b6481ab02f404b91dd0d4e1a6c036837d0756035434d86a30c36039c7228625112638d41fe8be681cf0d746f98dfd030a118a06ac69b0d46186c5b38b650c4a39145a88ea0817b025c8ee86a70d3601b41be86eb1c9638c46f48e5b06ba02f421e90b50dd6395c1e880d38dee2efa05ec6a30d36393c30d831901770e9c5b240978d4e1a6c036837d00021bbc37682e903d2025c08e8e091c1e363c7008e031bc6384403180f706ba02f426380dd010602ec1ea40bd9c02378c1ae80391c1a385429683a516b9025e0368097017a01a421e84c71cc207a417486a70d360df437786eb0dda02cc07b80dd0106126c0698e830f563a1490e8dba81a71bac1d58883115222dc45091eb08b60d7471d40bd8d4e1a6c1be8039016602f405fc2811ce102f601c81e9075602f48f580bf1c763a64752835d0a5a2d7205ec6eb06d62d7c60b80bd07fa08144c281571bd902fe37786ed23d6158c7208e9d06ba2d9c5ae845b0a562d64758849b008e418a05ec6eb16be3a5c720835d1bf102ce353869b06fa00043758d931b1a366c56980b2812f07a417486a70d360df400086ef0dd61bb46ca8e4b1ca238c46f4806301ee0d7404b84c701ba020c44a888d0177) (ReplayFast.packedGroup 6 0x2ac1b5819104fe0d6c1be8e2f03b641b410b81bb04b61d743e0874d035204040b240058006002c351869b0dda001471d8e651d523a9437b806d8cfa184c753866b0bfe35f2002c00b07fe000c351869b0dda001403680b91c8201be33e861300dd02e603680070d461a6c37683870cfa184c0378eb50cd617fc6bc9168815f0ae407190d880df1bac2b186f707b2356c31e8d5680db001c1f98adb039e01f40008dab1d6e064413f91a900223724023800101f236aa008ce2f01c60ae405e4007810e00046cb80f5032209fc0038019008e2b9415340078002025c6cb400580160ffc001800102de066c00280111b2638c472080d501a6001c8b8400580160ffc00186a70d361bb406281db03de0df4002806d04fe0b148c140118016000c0b7819b095e0bdc353869b00de020c07780af06fa01b403180e701ba133425c80b9002102be257806f01de020c001800b05ee1bac03280dd002202bc1d5862501ce001c61240118002365400884b901cd01be02f800b02de000c56d81cf00fa000400280d31b6a365400880e301ea039c25c806f0181066e00086eb0dda36ac72d912f1d6e09fc2b182c51c5e06061568a8082df00046cb8e331c8e066c07340bd9c8a017c86c40b79cc24562059c05f010e036c8e382a505564342028c05f04b900861da8a048007002c3768003010e0bbc15282a90042087c16580ef01661bb40058003010e0bbc154802f00421a8c34d80d90cca014433040b381ba131c25e86a30d361bb434180b680a31a0c82686168007073c353869b0006035c06c86650bf6014471d8e5103b6077c1be8df5017a3a92028c00301b2035c3308665018a034400586a70d361bb40ed81df06fa001402883ab0166011c34190610dc201dc0f981f506d6158c0b78eb116d640a45ae405183be076c2fd8adb1c62395c6f4805f0ac604141ae898d07be097a002c00b000a034c059819b00a1001637682c70d4e1a6c1be80010dd636547238e311cae37a42b1835d015629c413f87088007002c0018e51075600140008da1008e03e40bdc1911ce903e607a809780c601da01cc0eb094e0302002ce511cca1bb416391671b81000e00586eb0072415407e80030336034c0028063008e025c003c04703360eac07e86eb20aa2b6c0e7807d0dda158c720805f000e201c39887570efe03e4060818105fa39ec0bd90c28303018c07e86eb20aa073c1ed90f902dd03e602390610dd6415475886ef0d261a9422e84551812124483b8e950a46377c2848c12800f01f43a4876101f2001a002c0fd0dd641540058adb039e01f40008d9301662b4c6d3805f043602ac0028181100e1d5c3bf819d21e20daa0cec06501060eac0e7807d00021a4c35186ed07e60f6c1ad81630056005c08081ad0e961f943b2829b05560ab40538d9109220e442f8825281a70eac0058adb039e01f437586ed058e067406982b101c62a044248a890ac6117472080c1043644ea0cec0010dd62b4c1d48d8883370eac07e86eb20aa00043768d971cd6018c2b180ab032209fc1628e1f15020ad42c98db6800703f4375905515b6073c0008d951c8e38c472b806300be12b42b180ab0322164c0008d950322018c37590551cae03f403e8db501c6030439787310e6a201440387e50e4a1d243df8003041616bc2e3859d1caa14a42938de91c9e0594016904c8007038c03e81bb035209fc0018709012905ee1e68a8f04fe0b12081c735018100e600586eb0dda00e40bd8e310756035426485a90336040c162827f1c69066e7198e311c7a1bbc37682c7093636cc23d82b114f5035606a8e4082f7002c01c845901cd05ce251873a8207011c07a8063230607ec03b40e780be2b6c0e7805101ce0eac10d80d51d56128c08140d580a2011c07a806301a9040e07a807d1cd603ac0608731100e1d243b0829b01f30aac8c191130376377c08181a681cf011c07a80631cae03562b180978156064403b40518dde1bac37682c7093601441d580d3012e399c75582b10ac62a02069c6ed058e1bac6db8dc50ac62a04384827f01571a9c34d837507fe0daa04bc6eb08f629ec60282b10ac639aa028c6ed058e1bac353869b1c8e36d472b8e530ac611ec55e8c051a061c241e9827f06ea2e7a01ccadb039e01f40008d931b4636546cb805f01d6128c1d5821b01821cc440387490ec20a6c15582b1055a36246c8808300a2444c0778d8b0146040c0dd81a680170004353869b0016032c06b80c501b2072c01c8e091c1e363c700808100be0b7404b91dd1c320aec15e82a5055212bc6ff8daf0556006401f80ab016a039470891cd0dee076c830837d1bc6384c1ae8529176d02ae23b847b1c220c7c27440979c020b7402f8e0f0102072c06c80d7019607a43328e110bf6128c04b82bd055236bc10a80d2812f383c0f48e110946035c06c86650bf638040008d8f0396031406880ab01ca36bc02380d5012d02ae16e805f227d00e601c80aa81ab07b403b409781b2035c33081e9012d034e072878880db00043758d931b1a36ac5698da706ba034a01cc03900da002c06c80d1170900e600581cb01b2035c06586a70d36199433085fb007238ec0ed837d1bea035405e81df1d4903566408e50817b0d7408282dd00be1bac1d5821b16be2db4130859502e61d7201cc00b01b2035c33080cb1902)) (q (ReplayFast.packedGroup 6 0x2b6c008849b093a4154830806d00e61b940b681fb1bda056439f87e50e6a030401e80e31b7100f67358e690a5240ac5da40398012000c86e8001007236847418e651bea09e413f8adb00ba38ec713835d042e096c3ae87c10e5607640e0903d1b8206ec03d80e3057200fc04a4039810a1bac01c806303b203d40c881b9002e01da01cc0011b36003e04081d9207a06fc0dd81c121ba00043758d971b1a1c3c6c48d8b05a601740e9803d001e025439388070e6205cc0608da3095a41546d3400f80020aac15891731b290026000800904ea09dc6cc40098006437404280010dd61a9c34d837d03b206e40158ae3001e02fc04286eb03b206e40158ae3005a005c81e81bf01f607040cc811d21ba1bbc34986a30d361bb43528009015a002c13e8ae50be602cc05786130156415483090510a3e01bc05b849d00723aa46fa8dc11c4e3a9415a86f7157d02de0168017086d02ae37786ed093602aa059d0dd033204740ec81c1010a1bac0dc802b15c6002481e80ad002e007c07d90da80130ff41408008815f1bac04281b90202007c0cc811d21ba1bbc37682e903d2037424d84a10992131c03980111ca237d47518dc11d4a3a6403f81c2802300441b5400b801637b2056c0011b3100261b580010dde1bb46c98da11b1a36541ae845b0c4a00246d581e9093502ae01c8e7480df05f4727403986d6061422d800906ba38c43128e448023116c004400b86ba38d2004c0b916e1001e02e805f1bcd000e0008003000e363c13c8e06800f000c0008007000638b437586ed001600e41d5800904f209cc1628e7500224154341806f01561bb437590550d06077c34d86a31cc2184473e8e77116645a2055ce6d015a39bc9198669188501be17990cc80230eac3758e5d1cf6158c54082ad1c41002601c83ab0016000c71680010022002403782711b3101be0008d970dd61bb46c882c5030100260008ad320be0022008c0011b2e368437586ed1b5602ac82a867f002100e60018e2d0002365413c8e488017000c13b800104ea3662003cd9b04f239c2002c15f0231000e37586ed0016000c7048e0f1c0a2b6c040800520aa384425180eb0166386433f866d1c0e3864700805f0002363c351869b04fe37fc3098e17042e17fc6be878907ae45a2002c0031c02017c70780810016382456d80731c2a001470c86f7000e381c70c8e050002363c34986a30dda064413f806d1bfe19f470b85f31c1619ac2f18d72800f386437b8e0f010238140008d8f023a1bbc376867f1c221e0407580390cda116c3978d0d100a126c3d2804720c6419c2d88e12800b382400280af1c0e380470284bd1c2a43ec03980011b1e03d40318adb0d261a8c376819104fe01b46ff8e170be6382c2f18007016e038c03740b7842e017c3c490d70bf60ab405b8664800f381425e86ed0cce001c330830306020bbc1628a9a815f38047028e1521f6382403980011b1e03d402f806315b60fcc1ff819104fe37fc057806f8b2636ba002ce1521f638240398e0100be2b6c70280011b1e1bb470880eb000a381c0c8827f1bfe1a0c10b878900de17ec06b865c816f0bbc70140059c1201cc702805f1c2a00e439788050ed203ac1f980050619001e02f84bd0cc2196c17785fb227d00163378e168007002c37586ed00fa000c7418e371cbe001c60e918f000a077c82a91490cfe03ac05d80b71ce102ee60e8e370d461a6c730861b1d021db430381a322d102de0008d9b04fe388c10b82d100be467c3c44005800a001e00380b383be1162003ce3700fa2b3c74484ad0ac639c40008d9b01ea018c34986a30dda064413f800700da39fc2fb80b3010e0bbc154801900ed02ce7118e5f0dd61bb472582c5055a2b342f18e8a80db013482740079cbe00046cd827f1c46085c168805f0dda3a1407587890bf6001c17780de800f397c0758e231c960ab486b866f1d1500167448563183a397c351869b0dda19f43098e8b0cd60f62001c07d0016000437581cf15b6000c00281df20aa001c6d08e3b1cca3aa4751805f095203ac33680c10e5e20143b4806d02f601be07a806300dd01b656f8e64800f000c00586ed0dd6001482a867f03be1a9c34d8007016e01b4059837507ea02ec5f48c8b07a62e0205dc66d1ced02ce0058003000a077c0038001017602cc6c940bb8016000c375800520aa1bb433f800703be02dc03680bb0d461a6c30991471cc245b406940bb8d461a6c3099147190502e605d83cb174902de73e80011b5602ce07a8063032201be104917d00ed001e37686eb20aa19fc0ef8adb039e01f4351869b07e60ffc003806d0c26451c037916b1c7a0c343b787c10e6e02dc0b9406f83be0e1c0378d7d1cc245b2037c06f07a622b48b4406f9792191c5e6406d8dda1bac82a867f0d461a6c71986131cda17fc1d39168802300046ca8da3075618944a6400787e61bac82a81df000236ac7378e451d5e03d413f84a301d638bc00880bd1b920aac15691831cb6080405985a8800b000c00580051d523a9437b8ea91cca38ec351869b0dda01b2002c0050006002c05c800700de3904351869b0dda19f43098eb50cd617fc64180d3a2d20f2c6be406f8d461a6c376806e815700046ca8ad322e2369a003ce6b02de158c00380aa81732b6c0e7807d00021a9c34d8dab1c8a3adc031805f0ac6) (q (ReplayFast.packedGroup 6 0x8a61c88228853f080430788ab04560ff408d834f10d60ccc1a5829f100641241ce881c87fb020c043808503920ff4366c6f3058d1ac61da8391077e21aa349c3d320751a4615a82ad1ea519e67a582b11f4519de044808309be126a337c5cf0bcd19b635581b88cd7152432ac4f30a19190e04480850af2190a093c6550cd6206c09388248cd7048408f88728cab205c41b8125107d194e36687b68ca313c429f850c8b37166c45d464f8d9a055c29f81210a661eb4286464b8526116c3258fd08c9b0ed4432464b9eea0d747d5459b8722166a321c4fb0309183e041808707fa0b0a302c631058d180e301889907962212301c3c707a6235a175c4ab05d517e62e786230bcd17de11f82c88beb1b042fa45f38e2620421b0c5f306c117d61b086db0be71c6440145f189d6126a2d8c3b310d1169e47d854711ed167e4828547123516761d888d48b370ecc4404567804a032c0b542a7854e2042114c3c110d5089e11382290d5d11462b385410b1a1142154c4ab080e0afc8d082a8891704142454599872604dc08045978d861bea2c9c1dd01b903ee07d81df01b915d626380c08ae7188c673457198f60eec56a456f8c42187c66f456d90161fda2b4c5cf208914a662f83bb1571149e1dd8ab08a4b188c2f58523a0861b62290c5cf0bd1147e05e82868a3b0f4431445098ce6136638a87fe89af1eec2b444cb8c1e06ca0d3c1cd020a069a257c84d07722112254c08705da037224ec0130e3d122e02e91e48913086415a8bce88eb1b4c35743858da20e14073447387a64292238ca0b077a2f6a237c5cd0bcd11b6278853b0a19085630482150f991186278846088cf13c429d8591212e1432232c53b0b22465c231c5b50522204a230c53b232e14343bc881085371ed414d817488bf0e7c374445d8266046222cc23f01f1115e2bf86f4829f15fc0ac41098212037a0a4c14f002e052222ac63f0df511463dc87c50b69113e27d8158854b0a943ee443b8c5a1a0a218c431003610ea226c40b0865112e355816e888f163c2da44458af213ec0ce444382461f3c2f2868b0a15110612681b8887f0ca433e440d848e0402200c6a9038605f402c840d08650fe6214816e87ef1adc37a43f58bb200c21f5c7f90db50f862ec85d700610f7e2a3850b083a127c26685b883ff13ec0c041f183fe07c406e43dd828206e21edc13503390f6612380f887af0c8c33f43a9810201fc1d443d5872204021e8c7af0fb90f2618d83fe875b1ebc36d43a98b9e18aa1d2c4f30ad50dee02980a486e74174563840b0425073e0e781cd06e5073e0e78f6f03aa3e620e7c1d3039e075c7b8437383a2073c7bf42eb880e0b04175807086cf017429682cd20ea0572023c04701490d6631b849c86af045406f4355821207640df80de822f037c568811703010d4e0f3816486a312ec2d543358b0e1bd2193c41508261aba192c58109290c8619c80f8863b19e437a430d8c620b220f5c1eb06190c6607b80968627051c0a7810b01f10c3e0b2802d20f10c3617a906a8617102421943098d621bd2183c12d046a00c2182c5850de90c0e38080708603012c04b42fd8056044408c825285ef03f410542e7881e103435742e3852216ca027c0fd09cd010e02781c500850b861b986a106f50b6e8ae82c080bf017c3c4414d80ae053216ac049012d0b4603f8c44803b077400e42cd895a450a038c05b00e1069e03e81a684b7017c12d409980f6026214ec07f053906a603e81a8835b01f40d642c180c2110a15fc061088d06ae03e81aa84c3017c130415d80ba05720adc05d02b50af60408460813701ec04d42a98102119a153c7fd0f610a963fe87d0854720243d142a18fea1d4a14fc7870ee90a6e3c3874685231f2c3e4426d8f961eca12fc7ed0fbd09763f687d884671fb43e94189901a062210ac80d0fad07d63f287be8027201c00941ed900e1d420c4c7ef0d21004e3818012828b0d3c02a8189028907a604382a283971ac437340a78106029a0e1c6b30be5070635b835483731adc1ab41b7811211ba0dac08908e506ce033826c8347021c15441a1810e0a9a0cec6b50a3d066e375856e83231bac2b841858dd615ca0c0c6eb0ad9058e032816282d701940b540a581060292051c083014502a604180a882cb01940b2417d8d6617c20bdc6b30bf105ce35985f482df1acc2fb41698d6a14920b3c6b50a41056635a851c823b1ad429141198d6e0d4a080c6b706b103e635b835081cf1ac437240df810a06ca06ac085036d034e375857480d301a422740c180d21142003c453000d02fe2089070817b019c81740018002369205dc0011b4502e60008da0816f00046ce40b58002365a059c0011b2902be0008d88815700046cd4095800236a203bc10700e701940b3406f83b601940b4404381de020c05280a32082082a01ec637058900e60238063216d00460ef85bf0415003e0ef85ac801741ec2d540098f0a1e82003d0b3000700e473a8003007239c2001c00303b240f40df81c101020664353869b21ba00e41bb811d00120ffc007836b08ba116c0038e2d05b637b402e81d3001609cc3848e211baa36e402180e30169002e00480391cb9001e00181990d4e1a6c86e803906ee047400483ff06d6117400786eb010a07640dc8101002e40f40e080810dde1a4c37680070016) (ReplayFast.packedGroup 6 0x22d61df89c6916727041dd89dc8cff133431d867e915b14f44e648ab8ba2191c313460f8c1e19ea150c2a1046122861de88a0914f130c06e48a187862962449c2690c2d2236136851091170ee451047d1896e1f4243fc31f0d0521f620f908690f3130c332487384860b123e5cae10f9521a625b84ea90c30edc4ef485f8d7e1b045db485b8c462cca42bc623146d21562c88d2c90a7188c677483f906a19e241cc6bb075920de1c382e0906b0ee4413c3b317ad20961d98bfc9037078c1f64817814220362a383df0db9202e2a38cce9013137c2e44807863e0b2a402c6c7079a1bea1efc5890ff22004091829107bd1c4620c840b02f90f4635e83d10e21200e4f583bd16311ff62a38cd28feb1904310908c8fc71a3c28647c18fc61f023f7c4c30cc11fb63fc86dc8f6f17543f247a38f461eda3f5c7db0fd219c23f3c3c114751f9636786108fc70f041dc8a248fc318fc3238ce68fbf18fc3238d248fbb18fc3238b4e8fb3150464f47d780b210da3e9c5951fc91f46261867e8f9b429c28847cb961a2c6a3e4c56d0db5197631f86230cb91f1618d82ca8f031e0467647c38c7e42323e0c9ef077a2c72127c42d049e05ba3dfcf651ed61bdc7b447bd8c82165a152c2a50bcd1e963fc86d68d231e9434847bb877a27a23dbc9ed077a2c6a3dacb0f076e27ba3d9c5470a7632f23d8c3b312b51eb63d687af87820ecc50747ad960e0edc4f347ab8f4e1ea61d983c114151e9e4f183b716051e961dc83c1076628123d1c3b90782288a348c6910f430ef41d889da8e57151c59a469193ba0edc57e467996260ec457f447381d21caa210c6c708e50c1e122830685fb041c17e42158c3a0852021c6ed00851016202842086cf1a4433c41d183aa0d9a0d6c1d1035915ce30f857285a30b64168401d81fa0072166c0610599127e2c4849e8e53076c394446f8c3a11ba265c2f3099510361c8840c8f331bac06a802d15a2036456381e300051c6e099871a8b67133c2d947978e2e40ca3c8c6cf21590f461e886da8f1b1aac30b426184360982238c47107620edc50d478b87620edc50e4789883e14823c3c57f03391e1641888250a7a209a364c6c90d7e1b146bf47838f0233ac31e8cf08f03190431f8ce48eff26a431089a28ef3349c20f8d088eeb18743118ce884b733842b78cda81db085c16e825a808f03b4023477389f6066a3b7c5dd0061197635d87c30df107a611281e887370e6c84c465b843a06ca2e6c65b01b6197210ac5cd08de190410a476d80a6028a3b5c53f0a86151468e404d809a025a16fc60705bd1da62c2811c8a1713cc2854765a13e1be23b0c55104111d7e354811c8ebb18b42ea817c8eb719041e685968eb31afc36d4755939e000a26cc4d90ff5017e10d805e8ea70b5c874475187ce3cba003c00701711d3e2ea81c28c331adc82346158c321a7430a474d8d761be224fc6370142127a245c1cd09151d2e2bc86f48e930e3c39b47478b9a17922bdc57b07ed05561d9889c82a705540a990c48e8704942884741878a0df239fc6610c311cf639e90150bfe405a39ec6010c0e409a39dc6fd05c70b8c40947378da24262182c62f06091cd62be86f48e6718d4126844b01f11cc62ea86168e5f0494236472d9486150452242df85be0142395c4d306070c0c3d44421894611e415e84210f161e6a0d6c563035905760e6810502b91ca60bc816484c30b5c130472784be1ef2392c06522991c8e2a281571e8a3e0c23d8f808e3f13f421a471d8b9e179238dc38321391a2631186890466179c342868d0db242841a546898ee61ffc1a586890db112a60ee84a88e331aec36b444d838605f402c844c8e270cf409881b88e2318f42e886268e1f170c163464f8106021c31a824d0591170e04180870636166e11f82c28aa708fc0804167883a059a163c89f0452159c37782c70402166c1da88570aa6039c38788608aa720d40448025002a02142a78553028e215440c84f10242055c3278f611ec6162c2b185c303222162387c0cf019a032c367885f0cca0fc4433864707a63f9a386c1210ca1166e2cd864c8e170ae47a7470582361432163c2c7076a215a381c90f1222163c48c42c7858e1c142c587030e130224042857d03211c1616386ef0452159c06780cd01960fc42d581f90e091c1e36790988e0b021c0428f951fca0f4c1d5883302ae3dda381c7031236164449647038b1a165449b42c7876a0b1a37fc0cf01960224042869f0b56034a377c3b5108d166e1da859a8b6316042d846e784da142a372c62d0de91ac62c4849a8cef0ca4341460f8c761bea2cdc229108e166c42a82c70d82080442d867709e6183c2be88588cef151c0448083010a1b6c3fc880102460a44286850b023616e40e4858910a611fc23c8f588b37211c11485670b361ac43218859010a206433b8835033e3db4371c15710ad19de04180850392050433b46b18b36020c04283b7106a04d40e4459b8b0e0b1e1db883484530e7c2cd86b104520b1c1c8867787662112307c089010a13bc279818510b116c63178676858f0c6c1a78083010e0b1c16186350b620e442fcc3b310fd16c611583910b62183c3fc87cf076621f42fc88788b631b042d8460f8db20ff631188e4853f090c16142298d62212c1cf859b11060a7c1148838869f020c04383230c09)))) (q (q (ReplayFast.packedGroup 6 0x1a02068d0b901a200c2413c82716251b263648b5094bf094460f4a57989e14f462840b59ad202d23eac42709fa0472385d0950fee40d438583cb0766428c530858f14bd1c2e1dc8a5689833f243858fa0896f022461e41b5836a1c44260862d08022e0425b81b6836b1c440da8ac709b61f52635c3cd079629a21a8c3510321296653b83b314b131a6099821098c71a7c4c24ac98b5606420dbc711036d03160628ac8989b1be45e3867c83c307840b24c47843e0682622c1e1021e058a61ec40b006130d65fb854717e130ce0da85d7081605ba541c3bf07662a0a615c32305950bb617681a298530f4c5f84c239d66000a610c37906a60dd25f6c6a903092f8617a866495d72f84575448b8a5a122a5eacc4d078e2f520d8c57d0a0606c45df84c103092efe2be8b81033606dc0d882228fa31f4482e4ba197122e3c2a38b988df31a0c5df867c86c31aec1b09094821b1b6c3fb903517da2e8437c810c97db0ed41dd8bec983f412c5e48c1e97071b4c5dd86ae89af135c5c14c1f825a046260ec3cb16ad2f461e3829317a127b650789ec982f0de4605c1130d5d301606380c507d92f866c2829318992f7e0e186ab01f12f4e0e186ab0bae17640dc8bcd825a00c25e4c33b067a00c25dac42717692eee19f8bba978f031c0648664835f169427d81ae977f12f42734bbb868200c225dc4bb09cd2ee64c9867d2162000a565c6bb1595286e50d8b2a835f16942be8185035e16ac26484bb0d011d9635d8764976b05044e04b8397d60f4c5c14bad8b2234ca4e0c71303720cec0184469932211a237cc6fb0df20f4c4e04ba18df62e8437c4ba58b0e4024018812f03392dae67b8b6b195d2e8640283cb16c2163c5af46b181421ac25cfc13302012e762ca8bf296b7151c5ad4b7798be313c2a38c5496d7151c66c44d7879a0f2c5b5410d96ea135c5bb410b821604343574b858b120d625c0c57d030127064e08be096a31af46a2499984860b224c9c5830de911a62348c689323264429e89910a96264a4c8cc630a8a264229fccad135214fc65e437386e641a2234cc710a7e26621b9c37308d241ba4d9c3bf166526964d9854b13492d16012814a92d72d1429e854b12d52d16560854512d126ce689854513652d061df886e967b31445b78157131d2c863118ab6963f0a3c229862a80d310240344b1d8b9e189a58dc28b06020a12299c6c50a652c0e2ca8b029633055c7bd460f8d76203c3074b15911a03e2586c63f0a121c62581c4f521212bf620f8c9a829700540a589ea8e0b048c38244d78d8a165427a84d70df12ba620f8c90854b187431e82a49017161c0ce47278e4e40fa3b7c80b0a82343a3a0c5db0edd14ce196903509ea165429986fd02a21d02572c2fb0a652b8631f8ae08f931aec3e442d385a603ac86c4ae3870e244241cd19710722042446c235048a00c23c4c41f111a1e22236c11b08d92b8631182a5854a1fa43e787db0cde0acc56943eb8d820faa56fc6d7208619ba15bc7cf024619bc15b850c95bb18e437a446388c61bf2184c58906112b6e0a081188a9315242da42b782360abe11581b8854b173c33982af056e0a9456945e9883a17a256ac3b9169927062c789c095a7173c3144ad1965a0ee462b48cf919e250c58948cf8772233a567c11b0a212b361738434959740e436d4ac981b2139a55fc24702e52af6229841d09292a8e09e82510371014e02981c895331a8484c42ff85fe19ca260c4c1036d2a062ea817294e718b43a74a718c5a05ea533d08b0db5029e0e480ef014d29962678a538c7e19c2528c019005e10ca23ac6b30baa11d2526c24902f526de212816e9247151c2a5899e8a3b147436c491f9246247a395cb2b0e562c922f8c0830112030c06785f08fb3293443747b394a21ecc3ec8cac8ed729443d98a0f136e1dac68b4a519946335c29e8cb2949b0ee44604a4b82ca0b82522c5d9046e05ba512c541164d28862e8863d0c51287630b861104ce198250dca1b168a16345a04a1b8b22163c59e445188b611424bac54d0a8225d2507c54d0a822672502c0c3019608424f6c99f0a8a32ca4f5c085010607224f4c6c10d7e2dd24a2c587128a05624f3c1c901de0842372c6b30dc9278e31f874c93bb09c484c42e385c61be24edc4cf19d9274e7f98fed08fa3d724e7c6d304d2175430949c18b2231aa4dfc5950e99263613589858c2e184c263907892df165437c456b833215aa4b6cced0c463372184c62f0611253e1dc8c7a90ab163c42a494d879a465a48fc91f163d177636985dd0d5d028e07880a2929316542c78d3a928b047409a855c92870efc548493b89da1b6a45ad0430dad22ce2ec823703851d863b085c8896f12dc3eac4c30d011c4631687108b2f191c45590e70b2d0f5e31883d68a47148c38e46e78dce1f52450c8a107720f0445a48a1914222ca49bc41f192d243e25b890e92470ee449147d788161f5a496c6470d861be21f5c3330fe20faa495c41f0885248e1df8aa2923f0eec532491b962a0eec52f491992320ee41df8aa49233299c1dd8b20921f137c82e4879921e21e2404c5811011223644687d49227164437c46cb86661b2c0c443f582f6070c21683f492230ca41ff490fa1021a0a47bd1330d05224e2ea86d31125233e1dd8a5a8537055c14d48bd89be19ea058c32b0161) (q (ReplayFast.packedGroup 6 0xb3401181ac85733b0477a82b91e19058e1ac816311e1178e06780cb0b59086e1d58f2e82c71b3c84c80871e2a020c3c883a107320e3c10d827504e2058c79082c31df60ab440c421b8bf6021477580871e2a03340658015004e3c1410d87530eae35343668efb04a60aac2f146cd810e3c5410d80851dd6020c76380cd01960ad42f1c2d10ea1058e0658025071e0e840b18ed9010e3c54041827504e23c841618efb055a1b8c42343598196030c01480151a3a23c436883590bc60e7c1d082110b6210d22f1c8e50c3a23b21acc0831d8e022479d8015010e009c79b847d11b223942f18efb073209ec12986cd06b11b4684c80cf019a009c36886650366349679e85ff1e0934764a080cb004a1d244478f29074220b40b18ed902ae245268bc0871e2a022479d8f3d0c4a252c3db893c87eb18cc1fa45e989de1a2c2f48c7c9a2718cc0be4d0d847e2e7a45ac8b50e39342611f82c49a071724379867a99ff107c38e4ce988a62c72673c0f5060112461a782c686f712441bd4317862e099414540fb81f619ea66dc6d306f914762e8863d0c421472646c39112210cd635a8334982f0dd41bc81e7182e0592645c4430f49322612186350595321e1218635038532162c2842902b103ee26480fa990700d45a2405d80b601740308ed88e971ad4375874a95cb163c3a646fd8d8a2b9437e47f38aa205a2335c63f0c5116de33587f30b6d3206319817a98fb161c08e432187020c82192c4df064931ee7ef86011f612df66428be507a62df263bc29317de116c5fa42ef85de068a63ac4b9018131ce1c38c7184d20a12626c58502d11a3e3478534987b03f42e44c1f8a9e1b82303c4b31f824044303901c896712cc7dd85fd1f8512ce30085ff20250b7e25982de97ab0bd43304bc78d6a115a4f3c40709560b0203ec07f00fa3d1a0f0c1db13cd043e08781e0977f18b421f4bb980720a0a5dac63105892e961ce891089ab128c26a4b858cae184a5bfc399048e2dde54c80f895a70e5c56948398a8220e2094cbc9006204a408c4ad38c5a091c4599059038607042078057025200c2522c14121391fae2769094854f0a9c37e47bd84d20fc22b2c56508a9129e31f8523163a11e433842d3870e09a43698bad0c26131c33082e907c60ffa0ebc4a703ae0b4a2f3c24704bd15961e28a44809b0ca453986830cfa05ec25e8665178e0bcc1428287073a0132237c7bd0aca11ba2bdc37f2139097e1bf832081d703ac25390d88467173c119825f15a6179a287c6eb0af512de3f586268693016425b409b8f9e048c2f583490a1d020620384ab00c202040e68739210600246a6918d057a2f3c0cf809a968b016c8ff47738af21dca437cfb306ba3f8a175c0e105d517ce36285f3232d096612c860887b7161c1ed415582aa21ba49dc54712752be61988188893b12740384ad395a608ac14782c494b318c4191867c949b2eb4355837c948b0be41ff475f8c6a1d7c0b7491f844e068a48cc38302310856361821480871bc402148f781422e12394c62d1499093e31b824e87f318cc1fc423b8c6a08ea227c579089d1266083872882a701740a9449789321bcc24b42df8c0e0b6c16f48f396ce0ecc57c48dd80ae10ca413c16b0fb30cf408c470b8fb21c2c5bf47fd845617aa3ecc3b116cd1d5631681c28e2315443c3470b8402280c1db8b6681f70ba407d46b991ee19ea2f6c7fd195115b62b687188a27163c8494487818e0324330446781ae0364330401d8d6618b400e824717be070c1c883970d461aac4c98aa30372046c0a08a0508ce2f4a053c243100d0076053801d107d11360af8378836f18b42168a4c803b162431686b3065210fc84786f50d0605f42438429000607e45a2801c814f18b435980a704860c7c3a7844d038506c62ea81af8da609a44c241158bae109c0be410d84fa001a068c17b0386175c21940a78c5a1acc0d885ed11ba1c44053867d0d06195c32c84e3036e07ec04b89930eaa02b2053c62d0e2206c43ae842711ba17b445988f3014e2b1c3ec8ba4814f06c4388875d084e23742f6862d1166144c4138657036e029c0d78bbe814f1c444138657036e196431d875d0362146428985390c5a17b4479842711ba22cc2ea85870d662b1c05381991036000c06881150d5e11d435c891f021a24643858a58904f18b42f6867c8e2317b43168a45104e18b434184dd0d662ee44c987111d65291631685ed18992376316842f1499209e10088f28bdb0ca441f41b58d561a741bb41b18c5a06d43ae81b10d6605f4226c6a3132631320d8c62d036a2934194817d0bae1a8c52284010d66264c46e87d9104e06c45df822300620d0e06585aa836b18b43598b77089a06d433e868309ba0d0c1858be10006264a1a1cb770c5a113434184dd0cfa06d484284010d662ed4036820107d20e8c001828b051a087417985ed06861994306c60d0d5d2ed60fd8b76889b2ddc31686b3176a17b413e844d000e264a5dacb770c5a1acc0e186a313250c2e316874f0baa09a45d682490615209e48c891f104e0eec3854bad8da6185a5bbc62d107e2d4619488f383fa1be246ec72b07722dda46dc42f1769119e47988db11c6119c46e4ac78b0e27ac09a8a048477176411d81c283b3076485c494992922eb46a744e797aa323215dc2bb0346031c06d82ef09ce) (ReplayFast.packedGroup 6 0x22ec149815304ee0a040484153819e03340438f150bfa199478e4103819a030c041808702060cba048cfa70c023f32011c00d11260022006c009019e0334011800d012209f413b8a7302a502462ea8091190e0b1a0a9c6610c2902462ea80cd01960f9c64380cd01860cbc539827b02a6225c46a86e312ad018678a86011e0100360d4816b0012008c04880cf019a1994030800d1a2d06a600481458c6a020c04389988123020c0438091020718d44cc409184fa0a0406680c3058e0cbc31681c30d3a426406680cb07ce009c0d9889711aa22ec4a083c718f5008e0048023010632240b540818106021c15c80811d7e0ab4761408185620ad477b4023801202240418079010e02140d581450046205444b894b11aa159c45d81bd078e3b9c7888ec51e623c7c76a829705260a6407184ab080e073408280810206431422d910f012206a2011c009028a06ac0668027039e054c0d988cd113606f430080231e05073e0048145019e03340a9866500c2073c316867c80c303340678665004e06cc0308d24839f03340678665127e251c447893d0c7e0f3479a4153819e03343db81530c5a1982006c00d00c224f20dec087010a3c5410d8eea80c3180403041538baa1b3c30b89dd0e9d05160a281bd076206f444180cd004e054c84c88bf0d9e0f340d98c7b115d054e061801502a506f60d5889b0356069c0d6c3b5109906ae0418087053e0b1a0a2c15d0289069e0418087053d05761ac86d080130574004416b819a032c0b5415d82ba23c20b5c2c707cd05160a288d482c71a843c6415d802a05741d090630dd105760618015012d056e04480850d3e1bfc2bb818482a70e8404b4145876222ea069c27309810026004874911e1008e04380851e020eac77040098012008c0b1408f919a0ec44574061819a009c0d980cf0196021c0428f011dc2018433183f11e0612441d5889b11060f3445f4061819a009c0d980891e0e021c0308f0b0bfa24f2046c3b910f5008e06680270366032c1f8800d112a24f44a888b70c020f4c781400d8ace033401381b3019e021c332800d00460184300888f128e0f4c45740619e02189478540239e22189479a400d819a009c0d980891e623b6c78384b306ba223a004c0cd0196002400686d307e100360068061019e033439f400d8046178c0068009078a058c06680cb011a0fc43a485fb0112020c03c8087010a255c494894b122e14ac297852d1e7e3b347798f1b0956101c312845b039a3d0447f860b0b623c2449a82d7028a1cea046c61700c3002406680cb0f79008e00480cd0196022404280610046034a030c00902a603340658089010a15dc0c280238d3e1aa43de8616801b17ec0b18089010600a400a800d00c23aec76d85e30ac2190c01184371dad008e20384ab08fa008a030c009019e032c0448025010a05ac2d585ad06de15dc5f68bac801b00240448087010a00347718f171da63c6c2b1808c801b003400480cb004a01840b5808906d23caa030c009011a032c012806108b605ac36983692132252a046c0cb004a05ac04480850da60da41b78bad0d52034c84c892880c3058c20384ab001217ec0118407095617ec0658025010a05ac16d835b06de098477085631e1100362fd8163011202147688edf1db6158c2588407001a008e15e82c10f3500360448edb01063aec0148015001900260b180610112020c03c8029002a021c04281ed0462159c0e8808f039e008c7688ebb1da63b7c76d85630962101c00482bd001b11dc23e84351dad002616c856307561e7c3ce80090ece443c39c81ad0356023400682d0828b01840729164811f08c42b381d1019e032c2f18643113e023c2d5808701123c5c0418ec10d9e00a400a86e1086e16f40ad8f12811f178c32186cf0112020c0148015010a0eac75e8eed02a61b8421b85bd02b63ba2011c2310e0e159c0e885fb01060094043808500463b347798f1b07560b64047878f1a9a440c24481a71dfe06ec0de81451d9d023e04489e71e7d008e0e986cf0bf602240148015010e0214258852d00463bb478b83ab05b2023c15f84031e7210dc3218c1f0e05023e04480871e2e020c76484b100c201e43c791631a9a45bc24480e31dfa09ec79140238bf6020c04282cd0f1e440c011808f1d7a0eac08281ac80470b343c981f520e614b425881d3010e021477181050ac6057401183d30b41023e2fd82cd22c612c40e98061019e033403c808505b2023c8b780e301ca3b947778275116218520e8c5fb0112020c03c8087010a3b147988ee71e22074476a808f1e6507460448f3101063b143678029002a054c60f86e1086e16f4796815b892e11f446c4153819e0d0a047c1cd020a101c255852d0ac6074416682a90f1e1e4c8818db120e606b40d482bd02b60a5c14c808f0122054a1c7cbd110cd0d9e0438f0e84631b3c1c786cc83db033c06680cb01861d440f686d304d20e345d686ab0e4a0df20f6c75112ae17ec0b1889706b223541e681ed077222020f6c0891e62101c25580871e22020c7628897068a0e5c2b388311daa055c15f878f0f2a07b487587531e0609c413a8ef906ce00fc10c82308ea3255c3a886d30d991d4644b86e30da22352371c3cd1e4d1b461e482c68d9b09a430b86ab06e90d661c382288583458c1604023810e02147718ed31e36))) (q (ReplayFast.packedGroup 6 0xb1c035c3290c5a033c06680290cfa06c433240358c5a1acc06580c30412160c06780cd00520fb461186f48023004406580c3006a0824108858313d60504069811b00d602341da806d1099034e00880350196030c10882090b0627ac08d814100d6034c1d880091196188c46940d38022032c0618035041208442c189eb0282193c08d806b035a023600880350196030c10882090b0627ac08d8141076201ae00488a3103a22a444886bf114900d6387825f002a052c115857b02360dfc0088009019e032c0618029011a082c0a080350b5201ac317843901a6043409380e1106624344a889010a9a1e22093c59f120a24943c488f8821b20a4483893111f6152c3c440e180120224041858f0fd6274c2d340d3905624744978939010315342c787ea80d71c3c1bf825f0b86049c1ff83c50af6032c061808d041605040a5811b0012020406986bb00d603843118669105624bc37d854d213d01ae008800902a6188c4178927126616dc48540358e1e15ec12f80350d6e0224086806b07ed054e415891d125e16dc484406b8186022400a806b0005043608686f48297179c387408d8e1e170c12f837f024e179c0464127819600941fd826f1495023610080c3163609a4046810507862172082c0090c3e23a2070c3b51171034e00489550c4624e2046c0091086187c42040818012218c311885c80d7025c05a40358196030c0128015038e082c2bf81468023032c0618089004a00540428643006a082c10481470aee061435680110af608a408c40118196030c01a8209010a02241058577030a1aa434b86eb0012004437a834f0c6a01e4169806a80f303340658080802300d406580c304120214044820b0aee0614356869f0d2e06442e0802502ca00543758027058e16ec008862d04a601e41fd8d8280f30b1c06780cd0d0231cc33240118196030c01a820906b2030c01a80cb0412082c2bb8085011206440128165030a1a7c35682c70c86049c0088015028e00241bb8379078a09a403c8f670a8a152c48140798daa20b441788330f0a1fd201ac643004a15f401a814a80d715bc4744035801200d410087090b7e170404280890afa061434b858b0c861bac37a806b00f2023406988d7076222fa069c0d30c6603844c888cb11a2197446940d3819600940b280890106034c07088c7103e1c8c46240e181c21f241dd896a81a71bbc441408d80f21c2400480350b7e17042d8808c811f25ac1dd8990811b032c01281650112020c444882311be1c8c46c40798afa0334065803504020fb40428089030a1ab434f802502ca01e2035c085011215f40c286970dd600d437a80cd0402033c318866100d501e61c0837680d7193c35686a90d3e002406986130ade023a01ac57d0069018618f8252806b033c0658089010a2b22004c009019e00a483c40238c6e411a004c0090e920232004c105006a0334065802703661c3c1f380091176226c4578399117e038463d4009806a1c3c082800900d60ec446a88cd019a032c1f380270366033c0448087010a0e641448603047e01e484c815b0b5a199430380231ffe158c0308858820b00d4046810387321c1a069c083010e08fc22c82750585024635086ab0c21023601a88bb011a170c2ce408d8c9a22ea01ac009006a22041d988ba80db0c7c02dc083010e181201ac091006a0e8403680d2806b1d2401a8091019a032c04283ef00b6226c46b888507a63e4a02dc70701220334065874907de00d403580cf010e009c04281b30516023402d831f0cca008c03c80e1071e22fa070c3cb079a220a03ccf970c023e2202dc749012201ac066802703660a2404680cb07de00d4067866300b617e445c405b8c3a016c45f893904860ed4433405b8112020c03c8087010a19047c88f9b1f3a3d247cf82d9079e12ac0708c82806b024408183a1006a1d2446b889b019a032c1f680cf110a42641e9815b0b5a231c3e988c8806b0334065810301220e841f680cf006a0ee443583cb2132056c2d688750fa621da01ac1030742024406680cb07da1d2445f805b0112020c03c80870ace22641e38fe11fbe3de47e58f550956101c0e6810501c200d424e82951689040e081806d8122033c06680cb004a009c0b2874902a6057437486e10d9e056c0d986650b5a01b40b883b1118e232446b816b119905c606580cf0b5a229445488bf115e05ae2ca873c82bb032c06182110b0600942a7814a82a7033406583ee82070244069c0cb01860822048c0cd01960e2c040c3f102b901b606780cd010e021436786df0cca01b47de8fad1f6e3f1c7c683ab0bfa22ba036c0cd019e199403689471242165448a406d8112020c03c8087010a008c25984ad00da3d347df8f8f1ee63ee47e280e105b205c4245406d810a17f43128f8b0ac62492006c6330be1002600687490011018645482931249008e0a985ff0bfa3ea2004c0090206069c011800d010e252c4a08865010222ec149806102d618b43418091071a09fc036817a8103002408181a710ca252c45d829301a60204138836681a7020c043827901a505ae01189411296033c06680870cbe254c31e815382a63f5a081c023001a033c066808702060e2c194831b1296250445d865f12a62194149863d1e3a3f5c13b81538c023eba081c023001a0024043874912962504081831f10ca) (q (ReplayFast.packedGroup 6 0x281a2dec3930aa516ee2c381688b4318f42d08670860f402c80086251fa5007e016801f01060c1c190450192da35bc4298d8089db15543d98ff486db18cc3a740e986da140407444d39a6e023468c44a38d7e13b204cc4a308f6134c56b80988a07402408e45018dd61abc28185010061083e0ee820e83bf077c2e4451d8d7a14722d8c3b9166516a62a684ae81d70754075435783c60d5a2d3c58f0b1a32fa2d0c4790c4d167e81890371009150e55c836f86de151c557449b817e186a203c3b7078629f206fc0df142e0ed44eb440393da335c2a189a886df0dbc5614383880e100a078c58109be1a0c24d80f10705167635684fd09fe22341ee459393da32f224ac6a10d56184a1c1c49b0eda12520cfc4f5033e0e0a1fccc850d520fe22bcc7db19d1024e0498c028ae7090c18f80f394e210ec07982ca8adf216c59a456389be1a0a2b0ce2d0585069e1e587c882e305c40d3453f97c60ef4508453b8d421a6435386ad123d14be42b8a468a571ed41d983c11429143e311850d97f20edc51842ef8d561a8435386ad044e38b4177861281ab03540c2450987a6465a282c505160a0edc4f2450587820ecc50644ed8d821aec5db43058d6a0c12274c9491abd04ae09581390061074607e81d087fb1b0c1fe44e78d8a244a026c62d00990b5635484e683b718dc287418d831a0b52069c1db01a513561cb8d0c864b18bc192432386462ed21bdc6d509a907fe3188c2a80fb15e40ff407b80f601f215dc69b0d46173430b84c70dd612fc5ea800281e703cc1bd421f843e0aea273c50118c5135e3628b0285fb005c17e44d58d761b221f6c3ed0a7d0cfe19f85dc844332c466685911981015602a8220855f0abc2f544c1883e151c64544b38dd61cd21efc4f107bd12c63188334893b0f1c24e4465879611920bac15702e90fbe0ab8f82857f29641f782be8957055c25544af89da1d62256c4cd057d002e0ef800a89570f4c19b85f285c7296415f863b099a0b8a24ec3370ca512462a883da8917142436c4489883a2b3a23bc269106d074625e81d08897151458c430b86161d7221cc1210f2e023221bc635063621ca215cc3d09d21722203c4071af6191c6c044078c7e19046bb44039afe361c31e8d8487fb1744323860887df12f448880fd03a10fb61f685450a96327a1f6c99b0a7a267207dc0fb0d050f9e2c28158879f0ecc52d43cd876629e21d5c2f103650e861db89c8871f0e5407c86a101cd0e0e22d87270c4d0dbe1b78aa886ff0cdc3f8436f8a762aaa0f6c1ed0c250d9e2a0875886c30f2c8cb435d99ee33642a08cbe86b3188c67b434f89922f82010c021138e0ec44e240218776008206fc3c3076e2a3206ac0df01aa07940c04343864e41e2197cb23083e2c92054c0ef01510c361e383d318c10c0e318874a85cf0f84126827085b709344e042d99532046216bca3b076e300a13cc24d0de609e422581b885a725246b342d1872e2e7a166c4cf0ce109063188241100d0b0627e81ae857f18c41918682857b2f240dc42b98cda05ca15ac41f0bc90ab621587688553097c02a857a826f0ce41c18137038105d636e81750e8a200214fc11b08810a6611f8320852f18dc16542958672097c1bf877b07fd047e08f8121024a27ba08fca41023e2cea149c08900ce0bcc453428186460ffa13fc07b059e0ac486b405f85ae017a13dc4fb0d76111408e8539083a22d213cc427085e146c4e04275a23a0fb2138c63502dd09861e9833702ae15141b0425b8a7a21f2129c6a10d3e050463e81b9083a1ff2118c3c5159508a61da8b068437092c0a181b883eb18dc35841ed8d561a741ba41d38c6a090c3a741d185ea164a089c25b0ae61dd467940d38306059201dc03b01a50446305860c81d3019c1b686af05ce044c804850480ff0444605407181d201c202fc07f00bd073e1d98bce838f03e484e8055028d06f652483b7187506b6318831f1a1106ae63283cb181d06a65be8c41078e2f2a0d3cbc518fe0f1c61d417182e22dec1e98be282e30f341e58b6282d72df41e683cb16c905760ae8a6b14ee0f4c552415d98d629d41e38a8e82b7135c2734153876229f2093c3b91285034e074830301a504363bc8d6c81a711e426a4093879a3072036c3bd0762281a035c3b9165d01861dd83bd1391004662c83b117f50026004801101260184086885080c30024248801100d60022008c06d10a20efc09380090022034c461887100c21c3c1c9832904d2061c145414b86520a32093c06d07620eec425410582820412036c06d0013049c004414584d20a2a093c14510a20ed444f410d8776230a082c58713d5038609989ea81a70414472400980120ff447640cb899e16e2049c31f034d0236278853d0a19021627981210a19020e1c0909c80c315ec3874035852600d202dc083010e17da01ac0890106021c04280931ea23d1c22d819f116d004601a88ed002221c400486230c42239447485d5190e016a01ac0110196030c01a8211069e018442283b510d5018606580c3006a08441a7805b87660efc4254035811a004402d803500c2034c04180870619018600a802700c1016e01a8011002a009c070805b04a5038604680110106021c16180d3895e0efc1dd886c811b0d3c1638329002a004401a8027069e094c0618097070e0a3201ac035069e) (ReplayFast.packedGroup 6 0x1a2c0ed8c9c81ff2fe45f886c916ae1b046018bff0e321d3c3fc8bef0f9e0d641008bfd15c203fc53c43599806024c3e18bfc810b0d643d28359010a15ae381850f0e6902161ac808502aa0edc1e3408586b20b5c1d2808507a60edc8468a37034f18fc51a408586b20e9436086d70ff2048c0d38bf1140e2fd41e180850caa29e44bf811b0b790e963738b5686b3069c1d281130e060d643fa839107a620742c98cad19e6332c27983b5157215ac2a98705101d164e1e98337076a1b1c1c886db15961fdc31d90350eee1ff41af862304aa2adc24a8458874f2e242a58978874b069c1d28cf719e62e646008ccb07a60ed455c856b101e20741d3456b8d8e115467743a7995a13cc67081230f72110c32a841d0b26046c2b543a5834e1ed43fc87f7206a1ff440a83a5074e20142a58c29195d201640c83d3186a08144bf43a797122e842a5820512f10e963dc8805103e0f4c1da83a7195e333455d83a5088624ac229841d11ee327240fc7b902462fc45ff8c0317ea110c49584f30caa10745f7811b0ad629e45708bfc902b069c40a881d84021eca40cc9ab03f62daa40ac1a70f6a1fdc81a87fd0ff220143608819102915ae2c4856a90330ed440c8ca1155a110c18d823f052e2ba240cc819195e144c1008ca290330e4409184f30caa0dfc08d85cf0aa62ad240acbff1806201e22a8bfc900b1ee40918b8916ae2e343708443076a13cc32a8589083a29b408d856a8ffb338c66f8bf917221aec1e9845519b91fd63718b9086b3338c1ac8cf48f6b1b643fd885e8dc32e245cb868b170d069e0d38208878f1ed451441a7834e024c1f483ed0ab64014186c7030dc219b2049c093061a2dba0d3c39703f61ecc2aa83e9034e3f8c186c093061a2f5a0d3cb9b17322dbc5ab8b8d171616540d3409381260f1c8d34227844e06823d2c73d180103a63d280e88e130efc55946e7876e27da1e7c3cf0e4919061da8ab88b831a5c258820888fb2e642a28b8a88f71c8c384447982761702125c41d0a4908e608e864109fe13f412582390061082603686e717ad067e65e8c9b1472067c66540c98192036410444458b0e11140ce84ff039107660ec847d08f611e47ab447d9fd211fc7ac41d99eb63fc423e8fea839307640e440538b0e11140ce816909fe13f40ec80528fdb1b0c5fc47eb966a25cc2a28b268e3f161c0a0865f0b761e1c02c871e80a7014c21a47258e4a29e2367c6cf18011f4e5128b2a86330a2418c828483c331140f047038e0630023e4c14101050b0635482c08f7b1cec60047b7965a1cbe1e08a308e2f1cbc1b3c71706cd1ed651c853d14551e961e083c314b503a64ef83bf1391018e03180e88a07018c281405580c601522cec0630b3904ae031812a83a3018c0e840fb80c603ea15fc063057d02c603180b085b7018c16d427980c609e215ec06305790b9e03182e68e83018c3a0479f80c644321a4c06306911e760318b8287c3018c1f0479b80c62b4a094c06302511e5e0318bd28f2b018c52f479380c62f223c7c06311b51e360318bba87eb018c1fa44a980c612a20f8c06303e107ae03181ea8f0b018c82540dd80c60372018c06300611dee03190088ef30ef451740ff8e3a19bc20e822b01fd1dd61de8a288edb0ef451a47698d7e14f41d6476780c228641e18a908ea70ef451c47518bfa1b0a373c3b1076e286212dcab9154e096c55546cf8762317a345c6230d9d0ad634582b48d0b1adc19c83428983107c26086850d0e1b9c2f2474f92561e923a4c54b0d9d1c263848a068e7f07e43b5473d876e28e239dc3b3166915ae05088f70392114c2b5473987722cb239ac3b7146d0f3e1da83ce8e4f08042ab4725877e2bfa391c3b310c11c261e08afe8e072fe43118bfe8dff29b401189f68df308045fb46ef8c6e028416446e187621b82371cb970c462e62370cc5d0c46317a07fc49f11ee0a5c07f88688dbf2ae4368c23f06360e44080907705191b3e49587ec8d9314f45f946c387662cb2358cbff076a2ada34ccbfb076a2aca34bc697076a0ec4548469794f20eec5eb460d8c1a2fc2336c60b17f119365f883b5155118361d88c4e8c170ec462b45ff87662ca22c9ccad15fa3382201c0631629084e201859282ab2fcc29e8bf080ff18bc109406780c604f45e6406580fe0592031c5ff00c605541ca860d0d2d018e2ff866d040217fc031831b00ca0e445a0884e80cb193441080630bfe0fec32688e311de1534032806705c2221c2ae806700ca182a34bc84f076a227233ec24d0c6a2f7a326c64d0cd9018e03181548c6718cc2c083f680c717fc033806307220a2a336c83b076e2272334c4f106fd190632081b88cc705041ee86ad18f9197e0a083dd0d5a067232ec62f07ed190e32181b88c9b07e42ff460d8bfe019c031831b0c19190e356878685ff18f417f448b8c42122a320c6ad0239189e31a83348c3708fc1ee41758a8a05d2308c1410b75122e35e863d09150a5e05082968c1b08fc141460b90de3dea303c14118fa181635681188c0715440a745ff91820ec444e45fd8c620fda2fcc57f0b9117de31e86708be7151484a405380ae014a2f8c6bf0d8229bc1e189fc8b830e742a981f90b820e861da83a08bc70ca410186f88bbb281c1e18a788b830e4c09d85530b81170e54283c31421170653c81f90786))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c38141ed8da620e413d863b078a07b2153c2a717c50a8636a82a0854f0ed454d429d853a28c2150c60b0e050a7628783b7186d09d613a8bad064e06ba09bc245026d09ee2c885410ec909de1d98c3684b70edc523425396de092e1dc8aee833306645b741f589be0a5c0fa87d7093d08e64d98ab6843318e41fb41db94660f0c55941d594660f045974199877a27da011c05318021cf4011805319c22e646008cf70332335c39d81d5195a076c66583030c81076e0ea8cad19de173c0a0833707a61b1c289858f076a203c1538ab90f9e18c419a85e90d4e08ac1ee41d5866e0f4c0ea8ccb0dd615f42fe864083ab1b1c2c784f3054e173c67741998402020602986ce80bf0ca421f86810c5e013a029c08100a60edc02f40818066014c0408a06810b18bc2b14081876a2724368872280bf0f0457f83c30da229e2029c209006700cc011825303b6017c29c835d20560204507813507b6014c352830481032fdc12d84790539017e10c90950fee40d411c808107a6092c13b851300be17fc18183ce80bf0f4c84a87f7206a144c19b87770d760d7c12a8421159612d42fa81d50b161fe4151877d0b0e050404286eb09f60c0c1da877300fa0c1408e8ab5154e0664229841d0c8e0ebc24084d100bd021631d87cf0d76331c2e7864706fe02146624277866e42543fb87770d760f4c1af8255159618ec3fc87cf19a6173c323837f19a2021412dc3b3165502160a085e9045612541ee408184322fe45fb808508f202044bf40858d761c941818bf50b1e0b8a040c58717fa42543fc87cf028202045fa84fb023a1074042852084732d5c11c8303076a29b211ccb8f212a1fdc81a86bb171a163c57283b514ce18ec12d8a6c8433300c6718b9b19e21b042e786db0ff21f3c1bf8219028202142f441db84a600cc39f80230066094c13b827b03b607e411c424b87a642543fb9035199e144c66186eb0afa0ed43a88ab08473108411c824b0afa02aa125c421212a1fdc81a824b0ff1096e26683d6849702ac375825b053a1424125429d933e0984659425b824617f41fb862f076a096c55441db804600cc129827704f61b045fb8bf103b624ea13dc6c118062dac66c86db10020ed41488abb095a16e213bc25317361aec5c78b89127616445c54253840200ca125c3b3164d08661d98b36815708842c78595196500ce01180ab006506ee0a081050b3a1e1a055c697107e1704353861a8067024c0dd80ab00660ec462a883918a100ce055802307d2024c01981bb0cda160c360860d07621a5c41f86310bfa1bac0018c5b18a6243c2e784f306fe183a055c02307d2024c0dd80ab17ee20e45f940ab907e160c34b8bfd0c620fdc34d86a30dd6000c0558453097e165c5fd86171c5a09cc13b82c48377300c1d88c6082ab18bc30c403396de0ec45ab40238066300439e8023006630041d883b50766317c55c81551669069e2ce819c82ab05041294033806611ec01982d702aa06ec1db8a371462215c0d38692837700cc38181550046082423c897f140e0f0c53c81bb04a5076e2c88bf28377046c0ba8bf2806705540118033107e0f3c0ed83b3166e2cb4599856f037614e4100824b165604d44ba41bb87a606ea0edc033079e20fc0aa802317f22ffc57f8c030e06076c10c8539049604d44bf854d0df1092e02980a1088908663fd880105221fdc19687ff0e2a2ffc10c8bf50496046c344822b06360a5c1008bef17ee16cc37b82cc8497161c13d8bfc8433111c5fb8bf303f6135c4bf41db8ff61fdc81a86c1100d00ce011858702aa1b040a081db061a092c1d883b5006614e432f85bb00a61114115841d0142149455b4033828200cc62e8253156d00ce1e98337020a05041a286230e3242342b687c30ff219142c587cf0efa0d641d284fb0ee601f463e8199081610741d785eb055e086414e87930ec600cc15043a598a6094c55643598b2a32e2129c3910aa5092e011815503b60c340a086c117fe1c0c12585390e320d643fc8bf50f9e13ec1298c7d083a1d1c2f585e517f608ac2e5868d02020e941c88092874b1c643fb87770d8242342b6835f0c76162c12a849b00f9092e0a085870cbe16ec115824a86b31c643fb832d06b2024c23c897f09ae2fca1accb9d0ad90c365fc866d08f208e64d082611969076e01181050282161c0aa86c11806338c67a83b1076a318455d8239083a0214292415580462d5c1d283b1076a0ecc5b78a6d15de11e44bc847d1112161c0a08239083a2e6c5c886e30e321fe43e785eb010b08ac1ea402380461ef4011883f010a1c8c1d98b37165a2ccc577856f07a605540ddc7c316610556100872a810b008c1e78bf917e22ffc5ab8aff18061c0c36383c10ff6281c3fc86c90fb61d3c2218bef083a23dc2298bfd0c7e2c72011c0230f4a008c2b5802305ae0e940428155076e28dc1e383d30f8628d20aacbf917e22ffc50381550d160f0c5f781db14f1008e01180ff98020ec41da86df18bd008e0118703061a0ed43688b211561008e04280ff07620ed40118a5704021dac26a854280470ed41ac859300462e2465583d30f8632a2011c6bb076a1bac35b874f037616f455b8023193116f61e987190ff2110c1da86eb0d6e1f0c49b8023156906ee0dd86eb0dfe1b822c9ccdf17220f4c3e18cdc86b3338c67a8caf1576) (ReplayFast.packedGroup 6 0x9cc000813680c7007c010830a800b01642ea86d30012018c08a89850f1a09ac09b80310ef604ac3cc800480c701642ea86d30d6600245288433080215543d984090e6209cc0008475029a018c1b281968043007c3ae85d5084a06ba00fc01f02a2080c3e487ec803f02a400f8c5700420a64293402181522b4200fc25b004202a400f86d50c3e31646538cb70a7a03c41dc8b2f07020ce438d808301f2156c08d822b19ca02c43c48c9483370ee462c40f1877a28ca064c0c90c5e137c43c80f082cb2a741da8be4804302a40a8816518f2008410187c90541059601081510152059463f83bd14921f2456a4165804205440b2819b04061f241dc8b3f12ee16442d44203833605441dc87bb053207b61de83bb13a106ae1db8a1e82cb066c0a881ab033605440b281eb877a1cb20b2c19b02ca1af40a88cb50b222fe41e58462804305446678151015200840f589bd18fe348c1dc8d4120662d343fc8083024611b20f5c1510ede07ac1938d0e83d705440b2876f004207ac35e81ed0b220eb43e388110a920d844c341ed876230620f5c0a9132a31946368717162e0a6415341db876a2f8a0d5c71b0e7100860a8876f033600841d88c3a804302a40a8816503360ee435e80210356343c2c8846280430544010871b165900860a880a903b60a6401041db9612119459f41bd8e361d9a0cdc1510152315a0b2c151003e02a44a78b49053215c20b0c3b107762a1a0a8c01f0c3e02a400841178aee1bd2054c25b003e00240b08151078a0f8c1f2838706520afc1008085040e02a406e84dd0d061a04379863b069e130c2e48117032214e41e7857b0236059428c819b03b2324a0cdc61f03b5059600f837b02ca06f437d880f1022048c0cd8c0f076e28fa0cdc6550ed234b20b2c37b0c3e059452783b71881059637d880f1022048c0b28c11076a2b120b2c6550ed234ba0b0c25b003e1b5400481650c7605840a883c507c60e1c19482bf03d615ec08d835503a21a0c379862f0cca1324261907b032205041bd876b033607b46a08d711aa235942288d0683db1bec407881302460a4426988550b6907ae12d8009070e07aa0b0c01f03da15ec09981610a1907b61c4825b001207ae15f83ce834b0f8c0f98009097a080c06e418386520e241ff416584b6007c52c815107c60f9421f83290de61a0407e84cd0f3e05942bd811b06aa0d440c1820b0282066c4d08ccf19c632942db8cc28337187c34c418384b605942bd801f14b204cc0c0c3a102c22fe20b2c25b14b20f3a0b0c61f14660edc5fd4151870e244412d410f821e0de209cc3bd141904de35a877b0f390446340872102221bc4341410f86720da40b28107023103ee0a1827680430ef401040c98c5e22f2058c0090c5e137c07d880880ab1aec2c78a668097015408e401f84b61b5402580b10192043c58987eb04b6012c05880c9021e2c9c3ac87f7166e07b400f82690da604dc24a86130c2a054429986a9017e137433d86f30c62060448d41378c762b2c1e58afe821f09a436981a4819302c412d804b003e04dc59380c90a7214f409c8b248193096c025801f01920e3413486d3092a18540a8837909ba13140c18d028193096c058804b026e2cdc11881608163096c025801f0772314405885450a72295c09c898e8163096c02583b918c2007c13480b103da07ac087863b01920542087d0950fee0cb481a8c510d761b4c56589bf078a314c15785770302066c05f810f149907b6134858b0eca18ec30a84c502a107ae84a87f718a21b4c0f584950c26185429986a9017e2e0462941eb84b6002432b865903e102c612d804b07723144630801f04d20e341718c530aee0b54058861502a202fc26281808163196432b8161071a09a4004857705aa07b42d180b103d507b640d819a82730e3413486d3053a002409c415184d21b4c86084950c26185434a834280970e1c1948c73028a339c1c38329028a31cc02582690da6002414e816103e601d43a083e3170a037200fc2690da620d40f6801f02a2069619c8381034905464f68b2702a22caa00fcb37003e08320f6c83504d20e3409b8b37164e07b459542318c7608c20a8d0950fee0cb481a86bb1072139c2c883c50c76125430a843d19b6054429b41e786f20bf40e341a586ea0de460281e7185e2c6a0b0c38d04d21b4c00481a50d9a0b8424a84c702c2196406e80b1816201d40a24137871a09a4369829d001204da12dc6d50226096c36a83b70e0504de35b8339026e06941bc874102c209d2171c4f50da60b8c2ca86ab05f504e61608711029e04e43a081af08122eb212dc25b0c461b5419b852f003e15ba19bc6d507661c0a19ac3b918b90bee35d86d3175a184c21e863b0a620bec3a643278b2212ba186c3b3131509de098803084b70c3461b827704b50c3613b850e85c7165427a837506f20f140a886fc855f1b4c27786a90d5a2eb41be843d02a214d214ec341089909de36a811304ee080400f8ad084ef09dc14e8d630c42358400f8b47076630b2150c3b9168d09de1508277053a020c0a08d2102361c6c4dd82e31a7d007e369871b0672002400f838104d2308213bc2a104ee2d2a150c29d055e1c6c31080090106007c08d81410542347c69e862113720b8e1b3865085430e0419c86d304d20dd41bc82a105af0f940b242af8daa)) (q (ReplayFast.packedGroup 6 0x4e3bb81570ca60d8c10b82dd00a21d5c00985d309ee0622094c63f0b3d00ae094802b080505fe0a0866318fa09440bf419b87221adc11f831b08b20bbc162418d848a16620c1c0470a3d05ae40183c11115027e04f824082cb05ac0d4416182c2059203ac6bd00e90606194817d851a0a2c32d82f107fd04261ab81e30212046209ec141034d036606c83b507662952033c0f3048a08d4033411f87760dba079c0f9020204f43c9406780ce1e4c08c40d181a20eec1d88a6881a32d541da8a6a814f2a541da8bda80d30ed45ec40218daa0024010806901a2044c0be86c101e618d411d867d190e41641cb86ab0bae10740538441023603ec08f854b0f9903ce01080d101e6188435840f395660ed40c140d181a201a40c0802101e6091c3aa86ab217a1d9a0c0c06900420604079c005017b18c40d6823f063e02f41658287050a0e5c01c40758d7e1b045d84069800a1b5403a8023079e321c3518627004203cc0c683c100d101d601080050daa0f3c079802300d2090c1e0818d00ea0c6c0cd86210669066e010819a80eb18d403a40f381a203ca0c7c01d00a5034636a801d01a103ce1e786310042075430f831f01e61eda03ac29700ea0b2a079c24301e506365198621146d060e5ff862117f505f60028b930c422e5a08fcca70c4232aa010c02103a60342010c11f000a1b540118021079e091c0be402180421d9a0bfc23d0ef505f6004878f1501008608f80050daa008c01083ce82bf161c0a087d50cbe067427f878482a3091c16840218012008420690bd029b109c19d80fa82932bec1d98b68828f17f40d69203000504de01c828682570e8c093c039051904960f285aa823f03440e9864d0d2e0f3c068824702160f3c0688a81083a08040028391173e0404491811b0a2209b4400811f076a40c4536411f97ee2d5c824897e82170e842ee40f181e20ec41dd8a8a81e32a841da8be881bb091c1b640d58aee035206ccaed077e29a2068c00501931b5402940b187e2031c1338b1a8153426c1dd81da814f1dfc4d34075813e0342018c4251a25007e0e988ce802309a40088a80802f042c0a340118baa1cc42048984800b00c40088005003e1b5403180690da609a44e782c103621cc42138449002e029c5ea8467061e11dc33c4069966618845974021848e0082018c0a9006101961d9897e802f1acc00486d30baa09a44e782c1035e005c844817d0e620aec2438467067e00b400d84490de6037428182e9031e06340a240318062004400280b119da32ec67a86470a8a17cc3b287f90b1616543ed8cc900fa114c4554031800a269c00280650b9a004400f8009071a02c46768cbb19ea191c03a842f084e01a413d8fef19aa18047da8263006101d600280b119ea33b43238cbb0022007c0048075049208dc3bd827b0c063352058c065000a0ecc61f40a78922251203ac00902e605ec35485d70bb21bcc095811c80cb0044002801f00121b4c2ea8269139e074c1608731090e119c0d784c701ba045421382e90de60474844818d028a0e1c0934011803e018c0538065002201d400f40a7803e0014053806580ca02a61d98621068a007c5fd807583a60f3a032c005003e02a403280b10a960efc1d98075187d02c600280650b9a02a41a28d2b1a521f7c68a827b0a8a346c5658765078a162c0588c6707963052058c16d070e08040a4811f0f7d0196054816d000a007c35986d30baa09a44e781d30e620aec23384c700ca2f5423b812681530ee40548005134e081462e40a9800a02a42e686d51a7233d44d3855519da1f841c68ff68153001400f80090da609a44e78731090e119c26380dd17aa0ba41868269071a0b840bf81448023188400f8b2f0bce0042053c063166501d635e86db0ff2048c092874300ea1074115817b0c6a2a2a052ca63076a2c2a041c33902762462018c77b006101d636d87f902461dc43f1834a804300240b982b90bae176407d40178baa1b4c00481c315021bb42178427131a04da002c01f0c5a008443f801f00ea18b4002857f002e008436a801d09be138c05280a6809703ec16d403182561c42010c0750daa007c00e80050c5a00c4341867b01060cac010857f01b213243b040218c5a1ae431681150361005e00b842f00960082018c01f0c5a001436a801d09be00c2025c1150d6600240be86a90d461a7402540758daa007c00e862d0ae6007c31680050daa007403a80c9006300c4450808380120ca45df8ae303a210ea03ac6d30eba1754134830b084a2612031c247064100c6459800907020ce41239059038607042eb80fb11b9001636a801f003a00c4002820d0c5a0ca45df8683097a013a018c01f000a00c436a801d00c60e34450862d063e090c1628e2d0509018e00483390f3500c631685e2804300240bd81c3085e0f82002c0050daa007c00e8021041a06dc1c38329177e10ec25e84e1012e0c5c3324021803e00c412186d5004210b42128009003a1e343cd88a10c5a0ca45df8683034a060a018c01f004210b421280090c5a22cc018815f071a1b5400e81c3009a06d40318075041d018e146832b041d008600f862d001232040be86ab0d3a1ca41c683e1053a057c132826f06ee077434184e109b60372002c6d5003e007431680090da61d7453985d500b20084002855d13da018c08a898504d6) (q (ReplayFast.packedGroup 6 0x3440648021006604b403a86d70ff21f6c0158635017a2e4c5cb848b14420be41478d08805704ac0108071006604b401e83bb1566259c555802b156d00f606486350066091c01e86c120b2070c20e86ab053e1f3208ac64f0c6a070c355811480e300f409590310ff2048c36a803302fe03240b5841d003a0ef41dd9087139900f609590310ffe1c543fc87db0f9e007c36a855b004200cc096818f007a01bc038418f82fe007c053417f806604b405e417b80423fd2019c01f00650446115841d022105de17281b282eb0eec1d88a7e807b345468885d105fe14742458ac1051e0be411f803d1a1233e431a85a10e3a343a038c9b1136a174417f851d091625a414782f9047e00f468489ad0c6a168438e89ae806f0ef41dd89ca8057055c81887f70eee127440087450ffe1c5412e86c10ba200ac17f851d0c7a17dc3048257179e1d8c0ba81770e0200dc038416b8c5a4162095cb6f18a2263c00f80210daa156c037c15700de3e1208acaa30f2d012e1de83bb138500ae2e8864904b1007e025801f00ea008436b87ff0e2a097436a802b16de2e4c5ca80c900d60e8c08a8a6d05fe00745cb41158daa090c00e8115172d00ae025802b119e0324035c24702fd00ae0258587003e01d401086d70fee1ddc3ff825d0d6a1b540358c5b18b2314459e898f0ba204ac1d18b1306661b2c1b184f704ae05ac318831f003a00ac62b82df046505ae0648c5d04860452095c23f02fe0322035c04b003e01d401086d70daa04ac0c787ff04ba01d401086d50192090c0bf83a300d604542d8412b8192090c0bf8bbc80570cb43bb86d502ae14d40d384f506d6264c2ae802b0895012e3b3801f0daa012c318831f0192090c16580bd0255051e318823f063e0b2c2bf8bc707d2000c0a3918680971b5402583a30192007c03a87a30f82090c01086d70ffe09740b581158ba2147431e848b051e182417c82c304aa2ee2025c0c90486012a079c71301e609c4355821a8097193c31a8115047605ec217804a835b1ab40d641af8a8e13020cdc03107e905fe10b810502fd057e082815e80ff137c03f418d8b0e197a018c5d70061038e071827e82f30ce40e341538c9e09e2079c64f05cd01de3ca80f2805701dc0f0401f8056007c06441118dde2c7c47b40338daa0e8c0108110805700cc1c8801300561b4c19c8269213a05e41bc402b805600cc0098479035d00ae009803303f2004c019818d0e1e00ac2ed84790042054c2f881d50dae014c3fc819b02462afc244840c82a7054c019401380260ce436980330722041e1348379213a041c16b8374802700cc009853903820e440dd81b503cb08044f6401380660e4400980210daa0442009c01300661b540a081050b0e06940ce805784021572009c1c100660e44009805703ca1b4c19c826903ce0c820f2c1c10066004c02b80530335015e1c885d5048e2afc20680570625014e36a85e100a507562038a0b076a272a0ddc0770fb201ca0dac1b507860ed44ad89f3089628320dac1b5076e258c53f844b14d106d64e189cd08962562009c033036a1c3c00941b587221b4c19c8269213a0dd41bc813105ad004e0e081890042128c36b87f90f9e004c11582470cde066a009c033034a07041c886b701f2040435383310d421aac19d80fb044e004c0cd8427157d004e25181c1031200cc1c885fb0042004c56f418983120f0c1da8a128027008400982b31f9d004e01084a30dae1fe43ed87f7031222d42e783a9008a1fc40098a69076e270a009c1b5076e21244b1801314fd06d64e289cd12b209844ec418995120edc4ea415386360e4422c823f0d6e06240da41278722154c0a1831b03aa38b409340338daa04b40a9876702a21c6c01941398f1604e40f241538daa074c14c8080814f029c1dd815283570ef41d8895a825b00840dd81c10ece080c09681ab0a72023c56381410b3a202a118c95d07862592107c9f5078629aa106c5cf041907963c58bdc837700840e08767040604b40dd81aa825b1b4c19c8269070242741ba8379025a0d4a0d5c76701a2079436b87f90fee048c3bb820f015217541238abf083a085c11881ab076a2f6c8438bdc835706ac8438a9684630eec1d881ab210e29fa10bc1050f1d083e0f286d70fee1ddc3fc80d10ece22d456f85cf083a08ac331820f042e0ed45ed820d17b9085e0d58a970cd229da107c76703ca22d420e8adf0456198c2e786d70fee1ddc3fc80d107760ec40d58a7f041b13c457c82b68407080c54f83b517cd080e1dd83b1151106ee36a8539040606ec23483b1041a14f42a58982841b26042a28c0c8407080c10683b70f1615144ae420d92fa15145ee4203877a0ec44ad85451419079635f86c113d20ec45ae41e38eda2f9c1db8a2283470b2c0d182c883b71bbc14b81a38622068a0eac459047e0a0c01c80970b36031c29d41c18532074c0644127847e049c2cd41b78d6e086c56641b5851a0bbc023859a83630fb4088c55b1fe903f683d820b01ea03f4088828a8163244419480b080d301a454941af8daa08143d9401389f2004a09ec105027906b619d80fb055a1e4a0d5ca9514fa2b0424e8968835318fc3f4880f0aca19ca0d3c1570d1e194a015c3970f2600aa0d2c3910d5a13fc27e84028337170c1da90aa80a3014429f41898c6e066a028c3b10355) (ReplayFast.packedGroup 6 0xe4409d805f011a0fb400080f30d6e32341948247048a0a2c011857b02f205141b885df002d04ee02f80f30ab60e54096c7070716060206dc5c505ed017e0798393027604b41c9827d030e08141ff909d03e61c3c02f868105ea0fc202fc1d100be036c1f8413b872603cc0a5813b07260d3422c820503161ba43d9813f0042037a09dc39302321a841cd81f3040a155484e813a806b23ac46c889f10a220f401a88e081e71b4407981888277209c0cb40f381e61b5409d83ed0ab6008409fc3911fe9035e06380d7041504b60c3810082571394095812c82770e4c07980210daa081427641398bb618543f7841a821f0ce4369837507ca0ce4369810e815702ac11085a719b1047e3c1811e826f33cc670863919ee125c362863f0af206a2051c6390146125a097c301012e050c08040bd8a32108c05e412b8186033c27541298b0a06941f3819d084604c40d68402801704a43c885cd08f20e2c0958783001628ac1db8bf280170e540dd8f7d20f6002c7fc80c10a5a3fba095ccd519ea269c5cb8cbb09562ffa094c54f01190486355841a81f703ec08c40f381e6048429c808d07d9048609087a4820f0ce4369810682430e541c581bb02421c1c2e687831efa3fec1ca870716fe1b44094812b02ae32d430e8cb682572e4c30e8b908253268c4b382a5134104861c589a7146e2e5c65d8cab0e1a048414d411f8fc233d2088cae7076a3122079c7a507261ba41c9818b05b1034665c8ca919e21184669409d83b2325a04dc78119e102361ca86e880eb160440484df064a077c879406d8f9e1f6c38e8abd1639012e26f8373101100de318831f04d204dc165401f803e00dc5ca401f809600dc00f81fb0331012e046804b006e007c03680d100ea04cc0cc406d811a012c01b801f004203440a3806d0136151c04e406d80da02765bc83bd09aa27fa04dcb73077a13544fd406d8dba1fdc3fc809b00da02741de8a0113fa1afc106409d96f627a41068b7480db18dc050881707be1a1c0368bae81372dcc5d48ba7077a1afc03689fa809700dc0cc808d0256026c01b802101e6027402540f381e60ef44ff89f9140206bc4fd40f396f22dc45bd81af16e502760a3808c813700dc068801f09aa02360468037049502365b78037806e080c01b81e3003e135404680371779023e15a809a811b00dc62d4075849a18dc0dc80750d5626da03ac24d0c9e06e415e86ab049d01b636c87f90fb61f3c030c5cf0a46044433740518c6a1acc2594037803e027409480510a720184064806d00ea054401b40758a7201b426a84710a7a04e2036c13b08523132030c09d00da007c03a81fb00c100de1de83bb115a00da03ac06d00a2027408f807500a214e4094801f02be03ca03ac06d00a214e409486c1013a008436c87f9003e01d404781fb006e1f3c1de808c80eb047c29c86c100421b643fc813b00ea07ac2e7812f208901d629c86c1004201d409f818c80db007c04e812909aa01b2046c53d011a28f2047c0210276190c047813f845615a2046ccff148501d636080210db21fdc81a815280a301d40948021027e01443b386c10119014601080510d821b643fb87f908e2083409c413f8252007c0a8801f013a04a403a84d50d82008436c87f70ff2029c054820d02e9023636c87f9024609342388139011a421a047c13b0e221ab4352869f0afe15440b4808f036e07b2047c5510e3d01d600f8129011e03cc03a819502bd023e0478129003e04ec09f8766811f007c36081290042023c26a80a8811f22d40478ade8253059c094801f0fa607ec348417f8daa0f1a094c09d02fe0274064816702d62ccc0948b3682ff059c3d0416b8daa00720b3c3b90139054e65a8ccf129a338a046c08d083a046c13886ab088103ce09d876702a6193c12680f308821f542178792813b02741044147803e04ec09fc3970aa504be097822b066206e2097c5cf0f9e1fc438e84ef02cd04b60188785033504ae0a8801e817b06b408c408f84561074331401f811e007c4d2808f0256265c00f8539017a0ef44af412b825a023c3b6812a825b023c00f854b1952007c0478539020a2cc41dc812b811e316a05ec1051779023e05e808f033102f600f808f074e007c29c808f020a094a047c0bd0256023c00f412b817a1d9c096812b017a007c29c810507760ee44b0412d817a04ac4b2801f0a720efc4b88105046104ae00f85390256041405e87668257007c2a280bd0daa2aac1df87ea817b04b409580bd035504b64c7812b8256007c2a580bd0eea04ac4c8801e825704bc09586c1004204fc1d886d90fee40d4096814717fe300c3ad8bfa827f007c2a28c50825f007c2a680bd0ef2007c2a68c5482571a4405ec6d5003e14e405e83ed020b161c09e40bd803e027436a83b90fd5027636a86c10042032400e86d90d821fdc81a8c5d0126115463040758c0e0414213807680e304fc09783e080df17441bf404b8096083a034c63f161a1f0c4f181d70ce100f603483b1077629ea019c63d059900ae04e8002803f007c0158033007a2eac4bd8bb30872280c03780d1048e0452037c03d00562ecc00f8bab12f610e450190330ff213c40108bc312562e8c0688021014218dc406870b178100f6015803d18de0ec460d403d803e00ac36a855b007a265c1d88988807b0084037402b8056)))) (q (q (ReplayFast.packedGroup 6 0xd4249804f08ba04cc35686a10d560cf40e48b8109922872027c001042100d6024803508ba04cc35686ab13d6106c03340358092181c2ac8034805b008c024802d009e0c2434d9098809f0124000804f00920004011808900ce007c205860702b600b431783e90abe1dac7438618805b0124000808900ce11ac01684c30cc2121c23382f300ba0aec30c405d8b12123463481c880470004024802316fe1ba484c85390d42116407c81190456046c0a0803c80b315f45c081850992049202bc06704460334332404f82a20202025c00f0de9008e024804b000201242ae81050ed6008a025c151008500f605480a704061e2401e402387d2008a024c01708b21aac643801708b21a8484c8042807f3d547938fa51fbe3f8401f82ea802715543d985a50026400a021c001010101061468177051100ee3208c00806b1dac7f140318dd6045a005c6b7001a00e407b80c70015008e0498fe2802f00043b3401392920b4c274858d1a910036180809700920402005c91f0585001e56c83b51871000600583910002001c08081f919cd002e83b8001800e0804003800d03f20e5400085570016181a006c001000e08042aa84790ab900060468001000e008c00985890722080400b8425001a01da009c023000e00c41238023000e00c40af908503f20fb4000825f00e60e44100817b09ca004a018c00f027a10c2011c01700c6005c003861103f20fb4000839104021ccc0dd82c700ee00b4018812b02f6004e4d48cbd1732004c1f74017800e080400381f900020e44011810701bd004e6798c9b099e335a000c013000e07e400080170e4e0e540054001811a0002007c5870b1210c2000c013000e00d400e800102820634007819c8003001c00e801303f20fb421880010cb900d600980070b0e162400e84308027004c00381f9002e0e543038726802f015c0034013800e07e404683910c0e0fb40008013002e00d419481070aea1a0201acc7509721b4c3424017800e023400e80228027001c1c88201002e07e4046860707da00041fb862f0d6e04ec10f801d0cce008c2bd80350652041c18b828b03de07f40df804309321a04149805d0cca12842648013032202ac806901b0076407a01ac11b0c5e080418e8675018a0ffc0fe81bf078a0f8c25d879f06a20344055901b204618947ec4017800e160c2c486f316a1001e1c88006801f1a9427e8059060a10d2003c01708f2001c07a812e8017426437486a10a320462003c017024e002c2bf800704be03e408082c70d4e0cec0a183f701f6003c211814d029618e2007c0170016001c07c86ad029e153c355825f02e6008a003c017001611e4003800f06520a2c0fb8c8d046a02c41d5400f800e005c005857f024e1adc2bd82a9067204c4889800f0a2e146401a8041086a3234194840f016a1abc1b8828a80273bc478c8ecb1e4a004c76e40418dca109c04a80090f0900d6317874b0095003e003800b024e15ec889807f002e003c0a7844f006a0692007c0070016049c2bd911300fe005c19c86b70a72153c28a8c8d0652081c0fb85bf0b8e0f1408480b50ee60a2c34083710c760a4c357809d0b96003c010819f1801003e0ec800e80270734071400f99363274079856c800f049c00b800700b2003c1638147024e003c16380170016001c02c80130afe08d409480fb0c72102c1fb800307f602d2007c007002e002c2bf857b0262003c2f784270f0a0fdc0048094801f005c003857b0a2e04c4093800b00b2004c1c2857f08f208d41a480d5020e044c04a83f70c72123c21185f90446003a009c57f0a3215ec08c82c70d4e1e4c05e83f7084e18e2003c0170016049c003814f00260b1c0d24013829e1a7c27e86a90d4a113c2bf811d069a04c40a1822b08f21adc60b829504aa08741f2877b044616b4215863304de051447288ed11ea08544744007824e002c00b857f023a444c2a780410026091c0038113012a013c1fb4007802e08d4005857f023a050c020870f01f6091c0098515024e017c1458315027202fc051800707ed017e137826707fe07dc1f8404f819233bc09b8cbc8083005c005857f023a049c8898013048e153c2bf811d026216bc23c804f017e125c31c83f70e96311c04a80b7017602bc05980b90a0201040728c770131013e2d7804f021e044c2e6809b204240648078f5f1e8611fc252804108e5013e1f9826f03d209a408985cd013616fc069835520423d7c7ed8fdd204e01747c3807b059e0ac407540138b8e002e09380170016097c07c8101058e004c28c814d071e008a009c00b01f21a9c00b8013060a1ab423c86b7009e05643798677018a036a027c01708f2017c2ae4013802e002c07c833b0202050c093825f058e03ec3538013029a146c21182188027002c09f838f002e03e435681590de61aac0b7825f0045002e00b84790016004c2ae821300020c14646832901ae41ec0ee804f0416030c0d286810d061bcc0ce8665069a03f2009c12d0017005c23c8013027e002c12380df8226047a009c127002e11e4009813f0396037a0a3c23d084e03ea093c01708f2049a09fc01708f21574005c00b002d047e10985cd204a026e08f809a81f71e4c07d411d8c0a0472079cc9d192216546474017802e03cc1c89077020103ce00b80f302770e440a5405f872a2dda00bc05f19ce) (q (ReplayFast.packedGroup 6 0x329a00ac405163900360038691001a00541ce801c802b005400c854d004a005a00cc01700321eba00ec31b051a0a140238560802f005400c80070fa5005601080150fce005400389f1076e2c4200ac019002e0ecc1e08a2f003a282438c88010522032c00a401d8652006400b83c1145e1c643fb9035003a042c3188023060628b200bc007002e009c38c88010522001c00c801501961eb2013c01d000e00640138ba5078a15b408583031435009e00c800902160c8c0ff8027070e032200ec009004200743978019004200741d983c1145e1ea40d78a08803b001c0048b2d000e007400cc20500520064014825f01d100661c3831b0792081c146831b008e025c161801905d900ae1948c72805300240644027850241ec07784a880271f3c009402587821ec2011cae50cfe015200ec0170f4e06bc3d6401793c20edc5804013883e023a008c41f195d0026004800f800e20fa005c3b317fd0026004800b001e004c004800b83f20792004c00b0636002400886d5002e0072008c6d300210076005800f8636042a005c009001e002c638400f8012004c00780130daa005e1008016801f18d416282cb070e07e401c800e802f007400380210dba1ffc38a80230471004e004800d0c6a0b141658047070e003e716828280170e1c004c017000e008436a80090016007c00e8025001e23cc0a48aef07662d645b08b6d09b22992007c01d0025002e0048017000e00840158027004a01440a481d3001e0ecc0058b64804f05ac00b40258012001c06c4009802e001c01086d50d8200ac0068635003e0094004801d0db21fe415181d3086e1f1403c828f011600a420e8027005a14740178b390766301a016cb31005a0ecc60440278d821b643fb9035004e00c41d98b530fba1a4a018cc3f184e30c4625864715c9009e59883b318850026012801f07e6003431a82ab00561b04003802103a610dc02687c5051e022c36c87f90fb6009c00482710b9600cc28e866b0c5600c422d8d5680672cc42f683b307d6304c2798c248013074c1558021083a1fe409182a300660022013c0210d821b643fc81d3000e2ffc1d98027166100ce28e80310906121422d84cf1a9500c647387f7206a1ffc38a88fd1a16341467d854700d100be241845b198900262f6802d001233f2016c667090a276c6694025805a0032011c02307660efc5418709151200cc53d40239662008c0128033014900b602880168057005c100801e8053161c13880710ebd009e59d8b43161e2d3c279806e804b29741da8b00804708a4530400f95ea2bec5788af71662003c579401b81ee0b2a00bc209021618d43e2843703a60c6c0c14015800e14aa009c31b03a618d43598457006230cc2e6802a801b001c1e7400b96be2d64005800d16cd003e2e8863d08b6133c25b400d88b60f42004c50b1a01001e00483990e6e001a004c0ff0012000414c801e801300240318001003d0026004800d002500260078013000a002436a81b0801f003c009c0010daa0202006c0090019003e00081bc801b291400b400b96b62d82004c3810191001e0008009048e001c1cc800b022a0032005c001000e0e6400f8753003e002a006c01f0a51002e5f583b7144d002600383990085001e0008023000201240038583001203e435386a10dca426404040098002002404983e90b9a026c7f3400980120f6400a4009800e01240fd8103009200040058067019e033400f86610011002e0058101048e0052005c01b0052001c024834d0016112418c826703e1002e048816305e61fbc0248103090e0d340068001003e056c1f485fb038a00fa004c0090112021c1f4894b02b60c1a003c0490002001c033804f0de6007c02d8ac7001600ea003c0010092001c007801d0101003e84c800b0d422b6a005c6e92132002c2ab40078026001c024802f005a0094013800107d2003c7f3402780020124003801f02b62dfc017802d004a009a016c23f03b5009e0b8816502ba03c41528202804b001c06e801480171a8422e4007804a001c024800107d200b40018413005e1a5c22c823f09aa002a012c007082a102455f80158002040c040400f81e2080c31e8160800f00041f480150006012400f8013000e009c007806b16fe05440ad83830049003e024800107d2005400180070d6e003a013c6b701220f6422c86390095001e00a801300920004303802708b203e408c822b048e046c01a8007007a039c34f869d083500f629c803c806b176c3f28042800f000400f838302b600bc1f480271ffa116407c810d03420444003822b1faa11bc575400f801e10c40a0855315b9009e3568120804b157c3b59006802b004c20c80150fca012420b802f00021a5c22c823f09aa1a9c005c6a10016010200ac40b08320052011c23f0d2d005655f8042802700041f48049004600b400180150b12013c03384090c0e0554000801f08260fa42e68103002500560248023005a00041f4803500ce009c0438015004a159c265804f0de615f402d801f00ae040c4a5892911fe219445d864b112d013e0708a04806b008c01a84c70206030201ac049004610243038413005a00041f4801f0027056c02c8012805b02242088066804700041f48049004600b40018155006a040c2e6403580020fa401680030092008c2c48619003e1734243846702b6) (ReplayFast.packedGroup 4 0x24b4455858b08a601f401685951651000e00280270ff2007c012816d045e00e400683cd0c6212c418f809f0dd6006c3e880ad00060e1c8c94039803e08bc0128035000a001c31784df0032010c55a8ab30c8e01b200cc04300310096115801f800a001c00f87f90011007e3e780470cde209200ec01f004a0e2c38383c9063600e400e83ab044a09cc161402588be064c00fc38b0e0e0c6c0be4009800a002436e401b8072006c04b4009809601241028049009a007c041802d119e013429c802504860022012c049009a007c041804b00a2009420e87cb0d7e00f45684051803e012402680830d21013e227807500190136016853d009a05fc02780010f55013e1de8a56809b012c0fd80488097001c024804b03f21eb42a085048097001c3e983b92059012601f85450059011e59880210cdd010e18f8084807f019401f400987f20022012c587004900c601881f48083010462b80010fd901060038738807f001c4b94033806200ca01ec0210a4500ee26f806c806b16042c1800c8067090c0044031814218d411d8243034500be362863f12dd002e0058007166500b60168007164d00b61d98bf280532cdc1d98c02804f1b643fd86bd19d5009609a87f28023338c0088c9c8047001481d401d81ea2c6a00ccabb045e2cda00bcc95083e))) (q (ReplayFast.packedGroup 3 0x2cc2008c00708f6003400383cf00660102001c0090ff21f3c38e841d0fee40d43ff87150fb6141c01680110016000c01f81fb0aa2013a008c71d0c7e294c0178014801b001c3de400597de004c5f84003800600940b68007005600dc4674003803e009401a85e1000a001c01387f90ffe1f3c12e8003001a08bc00d871d002e0064008401b956a32a418f83c10e9228d40188c96802f007c116822f0fb61f3c00285cf0e3a006c5598043002d006e002835b0c8e0ff4011862905ba03b43ab8d4d039d003601387f9166e2c945988b2f0e92191c591862f0075000e00280270fee40d43fc87db000e000c59b8b31165e) (q (ReplayFast.packedGroup 2 0xc23d4005800e00a2001c0050022003402980090ff21f3c01080130cde08ac38e8045083a1aec3ff87150fb6001c1e7806116460cbc25380030016251435284b0800b0044006805300121fe43e7802100261c7420e866f0b9e1aec3ed800707660d1c3f884ef079e20fc030800504022512009c007104a) (ReplayFast.packedGroup 0 0x1e000c1cf801d00020f3a001c007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39498 : (runProg 6 (evenMask 217) (s39498,get4 s39498 0) p39498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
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
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h80 h84 h93 h100 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s39498 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R Z7785 u116 116),(R u1 Z4 1)⟩,⟨(R u80 Z800 80),Z4960,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1659,(R (R (R Z5530 u36 36) u93 93) u100 100),Z1659,Z1659⟩,⟨Z2623,Z6244,Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4308,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5227 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5643 u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6576,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z387,(R Z4552 u127 127),Z387,Z387⟩,⟨Z1198,(R Z5329 u93 93),Z1198,Z1198⟩,⟨(R u121 Z2126 121),(R Z5728 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,Z6806,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z578 80),(R Z4816 u93 93),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u84 Z1422 84),Z5440,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2388 126),(R Z5869 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3609,Z7279,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4002 u36 36) u100 100),(R Z7848 u116 116),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z4986,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u36 36),(R Z5560 u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2671,(R Z6364 u28 28),Z2671,Z2671⟩⟩,⟨⟨Z293,(R Z4380 u93 93),Z293,Z293⟩,⟨Z1049,Z5244,Z1049,Z1049⟩,⟨Z1977,(R (R Z5664 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z6652,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z453,Z4632,Z453,Z453⟩,⟨Z1222,(R Z5351 u127 127),Z1222,Z1222⟩,⟨Z2186,Z5776,Z2186,Z2186⟩,⟨Z3353,Z6832,Z3353,Z3353⟩⟩,⟨⟨Z612,(R (R Z4843 u36 36) u100 100),Z612,Z612⟩,⟨(R u84 Z1440 84),Z5459,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2427,Z6008,Z2427,Z2427⟩,⟨Z3670,(R Z7502 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4100,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),Z5018,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1787 u36 36),(R (R Z5580 u93 93) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2830,Z6440,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4422 u36 36) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R Z5268 u107 107),Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R (R Z5680 u36 36) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z6719,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z485,Z4704,Z485,Z485⟩,⟨(R u121 Z1277 121),(R (R Z5389 u107 107) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,(R (R Z5806 u107 107) u127 127),Z2248,Z2248⟩,⟨Z3428,Z6882,Z3428,Z3428⟩⟩,⟨⟨(R u80 Z680 80),Z4921,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5490 u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u80 Z2489 80),Z6080,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3756,(R Z7621 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4240 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z5201,Z943,Z943⟩,⟨Z1893,(R (R (R Z5597 u36 36) u100 100) u127 127),Z1893,Z1893⟩,⟨(R (R Z2875 u117 117) u127 127),Z6504,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4484 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z5307 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2072,(R (R Z5696 u36 36) u100 100),Z2072,Z2072⟩,⟨(R (R Z3118 u116 116) u128 128),Z6766,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z525,Z4768,Z525,Z525⟩,⟨(R Z1364 u28 28),(R Z5424 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,Z5838,Z2295,Z2295⟩,⟨Z3519,Z7037,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z742 71),Z4941,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1579,(R Z5514 u93 93),Z1579,Z1579⟩,⟨Z2560,Z6168,Z2560,Z2560⟩,⟨Z3818,(R Z7735 u28 28),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3875,Z7795,(R u1 Z10 1)⟩,⟨(R u80 Z805 80),(R Z4968 u93 93),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u65 Z1689 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,Z6260,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4324 u36 36) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5231 u93 93) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1954,(R (R Z5649 u117 117) u127 127),Z1954,Z1954⟩,⟨(R u57 Z2941 57),Z6592,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4568,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u20 20),(R Z5334 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2151,Z5745,Z2151,Z2151⟩,⟨Z3322,Z6815,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z584 80),(R (R Z4822 u93 93) u117 117),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1426,(R (R Z5444 u36 36) u100 100),Z1426,Z1426⟩,⟨(R u126 Z2394 126),Z5956,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3632,Z7323,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4024,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R (R Z4992 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,(R Z5564 u93 93),Z1755,Z1755⟩,⟨(R (R Z2741 u54 54) u61 61),Z6384,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z297,(R Z4392 u93 93),Z297,Z297⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5248 u36 36) u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),(R (R (R Z5668 u36 36) u100 100) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z6672,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z469,Z4644,Z469,Z469⟩,⟨(R u84 Z1226 84),(R (R Z5355 u36 36) u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2196,(R Z5783 u117 117),Z2196,Z2196⟩,⟨Z3375,(R Z6841 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z621,(R (R Z4847 u36 36) u100 100),Z621,Z621⟩,⟨(R u30 Z1455 30),Z5467,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2451 u127 127),(R Z6024 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3691,Z7571,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4197 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z906 84),(R Z5046 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1803,(R Z5584 u93 93),Z1803,Z1803⟩,⟨Z2838,(R Z6456 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z322 71),Z4440,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1127 u94 94),(R Z5280 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),(R (R Z5684 u36 36) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),Z6725,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z489,(R Z4709 u117 117),Z489,Z489⟩,⟨(R u30 Z1305 30),Z5403,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2255,(R (R Z5816 u107 107) u127 127),Z2255,Z2255⟩,⟨Z3443,Z6931,Z3443,Z3443⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4925 u36 36) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1556,Z5500,Z1556,Z1556⟩,⟨(R Z2501 u128 128),Z6100,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3762,(R Z7633 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4256,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),(R Z5208 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1898,Z5615,Z1898,Z1898⟩,⟨Z2884,Z6520,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4496 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R Z5311 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u100 100),(R (R Z5700 u36 36) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6771,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z544 u107 107),Z4774,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1373,(R Z5428 u93 93),Z1373,Z1373⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5853 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3545,(R Z7134 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z749 71),Z4946,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5518 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6188,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3827,(R Z7742 u28 28),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R Z7821 u116 116),(R u1 Z17 1)⟩,⟨(R u80 Z809 80),(R Z4973 u93 93),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u65 Z1698 65),(R Z5546 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u116 116),Z6276,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z265,(R Z4354 u117 117),Z265,Z265⟩,⟨Z1027,(R (R Z5235 u36 36) u100 100),Z1027,Z1027⟩,⟨Z1963,(R (R Z5655 u36 36) u100 100),Z1963,Z1963⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6608,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4596 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),(R (R Z5339 u93 93) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5756 u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3328,Z6820,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z589 80),Z4828,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u84 Z1431 84),(R (R Z5448 u36 36) u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2407,Z5976,Z2407,Z2407⟩,⟨Z3645,Z7342,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4044,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z885 u20 20),(R (R Z4996 u36 36) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1759 u100 100),(R Z5569 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z2813 126),Z6404,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4405 u93 93) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1079,(R (R Z5252 u36 36) u100 100),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R (R (R Z5672 u36 36) u100 100) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6692,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z476,(R Z4660 u117 117),Z476,Z476⟩,⟨Z1235,(R (R (R Z5359 u36 36) u100 100) u117 117),Z1235,Z1235⟩,⟨Z2210,(R (R Z5792 u107 107) u117 117),Z2210,Z2210⟩,⟨Z3384,Z6850,Z3384,Z3384⟩⟩,⟨⟨Z632,Z4863,Z632,Z632⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5476 u107 107),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2459,Z6048,Z2459,Z2459⟩,⟨Z3710,(R Z7588 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4208 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z910,(R (R Z5053 u117 117) u127 127),Z910,Z910⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5589 u36 36) u100 100) u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2849,Z6472,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z327 71),(R Z4456 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),Z5290,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2045,(R (R Z5688 u36 36) u100 100),Z2045,Z2045⟩,⟨(R u121 Z3048 121),Z6748,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,(R (R Z4720 u117 117) u127 127),Z493,Z493⟩,⟨(R Z1336 u94 94),(R (R Z5414 u117 117) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2281,(R Z5827 u127 127),Z2281,Z2281⟩,⟨Z3489,Z6976,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z720 7),Z4931,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1564,(R (R Z5505 u117 117) u127 127),Z1564,Z1564⟩,⟨(R u57 Z2518 57),Z6124,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3778,Z7654,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4268 u36 36) u100 100),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z998 84),Z5214,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1921 u117 117),(R Z5623 u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6536 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4508 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),Z5316,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),(R (R (R (R Z5704 u36 36) u100 100) u117 117) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3204 126),Z6775,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z555,Z4786,Z555,Z555⟩,⟨Z1385,Z5432,Z1385,Z1385⟩,⟨Z2345,(R (R Z5859 u117 117) u127 127),Z2345,Z2345⟩,⟨Z3564,Z7185,Z3564,Z3564⟩⟩,⟨⟨(R u80 Z788 80),(R Z4951 u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5522 u36 36) u93 93) u100 100),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2607 u116 116),Z6204,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3835,(R Z7754 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3984,(R Z7832 u116 116),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R (R Z4979 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R (R Z5553 u93 93) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2664 u116 116),Z6292,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z270,(R Z4368 u127 127),Z270,Z270⟩,⟨Z1041,Z5239,Z1041,Z1041⟩,⟨Z1973,(R (R Z5660 u36 36) u100 100),Z1973,Z1973⟩,⟨(R u121 Z2953 121),Z6632,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z436,(R (R Z4620 u107 107) u127 127),Z436,Z436⟩,⟨Z1217,Z5347,Z1217,Z1217⟩,⟨Z2177,Z5768,Z2177,Z2177⟩,⟨Z3339,Z6825,Z3339,Z3339⟩⟩,⟨⟨Z599,Z4836,Z599,Z599⟩,⟨(R u84 Z1435 84),(R (R Z5452 u36 36) u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2417,(R Z5992 u28 28),Z2417,Z2417⟩,⟨Z3663,Z7367,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4068 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z895,(R (R Z5000 u36 36) u100 100),Z895,Z895⟩,⟨Z1763,(R Z5575 u93 93),Z1763,Z1763⟩,⟨(R Z2821 u117 117),Z6424,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4412 u93 93),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1088,(R (R Z5256 u36 36) u100 100),Z1088,Z1088⟩,⟨(R u71 Z2010 71),(R (R (R (R Z5676 u36 36) u100 100) u107 107) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,(R Z6712 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z481,(R Z4692 u127 127),Z481,Z481⟩,⟨(R u121 Z1265 121),Z5368,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2242,(R Z5799 u107 107),Z2242,Z2242⟩,⟨Z3390,Z6857,Z3390,Z3390⟩⟩,⟨⟨(R Z651 u93 93),Z4889,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5481,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6064 u28 28),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3722,Z7604,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4224,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z935,Z5195,Z935,Z935⟩,⟨Z1876,(R (R Z5593 u36 36) u100 100),Z1876,Z1876⟩,⟨Z2858,(R Z6488 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4472 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z5301,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2055 u36 36),(R (R (R Z5692 u36 36) u100 100) u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6757,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z514,Z4734,Z514,Z514⟩,⟨(R Z1340 u94 94),(R Z5420 u93 93),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2291 u107 107),(R Z5832 u117 117),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3501,(R Z6995 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4936 u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1571,(R Z5510 u93 93),Z1571,Z1571⟩,⟨(R u121 Z2542 121),Z6144,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3789,Z7682,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z194,Z4292,Z194,Z194⟩,⟨(R u84 Z1004 84),(R (R (R Z5223 u36 36) u93 93) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1925,Z5632,Z1925,Z1925⟩,⟨Z2920,(R Z6556 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z367 71),Z4524,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,(R Z5323 u117 117),Z1182,Z1182⟩,⟨(R u57 Z2099 57),(R Z5708 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6797,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4801 u36 36) u100 100),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1391,Z5436,Z1391,Z1391⟩,⟨(R u126 Z2380 126),(R (R Z5865 u117 117) u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3575,(R Z7248 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u80 Z796 80),Z4955,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u80 Z1638 80),(R (R (R Z5526 u36 36) u93 93) u100 100),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2612 u116 116),Z6224,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3859,(R Z7767 u28 28),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,Z7791,(R u1 Z5 1)⟩,⟨(R u80 Z801 80),(R Z4962 u117 117),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5531 u36 36) u93 93) u100 100) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2626,Z6248,Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4316 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5228 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5644,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6580,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4556 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1202,(R Z5330 u93 93),Z1202,Z1202⟩,⟨(R u121 Z2128 121),(R Z5731 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,Z6809,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z579 80),(R (R Z4817 u93 93) u107 107),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1423,Z5441,Z1423,Z1423⟩,⟨(R u126 Z2390 126),(R (R Z5870 u117 117) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3610,Z7283,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4004 u36 36) u100 100),Z7850,(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R Z4987 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,(R Z5561 u93 93),Z1743,Z1743⟩,⟨Z2677,Z6368,Z2677,Z2677⟩⟩,⟨⟨Z294,(R Z4384 u93 93),Z294,Z294⟩,⟨(R Z1072 u117 117),Z5245,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),(R (R Z5665 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),Z6656,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z454,(R Z4633 u117 117),Z454,Z454⟩,⟨Z1223,(R (R Z5352 u36 36) u100 100),Z1223,Z1223⟩,⟨Z2187,(R Z5778 u127 127),Z2187,Z2187⟩,⟨Z3357,Z6833,Z3357,Z3357⟩⟩,⟨⟨Z615,(R (R Z4844 u36 36) u100 100),Z615,Z615⟩,⟨Z1443,(R Z5460 u117 117),Z1443,Z1443⟩,⟨Z2431,Z6012,Z2431,Z2431⟩,⟨Z3672,Z7513,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4104,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z903 84),(R Z5023 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1788 u36 36),(R (R Z5581 u93 93) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2833,(R Z6444 u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4424 u36 36) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1123 u94 94),Z5270,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),(R (R Z5681 u36 36) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),Z6720,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z486,(R Z4706 u127 127),Z486,Z486⟩,⟨(R Z1282 u93 93),Z5394,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2249,(R (R Z5807 u107 107) u117 117),Z2249,Z2249⟩,⟨Z3430,(R Z6883 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z683,Z4922,Z683,Z683⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5495 u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u80 Z2493 80),Z6084,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3758,Z7622,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4244,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z945 84),Z5203,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1894,(R Z5608 u107 107),Z1894,Z1894⟩,⟨(R Z2876 u127 127),Z6508,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4486 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R Z5308 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2076,(R (R (R Z5697 u36 36) u100 100) u127 127),Z2076,Z2076⟩,⟨(R (R Z3119 u116 116) u128 128),Z6767,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z540,(R Z4770 u93 93),Z540,Z540⟩,⟨(R Z1365 u28 28),(R Z5425 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,Z5840,Z2310,Z2310⟩,⟨Z3521,Z7047,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z745 71),Z4942,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1584,(R Z5515 u93 93),Z1584,Z1584⟩,⟨Z2576,Z6172,Z2576,Z2576⟩,⟨Z3821,(R Z7737 u28 28),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R Z7796 u116 116),(R u1 Z13 1)⟩,⟨(R u80 Z806 80),(R Z4969 u93 93),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u65 Z1692 65),(R (R Z5541 u93 93) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,Z6264,Z2652,Z2652⟩⟩,⟨⟨Z247,Z4328,Z247,Z247⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5232 u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1957,(R Z5651 u127 127),Z1957,Z1957⟩,⟨(R u57 Z2945 57),(R Z6596 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4580,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1206,(R Z5335 u93 93),Z1206,Z1206⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5746 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3324,Z6817,Z3324,Z3324⟩⟩,⟨⟨(R u80 Z585 80),(R Z4823 u93 93),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1427,(R (R (R Z5445 u36 36) u100 100) u107 107),Z1427,Z1427⟩,⟨Z2401,Z5960,Z2401,Z2401⟩,⟨Z3635,Z7325,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R (R (R Z4993 u36 36) u100 100) u107 107),Z864,Z864⟩,⟨Z1756,(R (R Z5565 u93 93) u127 127),Z1756,Z1756⟩,⟨(R (R Z2744 u54 54) u61 61),Z6392,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z298,(R Z4396 u93 93),Z298,Z298⟩,⟨Z1076,(R (R (R Z5249 u36 36) u100 100) u107 107),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R (R Z5669 u36 36) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z6680,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z470,(R Z4646 u127 127),Z470,Z470⟩,⟨(R u84 Z1227 84),(R (R Z5356 u36 36) u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2198,(R Z5787 u127 127),Z2198,Z2198⟩,⟨Z3378,(R Z6842 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z623,(R (R (R Z4848 u36 36) u100 100) u127 127),Z623,Z623⟩,⟨Z1461,(R Z5469 u117 117),Z1461,Z1461⟩,⟨(R (R Z2452 u107 107) u127 127),Z6028,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3696,Z7572,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4200 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,(R Z5047 u117 117),Z907,Z907⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5585 u93 93) u127 127),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2839,Z6460,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z324 71),Z4448,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1128 u94 94),(R (R Z5284 u107 107) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2024,(R (R Z5685 u36 36) u100 100),Z2024,Z2024⟩,⟨(R u57 Z3033 57),Z6727,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z490,(R Z4716 u117 117),Z490,Z490⟩,⟨(R (R Z1312 u28 28) u58 58),Z5405,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2258,Z5818,Z2258,Z2258⟩,⟨Z3446,Z6950,Z3446,Z3446⟩⟩,⟨⟨Z705,Z4927,Z705,Z705⟩,⟨Z1557,(R Z5502 u127 127),Z1557,Z1557⟩,⟨Z2507,Z6104,Z2507,Z2507⟩,⟨Z3763,(R Z7643 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,(R Z4260 u93 93),Z141,Z141⟩,⟨Z958,Z5209,Z958,Z958⟩,⟨Z1902,(R Z5617 u107 107),Z1902,Z1902⟩,⟨Z2885,Z6524,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4500 u36 36) u100 100) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R Z5312 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u100 100),(R (R (R Z5701 u36 36) u100 100) u127 127),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6772,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4775 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1375,(R Z5429 u93 93),Z1375,Z1375⟩,⟨(R (R Z2320 u46 46) u61 61),Z5854,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3546,(R Z7136 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z751 71),Z4947,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5519 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6192,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3829,(R Z7743 u28 28),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,Z7822,(R u1 Z18 1)⟩,⟨(R u80 Z810 80),(R (R Z4975 u93 93) u117 117),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u65 Z1700 65),(R (R Z5547 u93 93) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u116 116),Z6280,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z267,(R Z4355 u117 117),Z267,Z267⟩,⟨Z1032,Z5236,Z1032,Z1032⟩,⟨Z1969,(R (R Z5657 u36 36) u100 100),Z1969,Z1969⟩,⟨(R u121 Z2950 121),Z6612,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4603 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,(R (R Z5340 u36 36) u100 100),Z1212,Z1212⟩,⟨Z2164,(R (R Z5757 u107 107) u117 117),Z2164,Z2164⟩,⟨Z3333,Z6821,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z590 80),(R Z4829 u107 107),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1432,(R (R Z5449 u36 36) u100 100),Z1432,Z1432⟩,⟨Z2411,Z5980,Z2411,Z2411⟩,⟨Z3647,(R Z7353 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,(R Z4048 u127 127),Z35,Z35⟩,⟨(R u84 Z891 84),(R (R Z4997 u36 36) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1760 u100 100),(R (R Z5571 u93 93) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2815 126),Z6408,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4406 u93 93) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 Z1081 30),(R (R Z5253 u36 36) u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1996 7),(R (R (R Z5673 u36 36) u100 100) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6700,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z478,Z4664,Z478,Z478⟩,⟨(R u57 Z1239 57),(R (R Z5360 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,(R Z5794 u107 107),Z2212,Z2212⟩,⟨Z3385,Z6853,Z3385,Z3385⟩⟩,⟨⟨(R Z646 u93 93),(R Z4864 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5477 u107 107) u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6052,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3713,(R Z7593 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4212,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,(R Z5055 u127 127),Z915,Z915⟩,⟨Z1871,(R (R Z5590 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2850,Z6476,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z328 71),Z4460,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R Z5291 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u36 36),(R (R (R Z5689 u36 36) u100 100) u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z3059 121),Z6752,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z496,Z4724,Z496,Z496⟩,⟨(R Z1337 u94 94),(R Z5416 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2287,(R Z5828 u117 117),Z2287,Z2287⟩,⟨Z3491,Z6983,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z722 7),Z4932,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1566,(R Z5507 u127 127),Z1566,Z1566⟩,⟨(R u57 Z2524 57),Z6128,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3780,(R Z7658 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4276,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z999 84),(R Z5218 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1922 u117 117),Z5627,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6544 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4510 u36 36) u100 100) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),Z5319,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R (R Z5705 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3207 126),Z6776,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z561,(R (R Z4787 u36 36) u100 100),Z561,Z561⟩,⟨Z1388,Z5433,Z1388,Z1388⟩,⟨Z2346,(R Z5861 u127 127),Z2346,Z2346⟩,⟨Z3568,Z7226,Z3568,Z3568⟩⟩,⟨⟨(R u80 Z790 80),(R Z4952 u93 93),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1606,(R (R (R (R Z5523 u36 36) u93 93) u100 100) u107 107),Z1606,Z1606⟩,⟨(R Z2608 u116 116),Z6208,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3837,(R Z7756 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3988,Z7837,(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z4981,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1706,Z1706⟩,⟨Z2665,Z6352,Z2665,Z2665⟩⟩,⟨⟨Z271,(R Z4372 u93 93),Z271,Z271⟩,⟨Z1044,Z5241,Z1044,Z1044⟩,⟨Z1974,(R (R Z5661 u36 36) u100 100),Z1974,Z1974⟩,⟨(R u121 Z2954 121),Z6636,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z440,Z4624,Z440,Z440⟩,⟨(R u84 Z1219 84),(R Z5348 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2180,Z5771,Z2180,Z2180⟩,⟨Z3341,Z6826,Z3341,Z3341⟩⟩,⟨⟨Z602,(R (R Z4839 u36 36) u100 100),Z602,Z602⟩,⟨Z1436,(R (R (R Z5453 u36 36) u100 100) u127 127),Z1436,Z1436⟩,⟨Z2418,Z5996,Z2418,Z2418⟩,⟨Z3665,Z7369,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4074 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,(R (R (R Z5001 u36 36) u100 100) u127 127),Z897,Z897⟩,⟨(R Z1764 u100 100),(R (R Z5576 u93 93) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2825,Z6428,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),(R Z4416 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,(R (R (R Z5257 u36 36) u100 100) u127 127),Z1103,Z1103⟩,⟨(R u71 Z2012 71),(R (R (R Z5677 u36 36) u100 100) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3019 57),Z6714,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z482,(R Z4695 u117 117),Z482,Z482⟩,⟨(R u121 Z1270 121),Z5379,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,(R Z5800 u107 107),Z2243,Z2243⟩,⟨Z3422,Z6863,Z3422,Z3422⟩⟩,⟨⟨Z652,Z4891,Z652,Z652⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5483,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u80 Z2484 80),Z6068,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3735,Z7612,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4228,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z5196 u36 36) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1879,(R (R (R Z5594 u36 36) u100 100) u117 117),Z1879,Z1879⟩,⟨(R (R Z2872 u117 117) u127 127),Z6492,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4474 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R Z5303 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2059,(R (R Z5693 u36 36) u100 100),Z2059,Z2059⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6758,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z515,(R Z4737 u93 93),Z515,Z515⟩,⟨Z1341,(R Z5421 u93 93),Z1341,Z1341⟩,⟨(R (R Z2292 u100 100) u107 107),(R (R Z5834 u117 117) u127 127),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3503,(R Z6996 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4938 u93 93),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1574,(R Z5511 u93 93),Z1574,Z1574⟩,⟨(R u121 Z2547 121),Z6148,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3803,(R Z7687 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4296,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5224 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1928,Z5638,Z1928,Z1928⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z6560 u28 28),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4528,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1184,Z5324,Z1184,Z1184⟩,⟨(R u121 Z2115 121),Z5712,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6799,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z575,(R Z4809 u117 117),Z575,Z575⟩,⟨Z1392,Z5437,Z1392,Z1392⟩,⟨(R u126 Z2382 126),Z5866,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3579,(R Z7253 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u80 Z797 80),Z4956,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u80 Z1640 80),(R (R (R Z5527 u36 36) u93 93) u100 100),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2613,(R Z6228 u116 116),Z2613,Z2613⟩,⟨Z3860,(R (R Z7768 u28 28) u116 116),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R Z7792 u116 116),(R u1 Z6 1)⟩,⟨(R u80 Z803 80),(R Z4966 u93 93),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u1 Z1666 1),(R Z5534 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2631,Z6252,Z2631,Z2631⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4320,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5229 u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5646 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z6584,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4560,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u20 20),(R (R Z5331 u93 93) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2131 u107 107),Z5733,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3320,Z6811,Z3320,Z3320⟩⟩,⟨⟨Z582,(R Z4818 u93 93),Z582,Z582⟩,⟨Z1424,(R Z5442 u127 127),Z1424,Z1424⟩,⟨(R u126 Z2391 126),(R (R Z5871 u117 117) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3613,(R Z7288 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4012,(R Z7851 u116 116),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z4988,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,(R (R Z5562 u93 93) u117 117),Z1744,Z1744⟩,⟨Z2735,Z6376,Z2735,Z2735⟩⟩,⟨⟨Z295,(R (R Z4388 u93 93) u107 107),Z295,Z295⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5246 u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1984 7),(R (R Z5666 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2959 121),Z6664,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z456,(R Z4636 u117 117),Z456,Z456⟩,⟨Z1224,(R (R Z5353 u36 36) u100 100),Z1224,Z1224⟩,⟨Z2188,Z5780,Z2188,Z2188⟩,⟨Z3372,Z6835,Z3372,Z3372⟩⟩,⟨⟨Z618,(R (R (R Z4845 u36 36) u100 100) u117 117),Z618,Z618⟩,⟨(R u30 Z1449 30),(R Z5463 u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6016,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3689,(R Z7522 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4192,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),Z5036,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1790 u36 36),(R (R Z5582 u93 93) u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2834,Z6448,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z320 71),Z4428,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u94 94),Z5272,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2021 71),(R (R Z5682 u36 36) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3030 57),Z6722,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z487,(R Z4707 u127 127),Z487,Z487⟩,⟨Z1288,(R Z5396 u127 127),Z1288,Z1288⟩,⟨Z2252,(R (R Z5810 u107 107) u127 127),Z2252,Z2252⟩,⟨Z3437,Z6913,Z3437,Z3437⟩⟩,⟨⟨(R u80 Z689 80),(R Z4923 u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1553,(R Z5498 u127 127),Z1553,Z1553⟩,⟨(R u80 Z2495 80),Z6092,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3759,Z7629,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4248,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),Z5206,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1895,Z5611,Z1895,Z1895⟩,⟨(R (R Z2877 u117 117) u127 127),Z6512,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4492 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R (R Z5309 u117 117) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u100 100),(R (R (R Z5698 u36 36) u100 100) u117 117),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z3120 u128 128),Z6768,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z541 u107 107),Z4771,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1369,(R Z5426 u93 93),Z1369,Z1369⟩,⟨Z2313,(R Z5842 u127 127),Z2313,Z2313⟩,⟨Z3522,(R Z7128 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z746 71),(R Z4943 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1585,(R Z5516 u93 93),Z1585,Z1585⟩,⟨(R (R Z2581 u54 54) u58 58),Z6180,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3823,(R Z7738 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,Z7812,(R u1 Z15 1)⟩,⟨(R u80 Z807 80),(R (R Z4970 u93 93) u107 107),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u65 Z1694 65),(R (R Z5542 u93 93) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,Z6268,Z2657,Z2657⟩⟩,⟨⟨Z261,Z4340,Z261,Z261⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5233 u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1960,(R Z5652 u127 127),Z1960,Z1960⟩,⟨(R u57 Z2946 57),Z6600,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4588 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u20 20),(R (R Z5336 u93 93) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5751 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3325,Z6818,Z3325,Z3325⟩⟩,⟨⟨Z587,(R (R Z4825 u93 93) u127 127),Z587,Z587⟩,⟨(R u84 Z1428 84),(R (R Z5446 u36 36) u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2402,Z5964,Z2402,Z2402⟩,⟨Z3642,Z7329,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4032,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,(R (R Z4994 u36 36) u100 100),Z873,Z873⟩,⟨Z1757,(R Z5566 u93 93),Z1757,Z1757⟩,⟨(R u126 Z2809 126),(R Z6396 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4402 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1077,(R (R Z5250 u36 36) u100 100),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R (R Z5670 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z6684 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z472,(R Z4648 u127 127),Z472,Z472⟩,⟨Z1228,(R (R Z5357 u36 36) u100 100),Z1228,Z1228⟩,⟨Z2207,(R Z5790 u107 107),Z2207,Z2207⟩,⟨Z3380,Z6848,Z3380,Z3380⟩⟩,⟨⟨Z625,Z4849,Z625,Z625⟩,⟨Z1464,(R Z5473 u107 107),Z1464,Z1464⟩,⟨(R (R Z2453 u107 107) u127 127),Z6036,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3707,Z7575,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4204,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,Z5048,Z908,Z908⟩,⟨(R Z1814 u100 100),(R (R Z5586 u93 93) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2842,Z6464,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z325 71),Z4452,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,Z5286,Z1129,Z1129⟩,⟨Z2030,(R (R (R Z5686 u36 36) u100 100) u127 127),Z2030,Z2030⟩,⟨(R u57 Z3034 57),Z6728,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z491,(R (R Z4718 u117 117) u127 127),Z491,Z491⟩,⟨Z1322,(R Z5407 u127 127),Z1322,Z1322⟩,⟨Z2261,(R Z5819 u117 117),Z2261,Z2261⟩,⟨Z3447,Z6970,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),(R Z4928 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1560,(R Z5503 u117 117),Z1560,Z1560⟩,⟨(R u57 Z2509 57),Z6108,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3775,(R Z7645 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4264,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z969,(R (R Z5210 u36 36) u100 100),Z969,Z969⟩,⟨Z1919,(R Z5619 u107 107),Z1919,Z1919⟩,⟨Z2888,(R Z6528 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4504 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z5313 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u100 100),(R (R (R Z5702 u36 36) u100 100) u117 117),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u126 Z3197 126),Z6773,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z546,Z4776,Z546,Z546⟩,⟨Z1381,(R (R Z5430 u93 93) u127 127),Z1381,Z1381⟩,⟨Z2342,Z5855,Z2342,Z2342⟩,⟨Z3547,(R Z7178 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u80 Z785 80),(R Z4948 u117 117),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5520 u93 93) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2596,(R Z6196 u28 28),Z2596,Z2596⟩,⟨Z3830,(R Z7745 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3966,(R Z7830 u116 116),(R u65 Z20 65)⟩,⟨Z811,(R Z4976 u93 93),Z811,Z811⟩,⟨(R u65 Z1701 65),(R Z5548 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2662 u116 116),Z6284,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z268,(R Z4356 u117 117),Z268,Z268⟩,⟨Z1034,Z5237,Z1034,Z1034⟩,⟨Z1971,(R (R Z5658 u36 36) u100 100),Z1971,Z1971⟩,⟨(R u121 Z2951 121),Z6620,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4604 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1213 84),Z5344,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2166,(R Z5758 u107 107),Z2166,Z2166⟩,⟨Z3335,Z6822,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z591 80),Z4832,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1433,(R (R (R Z5450 u36 36) u100 100) u117 117),Z1433,Z1433⟩,⟨Z2413,Z5984,Z2413,Z2413⟩,⟨Z3649,(R Z7359 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4056,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),(R (R (R Z4998 u36 36) u100 100) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1761 u100 100),(R (R Z5573 u93 93) u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2816 126),(R Z6412 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4407 u93 93) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,(R (R (R Z5254 u36 36) u100 100) u117 117),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R (R (R Z5674 u36 36) u100 100) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6704 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z479,Z4668,Z479,Z479⟩,⟨(R u57 Z1242 57),(R (R Z5361 u36 36) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,(R (R Z5795 u107 107) u127 127),Z2213,Z2213⟩,⟨Z3386,Z6855,Z3386,Z3386⟩⟩,⟨⟨(R Z649 u93 93),Z4865,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5479 u107 107),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6056,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3715,(R Z7596 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4216,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,Z5193,Z917,Z917⟩,⟨Z1873,(R (R Z5591 u36 36) u100 100),Z1873,Z1873⟩,⟨Z2851,Z6480,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z329 71),Z4464,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z5298,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u36 36),(R (R Z5690 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3071,Z6755,Z3071,Z3071⟩⟩,⟨⟨Z499,(R Z4728 u127 127),Z499,Z499⟩,⟨Z1338,(R Z5418 u93 93),Z1338,Z1338⟩,⟨(R (R Z2289 u100 100) u107 107),Z5829,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3498,(R Z6992 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z723 7),(R Z4933 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1568,(R Z5508 u127 127),Z1568,Z1568⟩,⟨(R u121 Z2535 121),(R Z6132 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3782,Z7659,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4280 u107 107),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1001 84),(R Z5221 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1923 u117 117),(R Z5628 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2907,(R Z6548 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4512 u36 36) u100 100) u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1175 71),Z5320,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),(R (R (R Z5706 u36 36) u100 100) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6794,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4790 u107 107),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1389,(R Z5434 u107 107),Z1389,Z1389⟩,⟨Z2347,(R Z5863 u117 117),Z2347,Z2347⟩,⟨Z3570,Z7232,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z791 80),Z4953,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u30 Z1608 30),(R (R (R Z5524 u36 36) u93 93) u100 100),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2610 u116 116),Z6212,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3854,(R (R Z7764 u28 28) u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3996 u93 93),(R Z7842 u116 116),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R Z4982 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1712,Z1712⟩,⟨Z2667,Z6356,Z2667,Z2667⟩⟩,⟨⟨Z287,(R (R (R Z4374 u36 36) u93 93) u100 100),Z287,Z287⟩,⟨Z1046,Z5242,Z1046,Z1046⟩,⟨Z1975,(R (R (R Z5662 u36 36) u100 100) u127 127),Z1975,Z1975⟩,⟨(R u121 Z2955 121),Z6644,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z443,Z4628,Z443,Z443⟩,⟨(R u84 Z1220 84),Z5349,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2183,Z5772,Z2183,Z2183⟩,⟨Z3351,Z6828,Z3351,Z3351⟩⟩,⟨⟨Z606,(R (R (R Z4840 u36 36) u100 100) u107 107),Z606,Z606⟩,⟨(R u84 Z1437 84),(R Z5455 u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2423,Z6000,Z2423,Z2423⟩,⟨Z3666,Z7382,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4076 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z899,(R Z5003 u107 107),Z899,Z899⟩,⟨Z1765,(R (R Z5577 u93 93) u117 117),Z1765,Z1765⟩,⟨Z2826,Z6432,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4418 u93 93) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,Z5260,Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R (R (R Z5678 u36 36) u100 100) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),Z6715,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z483,(R Z4696 u117 117),Z483,Z483⟩,⟨(R u121 Z1271 121),(R Z5382 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2245,(R Z5802 u107 107),Z2245,Z2245⟩,⟨Z3425,Z6868,Z3425,Z3425⟩⟩,⟨⟨Z657,(R Z4893 u127 127),Z657,Z657⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5484 u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2485,Z6072,Z2485,Z2485⟩,⟨Z3738,Z7615,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4232,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),Z5197,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1885,(R (R Z5595 u36 36) u100 100),Z1885,Z1885⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6496 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4478 u36 36) u100 100) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),Z5304,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2064,(R (R (R Z5694 u36 36) u100 100) u117 117),Z2064,Z2064⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6760,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z519,Z4738,Z519,Z519⟩,⟨Z1358,(R (R Z5422 u93 93) u107 107),Z1358,Z1358⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5836 u127 127),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3505,(R Z6998 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4939,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1577,(R (R Z5512 u93 93) u107 107),Z1577,Z1577⟩,⟨(R u121 Z2548 121),Z6152,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3805,(R Z7732 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4300 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5225 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1931,(R Z5639 u117 117),Z1931,Z1931⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6568 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4533,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1196,(R Z5327 u93 93),Z1196,Z1196⟩,⟨(R u121 Z2117 121),(R Z5713 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6800,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z576,(R Z4813 u93 93),Z576,Z576⟩,⟨Z1393,Z5438,Z1393,Z1393⟩,⟨(R u126 Z2384 126),(R Z5867 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3591,(R Z7256 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u80 Z798 80),(R Z4957 u107 107),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u80 Z1649 80),(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2619,Z6232,Z2619,Z2619⟩,⟨Z3861,Z7775,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,Z7793,(R u1 Z7 1)⟩,⟨(R u80 Z804 80),(R (R (R Z4967 u36 36) u93 93) u100 100),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u1 Z1672 1),(R Z5537 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z6256 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4322 u36 36) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5230 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1951,(R Z5647 u117 117),Z1951,Z1951⟩,⟨(R u57 Z2940 57),Z6588,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4564,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1204 u20 20),(R Z5333 u93 93),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2136,(R Z5742 u127 127),Z2136,Z2136⟩,⟨Z3321,Z6812,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z583 80),(R Z4820 u93 93),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u84 Z1425 84),(R (R Z5443 u36 36) u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2393 126),(R Z5872 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3620,(R Z7292 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4016 u107 107),(R Z7852 u116 116),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z4989,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,(R Z5563 u93 93),Z1746,Z1746⟩,⟨(R (R Z2740 u54 54) u61 61),Z6380,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z296,(R Z4390 u93 93),Z296,Z296⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5247 u36 36) u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),(R (R Z5667 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),(R Z6668 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z459,Z4640,Z459,Z459⟩,⟨(R u84 Z1225 84),(R (R (R Z5354 u36 36) u100 100) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2194,Z5781,Z2194,Z2194⟩,⟨Z3373,(R Z6839 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z620,(R (R Z4846 u36 36) u100 100),Z620,Z620⟩,⟨(R u30 Z1450 30),(R Z5464 u107 107),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6020,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3690,(R Z7568 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4196,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z905 84),Z5044,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1791,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1791,Z1791⟩,⟨Z2836,Z6452,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z321 71),(R Z4436 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1126 u94 94),(R Z5278 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2022 71),(R (R (R Z5683 u36 36) u100 100) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),Z6724,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z488,(R Z4708 u127 127),Z488,Z488⟩,⟨(R u30 Z1293 30),Z5397,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2254,(R (R Z5815 u107 107) u127 127),Z2254,Z2254⟩,⟨Z3439,Z6920,Z3439,Z3439⟩⟩,⟨⟨(R u80 Z691 80),Z4924,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1554,(R Z5499 u117 117),Z1554,Z1554⟩,⟨(R u80 Z2498 80),(R Z6096 u116 116),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3760,Z7631,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4252 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),(R Z5207 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1897,Z5614,Z1897,Z1897⟩,⟨Z2878,Z6516,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4495 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),Z5310,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2078 u100 100),(R (R Z5699 u36 36) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z3121 u116 116),Z6770,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4772 u36 36) u100 100),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1372,(R (R Z5427 u93 93) u117 117),Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5852 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3524,(R Z7133 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z748 71),Z4945,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1600 u93 93),(R (R Z5517 u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6184,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3824,(R Z7740 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R Z7817 u116 116),(R u1 Z16 1)⟩,⟨(R u80 Z808 80),(R Z4972 u93 93),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u65 Z1695 65),(R Z5545 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z6272,Z2658,Z2658⟩⟩,⟨⟨Z262,Z4352,Z262,Z262⟩,⟨Z1023,(R (R Z5234 u93 93) u127 127),Z1023,Z1023⟩,⟨Z1962,(R (R (R Z5654 u36 36) u100 100) u107 107),Z1962,Z1962⟩,⟨(R u57 Z2947 57),Z6604,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4592 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1208 u20 20),(R Z5337 u93 93),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5755 u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3326,(R Z6819 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z588,(R (R Z4826 u36 36) u100 100),Z588,Z588⟩,⟨(R u84 Z1429 84),(R (R Z5447 u36 36) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2404,Z5968,Z2404,Z2404⟩,⟨Z3644,Z7331,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4040,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R (R Z4995 u36 36) u100 100),Z882,Z882⟩,⟨Z1758,(R (R Z5568 u93 93) u117 117),Z1758,Z1758⟩,⟨(R u126 Z2812 126),Z6400,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4404 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 Z1078 30),(R (R Z5251 u36 36) u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1993 7),(R (R (R Z5671 u36 36) u100 100) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),Z6688,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z473,Z4652,Z473,Z473⟩,⟨Z1232,(R (R Z5358 u36 36) u100 100),Z1232,Z1232⟩,⟨Z2209,(R Z5791 u107 107),Z2209,Z2209⟩,⟨Z3382,Z6849,Z3382,Z3382⟩⟩,⟨⟨Z629,Z4862,Z629,Z629⟩,⟨(R Z1473 u61 61),(R Z5475 u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2454,Z6040,Z2454,Z2454⟩,⟨Z3708,Z7577,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4206 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,(R Z5050 u127 127),Z909,Z909⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5588 u36 36) u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2848,Z6468,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z326 71),(R Z4455 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),Z5287,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2044,(R (R Z5687 u36 36) u100 100),Z2044,Z2044⟩,⟨(R u121 Z3046 121),Z6745,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z492,(R (R Z4719 u117 117) u127 127),Z492,Z492⟩,⟨Z1328,Z5409,Z1328,Z1328⟩,⟨Z2280,Z5821,Z2280,Z2280⟩,⟨Z3488,(R Z6972 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z719 7),Z4929,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1563,(R Z5504 u117 117),Z1563,Z1563⟩,⟨(R u57 Z2512 57),Z6120,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3776,(R (R Z7650 u28 28) u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4266 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z997 84),(R Z5213 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1920 u117 117),(R (R Z5621 u107 107) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2897,Z6532,Z2897,Z2897⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4506 u36 36) u100 100),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1171 71),(R (R Z5315 u36 36) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R (R (R Z5703 u36 36) u100 100) u117 117),Z2083,Z2083⟩,⟨(R u126 Z3198 126),Z6774,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z548,(R Z4783 u127 127),Z548,Z548⟩,⟨Z1384,(R (R Z5431 u36 36) u100 100),Z1384,Z1384⟩,⟨Z2344,(R Z5858 u117 117),Z2344,Z2344⟩,⟨Z3550,Z7179,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z787 80),Z4949,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1604 u127 127),(R (R (R Z5521 u36 36) u93 93) u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2605,Z6200,Z2605,Z2605⟩,⟨Z3833,(R Z7753 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3976,Z7831,(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z4977 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R (R Z5551 u93 93) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2663 u116 116),(R Z6288 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z269,Z4364,Z269,Z269⟩,⟨Z1038,(R Z5238 u107 107),Z1038,Z1038⟩,⟨Z1972,(R (R (R Z5659 u36 36) u100 100) u117 117),Z1972,Z1972⟩,⟨(R u121 Z2952 121),Z6628,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4616 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1215 84),Z5346,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2171,(R Z5759 u107 107),Z2171,Z2171⟩,⟨Z3337,Z6823,Z3337,Z3337⟩⟩,⟨⟨Z596,(R Z4834 u117 117),Z596,Z596⟩,⟨(R u84 Z1434 84),(R (R Z5451 u36 36) u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2415,Z5988,Z2415,Z2415⟩,⟨Z3651,Z7363,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4060,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z894 84),(R (R Z4999 u36 36) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1762 u100 100),(R Z5574 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2818 126),Z6416,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4408 u93 93) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u30 Z1087 30),(R (R Z5255 u36 36) u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2007 71),(R (R (R Z5675 u36 36) u100 100) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6708,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z480,(R Z4672 u127 127),Z480,Z480⟩,⟨(R u57 Z1248 57),(R (R (R Z5362 u36 36) u100 100) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2214,(R Z5796 u107 107),Z2214,Z2214⟩,⟨Z3388,Z6856,Z3388,Z3388⟩⟩,⟨⟨(R Z650 u93 93),Z4866,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5480 u107 107) u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6060,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3716,Z7602,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4220 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z932,(R Z5194 u93 93),Z932,Z932⟩,⟨Z1874,(R (R Z5592 u36 36) u100 100),Z1874,Z1874⟩,⟨Z2857,Z6484,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z330 71),(R Z4468 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5299 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2054,(R (R Z5691 u36 36) u100 100),Z2054,Z2054⟩,⟨(R (R Z3092 u58 58) u64 64),Z6756,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z503,(R Z4732 u127 127),Z503,Z503⟩,⟨(R Z1339 u94 94),(R (R (R Z5419 u36 36) u93 93) u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z5831 u127 127),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3500,(R Z6993 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z725 7),Z4935,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1569,(R (R (R Z5509 u36 36) u93 93) u100 100),Z1569,Z1569⟩,⟨(R u121 Z2541 121),Z6136,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3784,Z7672,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4284,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1002 84),(R Z5222 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1924,(R Z5631 u127 127),Z1924,Z1924⟩,⟨Z2914,(R Z6552 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z366 71),Z4516,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1177,Z5322,Z1177,Z1177⟩,⟨(R u57 Z2097 57),(R (R (R Z5707 u36 36) u100 100) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3231,Z6795,Z3231,Z3231⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4793,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1390,Z5435,Z1390,Z1390⟩,⟨(R u126 Z2377 126),(R Z5864 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3572,Z7235,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4954 u36 36) u100 100),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1637,(R (R (R Z5525 u36 36) u93 93) u100 100),Z1637,Z1637⟩,⟨Z2611,Z6216,Z2611,Z2611⟩,⟨Z3858,(R Z7765 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4000,Z7843,(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4985,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,(R Z5559 u93 93),Z1729,Z1729⟩,⟨Z2668,Z6360,Z2668,Z2668⟩⟩,⟨⟨Z290,(R (R (R Z4376 u36 36) u93 93) u100 100),Z290,Z290⟩,⟨Z1047,(R Z5243 u117 117),Z1047,Z1047⟩,⟨Z1976,(R (R (R Z5663 u36 36) u100 100) u107 107),Z1976,Z1976⟩,⟨(R u121 Z2956 121),(R Z6648 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z452,Z4630,Z452,Z452⟩,⟨(R u84 Z1221 84),Z5350,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2185,Z5774,Z2185,Z2185⟩,⟨Z3352,Z6830,Z3352,Z3352⟩⟩,⟨⟨Z609,(R (R Z4842 u36 36) u100 100),Z609,Z609⟩,⟨(R u84 Z1438 84),Z5456,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2425,Z6004,Z2425,Z2425⟩,⟨Z3668,Z7387,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4084,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),Z5015,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1779,(R Z5578 u93 93),Z1779,Z1779⟩,⟨Z2827,Z6436,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4420 u93 93) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,(R Z5267 u127 127),Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R (R (R (R Z5679 u36 36) u100 100) u107 107) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),Z6717,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z484,Z4700,Z484,Z484⟩,⟨(R u121 Z1276 121),(R Z5384 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2246,(R Z5804 u107 107),Z2246,Z2246⟩,⟨Z3427,Z6871,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z679 80),Z4895,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5487 u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u80 Z2487 80),Z6076,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3754,Z7617,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4236,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u20 20),Z5200,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1888,(R (R Z5596 u36 36) u100 100),Z1888,Z1888⟩,⟨(R Z2874 u117 117),Z6500,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z334,(R (R (R Z4480 u36 36) u100 100) u107 107),Z334,Z334⟩,⟨(R u7 Z1148 7),(R Z5306 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2070,(R (R Z5695 u36 36) u100 100),Z2070,Z2070⟩,⟨Z3107,Z6761,Z3107,Z3107⟩⟩,⟨⟨Z522,(R Z4747 u117 117),Z522,Z522⟩,⟨(R Z1363 u28 28),(R Z5423 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2294 u100 100),(R Z5837 u127 127),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3517,(R Z7036 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4940 u36 36) u100 100),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1578,(R Z5513 u93 93),Z1578,Z1578⟩,⟨(R Z2556 u117 117),Z6160,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3806,(R Z7734 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4304,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1010 84),(R (R Z5226 u93 93) u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1937,(R Z5642 u127 127),Z1937,Z1937⟩,⟨(R Z2928 u128 128),Z6572,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z370 71),Z4548,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1197,(R (R (R Z5328 u36 36) u93 93) u100 100),Z1197,Z1197⟩,⟨(R u121 Z2119 121),(R Z5717 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,Z6803,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z577 80),(R (R (R Z4814 u36 36) u93 93) u100 100),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1421,(R Z5439 u117 117),Z1421,Z1421⟩,⟨(R u126 Z2386 126),(R Z5868 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3608,Z7262,Z3608,Z3608⟩⟩,⟨⟨(R u80 Z799 80),Z4959,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z5529 u36 36) u93 93) u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2620,Z6240,Z2620,Z2620⟩,⟨Z3862,Z7779,Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39498 ok39498)
