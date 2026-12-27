import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s25663 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490133) (lf 90117) (lf 90117)) (node (lf 1315079680977813508) (lf 1117009263874179096) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 8634058124478159274122) (lf 1053954470104891464) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108203214782563847118569510) (lf 8560262112390119358490) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 614411) (lf 100064886702104) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 126456051843126) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 972854493581082636) (lf 6107603027) (lf 6107603027)) (lf 15906480301)) (node (node (lf 117110136283283) (lf 98965375221812) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705079) (lf 8633913990591875072044) (lf 8120705079) (lf 8120705079)) (node (lf 48934106505241) (lf 7674611221371986198536) (lf 48934106505241) (lf 48934106505241)) (lf 7986798679)) (node (node (lf 33537051025429) (lf 1116978477548142616) (lf 33537051025429) (lf 33537051025429)) (node (lf 8338874188302428700867) (lf 8265105214304626065460) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321431) (lf 7969759128750899150860) (lf 15101321431) (lf 15101321431)) (lf 3244315))) (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 819750800901554310) (lf 136349911810076) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301325) (lf 1035947767908483144) (lf 121510062301325) (lf 121510062301325)) (node (lf 8781695141208057757862) (lf 7674737338654227218470) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046286980775231620) (lf 774704907143184412) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124835161333661712) (lf 131954281152576) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 119311307530437) (lf 118755510911038) (lf 119311307530437) (lf 119311307530437)) (lf 16040943847)) (node (node (lf 84023517546404981246148614) (lf 864793392365174842) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178115550791936065562) (lf 8855355984270085161004) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454570708) (lf 8560199052099731406856) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 16712122600)) (node (node (lf 2214846487) (lf 837764092583575576) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 8043645207327418089526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401054597152) (lf 7305604288900155785236) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 3408241) (lf 2483134469) (lf 2483134469)) (node (lf 129205167055019) (lf 1008892084880998428) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989319) (lf 8634058123372137234508) (lf 6375989319) (lf 6375989319)) (node (lf 61030076604459) (lf 7305793455477668479024) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 12214919222) (lf 1695919) (lf 1695919)) (node (lf 12148170899) (lf 128657088397396) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470535) (lf 7231754255613330292744) (lf 52232641470535) (lf 52232641470535)) (lf 13577312605488242360368)) (node (node (lf 48929945346057) (lf 123154362794056) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094009373) (lf 7822239241346715402292) (lf 4094009373) (lf 4094009373)) (node (lf 121510733373595) (lf 7453151215494289850380) (lf 121510733373595) (lf 121510733373595)) (lf 2015454)) (node (node (lf 35736342732825) (lf 864791188308672536) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933703852103) (lf 8633995060882726027318) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892579) (lf 5903651740395191353366) (lf 1892579) (lf 1892579)) (lf 3244351))) (node (node (node (lf 1122439) (lf 3375485) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 100067638165556) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 9150593983432754987092) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 8560226107782356140102) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 810742500255236140) (lf 14161191059) (lf 14161191059)) (node (lf 4228309031) (lf 810742495758942252) (lf 4228309031) (lf 4228309031)) (node (lf 135804653068487) (lf 5903651732698609958920) (lf 135804653068487) (lf 135804653068487)) (lf 811091)) (node (node (lf 120407194837147) (lf 1008923973604081750) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953452704) (lf 1008905279020531764) (lf 12953452704) (lf 12953452704)) (node (lf 14832804045) (lf 6272586616372495335436) (lf 14832804045) (lf 14832804045)) (lf 3260685)) (node (node (lf 2617548835) (lf 112155286896664) (lf 2617548835) (lf 2617548835)) (node (lf 99135754527527676485877828) (lf 918839882200711232) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15637979301) (lf 7674728322658879438870) (lf 15637979301) (lf 15637979301)) (lf 3260747)))) (node (node (node (node (lf 155659) (lf 3490135) (lf 155659) (lf 155659)) (node (lf 99517413499013) (lf 1117012562409111576) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921869) (lf 1008922871206674504) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407277777063) (lf 7674728328156437577760) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1663115) (lf 9328721944) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 105565599039546) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 972859991139221526) (lf 14295916739) (lf 14295916739)) (lf 110620845065368920025317422)) (node (node (lf 117110136283269) (lf 1053941278180196404) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120606745) (lf 7896071249239915102252) (lf 8120606745) (lf 8120606745)) (node (lf 53332287332377) (lf 7305703361494888349704) (lf 53332287332377) (lf 53332287332377)) (lf 16712130791)) (node (node (lf 88521223397525) (lf 12482723864) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953868503918561476612) (lf 8486484157588052852788) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 14967070927) (lf 8560172032700990390284) (lf 14967070927) (lf 14967070927)) (lf 3178785))) (node (node (node (lf 1204363) (lf 3228009) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 774704902646890524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707800064226900869260) (lf 1035951066443415624) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908841) (lf 7969786166841337839658) (lf 1908841) (lf 1908841))) (node (node (lf 385035) (lf 864776899690758172) (lf 385035) (lf 385035)) (node (lf 132504104607917) (lf 14630469704) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510599237829) (lf 936859781019861066) (lf 121510599237829) (lf 121510599237829)) (lf 16040911055)) (node (node (lf 118209782145171) (lf 981886982677020730) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550750362) (lf 9150548925446248644652) (lf 12550750362) (lf 12550750362)) (node (lf 136354476007638) (lf 8560262102494514708488) (lf 136354476007638) (lf 136354476007638)) (lf 1007723)) (node (node (lf 4228112411) (lf 1116987273641295896) (lf 4228112411) (lf 4228112411)) (node (lf 127007486173379) (lf 918834384642572342) (lf 127007486173379) (lf 127007486173379)) (node (lf 123710025179345) (lf 6493974571253223391252) (lf 123710025179345) (lf 123710025179345)) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (node (lf 8633913990596238000266) (lf 98967589650476) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448519) (lf 9150593979034708475980) (lf 14027448519) (lf 14027448519)) (node (lf 109412288167125515646877738) (lf 8560262124484747264048) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 2214731785) (lf 1105992) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 136354072559706) (lf 12550824099) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 7969624018563054534664) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 132507191877809)) (node (node (lf 5972893717) (lf 954875280517398604) (lf 5972893717) (lf 5972893717)) (node (lf 11732417495893935505438) (lf 7084387492795500675124) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 999920078253867210) (lf 8559955859918876213260) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195139)) (node (node (lf 53330676293657) (lf 1008906378532012056) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166964745) (lf 8486457137089800208438) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772475619) (lf 7453205264187376533526) (lf 15772475619) (lf 15772475619)) (lf 3227973))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907620) (lf 112162266251316) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901283135817486237712) (lf 9150639020528540401750) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194637) (lf 8560262138778398425162) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013756563) (lf 94567328710700) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 8633886968994110799916) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 7674566185375712411656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023603)) (node (node (lf 120409073901723) (lf 1117012563684425818) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033730115) (lf 7822338320538517733428) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 7969687071156861091852) (lf 1826911) (lf 1826911)) (lf 3260687)) (node (node (lf 11476967587) (lf 123151745351704) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 1053947873035092032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 127558517031076) (lf 7969903249436533407766) (lf 127558517031076) (lf 127558517031076)) (lf 3391821)))) (node (node (node (node (lf 548883) (lf 3490139) (lf 548883) (lf 548883)) (node (lf 810742502000967812) (lf 1080992560946429976) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12249124497688531386380) (lf 1117009263874179144) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 131407143526567) (lf 7969759141945038684196) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 42334217805837) (lf 119856096296984) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 12885491776) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 891800695404544032) (lf 14430134419) (lf 14430134419)) (lf 132507192090855)) (node (node (lf 954862087049461892) (lf 100064886849590) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11511308769138041061400) (lf 8633941012189639344172) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 66526963769417) (lf 7674728314962298044424) (lf 66526963769417) (lf 66526963769417)) (lf 2023639)) (node (node (lf 121506572181645) (lf 14227767320) (lf 121506572181645) (lf 121506572181645)) (node (lf 14295867589) (lf 8634085131775761973300) (lf 14295867589) (lf 14295867589)) (node (lf 8265145767599913156766) (lf 8560262104693537964044) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3441003) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 810733699665920028) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 1053968763756265544) (lf 1695823) (lf 1695823)) (node (lf 66528037642313) (lf 7969876238833885413418) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1302667) (lf 963856091493089308) (lf 1302667) (lf 1302667)) (node (lf 131954281685166) (lf 16107044936) (lf 131954281685166) (lf 131954281685166)) (node (lf 990910679573217476) (lf 1044953869060997208) (lf 990910679573217476) (lf 990910679573217476)) (lf 62129856913489)) (node (node (lf 963870386419851398) (lf 981890281211904064) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094124085) (lf 8634085127377715462188) (lf 4094124085) (lf 4094124085)) (node (lf 52232909840411) (lf 5903624713299868942348) (lf 52232909840411) (lf 52232909840411)) (lf 1007677)) (node (node (lf 6375858207) (lf 98960878764056) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177349128326) (lf 1008906378532159542) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123709890896033) (lf 7674566191972782178324) (lf 123709890896033) (lf 123709890896033)) (lf 3211569))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350187) (lf 112161729380396) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966972619) (lf 9150666036628746534988) (lf 14966972619) (lf 14966972619)) (node (lf 131407411962027) (lf 8560181070686570725444) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436088337) (lf 15033491552) (lf 5436088337) (lf 5436088337)) (node (lf 3557072917) (lf 131956831289446) (lf 3557072917) (lf 3557072917)) (node (lf 122610110881991) (lf 7969660047360073564168) (lf 122610110881991) (lf 122610110881991)) (lf 132506789224625)) (node (node (lf 5972893705) (lf 1053954472319729740) (lf 5972893705) (lf 5972893705)) (node (lf 4362592305) (lf 8043645206227906461748) (lf 4362592305) (lf 4362592305)) (node (lf 999919527894007962) (lf 6051207673089068548108) (lf 999919527894007962) (lf 999919527894007962)) (lf 3350935)) (node (node (lf 123705863954589) (lf 1116992771199516696) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120437257) (lf 8634085132875273601078) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772442787) (lf 6272631657866327261206) (lf 15772442787) (lf 15772442787)) (lf 3227975))) (node (node (node (lf 9740205143286557491204) (lf 9060286475) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1433647) (lf 123157382692916) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 9150639022727563657306) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941739) (lf 8781695132953935151192) (lf 1941739) (lf 1941739))) (node (node (lf 46731190509587) (lf 981879286095626284) (lf 46731190509587) (lf 46731190509587)) (node (lf 135252212596886) (lf 7527091331768779194412) (lf 135252212596886) (lf 135252212596886)) (node (lf 53332287348821) (lf 7231862342004387381256) (lf 53332287348821) (lf 53332287348821)) (lf 135255098540210)) (node (node (lf 8043618172539944263818) (lf 1117021359777448042) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13624713411) (lf 8855355988668131672116) (lf 13624713411) (lf 13624713411)) (node (lf 52232909938767) (lf 7453205258689818394636) (lf 52232909938767) (lf 52232909938767)) (lf 3195157)) (node (node (lf 12013854883) (lf 136347495497752) (lf 12013854883) (lf 12013854883)) (node (lf 129207314784459) (lf 8265105220901695832128) (lf 129207314784459) (lf 129207314784459)) (node (lf 57731273482311) (lf 6125039693076896153626) (lf 57731273482311) (lf 57731273482311)) (lf 3178833)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 10847144912193109417990) (lf 105563585773596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130306155323595) (lf 1053959967663112264) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407143297191) (lf 972868784883220518) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552966797) (lf 128652189450264) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215908654132681342992) (lf 119859653066816) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 936839989810561062) (lf 1744981) (lf 1744981)) (lf 16175194343)) (node (node (lf 47830836387863) (lf 981884783653765174) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638576115755) (lf 7822338316140471222316) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709622509781) (lf 7969885227341442498568) (lf 123709622509781) (lf 123709622509781)) (lf 16577650871)) (node (node (lf 990878240020267148) (lf 15435874328) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 954875284410613892) (lf 9150639001836842729524) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 53332287299617) (lf 5903651739295679725588) (lf 53332287299617) (lf 53332287299617)) (lf 3211559))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 864776895194464284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 1117021358502264904) (lf 7449747535) (lf 7449747535)) (node (lf 16712016103) (lf 7969930282029413957674) (lf 16712016103) (lf 16712016103))) (node (node (lf 1433735) (lf 1080949681804935196) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 131955086458956) (lf 3959873587) (lf 3959873587)) (node (lf 990910679573102740) (lf 5903588682303826657288) (lf 990910679573102740) (lf 990910679573102740)) (lf 62129454063665)) (node (node (lf 18143619768329) (lf 116557561364552) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362575917) (lf 9150666019036560490540) (lf 4362575917) (lf 4362575917)) (node (lf 12765696388194831515674) (lf 6493920523659648335884) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1933532)) (node (node (lf 10671579287) (lf 981883680853491736) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 7822338321638029361206) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976446263456) (lf 7674755343157132083220) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3277113))) (node (node (node (lf 73735) (lf 3473785) (lf 73735) (lf 73735)) (node (lf 33538393350157) (lf 126455380754476) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040845519) (lf 8855401042256591503444) (lf 16040845519) (lf 16040845519)) (node (lf 1071986469458690218) (lf 8560226106682844512324) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1812127763) (lf 16107233392) (lf 1812127763) (lf 1812127763)) (node (lf 12148162708) (lf 136355548954736) (lf 12148162708) (lf 12148162708)) (node (lf 135804250415255) (lf 7305586267904576503816) (lf 135804250415255) (lf 135804250415255)) (lf 1085498367650955440)) (node (node (lf 85231410240267290920763402) (lf 1008922874092453972) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362477601) (lf 918833285130944564) (lf 4362477601) (lf 4362477601)) (node (lf 14832853149) (lf 7453160222693544607756) (lf 14832853149) (lf 14832853149)) (lf 3227913)) (node (node (lf 123156108132508) (lf 954868679756480536) (lf 123156108132508) (lf 123156108132508)) (node (lf 57730333810761) (lf 8633941019886220738618) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906660549) (lf 7969759134248457289750) (lf 15906660549) (lf 15906660549)) (lf 3408201))) (node (node (node (lf 1138699) (lf 1105944) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 136351522422836) (lf 7449485359) (lf 7449485359)) (node (lf 131956429430990) (lf 9150666053121420951658) (lf 131956429430990) (lf 131956429430990)) (lf 16175177933)) (node (node (lf 46732801187861) (lf 1116987274916986924) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362526773) (lf 8633895976193365557292) (lf 4362526773) (lf 4362526773)) (node (lf 53332287348809) (lf 7305658325498614562824) (lf 53332287348809) (lf 53332287348809)) (lf 2023543)) (node (node (lf 18143888236565) (lf 864776894657298456) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 8265096207105371308084) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195735) (lf 7231871351402665394188) (lf 123710025195735) (lf 123710025195735)) (lf 3293463)) (node (node (lf 8338730055520019054755) (lf 963886874261880856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 8855491103254022799424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 57731273252903) (lf 7453205266386399789082) (lf 57731273252903) (lf 57731273252903)) (lf 3375445))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 1008923970718318616) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679437) (lf 1117004865827602504) (lf 1679437) (lf 1679437)) (node (lf 128108608643271) (lf 7453250305681208459296) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155211) (lf 102263909990424) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 128655075131446) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 972858891627593748) (lf 6107619411) (lf 6107619411)) (lf 1957999)) (node (node (lf 99516339626117) (lf 918833289358835764) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120623129) (lf 864785691287486508) (lf 8120623129) (lf 8120623129)) (node (lf 66526426882073) (lf 7969759126551875895304) (lf 66526426882073) (lf 66526426882073)) (lf 7986798647)) (node (node (lf 18143888187405) (lf 11543085080) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 8855401024664405458996) (lf 1613893) (lf 1613893)) (node (lf 15101321423) (lf 7674638245168773726220) (lf 15101321423) (lf 15101321423)) (lf 3277083))) (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 6641602571436743295004) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 1053962166686400584) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076843046387410583718) (lf 7969930279830390702118) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 253969) (lf 810733704162213916) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 136352327729216) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307530389) (lf 936857581996605510) (lf 119311307530389) (lf 119311307530389)) (lf 131407411994831)) (node (node (lf 84023517546408279848181766) (lf 102263910105146) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 102816351084699) (lf 9150503889449974857772) (lf 102816351084699) (lf 102816351084699)) (node (lf 123159866687700) (lf 7969930263337716285448) (lf 123159866687700) (lf 123159866687700)) (lf 16712122584)) (node (node (lf 4228128799) (lf 864785690750451736) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821732469624815622) (lf 8633941017687197483062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025212121) (lf 7453178241490100633620) (lf 123710025212121) (lf 123710025212121)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 1053928081825792028) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 8855419052257054507084) (lf 7449731143) (lf 7449731143)) (node (lf 58830516477995) (lf 7674728336952530599984) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 927837191354269830) (lf 12214951990) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 12550856883) (lf 136353669906516) (lf 12550856883) (lf 12550856883)) (node (lf 65427317907527) (lf 7305541231908302716936) (lf 65427317907527) (lf 65427317907527)) (lf 13577312604388730732592)) (node (node (lf 5972893719) (lf 123154631229512) (lf 5972893719) (lf 5972893719)) (node (lf 35738356244535) (lf 8043600170231632674868) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 7674512144379207122956) (lf 122610245066955) (lf 122610245066955)) (lf 1949918)) (node (node (lf 53328528777241) (lf 100060390408216) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729796874311) (lf 8855355989767643299894) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925347) (lf 8191048005539336503318) (lf 1925347) (lf 1925347)) (lf 3277119))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 102266661453876) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 9150639019429028773972) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194667) (lf 8560262136579375169606) (lf 7584194667) (lf 7584194667))) (node (node (lf 10403111059) (lf 819749699509993516) (lf 10403111059) (lf 10403111059)) (node (lf 4228309015) (lf 7527082324569524437036) (lf 4228309015) (lf 4228309015)) (node (lf 122609976533143) (lf 7969687068957837836296) (lf 122609976533143) (lf 122609976533143)) (lf 111830139851395718072385586)) (node (node (lf 102814874558611) (lf 1008926172627337306) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953452704) (lf 1053941275965325364) (lf 12953452704) (lf 12953452704)) (node (lf 14832803997) (lf 693631312589963276) (lf 14832803997) (lf 14832803997)) (lf 3162383)) (node (node (lf 2885984291) (lf 116553870278680) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 954868679756546112) (lf 1663051) (lf 1663051)) (node (lf 15906414757) (lf 7969876227838769135638) (lf 15906414757) (lf 15906414757)) (lf 3293515)))) (node (node (node (node (lf 286731) (lf 3359067) (lf 286731) (lf 286731)) (node (lf 12148121765) (lf 1053965465221333016) (lf 12148121765) (lf 12148121765)) (node (lf 42336231399437) (lf 1035944469373550664) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805324288199) (lf 7674737335355692335136) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1155085) (lf 112159514787864) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 12482838586) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 765696606900404250) (lf 14295916691) (lf 14295916691)) (lf 13503521126143666798638)) (node (node (lf 810733704834072708) (lf 1116991672963498036) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120705049) (lf 8043645201829859950636) (lf 8120705049) (lf 8120705049)) (node (lf 66526426865737) (lf 7674638242969750470664) (lf 66526426865737) (lf 66526426865737)) (lf 16712130775)) (node (node (lf 121506572230805) (lf 12885426200) (lf 121506572230805) (lf 121506572230805)) (node (lf 117111747289283) (lf 8634058110177997701172) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967070879) (lf 7674737324360576057356) (lf 14967070879) (lf 14967070879)) (lf 3211553))) (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 8633850931400998748188) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 1053965465221333064) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528037642343) (lf 972870983906476074) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647199) (lf 85771235688476) (lf 647199) (lf 647199)) (node (lf 105564995961004) (lf 15033172040) (lf 105564995961004) (lf 105564995961004)) (node (lf 121510599237781) (lf 972888578441543754) (lf 121510599237781) (lf 121510599237781)) (lf 16040911023)) (node (node (lf 819742003734659206) (lf 1008908580441292858) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 102816283967642) (lf 8486484153190006341676) (lf 102816283967642) (lf 102816283967642)) (node (lf 136354476007636) (lf 8781695088973470040072) (lf 136354476007636) (lf 136354476007636)) (lf 1007707)) (node (node (lf 6375596059) (lf 819754091852234776) (lf 6375596059) (lf 6375596059)) (node (lf 127008023044291) (lf 954863182198407222) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025179297) (lf 720657308400746516) (lf 123710025179297) (lf 123710025179297)) (lf 3326251))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 100067101294636) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966989007) (lf 9150621000632472748108) (lf 14966989007) (lf 14966989007)) (node (lf 131407546245323) (lf 1044953867785797694) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288473609) (lf 1138760) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 128657893703776) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 5534689829625983565832) (lf 122610110882003) (lf 122610110882003)) (lf 132507057856721)) (node (node (lf 2214797321) (lf 963882479772155980) (lf 2214797321) (lf 2214797321)) (node (lf 11732417495893667069982) (lf 864790089333997620) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999920078253867162) (lf 8781316788803793485836) (lf 999920078253867162) (lf 999920078253867162)) (lf 3252619)) (node (node (lf 87045020344130017658339344) (lf 1035927976698888216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729259986953) (lf 8265105215404137693238) (lf 57729259986953) (lf 57729259986953)) (node (lf 15504007363) (lf 7674566193072293806102) (lf 15504007363) (lf 15504007363)) (lf 3342661))) (node (node (node (lf 9739988966106397196292) (lf 3506557) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062946280693907596) (lf 116560312827956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901350691461298454544) (lf 8634085152666482901082) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584194605) (lf 8560262142076933308496) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161240211) (lf 918828891312324652) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 8855247897879028072492) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 7969714090555602108424) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1859795)) (node (node (lf 120409073868947) (lf 1035951068926492768) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033746499) (lf 8043699249423435006004) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034775) (lf 6272613637970259607564) (lf 53332690034775) (lf 53332690034775)) (lf 3293455)) (node (node (lf 12013838499) (lf 126450682888216) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 1080969471201968192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129757540286628) (lf 7969930271034297679894) (lf 129757540286628) (lf 129757540286628)) (lf 3440973)))) (node (node (node (node (lf 548899) (lf 3277151) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 1117021358502264856) (lf 1368103) (lf 1368103)) (node (lf 12249124496039062568972) (lf 981902372551442504) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 127008828350631) (lf 7674638258362913259556) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000833945388945089052676) (lf 123154362794008) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 112163071557696) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 936836691275677728) (lf 14698569923) (lf 14698569923)) (lf 16175194347)) (node (node (lf 7822230220957683957892) (lf 918834388870463542) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405189058732654616) (lf 954857684640268332) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 53332287234073) (lf 7969876220142187741192) (lf 53332287234073) (lf 53332287234073)) (lf 2023607)) (node (node (lf 720662262378037388) (lf 14362001432) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111747289221) (lf 8855446060660679245876) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 5682272796012252938260) (lf 1843297) (lf 1843297)) (lf 3260709))) (node (node (node (lf 1597603) (lf 3162479) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 7822230220953321111580) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 1080990361923141704) (lf 5436465227) (lf 5436465227)) (node (lf 1621357445551800392) (lf 8560172049193664806954) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1433739) (lf 981870490002604060) (lf 1433739) (lf 1433739)) (node (lf 131954281685164) (lf 16643981384) (lf 131954281685164) (lf 131954281685164)) (node (lf 990910679573217428) (lf 1071975466825269336) (lf 990910679573217428) (lf 990910679573217428)) (lf 62129856913457)) (node (node (lf 7896026205551422750854) (lf 1053947875249963072) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094124077) (lf 9150593961442522431532) (lf 4094124077) (lf 4094124077)) (node (lf 12765696389844703002698) (lf 6051198665889813790732) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 892989)) (node (node (lf 10805829787) (lf 918833285130780696) (lf 10805829787) (lf 10805829787)) (node (lf 1035945575395639430) (lf 1053942375476953142) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123709622460577) (lf 7969714097152671875092) (lf 123709622460577) (lf 123709622460577)) (lf 3244337))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 116559775957036) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 8043744303011894837332) (lf 16040714443) (lf 16040714443)) (node (lf 131407411765419) (lf 7674755369545411149892) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436219409) (lf 15435874315) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025196665124454420) (lf 136354877866086) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881943) (lf 5682272789415183171592) (lf 122610110881943) (lf 122610110881943)) (lf 1085498367919587536)) (node (node (lf 1269787) (lf 1117004867103031372) (lf 1269787) (lf 1269787)) (node (lf 4362592289) (lf 8265006135112823734324) (lf 4362592289) (lf 4362592289)) (node (lf 15101305051) (lf 6272568601973985820684) (lf 15101305051) (lf 15101305051)) (lf 3482023)) (node (node (lf 123708011454623) (lf 864793387331960856) (lf 123708011454623) (lf 123708011454623)) (node (lf 57730333745221) (lf 9150593966940080570422) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709731) (lf 6493992586751244533782) (lf 15906709731) (lf 15906709731)) (lf 3260743))) (node (node (node (lf 9740205143287027277830) (lf 119856096296967) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288719403) (lf 126455917625396) (lf 3288719403) (lf 3288719403)) (node (lf 123159329751244) (lf 9150621011627589025888) (lf 123159329751244) (lf 123159329751244)) (lf 15906726093)) (node (node (lf 29139004497941) (lf 1008900883859898412) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986125593821334) (lf 7822239236948668891180) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 48934106603593) (lf 7305649318299359805448) (lf 48934106603593) (lf 48934106603593)) (lf 991349)) (node (node (lf 8043618171440365453450) (lf 1117024658312331376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161584323) (lf 9150503893848021368884) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393756454942) (lf 7969714092754625363980) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162391)) (node (node (lf 15235080355) (lf 1008918473160097816) (lf 15235080355) (lf 15235080355)) (node (lf 120410416439491) (lf 9150548936441364922432) (lf 120410416439491) (lf 120410416439491)) (node (lf 61029942616135) (lf 6272613645666841002010) (lf 61029942616135) (lf 61029942616135)) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 10469572636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793849541) (lf 1080981565829988424) (lf 121509793849541) (lf 121509793849541)) (node (lf 135805189808295) (lf 7305793449980110340134) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 774704907278172292) (lf 131950724382744) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11216124826914795126800) (lf 123158187999296) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544308436063486623812) (lf 972868787232243750) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 132507192058031)) (node (node (lf 47832447000599) (lf 1008906381418037302) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576115739) (lf 8043699245025388494892) (lf 34638576115739) (lf 34638576115739)) (node (lf 136903762043093) (lf 8560181037701221892104) (lf 136903762043093) (lf 136903762043093)) (lf 2039929)) (node (node (lf 990879889489035404) (lf 15704342552) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630279) (lf 864791188845625398) (lf 1630279) (lf 1630279)) (node (lf 1585320401457315920) (lf 6125012668180596998164) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227943))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 8633941003393546321948) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 1117024657037197384) (lf 5302214727) (lf 5302214727)) (node (lf 16712081641) (lf 8560226092389193351210) (lf 16712081641) (lf 16712081641))) (node (node (lf 1695879) (lf 1116978478823964700) (lf 1695879) (lf 1695879)) (node (lf 12282405043) (lf 136353133035596) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 6051162634893771505672) (lf 1761367) (lf 1761367)) (lf 13577312605488510992464)) (node (node (lf 2214797335) (lf 117656804573256) (lf 2214797335) (lf 2214797335)) (node (lf 4362575901) (lf 7084369478396991160372) (lf 4362575901) (lf 4362575901)) (node (lf 122610379350219) (lf 666609714825691148) (lf 122610379350219) (lf 122610379350219)) (lf 16577847519)) (node (node (lf 14966579355) (lf 1008905279020367896) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964805) (lf 8043699250522946633782) (lf 48933166964805) (lf 48933166964805)) (node (lf 1013430876934635680) (lf 7969930269934786052116) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3309881))) (node (node (node (lf 188423) (lf 3506553) (lf 188423) (lf 188423)) (node (lf 90673421238059478307602444) (lf 128654404042796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781650092566125297862) (lf 9150548947436481200212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1071986469458493610) (lf 8560262135479863541828) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10134659219) (lf 16107266160) (lf 10134659219) (lf 10134659219)) (node (lf 99517749035156) (lf 6715425585324827770924) (lf 99517749035156) (lf 99517749035156)) (node (lf 122609976631495) (lf 7674521149379438624776) (lf 122609976631495) (lf 122609976631495)) (lf 1085497268139327664)) (node (node (lf 85232590831888008332066826) (lf 1053958870366240852) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953452704) (lf 954862082686779444) (lf 12953452704) (lf 12953452704)) (node (lf 15101305045) (lf 7674521151578461880332) (lf 15101305045) (lf 15101305045)) (lf 3260681)) (node (node (lf 123158188531870) (lf 1008911876090232856) (lf 123158188531870) (lf 123158188531870)) (node (lf 48933703852041) (lf 1116994970222919738) (lf 48933703852041) (lf 48933703852041)) (node (lf 15235326117) (lf 972859988790198294) (lf 15235326117) (lf 15235326117)) (lf 3162443))) (node (node (node (lf 106507) (lf 1138712) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 105565330604086) (lf 3154468903) (lf 3154468903)) (node (lf 131956429430988) (lf 666609718516678668) (lf 131956429430988) (lf 131956429430988)) (lf 16175177901)) (node (node (lf 83417800140907063963435012) (lf 819754097556504628) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691421721) (lf 9150404810258172526636) (lf 3691421721) (lf 3691421721)) (node (lf 66526963769431) (lf 7674593206973476683784) (lf 66526963769431) (lf 66526963769431)) (lf 8121147495)) (node (node (lf 18143888236557) (lf 85766739034136) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 8634031088580233429044) (lf 15235342531) (lf 15235342531)) (node (lf 123710025195727) (lf 7231889365801174908940) (lf 123710025195727) (lf 123710025195727)) (lf 3326231)) (node (node (lf 1351717) (lf 981901273039798296) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 954875276826345544) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61029808136231) (lf 7969714100451206758426) (lf 61029808136231) (lf 61029808136231)) (lf 3391829))))) (node (node (node (node (node (lf 286725) (lf 3408215) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 1053959967663112216) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921925) (lf 963886874261880904) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608643239) (lf 7969759139746015428640) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1269899) (lf 105562444922904) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 131953610063926) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 720658412006014998) (lf 14430150867) (lf 14430150867)) (lf 62129856929895)) (node (node (lf 117108525670533) (lf 963869285632622644) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362510361) (lf 7527136367765052981292) (lf 4362510361) (lf 4362510361)) (node (lf 53332287332425) (lf 8560054936911655288840) (lf 53332287332425) (lf 53332287332425)) (lf 7986667575)) (node (node (lf 33537319477269) (lf 12080021528) (lf 33537319477269) (lf 33537319477269)) (node (lf 46734412161093) (lf 9150548929844295155764) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321375) (lf 7969786150348663422988) (lf 15101321375) (lf 15101321375)) (lf 3293467))) (node (node (node (lf 1335431) (lf 3359079) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 6862963500321660567580) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132676) (lf 1080983764853276744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9076870068535266164902) (lf 8560226090190170095654) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 385041) (lf 819740903416971292) (lf 385041) (lf 385041)) (node (lf 132503030849709) (lf 13690830920) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510330785989) (lf 936857582399258694) (lf 121510330785989) (lf 121510330785989)) (lf 16040943823)) (node (node (lf 84023517546408279781031942) (lf 918836587893719098) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550815914) (lf 8634031084182186917932) (lf 12550815914) (lf 12550815914)) (node (lf 1117015867454570708) (lf 8560226073697495678984) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 136905708339416)) (node (node (lf 6375612447) (lf 1053936877918584856) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768226848774) (lf 8855301946572114755638) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025212113) (lf 7969687075554907602964) (lf 123710025212113) (lf 123710025212113)) (lf 3195179))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 1080949679992668188) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449862223) (lf 9150566957436944203852) (lf 7449862223) (lf 7449862223)) (node (lf 109412288176133265261609034) (lf 7674737344151785357360) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1140957193) (lf 12483387450) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 123159664394326) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 7453115184498247565320) (lf 52232641372183) (lf 52232641372183)) (lf 132507192074449)) (node (node (lf 2214797333) (lf 126452897726536) (lf 2214797333) (lf 2214797333)) (node (lf 35738356244511) (lf 8264961099116549947444) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066907) (lf 7969660049559096819724) (lf 122610245066907) (lf 122610245066907)) (lf 16510730462)) (node (node (lf 53328528777233) (lf 963870381587218456) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535120453641) (lf 9150503894947532996662) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859779) (lf 6272613643467817746454) (lf 1859779) (lf 1859779)) (lf 3309887))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 105565196386356) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192777) (lf 9150566962934502342742) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315742797) (lf 7969930299621600002122) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013723795) (lf 837764098019508268) (lf 12013723795) (lf 12013723795)) (node (lf 3691307031) (lf 7822230229749414133804) (lf 3691307031) (lf 3691307031)) (node (lf 135804116066455) (lf 7231844327605877866504) (lf 135804116066455) (lf 135804116066455)) (lf 2023651)) (node (node (lf 120407060603027) (lf 1053962168901124186) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 1080962874132201524) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 7305604284502109274124) (lf 14832738461) (lf 14832738461)) (lf 3211535)) (node (node (lf 2886000675) (lf 117653516124184) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 963875879145504832) (lf 58829979623499) (lf 58829979623499)) (node (lf 129757943185604) (lf 7674737329858134196246) (lf 129757943185604) (lf 129757943185604)) (lf 3342667)))) (node (node (node (node (lf 548875) (lf 3391835) (lf 548875) (lf 548875)) (node (lf 11611185285) (lf 1080987063388209176) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 1053958868151468104) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608413863) (lf 8560262115688654241824) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 24740957921293) (lf 117656804573208) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745452199) (lf 128655343566906) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 999883787524096026) (lf 14698602707) (lf 14698602707)) (lf 13503521126143398363182)) (node (node (lf 954848892909928580) (lf 837769595577647158) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1405158271735988248) (lf 8265006130714777223212) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 48933972287513) (lf 7305793433487435923464) (lf 48933972287513) (lf 48933972287513)) (lf 16712130743)) (node (node (lf 88521223348365) (lf 589848) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758931139) (lf 8855419039062914973748) (lf 13758931139) (lf 13758931139)) (node (lf 14967038159) (lf 7969930265536739541004) (lf 14967038159) (lf 14967038159)) (lf 3244321))) (node (node (node (lf 1597579) (lf 3359083) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 6862999529118679597084) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854107422429315212) (lf 1080987063388209224) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454243913) (lf 7305793452179133595690) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 647215) (lf 918820095219302428) (lf 647215) (lf 647215)) (node (lf 131953275027628) (lf 15435874376) (lf 131953275027628) (lf 131953275027628)) (node (lf 119311307415701) (lf 972891876976427088) (lf 119311307415701) (lf 119311307415701)) (lf 8855513644349823500462)) (node (node (lf 963857191810515078) (lf 1053944576715079738) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 102816283967642) (lf 8634058105779951190060) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794139) (lf 5534689831825006821388) (lf 1794139) (lf 1794139)) (lf 1007675)) (node (node (lf 4228112407) (lf 837768490630152216) (lf 4228112407) (lf 4228112407)) (node (lf 127008023109831) (lf 963870381587365942) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025113761) (lf 7305631310497920057364) (lf 123710025113761) (lf 123710025113761)) (lf 3457325))) (node (node (node (lf 10000375941) (lf 3473779) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 105564659515436) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 8855491109851092566092) (lf 16040730831) (lf 16040730831)) (node (lf 131407546245291) (lf 7674737355146901635140) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5435957257) (lf 14362402902) (lf 5435957257) (lf 5435957257)) (node (lf 6863008549520194945170) (lf 131956428636256) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748167) (lf 5682263782215928414216) (lf 119311441748167) (lf 119311441748167)) (lf 132507057856689)) (node (node (lf 48930482233353) (lf 981896878281670732) (lf 48930482233353) (lf 48930482233353)) (node (lf 11732412989545260630046) (lf 7527136372163099492404) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999920078253801626) (lf 5682272791614206427148) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293443)) (node (node (lf 87046201075363972919787536) (lf 1053942375476805656) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933703852101) (lf 8265123229802647207990) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007331) (lf 7969714098252183502870) (lf 15504007331) (lf 15504007331)) (lf 3162439))) (node (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062944631225090188) (lf 117659824472116) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573325) (lf 9150593986731289870426) (lf 123709085573325) (lf 123709085573325)) (node (lf 7315497005) (lf 8781623070961850581072) (lf 7315497005) (lf 7315497005))) (node (node (lf 7748434236364146507923) (lf 954857688331354156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617260679318) (lf 7084369473998944649260) (lf 100617260679318) (lf 100617260679318)) (node (lf 9076798001593970114710) (lf 6272631650169745866760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1859763)) (node (node (lf 6862900449933387776138) (lf 1053965467436007520) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6644359235) (lf 8265060178308352278580) (lf 6644359235) (lf 6644359235)) (node (lf 53332690001999) (lf 720652910354235404) (lf 53332690001999) (lf 53332690001999)) (lf 3326223)) (node (node (lf 15235063971) (lf 128649974579224) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 1116998268757803072) (lf 120410416455883) (lf 120410416455883)) (node (lf 129757942939812) (lf 8560226081394077073430) (lf 129757942939812) (lf 129757942939812)) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 1117024657037197336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082885) (lf 1008923970718318664) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805726941383) (lf 7969786163542802956324) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293049477) (lf 123154631229464) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446957) (lf 116561118134336) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569875) (lf 972865488697360416) (lf 14698569875) (lf 14698569875)) (lf 132507192090831)) (node (node (lf 954862087519248516) (lf 954863185889493046) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1531963) (lf 963864884029227052) (lf 1531963) (lf 1531963)) (node (lf 66526963769369) (lf 8560172030501967134728) (lf 66526963769369) (lf 66526963769369)) (lf 16577781975)) (node (node (lf 990879889489084564) (lf 14630469656) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13758931077) (lf 9150593965840568942644) (lf 13758931077) (lf 13758931077)) (node (lf 53332690018385) (lf 5903633724897170210836) (lf 53332690018385) (lf 53332690018385)) (lf 3326245))) (node (node (node (lf 7158066364012550996100) (lf 3244399) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 7084387479601361141788) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 1117019159478976584) (lf 5436465223) (lf 5436465223)) (node (lf 13282196226605860044872) (lf 7674737340853250474026) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1695883) (lf 1008892087766876188) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 123158993305676) (lf 1466419) (lf 1466419)) (node (lf 972894631594852500) (lf 5460866824533992112136) (lf 972894631594852500) (lf 972894631594852500)) (lf 62129856716849)) (node (node (lf 13745439023113) (lf 1116998270033264704) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124061) (lf 8855491092258906521644) (lf 4094124061) (lf 4094124061)) (node (lf 12765696389844703002650) (lf 6124985642184786214924) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 1711434936395595836)) (node (node (lf 10805829783) (lf 954862082686615576) (lf 10805829783) (lf 10805829783)) (node (lf 1035945575865442438) (lf 1080963973643829302) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1013431976714764496) (lf 7453250299084138692628) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309873))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 119858310889516) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 8265105231896812109908) (lf 14966972615) (lf 14966972615)) (node (lf 129207851638955) (lf 8560199085085080240196) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1204243) (lf 15436177510) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 131957099724906) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 5903633718300100444168) (lf 135804250415303) (lf 135804250415303)) (lf 1085498367919587504)) (node (node (lf 32437539397651) (lf 963886877818667092) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356162593) (lf 8633941016587685855284) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853205) (lf 6493929530858903093260) (lf 14832853205) (lf 14832853205)) (lf 3514795)) (node (node (lf 123708011454621) (lf 1053944574500093976) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166948361) (lf 8855491097756464660534) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638225093) (lf 7969741119849947774998) (lf 15638225093) (lf 15638225093)) (lf 3293511))) (node (node (node (lf 9195012228) (lf 85770966892568) (lf 9195012228) (lf 9195012228)) (node (lf 3288719399) (lf 128654940913716) (lf 3288719399) (lf 3288719399)) (node (lf 131955422773452) (lf 9150639026026098540640) (lf 131955422773452) (lf 131955422773452)) (lf 15906726061)) (node (node (lf 46731190542357) (lf 1053936880133685292) (lf 46731190542357) (lf 46731190542357)) (node (lf 135252212498582) (lf 8043600165833586163756) (lf 135252212498582) (lf 135252212498582)) (node (lf 66526426882133) (lf 7674584199774221926408) (lf 66526426882133) (lf 66526426882133)) (lf 958549)) (node (node (lf 8043618172539877081226) (lf 10469212184) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235326147) (lf 7896161325630509187124) (lf 15235326147) (lf 15235326147)) (node (lf 12913153249393488019486) (lf 7674584201973245181964) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227927)) (node (node (lf 12013887651) (lf 1080976068271767576) (lf 12013887651) (lf 12013887651)) (node (lf 129207314800843) (lf 8634058116775067467840) (lf 129207314800843) (lf 129207314800843)) (node (lf 61029942616103) (lf 720660606935629850) (lf 61029942616103) (lf 61029942616103)) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 123155772080156) (lf 100617059360931) (lf 100617059360931)) (node (lf 121510062301381) (lf 1117010363385823304) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870068535266394310) (lf 7674728331454972461094) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918820095354028164) (lf 136348770959384) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 91882494649641645491191824) (lf 126456722931776) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12544308436063486623764) (lf 909823889604427824) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16175194319)) (node (node (lf 84022336846697872777953286) (lf 1053942377691824182) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576050203) (lf 8265060173910305767468) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930391) (lf 7674755336560062316552) (lf 136904298930391) (lf 136904298930391)) (lf 13872496543863466164312)) (node (node (lf 1302559) (lf 16107044888) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 7527136373262611120182) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585320401457315872) (lf 6272586620770541846548) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3260711))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 129205167038635) (lf 918820090991411228) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989323) (lf 8634031101774372962380) (lf 6375989323) (lf 6375989323)) (node (lf 136355549880550) (lf 8191327239711350259754) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1433759) (lf 12080701492) (lf 1433759) (lf 1433759)) (node (lf 12550840499) (lf 117661971955796) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 6272523563778688778248) (lf 52232775720983) (lf 52232775720983)) (lf 13577312605488510992432)) (node (node (lf 48930482233367) (lf 117657073008712) (lf 48930482233367) (lf 48930482233367)) (node (lf 4094074925) (lf 819754093060210740) (lf 4094074925) (lf 4094074925)) (node (lf 122610379350171) (lf 7231790286609372577804) (lf 122610379350171) (lf 122610379350171)) (lf 16510730462)) (node (node (lf 14966579351) (lf 1080962874132037656) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 8265060179407863906358) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859683) (lf 8191327227616722354196) (lf 1859683) (lf 1859683)) (lf 3359035))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 131952938975276) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 8634058127770183745620) (lf 1712209) (lf 1712209)) (node (lf 1062978719843958954) (lf 8781695121958818873412) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10403094675) (lf 16644104312) (lf 10403094675) (lf 10403094675)) (node (lf 12148048020) (lf 6862999537914772619308) (lf 12148048020) (lf 12148048020)) (node (lf 122609976631447) (lf 7969669054559328321544) (lf 122609976631447) (lf 122609976631447)) (lf 1007735)) (node (node (lf 85232590957989897410068490) (lf 981902375839809622) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581232) (lf 963869282075738164) (lf 1581232) (lf 1581232)) (node (lf 15101305037) (lf 5903651734897633214476) (lf 15101305037) (lf 15101305037)) (lf 3293449)) (node (node (lf 123158188531868) (lf 1053947873035026456) (lf 123158188531868) (lf 123158188531868)) (node (lf 57729796874249) (lf 8634031091878768312378) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709701) (lf 7305793441184017317910) (lf 15906709701) (lf 15906709701)) (lf 3195211))) (node (node (node (lf 221195) (lf 94567328481304) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 12214403126) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 666609718919331852) (lf 1728595) (lf 1728595)) (lf 1941709)) (node (node (lf 99516339626131) (lf 837768496066019380) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120623157) (lf 7084387488397454164012) (lf 8120623157) (lf 8120623157)) (node (lf 53332287348761) (lf 7969741112153366380552) (lf 53332287348761) (lf 53332287348761)) (lf 8121147479)) (node (node (lf 33537319477275) (lf 954848888546885656) (lf 33537319477275) (lf 33537319477275)) (node (lf 14161633475) (lf 8855392017465150701620) (lf 14161633475) (lf 14161633475)) (node (lf 15101321435) (lf 7453250294686092181516) (lf 15101321435) (lf 15101321435)) (lf 3162395)) (node (node (lf 10773132750418740527108) (lf 1008922871206674456) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8634058124478226456714) (lf 981896874993221704) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 108203214782563847118798918) (lf 8191075029336124031002) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424597))))) (node (node (node (node (node (lf 548869) (lf 3473751) (lf 548869) (lf 548869)) (node (lf 12148056227) (lf 1117010363385823256) (lf 12148056227) (lf 12148056227)) (node (lf 59928820162635) (lf 981901273039798344) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407277777095) (lf 7305793446681575456800) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1400971) (lf 9060286488) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 136351656640566) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 936831193717538838) (lf 14698586323) (lf 14698586323)) (lf 62129856929871)) (node (node (lf 117110136348821) (lf 981883684142137396) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705077) (lf 7822284272944942678060) (lf 8120705077) (lf 8120705077)) (node (lf 66526963769429) (lf 7231916385199915925512) (lf 66526963769429) (lf 66526963769429)) (lf 2040055)) (node (node (lf 10478020867438799962132) (lf 12214255640) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11953832472922519257092) (lf 8265123228703135580212) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 14967070935) (lf 7674728317161321299980) (lf 14967070935) (lf 14967070935)) (lf 3440925))) (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 7084324429206577840156) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8117504253868195217548) (lf 1117012562409111624) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870067985174806694) (lf 8560262118987189125158) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 837755301926486044) (lf 647185) (lf 647185)) (node (lf 132504104607919) (lf 14227767368) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510330785941) (lf 972886379418288198) (lf 121510330785941) (lf 121510330785941)) (lf 16040943791)) (node (node (lf 100615985488019) (lf 954865384912748602) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550815898) (lf 9150539918246993887276) (lf 12550815898) (lf 12550815898)) (node (lf 136354006221012) (lf 8191327221019652587528) (lf 136354006221012) (lf 136354006221012)) (lf 16712007896)) (node (node (lf 2080595991) (lf 1080958476085461016) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 9150449851752004452406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025212065) (lf 6272613642368306118676) (lf 123710025212065) (lf 123710025212065)) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3506545) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695816810634) (lf 8634031075386093895708) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448523) (lf 8634085144969901506636) (lf 14027448523) (lf 14027448523)) (node (lf 109412288176133265261412394) (lf 8560226095687728234544) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 2214731789) (lf 12886007872) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 136353804124246) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 7674476113383164837896) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 132507192074417)) (node (node (lf 1677893641) (lf 128652189450312) (lf 1677893641) (lf 1677893641)) (node (lf 96111964126363120197550110) (lf 8855256909476329340980) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245001371) (lf 8191020978444014092300) (lf 122610245001371) (lf 122610245001371)) (lf 3187075)) (node (node (lf 53330676293661) (lf 981884780365135896) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745223) (lf 8265096208204882935862) (lf 57730333745223) (lf 57730333745223)) (node (lf 1859747) (lf 7305631311597431685142) (lf 1859747) (lf 1859747)) (lf 3350935))) (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 12080185396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553310987325458780586000) (lf 9150593984532266614870) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7315742765) (lf 8560226109981379395658) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161207443) (lf 864785695783780396) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 8043591158634331406380) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 7305631303900850290696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023635)) (node (node (lf 120409073885339) (lf 1080983766665396314) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 1116991671688036404) (lf 4765294659) (lf 4765294659)) (node (lf 8265136760400524181660) (lf 7453178237092054122508) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3244303)) (node (node (lf 11208532131) (lf 119852807815192) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 1008911876090298432) (lf 58829979639883) (lf 58829979639883)) (node (lf 129757943185572) (lf 7674755344256643710998) (lf 129757943185572) (lf 129757943185572)) (lf 3375437)))) (node (node (node (node (lf 286739) (lf 3473755) (lf 286739) (lf 286739)) (node (lf 12148056197) (lf 1117015860944044056) (lf 12148056197) (lf 12148056197)) (node (lf 12249124497688531386436) (lf 1080980466318344264) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 131407143526599) (lf 7674611236765148987428) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 24740957888517) (lf 117657073008664) (lf 24740957888517) (lf 24740957888517)) (node (lf 16040452267) (lf 131953878499386) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 891800695001890848) (lf 14430134467) (lf 14430134467)) (lf 13503516619794991923246)) (node (node (lf 954862087519248530) (lf 100064618414134) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1405189058732671028) (lf 8486367059599694495788) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 66526426865689) (lf 7453367386077380771848) (lf 66526426865689) (lf 66526426865689)) (lf 2023655)) (node (node (lf 121506840682645) (lf 13690830872) (lf 121506840682645) (lf 121506840682645)) (node (lf 14295802051) (lf 9150566944242804670516) (lf 14295802051) (lf 14295802051)) (node (lf 14967038111) (lf 8560226075896518934540) (lf 14967038111) (lf 14967038111)) (lf 3277089))) (node (node (node (lf 1335443) (lf 3391851) (lf 1335443) (lf 1335443)) (node (lf 32438613270563) (lf 7084360458003596869660) (lf 32438613270563) (lf 32438613270563)) (node (lf 8707854109071898083468) (lf 1117015860944044104) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66527500755017) (lf 7674728333653995716650) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81605370723245044590002182) (lf 954848892238331932) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080969475564880044) (lf 15704342600) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510330671253) (lf 999917872787210328) (lf 121510330671253) (lf 121510330671253)) (lf 1974385)) (node (node (lf 963870385950048390) (lf 954868683447631936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575931) (lf 9150566939844758159404) (lf 4362575931) (lf 4362575931)) (node (lf 52232909905947) (lf 5682263784414951669772) (lf 52232909905947) (lf 52232909905947)) (lf 1007725)) (node (node (lf 6375596055) (lf 864790088797028376) (lf 6375596055) (lf 6375596055)) (node (lf 963883583311200390) (lf 981884780365283382) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 123709890961569) (lf 7453205263087864905748) (lf 123709890961569) (lf 123709890961569)) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3506547) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 11543314476) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 9150639015030982262860) (lf 13893198023) (lf 13893198023)) (node (lf 131407411962059) (lf 7969885260326791331908) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288604689) (lf 14630871130) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 136354475212896) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 5903624711100845686792) (lf 119311441748119) (lf 119311441748119)) (lf 132507057660081)) (node (node (lf 5972959257) (lf 1008918476045942860) (lf 5972959257) (lf 5972959257)) (node (lf 1581121) (lf 7822284277342989189172) (lf 1581121) (lf 1581121)) (node (lf 990912328639266970) (lf 5903633720499123699724) (lf 990912328639266970) (lf 990912328639266970)) (lf 3318163)) (node (node (lf 106113677910173) (lf 1080963973643681816) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729796874309) (lf 8486484158687564480566) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772442819) (lf 8191075027137100775446) (lf 15772442819) (lf 15772442819)) (lf 3211591))) (node (node (node (lf 9740205138888510980100) (lf 100064886702087) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693858444) (lf 119858847760436) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178595533) (lf 8855491117547673960538) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177963) (lf 8781695128555888640080) (lf 16175177963) (lf 16175177963))) (node (node (lf 1220629) (lf 963864887586111532) (lf 1220629) (lf 1220629)) (node (lf 135252212596902) (lf 819749695013699628) (lf 135252212596902) (lf 135252212596902)) (node (lf 1777753) (lf 6493992579054663139336) (lf 1777753) (lf 1777753)) (lf 1728691)) (node (node (lf 8043492070650799079562) (lf 1080992562758418538) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 8633995059783214399540) (lf 13356277955) (lf 13356277955)) (node (lf 53332690001951) (lf 7305631306099873546252) (lf 53332690001951) (lf 53332690001951)) (lf 3178773)) (node (node (lf 11476983971) (lf 131948912115736) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 7896161332227578953792) (lf 129206375243971) (lf 129206375243971)) (node (lf 1892455) (lf 8560262110191096102934) (lf 1892455) (lf 1892455)) (lf 3490125)))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 98966515908636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510062301387) (lf 1035945568885194824) (lf 121510062301387) (lf 121510062301387)) (node (lf 135805726941351) (lf 7305793448880598712356) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552835717) (lf 126452897726488) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695672337) (lf 117660629778496) (lf 62125695672337) (lf 62125695672337)) (node (lf 8043744303020015894674) (lf 936838890701586468) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 132507192090799)) (node (node (lf 1237015) (lf 963870385144250422) (lf 1237015) (lf 1237015)) (node (lf 34638710399003) (lf 1116987273641525292) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426767385) (lf 7674737322161552801800) (lf 66526426767385) (lf 66526426767385)) (lf 16577781943)) (node (node (lf 990879889489084556) (lf 15033171992) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14295801989) (lf 8855491096656953032756) (lf 14295801989) (lf 14295801989)) (node (lf 53332689952801) (lf 7969669061156398088212) (lf 53332689952801) (lf 53332689952801)) (lf 3162407))) (node (node (node (lf 1089541) (lf 3260783) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 8633913981795782049820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 1080992560946430024) (lf 6376005711) (lf 6376005711)) (node (lf 16175145191) (lf 7969885246033140170794) (lf 16175145191) (lf 16175145191))) (node (node (lf 1302663) (lf 1053928084040663068) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 128656551526476) (lf 3691421747) (lf 3691421747)) (node (lf 990909030104334484) (lf 5682227753418909384712) (lf 990909030104334484) (lf 990909030104334484)) (lf 62129722695761)) (node (node (lf 1677910037) (lf 112159514787912) (lf 1677910037) (lf 1677910037)) (node (lf 4362575925) (lf 9150638997438796218412) (lf 4362575925) (lf 4362575925)) (node (lf 12765696389844702937114) (lf 6272559594774731063308) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 1941725)) (node (node (lf 14966595743) (lf 963869282075574296) (lf 14966595743) (lf 14966595743)) (node (lf 8486466157489704943750) (lf 1116992771199664182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1013431976714698912) (lf 7674728321559367811092) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3424565))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 123156845821996) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 8634040113371674230868) (lf 16040714439) (lf 16040714439)) (node (lf 1071986469458690250) (lf 7969930296323065118788) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1543675923) (lf 15704612970) (lf 1543675923) (lf 1543675923)) (node (lf 12148162724) (lf 136355146301546) (lf 12148162724) (lf 12148162724)) (node (lf 119311441649815) (lf 7231799291609604079624) (lf 119311441649815) (lf 119311441649815)) (lf 1085498367919390896)) (node (node (lf 50031738724379) (lf 981901276328181844) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738221944865) (lf 8855301945472603127860) (lf 35738221944865) (lf 35738221944865)) (node (lf 14832853197) (lf 7231799293808627335180) (lf 14832853197) (lf 14832853197)) (lf 3178761)) (node (node (lf 105563922088092) (lf 105557948629016) (lf 105563922088092) (lf 105563922088092)) (node (lf 57729259970569) (lf 864793387868880954) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638225061) (lf 6494019608349008805910) (lf 15638225061) (lf 15638225061)) (lf 3342663))) (node (node (node (lf 1122438) (lf 85771235328024) (lf 1122438) (lf 1122438)) (node (lf 4228259887) (lf 131953475846196) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898670284) (lf 9150666047623862812768) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1974509)) (node (node (lf 46732801155093) (lf 1080958477897957420) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107986125593821334) (lf 8264961094718503436332) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 48934106603545) (lf 7231871349203642138632) (lf 48934106603545) (lf 48934106603545)) (lf 958517)) (node (node (lf 1286173) (lf 810733698323546136) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 8043735278220454035508) (lf 13624729795) (lf 13624729795)) (node (lf 12913148743045081579550) (lf 7969732107153134878732) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3277079)) (node (node (lf 15235113123) (lf 1117004865827602456) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 9150593972437638709312) (lf 129207314768067) (lf 129207314768067)) (node (lf 65427989127239) (lf 7305631313796454940698) (lf 65427989127239) (lf 65427989127239)) (lf 3342673)))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 128653330300956) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323589) (lf 1008926169741606984) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870068535266394278) (lf 7969876236634862157862) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918828891447050372) (lf 10470121500) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11216124835161333678096) (lf 128655746220096) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 121510599237843) (lf 936845487771353136) (lf 121510599237843) (lf 121510599237843)) (lf 16175194287)) (node (node (lf 84023517438318590189256710) (lf 1116992772475125814) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124558541550665770) (lf 8633995055385167888428) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930389) (lf 7969903241739952013320) (lf 136904298930389) (lf 136904298930389)) (lf 136905775456473)) (node (node (lf 2214846491) (lf 16643981336) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 7896071254737473241142) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401457250336) (lf 693635710636474388) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (node (lf 129204361715875) (lf 981870486714122268) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449731147) (lf 9150539935839179931724) (lf 7449731147) (lf 7449731147)) (node (lf 1925227) (lf 8560262121186212380714) (lf 1925227) (lf 1925227))) (node (node (lf 1695903) (lf 12080734260) (lf 1695903) (lf 1695903)) (node (lf 12148170915) (lf 123159530176596) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 6493884492663606050824) (lf 48934106488855) (lf 48934106488855)) (lf 13577312605488510795824)) (node (node (lf 1677910025) (lf 119856096297032) (lf 1677910025) (lf 1677910025)) (node (lf 4094074909) (lf 7527091336166825705524) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439131) (lf 7305577262904345001996) (lf 121510733439131) (lf 121510733439131)) (lf 2015470)) (node (node (lf 1318945) (lf 1116991671687872536) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 8486421108292781178934) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181492323) (lf 8560262109091584475156) (lf 7181492323) (lf 7181492323)) (lf 3211583))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 130304007577771) (lf 136350985551916) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750395977) (lf 9150566961834990714964) (lf 53331750395977) (lf 53331750395977)) (node (lf 1071985919098699946) (lf 7969930297422576746566) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12013707411) (lf 16644137080) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 7084360466799689891884) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 8191029983444245594120) (lf 118211661586583) (lf 118211661586583)) (lf 1007699)) (node (node (lf 102815008792731) (lf 1008923973335646294) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581216) (lf 981883680853655604) (lf 1581216) (lf 1581216)) (node (lf 15101304989) (lf 6125012663782550487052) (lf 15101304989) (lf 15101304989)) (lf 3326217)) (node (node (lf 1335331) (lf 1116998268757737496) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 8634058113476532584506) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906709669) (lf 7453367393773962166294) (lf 15906709669) (lf 15906709669)) (lf 3244363))) (node (node (node (lf 352267) (lf 98965375057944) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 123157516910646) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 765688910319009804) (lf 5839167571) (lf 5839167571)) (lf 1941677)) (node (node (lf 117108525670547) (lf 864790093830291508) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362526745) (lf 837764093523214380) (lf 4362526745) (lf 4362526745)) (node (lf 66526426882121) (lf 6494019600652427411464) (lf 66526426882121) (lf 66526426882121)) (lf 8121147447)) (node (node (lf 15944730714125) (lf 1053928081825431576) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 9150539922645040398388) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195679) (lf 7674611223571009454092) (lf 123710025195679) (lf 123710025195679)) (lf 3195163)) (node (node (lf 1315075282931302404) (lf 1053958868151468056) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8634058123378647646346) (lf 1035940071326974024) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 108203214782563847118798886) (lf 8191102050933888303130) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473749))))))
set_option maxRecDepth 524288 in
private def p25663 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dae2d581dc876f019c1db4f1b8d261d0a3e2c8150f891e7e0658f6a8f0b1e143cf4f1385ca3c6a3cdc28103520c74789834d0f3621443e047e58f8e1f923bec85d0ef93b3678982311d993e561728a7a9f0b02140dd87749e973d2c11c4e8b810e3a2a3b4c05d1f0902be3b480ae9f23112406147758896030a3b3c059015e01643b388510eea3e4408e4f938d6a11a27c8c2df04413e3e03f8f429f1b1f343ab474f80b202043a78f74948f0194523478d8f1a073218dc36b06353c3678680ae9f1709ec7894f898f9e1f7642f87dc9f0f021c14380c287fb02241fe4f8585c2086a3b1c059015e1d8c42e875700de001478a4f8382ae21da795c0af1e56047a3e8c0af0ec61d9c42e88510eae1f440368007073d3e0628c8398880302242004f7f80ca0a240614f79835201f47bc4f7d869e0d2a7bdc2e71e353de606c82e71e853dd6219805906d63dd27bbc0591eeb0f141d04f719ee202ba7b9c7f108d13c6678c80ae9ee31d9c3ac806e8edb1db40574f6f80b204e408f431b8c820faa18bc31b062e2122753c5971d4d1d2e02c874a9edb1d8c0574f159e2a085a7b5c13f1e353d667ac80ae9097219442586e29ed31b441584f6780b200f40354f658272032413a8f1a9ec7016401f83d700d93d861aa829e9ebf0d4c1a54f5d8b2e11aa7adc19d017a1a341a586af069e0ac278dc0591e6a20543cf8215001e001478d4f3580b21d743bc8f349e1b3c3410c4f598ed21f0e41c87c29e3f1b441564749802a02bc78f87488f5320543d44f5780c606f4269812c8f9321443e447d78f8e1f5a3c2c8150f091d963b280ae9d4f02bc2358ea70ec53d5606c811c846b0c7411a4f53890615ac29a484380ca210a7a8c07f04691e36796878c9e8318e43904a478c1a0ed207bc08304c63d02079cf5101e603dc5234f5193fe03e44bf4f4f85120882765c73510a6219443147558eaa2002421c28910852036432880c90af3cb43d3485590ae21523b5c76b015d1fee43287fa8f471e8c7658298831b06341b1486190c21cd27a6c44d01853d2e0578f1f0f493d2642e87a29e8f07942fd821a9e8b21443cd475990a21d627a1c05b015e3cac09247bd90da1ef2798c5b303b53c463d28f3105353a36788829a90931b8c39a8e8d1091219e43387349e83013c04d4f3980fe01740f28f39046e1e64794c85f0f493c36794879a8f2f07541b1475180ba3ce23a7c7d7015e1d443b647478f2e1e7c3a3874f0eae1f547864f3f8ece02ba3a5c0af0ec61d9c3a3874b0eae1f44786cf0d00dd3cf642887d09e771e7c40a87d49e73079410b4ad586d613141d34047808e01d2547cad504622a3a79bc05b019604fc05787630ece1d1c3a587570eea3cd6035800302393cce0248074853b0a740574f3190be1ec2797c089088e030a793cf27015d3cb642887749e571dd4794c8510ecd3c9e3b48ec102390a763b5829d0f6b1d3c3da4f0d800e0e820c6c083031a3c323b9c85d0ee53c3e03580af1e1e1d5a3c1c8390f053b3676682988ee31dc43cb4f25834e0472791c85d0f2d1dfe42f877e8f9b21743e64f21815e1dfc78fc85f0ec93c6678c876a82e302140b84f1d81b604aa3bbc77710721e7278dc11d00d61e2e3b9877190ba1d5a0e5c1cb01f61e2c42f87709e33085478bc74f0f3d20be432882e9e2b1e7c057874f0ed53c4e0f282149e2302bc3d78f0f90ba1d8a786c04d0135210e0f382208ea71d4c4214f0b803e00cc1084f09809601d2783c45d084905d604281749e0b1a6439f4edd8a2211943188edc9e0715842584f018a361c8a77fc1f103e61bc23aac75510b53bf637d862f0e39061e0ab8186898f1c041ce84c69df70aec16c4ef98e1a1c8a77bc1eb00693bd62ce86f508fe20743fe849c9de70af416c4ef18b363bbe3fd886510353bb62ab87388f0f1e1c3fec8570ff93bae383873e9dd31fe4405c86d10153b9e26387f9100721b44014ee5864e0ca416482448f6f215c3db4ee3854e030a770c1f7051e091276fc28d04893b7638e859b1db7215442b881c9db3179439b84b09daf1bd4279847f09353b5600d803107313b4e27184db01d93b462ae835d03b93a961bb8ea49d9f0224227837708010f1e1e38d23078634621e3cec71a4a0f1c68b4ecd8f2e3b2e42e87ae9d9302fc0ec4ec787b20f0468d4ec580ce0ec438a83ae9d871f4c760c8390eed180e1d886030c161bc275fc2bd05ad07b605a80bb006907ae0f581ed0de13af6033844f075d3aee22c80c29d73038424b4eb78dca1bac2744eb5836e1642384c7090e493ace06d810c9d6315742174eaf8d021ce2756c7070e453aae2d68ea9889611e2753c85d0fe13a96044844f07f116c62d887389d47169439c4ea1836e07642d387389d3f112474ec06706de0ec274dc44908f101d603080749d3311241d74e97891e124437782d71d2b083c10380349d271a04748c5650e713a3e39583e50cca14cc39a880b1d1b21b44304e8b851e091a744c72b0cca0f943234e878e6a1eb442288689d0b1a04741c55d0e713a0639583e50a7139fe07080eb032939f6075816e8917122424580349cf7199c56a4e798cd639de14a86c29ceb07bc146822897ef1cac2b584830a652fce334840e97e32fc427d84ff17cd2fc65f2851117e12fb65f98bf709f22fb238ec6f30e3939ce23084651891) (q (ReplayFast.packedGroup 6 0x170c32b505f83aa0d7a82ec55707e2152282dc81b0b3541660b3854aa0af171c01a47fd8ffa127282ac5571f49414e08284b6a01f171c8075051905a2182827c4870a9141362a98738a0971b942f542a5854a030a824c69f018507460e880c2a08f19dc39c50458c761c82821c23d0cb13b2e765871ca0830af4192503f85521b5a81ec1e9048920c642a8830a0770a4c0df8360a07319d439c503780ba1f5479e8f171e7e002c10b5035810210fc4195033803608423a6c5570a9d17fe2ff88270e9940c6028809ca05f0c741a6502d87fa10041b88eb09b07033406280cb1b0540ae1b583cb20530e847c6cf8d00dd219602d84c510ca3b0c091502784ee0d541a35025807e032c1eb806ea047172432b502184ee0d543b587c5068d407e2af819aa03b00fc1df83a120373e34036501985161b2422686aca02f06e4071816c9cfb1a0421645458a8a39f280ac59120271c4439f501185c6024a807c5c5006940360d682e70125402e06e81b3031205b27cec6711f3940260b6817101d61522788c24f03c63c427d0c2ad018211d278cc07d00ba0a040d48f188ba317447d046158c1e185437850078cfe09b2802c5630e71400e2c085b486f30dec1bc86f0a0031f5c1cf4f4b80fe09f418e8f4a8ee31dc410b4f5585ce3d543bb82149fff3d6c1cc4ffd88920ec27fdc1110ac6065a42bc85704713fe634e873c9fef115c1d84ff585760b5a7f9c5651f493fc622a83b69fdf00a40954fed8e2216043a04feb8ebe1fdc2354fe9837a04aa7f3c6730cb93f963398e909fc71abc3444fe18b8617927efc6930cb53f7614586c705593f6e1708f8a8d9f1b3c39c4fd984ca1ce27ebc52d02b93f562b087389fa70c740d481589fa309947ce4fcf8cf23a427e6c10d022a037c16b4fcb897604b27e4c6790e713f1e33a826c9f8b17bc1d84fc3825a00c41d7431f8f7a0c7a7e0c36f075d3efe16f81249ec311547b04fbd8cde19727ddc6b50d153d8627183b48edf3d847c540fb8ede03ea7dcc4e3075d3ede36587388f7b1ef44304fb586de13441d74fb386de0e627d7c8330eda1d5c3eb8fae9f630f6c0394faf80de001c1cf476f8ee61dba7d6c4c502453dce4198f729f570dbc1db4fa9897617bc1db4f918eb201ba7bcc4571d393dde2af87389edf3b343d34f6d86ce0e827b2c7110e793d863ce87b906193d7622b80c29e2309cc78882369013202437147a380fe093c0f187a29eb70dd41b986f09e8f01ac3c58f249e731c442c0873c9e2b1cd4410859a9e1b177c39c47ef8fde1cd2768c481070a126a766cf451f15108e09c8f2485eb11e4211847485db0bb437482f48ecf01943b34571836215c2763c4451eb52fce02e8ecc8f4709cc3d14bf180ba3c525f6c05d1e19180e03386028e9f10ec3a7474780be1d1a3cdc05d0f3508d603f823495ab10dc7ae486d84ee3d8218dc081063515de222857690d70a047bc486980be3d1a432c43d15a90f1e31483c690c71594768485f97e22fb242ec0671f2121460d08f6e909f06847b24845886a3dda41ec27b1e7119261ed8ec680df0164037406b80b201aa038c05900e101b602c806c80e7016403946478e52191a322c7290c9114de39486448a671cac29b43e98e5614ca0acc07d02b1085602e8214846f01fc11b415b80fa056a0aec07d02b90e8e02f83a28743017c1d043a781020fa21cfc05f073d0e9602f83a68437017c1d2421980ba086a10bc05d042d049602e82188247016c092411f80b6047a090c05b0241047602d81228127016c08e407b80f6024a41dc46317e50b4e37b82d2893b1bd424e423980fe08e21f5c08107d50c7e396831e8a731cac29c45358e5614d2190c72d0641126e37a849a9073219442747e990ca1fa2414c851105120ce42e8f6c9047217441947db90ba1f6a410c8231041204641188109013208c4044801904620023f7c8230fdd209e42288268fdb21143f6482d90da20b2412c86d10491f1e3e3883c902f1f1c40b47f78f8e1fda3e5c7c70f95205640a883a9057205441547bb902a1eea409c83910251ee641c87b88f1f20e43c7479190be1e4239ac86b0e69213e4318734909b21a439a46e3909e1b8a3a6c84d0dc500563a680149f4f0c740d4827d068d3e2e02e8f8a9e4b036402d8f24948f11245234f4f80ca3d3a7a9c72b1ea53c063858f009dc3021c7704edf810e3b7a74cc0671d310fe604483f88143020c050409f8106027a110c06504410fee04483fa87ff02241ff422980ca08a2112c0650449088e0328222844f0194113424b810e092a121c087048509160438244848f021c1234249810e09221d8c067076104ae031812a8263018c098413380c604ca03bc06100ed0276041809c8137020c04d412f80c604ba096c063025939f60428e7c82df02140b7416d810a05b20b9c08502e50ece03383b2876b019c1da43af80ce0eba75ec3771d7939d60328e748f471e8c11b4fa58cfa1ce27d1c1b51e3b018c78e4fa18b9e00d27cfc6730e711eb642287ac9f3b170c32e4423884616c26d7cdaf02f605e46a04daf9ae205fc6d74f9b84ee033c1aa82988f7f006c03a47a580fa06a418e828103ca0b9c11c87a510be1efc1a64f55835201741738f549eb3008c01883b08ae315c409287790f8a0d322b8c5711eb20d327ccc5b308f13e5e0db85ab03b1) (ReplayFast.packedGroup 6 0x25ac2638805109616fc89240f1a212020c0168019010e155c1cc80f1128623cc45a8959129e0e1404883211af608c44b6431f855a0d8a188c63b11ed03c62ab87070e4613bc88480150e5a03c445088ed11d60cd437a847f222e1cd4400849b070a23a2078c5570e6e1c1c39184ef22121c1415c872d1b3e02c40448083010e0ccc88f80f106221bac377865d008a22bc4ad8091046231fc18f40458dea41dc02240f18aae447c199873722121cb4044808712921bd423f8735109220042de90950cba03c2188c085011215442b48557223e0ccc39191090e5a020c0438311115e02443d68c7f0f7708c489147ad89de1cd4410859b08be24e2188c557223e1c8c277802900561bd423f88490e6a16f440086f1212a126c16680ef0aae447c39a8821109a1eb4044808505b20b7437781fb0aa215a4489859b037e10341b1829304b503c639683330dea155c88f8735104222b44a880f90462240c88d8c8a808b11fc2789095093603bc16c804501f222b41c288aa808b240c1c28900802b4484396834f1b3e0224042891f11c60ccc48e91291236244448c9109122a1bd439a88011ada245c00a90950ad203bc2a685510ab21bbc45282d901f223ea00ac72d123a0ccc37a8735100221bc044808300f20214278847f122606fc24d849d008a03bc0c988a5038603e4078818302f236746b38311045e0da43dd80149223246c471891d06661cb40418085191a229448885631e02065c0cc8917037e041c2b5888111f613f437b8913a16e1672488cc8d114a238c48a891b016a00b400c8881122201d47a98565122611cc1cc845f070a378409f8d109ea71bd448e83330e5a020c042819901de366683b910c991b246c0588029003202140bb8157191a3c0448a888103b204340e180f51b31323648d852d11c62474199872d016a02c40428591122e3d4c2b58811191a1cd2894d121123e367c894912b225b147c756512b922a41944528157005200640428881021a01d407a8ccd027e364a28ec51d20e944a688c8918885715742155127a126258a7efc089010e44926afc66f1fbd35366a682e51abd44967ce896c8dc71b8c400849aa1eb0224043866721e9448689088c2a2473e744ad5121860621ea88fc66d21d51ef680a8742864302240438f9c863f0ccc39686670f7a0ae40bb833304620c7c19082e31aa605ec0ec8dc4a23b1bb416b511b81120214077817905b2167437785690aa144662a98da6885719e421551178112021c3328f9d11e9443e0418087055243f2832c083010a443a28cc55b0a32419288ac1831b81444e1188c8a885702240418471085544464598965046236726d3c089010a15f42a64d9d810e3674888817b02fe369a888cd9d0106021c69b81791ad5443e2af81d5032d43ae04480870cce43aa886c5092217120424e5109811202142aa9104a20f11fc27b849c9ff7020c0148019010a3fec0c95105890e153a6f8c03900d5366e04180851be2366c0c18d5ea20708c47ce8970a203213487fc7530d75322e3968087010a0c8464587bca1fb19ec13550fb81660ab287cc2ad06b936760418087010a35846f981831b3940ae21d902aa1ef170437850f59f3a22da18fc72d06660c7a879c84d21e31d4c35f50eb9f3a25426b6c089010a35b27efc089010e3f7a4b7d0eb12de19ac47a50eb8cc6199c47b4d6d891a161c2a84d63810602146b68d629beb230c17e88be9adb43ac6d5817f1ad9358e6b18df4923b02240438667123943be23c842aa1db0224042848d0a9d24767ce891c8eab1d5424e4867816a11e23fec7fd10cd3fbe83b849a9b3f02c47f74d639b3e060c6b150eb82f205ec69d4d7382fe35ca874c28d03de088a873c78b0125439687181e71e9e1c5c14482ad042219dc31b85c10bca0aec39c86f105b20bc4252818f1d65438e14490daa1c3014404f431f8cce08c418f41f583ea07dc37850df97ee13ec2b5880d1036167286ec07f04e61daa86dc1e70445436621f836b0bf60e9286bc5fb0435435606c8f2aa1a70fec200855721194346040843d1065433e14081b11e7d05060a0811c8aeb16542ba50cd836e030a865c4570769432636890c7889211d2862c28704ba07a41215059891a4162861c75310b1406e80d839ea18335140a08d2ca17f197c33983f8a17b115c39e4f8d886a0f147c6821aa17719047884de387b60f446f150b980a604423b0c619045101ee3c1876100f542de4108734a16b19043454ea59d9e3a943398658a167035c06c8d2e9e57016c79550b184a607947a850af80ae00d2856c5cb21571c5c37850a98bd619f433f80a0a14f09cc0f1824f046d429622185f30741428e35a829ea14306e40718132a13f134484ec4550769420e2279082a137063c39c509985860c9284bc55f21013bd62788ef49bab0b8c6ea509588fe13c424e50938ab61ce2848c55b0961423e3869044a11b12342a5411581ba05b2087c1150036043a845c20b05ad422637585e4a10f121c25850858ab2411a841c3770761420633f8738a0ff21343a986c2a0fb0dc41cc507b8c761c9a83cc6ed0bd541de4008734a0eb1c2c39150738aaa121c2595071857a0caa837c487096d41b610582daa0d70af416d5069872212da323c66710c220b432350678dd6179c2f2805706e60e62832c4850965418e1c885eaa0c3))) (q (q (ReplayFast.packedGroup 6 0x32de65b8cb902fe338265bc18302f232da6e2c6790cde0fea6e1c013000a40a26e0c6770bc9366e03180611b35257e33c8fd490c724ec43188c911a125062918eac92771c1c39048d98e161c82464c63b1192119446c489388fe126a446c3672039221e443888d12be144c49d488d89fa14044a048879126221c27c888c9b63019c031848509d5369e0a18cd49b37364c6cd81451b3f04ec6654d9b80c6364c0308d9599aa04dc6674d938296051c09f8d949af308643bb8122903b1c3439047b78f6e20726afc5590e71218e38387210176218c6af847908e61b2c7ea4d5f8e0e1c8445e8d5f016e07642b181070e72177c16e4897912e221c1ce888c90c71c1c39080bb016e18ec23c886303b6357e64c887890c71c1c45e87210c7602e4013801710c60e6487c8d5b8cfe082c6a7d07905ad218e05c8023002e19f44318739055a1594105810d05b922f664588c110f20bec45e48638e72218c1b14d4d80ca018c15d82f299bf21e446383051179326603180611932336c09d8ce89933052c09f8dca991b019c03288098b82188a263c7011012131a401c47f098e166c4018818862302ec1884c8b80ca018c1764c878eb61f4c1e2839f000e01b263fc1a3204d25de13a8bf092e704fc78949718e8e085a4b6c24b12d70b0c193496983c2259e14182168fbf3e443fa47c98f921f7a4b1c1ed0761258630690da92bb26044bc830712ed256605f81da84bf0a340f7825f1dbe19bc156495786e20fe24aac7130e7d254e77f822092970d4414f493d8a62057249cc1b1050a0d3248fc1a701b2048a48ec05b035e1daa48dc48f12330dfc378491781be007415f810a922709ec10c4911835a048a14bc0810c8207945f88217107a1e8414b87c70d1124161828a7892030e5c02985ea91f7065c80f80dd02e923e603282230056030a47bc69911df1c3c39e46fb8df61c72475c66d081d235624288c58e321bc245dc55f0b6d22e63898740916312342a4908309d916b624385ad0b66152c8059072915f065c0ca804d013d22961f8842c911f179c2f2805720f92126160810105b520ee3f7883a8e071a142df853680a3014405042cd802a223c45287030e0e0b32381c0890106021c330866304d609b47e888d6859b223c39088c311aa1c0c46282b9002a1cb404480830052021c0158f9d0cfe212c46b826d059a22fc2df85d70de21bdc198847d1091229688788da911f237c00a884b1be921ce00a884b8106021c33f820b04d91eee41c86df09391dc63b8806e808b1ca46af892c802b231402280150e0e0d7c39187ad8b561d023a4c0f5220d00560229065002a448447c88bb0e9215743d68da712d11eb647c842b12e619ac199906511760ae40ab8321222625c23a4c089010e254c04891030106021c0428d6102ae44644b4422f8ac23e92078c7030b7e2122022d121008a237a03cc70f1e09011600a8d9f016a020c016801901e201142e9822f0e9221cc38590751ada1c84277807908e60e643d689591286258c4a78481070a126c3dd87f910160fa4204808d05ca38723d6c8731b3e00540788045045e1d2401680190e161c8403c8399016a11cc3d6833311da23a445288ea8f5b21cc6cf801501e201142e9822f0e9200b400c90750e161c8403c8399016a11cc2778d6d0e5a223c42588a511d643ac3d6894c909723a449f884b0f5b12043d648a588be0e1470e82e51bc1223e47689391292212c22f859b103620e464382e5193121ce00a80450ba608bc3a4872d11de25844aa8333109621bc37a8083010a1eb44898481037e25742ac819690df13bc756484b8cc23a4488f47ad8dea020c04289130e6a06fc400819301de12723a4c083010a158c7808199020e223c17d8904845f174c02280f1002a367c11791091e02212c458422f8ba60114396822f114222d445883330e1641d439084ef115e1bd445090f51e2a22ac232863b117108be02280f1002a367c05a80b1005200643d681d9021a1d240ab8963045e255c448893f1abe070c07a896708f211946d8484b816a02c4042895d0b22212a3d6c0f11b3e020c01680191ada1c1c47789550e4224f43d6894b01220e141cc87ba8f5b155c3d647bb9aae0b946bc4749810a020c6a68d9b05ca44546c945d38e0e15b62b48740845f02c4014801911e2257478081d9021a4442116c7072089055623086ba811f1ab439e408d811a356c2028d56811b10242058de0808b011438387210e46023425d8522811b020c014802b010a158c0cc87390946041c16685d30de101e62b287ac808b12ec05a80b1008a164400a8d9f005a006404280f1075e01d40ec87bb10de046c4528079116a15ac4594079835602240418079010e055c0aa88f110e6258c2b681c31b8a353c6e48dc7045a08bc046808f06d61d22452cdc10296334a437c8910ad622523ddc0850f7621bc7c1889090df046c6e7814b19bd212e0ab87bb9b860b946ff43118d8a11e2078c0b300560882022c0150e5a022404291090e0e1c8439184ef01e215342a7856908fa1bbc3d6804511e6228447688eb06220cd437a91170b7b118c78a40458e421c8c3d680b50112020c0438473008a22bc4ac89491272024422f87bb1afd01163d6911f06661cb402285bc8f5b02d404480830cfa18ec87745bd8dea13bc38282b90e5a022404389430c72) (ReplayFast.packedGroup 6 0x28ba8bfc337067e0cf4513517b8e862154229869f22f610025ddc2fd177545f62408fee95ef0bf457b4af585fa2bd28bdc033048940b633b902ca2f305a42a591778dce1d0282bc5ed0bce0e5482b517585fa2f1a8b9c51116b545c60e49072a2df1c5c1794fef8dea3fba8b6cedf228545ae383873c97730bf45dc4af385fa2bca8b4c6e90e4124661be8918a2cf0bf457851658cce1994571516386820cec56f4b07866e0cf4583512188a6030a86fc3990bd542a6027809ca0b7170431b85e6a0a7111c8b1504b892a05ac2a5502d8e721d042a091449fa3111c1fd4edb86ee113c1fd41f783ee215642a87409d231c443784dbd888e16d2418c0ff00691bee38188310df536ee2008447085d25fe0e3897e9b53167476d871c99a315ac76e4ccb8ac20e4c8294b75850e092a47dc1d511f52d4e406905a946700bc0ba49fb891e00d20fbce9103ed105e389874483ef105c0fb49db8e1e189a0fbc1f704960a3c3a141f783ee07a42f5841b0e71105e20b8daa8df718ac37d49d985e206e4071816e935f18e47e8497d88ca41ca417c82f10821aea4bccaa105f22a12237c28112e5105e20b846f08a61ce420d86d704ba412c7fc464989221bc21e3c3c70c91105e20b895da28a1d0220bceed08020dc41bf841704ba17aa20bceed080200c40b781b303720c8c00f811306e20dfc1be915107c642a481689af0bca18ec3788075082e1c44290897912ba25f46048c6113fa145c668497da24233444be8a0113f2437c4fd495d92ba332c6688307141d25766de8da912b925e6294885f19a227644bc8dbb13b520664058818935f40b4200837f06fa45441f1803102de06cc0dc8323003e044c378912f0e2201d429089af16a62ddc5198b7916fe2dd486fc1c721bd2d4e5388dbd130926be5a78b531b7a26ba816c471205942a67768401003e0dc41bf82612151458e22986d6a2c33e1c1ae45fd873a17f28afc4ef0e45457628284f11831456e1ca8bf9841a17aa5eacbf905f22f52665cccb13d213cc5015159838e41ca8abc5050a0e30e2516ca2d16920cd45174dbb81f236ea8aacc0d09f2315a8a9c50509e22f928a8c2a906b9453e0f7828d049536ae3a187410e1e44c26d4c0f9038e36a41a88daaa25f1c1c3a051298a0a141c2788c1ca243332c50084fb13f136f62848cd09b7736cc6dd85971b79445e198833f066e28d2516c33b065e28b2875c47f01e126fe2838509137d23ee2af88fa9e9706a47a550d7877e44ba643c0cd190d252e13b894aa147034c85150cf80ba433a2bac4370ae93e360668f8c90cb06bc432502f84fa40ba7aac2811ea91e7e13a879e8e9f03343a74f8388ba44a20c3c335030d372e1e58dca9cc73e0c731493d835624f2482c30b120922962ab88a48b5b156c2d650118886435a56ac1ad202108d613e823490db034456a40cf819e21b218dc43b063515de0d8857690d309fc43450618aaa44827dbc1bb1f6d1c0e33187028ec30a443b050598ab24162770c67120c138d630290ea9c5f19b488b40458e5a01122a2c1bb0a8919463288ee09a0338d471783bf1a01453604f801d003e091406083faa29717ec4b8432b8a961bbc1954fb588aa3ed28a4c4630b35451e229873c90ab1ba419247eb8e3a21543f548bb83aa22ea890c167224145163748326a2870b0c17751418c7224ea89fc289044d1f463e88001001a406a89ec1e7044944ee09f8878a2731bb431151378b8619c42f350bfa17e196289ac1390c4944be1b3803f05ca44bc3ab87cd1e460e840568124921f0b94487478b8f1601b2899c2bd064d3e6e1278f9aa263114c14786530d5925c66e18970a25f04fc038491383ca244a895c711091a161c2734dfb8b0e42326b9c331065e26ba0bcc1791ae637ea668cd9319ba04dc6684ccb9b26050c0a4c149199544a61e28e509bef2acc3158aac93d727c431589ea878f37dc1e34f539ea62d2c18489d69ea70c1c18589b08c9337dc69286491a5137de7a98df6a24b1ddc08e512383c20a0410a5121890e152a08ac1bb0229446e3788f5b222b173401a511386de3a62888c6071fed3b7e0f78edea20f0a041708bec8b9f19cc2e783ef0cad440e155867b056143d60eb81db05560ac42af8e08a1d71b943758eff21ab0a2411147918f221e626cbccd1027e365a861c4f709fa140c63050b7803e0eba4b3c5fb12cd42562b084b6a0fb120424d507783c225da839d0b70b4141a62d4852d0b213ede2a3816e882f105c7db50459ea21ea486e4d69892e1bc20bcc18302f235a2782c1af098a047a728ce5107a20f5c7304e519c9a0f747284027804e005c2ad8f0499d31bac25b4ce799ca33a41dc8ce6a04f0ee466d4dcb8786372a80fd0c30d754076173884e9fa317042f24fa58dde1ba42764e639cc6393c1ef8e509cc70f541eb8e629f070efc1e583c91cb53d4e1e483c5079639aa789c1e517e11d4613d87509e0b15741cc47b18f221ec2704c67b0e71381e38387249a3b34742058cc69bff381c1e28e089bef37dc1ed83dd1cc537de72f83df1cc1372e1de8d109b9317042f34dc78dd61b942754d6f8c7a17042f54d658fba1e62312c2811ef5188631286e50c4105fe6b28df702fe35ba6b2c18302f235926d8c4850ac241a2667c3f10cad33360d390d499731c446d84cb7996e333c65a817b1999)) (q (ReplayFast.packedGroup 6 0x2e045b68b91172a2e4c5b0888707ca1bf427f84610fd6103a2ecc5630bb123ae4758631167126ae231846516b1216e42d851109f22e1242dcb6709f62d7212cc2590e0e216c88481671dc9216e2b18259234e206638387411dd611642c880b117a11fa65c18b71171a2e5c5b283e508be2cd220bc3e508be2062208c3fd06af11448ca4259974a158c12c848720c2161c5e542598ac6411c0c484171fe62d3424284b1096e13bc5a28b9d14f209644de86311ea5096663b8b2115d60d5c37f8ecb04b231e21abc6f3167e2cec59e8adb1356118c19c917084b31c74765885310b2216c5ab87e90ea62084571846307ca1b0c2d0841106ae096456f4aeb968e2bac6344b4d8ac631c45e54ae395c60ce45a64c7995ce0ce45a84b45972a2d1418189ba93bf054c4ef4c778e561ca45c54c718dce46dc3a048198b3620642994c698dfe3b2a5e5c52909612e9615e810705b126de4db89b109fa2d724dbc51309f226da59ccb5916ba45b45af49bd967226f25abcae906722d5259cc303168d2bae575833916ad271e53b863114cd23ae5cb863116c5221e5b08631172520c63368b6e8313158c41881890bb3121c83081670b1246cc2a7418990620e5c1c783910ac6411c0c487070e7217742ec8e0723561bc4256851b11d60b2c5d38c6903da31e475a8c8d22d506264188397071e158c0c4885f890a1c44475885f18f202144e2485f8e22411c05d90130e721774646418998ee2e94418838f07220ffc2b19047072e14a4638885f21c206244439193138b0c9c194808705910626638852908f627148da8b210dee2f2c4e3833d1072206c1af81bf031216744efc56912b9271e5978b2319a22ce24e2c2fd061227144e389c313be273a668c3e508c639924efc6fd19a1217e42f89de98ef20c41c783970ac6411c39c85dd0bb231dc24287111d22404c3a08459191a0b248c5c085010e0ca2646c0b9191a1ab263bcc7118ed43862b184b30dce1d0439f8c6908b23ad25d2c8310ac62e9465cc7390bba24ea5d2c34f10620e5c1c783910ac60b3c8c58ba5090a1c444758c79016e32e487081db095a066a8cfc51509f614444f24ba598e22e928c5c0b103b63fea63cc2c9006a058c1934c7192d6058c6384a039406140c28b8c14940727a427f8a0298e325ac8c5815f02591fbe3f78c6c98d343840cd4bcba36a31e4638856b18d10b2616482cb00692e9e0428083033120c65e5883097472e8c4c582fb14f52e8e17c8305130d27260ed81969063158c20b8831090a469c25b8b9d13922e8a5cec71106be062419480871dc927262b18831234e2e9a418cb9d059e27243838863237a23ac8cf8563096e041407f80b508a211540f68831070127268de8ff3082e27242b19047096e46e48c98b5386520c9c0438b52a37b46dc5ced12f173a25728dcc4b109de2e944ef4b9d973a46263888740973b158c8bb84b703123fcc25884ef082e27248238ba706be277e8c489df17392e9e20b8ba5869e462417c830513a12e8e8c489df174d2e862328e78973f076c0ca4b9d97422e745cf8ba5174645b6231916ca36b1cac3948c70a2db0f9459a49df85f6277a6ddcdbb0859105e2b182c30e2625ac192815f082e09148b681f4882f0b0c192918b01820a3c20b91b70b22134c25849c993922f2e8848167064e2d4e3748ee4939327242b18b53236a12c425b80ff1eae462c7f991b90ad21bdc5e582fb132d46e619e88f316663bac28d845917a216428cfceb50b223fec5e8c1bb233d2f2e5e88bcd17a62ef428d8e8f09062f2a8dad1b716a727248bb91b5225e2d4a8dbc485237927268db816712d62722772cee506520a3c39f51b78ac646e424284b1096e03fc8e091b9090a46da8dcc563237246fc25884b701fe47067ab89c923170b0c389918b05ed46fe8dc91bd8dde1b9c19381bb2377164422c873ea2db1bbc373916ca37345dc8dbc9c9236b0b0c20b87130ca30c9432886f0961b0cdc5864c79a3321bdc63c8c4f166e118c19e8f14a3670e448d8c37107f531de4e48b53941e0bec5e949c985fa2722475c2c90b8e1bc23f7c6f718ee31245998c2f07ca0cf423087ef11d52cd62b58b5317ed2c8659a86650cce198c59051af88c6117c61251718a2645c264fc463193d46668cc86670cc62ce28d6d1ad0cca199c59151ad966e19b462747098c721c22596cb2d0cda31028d5c6e709421c92418c5630dd6171c2e28831096d46a62e385c112c5469e242851b0961469610f91a38c46187c8d0c457075d467e05e8ee4a33b07ac10849c9861227228bec72b22f9466e161871322d9327e22f8c3697eb1cac5968bf518820a542318c9ea33331e43358b36a32f0b0c386916ca23700d4164911a966b465c626866d166907de0fb8daaa32f19a43358b1ea32b114c8b54dab9b5621528c3c18902dd460e19b833d162140b627d851118312c3619e8b0c83ef460c8c383fd1ff21ba40fb918d07fe0ff401880bf2059464e0c4835ea2db45b419251918e2e1734378518f809a026a8c6c563208d462e76f8324a3130c1c17e830913813b2e3798ecaa30f257c0fb51858cee170431b85e4a30707dc2aa9046a3031c54378517b8e2e446a8b1c555090e015c02984b6a07f19ec81f502d82de0c9a0fbc677205a45ec3a181f708a60ff2517c6291275288e8b18a230672) (ReplayFast.packedGroup 6 0x1a147a08b8895df31dc5908aef14d2120437a8463137e2d2c5708af186721c0c74786830ad245aa577cb2115db2dc44df8b6495d7123c74a4ae396a6057c8208ac1048a07a475f4ac181820a3c3de4a9f81ce04ba52cc2f90b3526f62478e90907f0f8c7834703852a0ce487946e3891e1bc20c5c18b05b11b865b78b63056e2e2a35ec103041e0b6a195c7210e4e1c2c29141f7859e03c40fb893a856f0e1422f85051de241f20fbc0f103ee26cc15b42f99042211a15bc63b0c721c1c40c87411dd616344de41f781e224ec370855902ce37ec07881891fe6465c41f86f70c7207dc398833d066e2c1c8c18aed160a2c245878b0322a60adc23f87050b7e0e1437141f7831220fc7f986e1210a156459081671bf61bdc0fb8a9f0e522a4c168832b22a62f8c27c8bee85a3118c22f8bea83ef062441f80f11fe61b84842855908f618e43148b2102ce37ec8cb86f703ee1af4394883910820b4438182f9065614142788c1b1cee2c5217cc46308be0be45da4703964220e4420870306562964361829514a5296662c84f9181d1c0e231845f181d1af657186bd193e32b48ae91548d7b30046268c3d0a0a119465641f7831220fc0788ff30dc242142ac87390bbe18e43148b2102ce37ec8cb86f709de07dc394832b10722104168846308be2ed46198c1b181e0adc87542d18d7a2bba0fbc47b16421bdc0fb8ae30ad22b0455b8c9f192e0b443dd46e181e23fcc8cb883f03121c0c49d453387ca3a0429986e10ad214dc4bcc68322d51c0e314863b0c722c8423d8703067a0cdc5839183160a2c0c4df8b0a8e072c8437b8aeb0e5220e4420870312f22a6435e91af0d7639e43428b2a8e071bdc3948861105a25e452c8a9307ca1c0c54e4a598e522184416883910821af41f284630e0639e452c46bd94a20a5473c86bd08ca1a145ff4aef85f22f0a575c2b315c61cac5fa8c6e95c71bdc5ea8a9f164220e44208ae3193e39e452d4ae3963e2e846004acb870a3fba4efc2950d7920fe0788707107e1d04775893b08b218ec31c89bd8d5a0a2c1ae483f81e224ec5868ff3163a1bdc314863b0c722b2c5668ab5137a1ca441c884120fe1af4230868518512096412883e937b295c14a8a9a81e303c44d9c16716a50cae41c881b02ce1564839859b037e15a40cb832b229a15320fbc1f70a991eee2cd881b0ff61eea47bc45107f523ae1c28ed6906315a42cd48018d061cf23f7c5c10bd11cce33b905a8a732db45b08b8717220e1424083e520fa3ba429c40f19fe603c44188189137a466c5a2873316e62d9c5bf8b8f17321204475473381e23fcc0c4919b168a26f439987ef16860c0c4dc47ef90621fbc4008b3d060626c2400c48110020f9453a47ef8fde2cfa29cc3e913be14e23f7c30313651cce078818923362d0418189b481e3466c7f9818915c61fbc0788733067a23dc5978b3716462c5c4dfc48107ca1414400c38508be200247bc33d15ea141c19e873322ce0bf42408aef15f223ae1c2845f07ca200624d856d881e1fb43ff40f183122b8c3f786f711d646b48da88390e6a206c40080f1184e3114282838508be3b5c2cd8c650ad24622078d1ad0dee1cd44088189090203c447b83ff22ae1c442b68e8e91ef120437b917d070a23dc61c40f1890246b437b88391036313c6018bc50a0a0adc8be80f10706312c8c2870f18a239cc5c948eb8dee141c47589bf16362d3440d885305fa141c5d7845f1dfa166c5c28bce937f23ac57884810e56141c37b917d0e6a0bf41c28811176623de74089df1d1d23ae5dd8af10e56141c37b873510720bf48be882110a62ea41c18efd177e1c3c8c28bc308ca2e4a3f7caf716622c7437b88eb189230bc4df8c6d18ea2bac1c28e8f0fde15a447b48eb96622c744754ae383122bcc0c48b8316322b8c6088c3f08be2cd42898a00966b317c37b8b350e6a204461f8c6307ca2fdc62d871110422e4e2b6859a95c72c6459a8bb915c61bdc41c88530e6a208417e8bab08be3bf42cd8bc9170b15a4592c70f0e812bc617e8af10cda199457c4af19782199c5784af7867a2bdc59948eb91d61bdc39a880105fa2ef45d88ed117992bce19e8af3164d2c6658c866d0cca2c9258ccc3d0cce2c625c1d17518c1105e5b48b5b16ee2dec20b8b78906345944188ae88a6b120429a4b81813e06625aec01d00660e625a6c7fb10721cac36f8729169a126a598c72b0e5231aa596c5c121552c6e59686650cce2c6a58ecb310cca199c58e4b31988e19b45984b4d98820e146114b478b0e416259dc38d0bd52b6e56d885e9673141c285850f13d12cd6395872918b92bae8da86f717a62ccc63989bf18ea0adc19e80f095c7144417e8baa95b714242868c2e91d70bf428388ea937f31b42408c60937b26f45b38b950a0a2dfa4dec9bd137e45ca4decb610a162de2475cbc70a162ec2443c3071315217e50789f10a0a280242dc083011202d487747eb85920c921ffc3ff2252467c50090c318b50ffe42d87eb07fd216e62a8c6109fe30223f5c4f50a1630523f4c3af0c411766042832687ff30bc2798c6684b304b417641898ac6062465c825883132e9412c8397071e158c42f82590722158c2ec904708f62c841c783ff070606243f585290e72177442d87e913563994735888717322dcc1f28b8e910f23ac3f447eb970e)))) (q (q (ReplayFast.packedGroup 6 0xa341104195973e06d40ca4b7d81c62df262fc44f06ee0eda62ec2bb00a60b6262dd03707423166006801317e130063388c0098af11143474c558cf609a23a6c3f10e99314e2a9857d0a95314606d812e844f0a441134c4f8af636f42a44c4da2c24102625c5551bf531262198468988f45a416b4c45857a1bc21bfc6eb0a96153c1bf88f6905f15842174695a0a61a5432b4537905e14da620c05716e105b60d9816c987f034c7c94c3d80b23dc2619c60d1d3930a61bb8ecf1d4a17241db4c1b810e0a340614c1588760dac1cf4c11835e3eb2600c5c30cb11b5634986d497ff1a4c32c4bfd991623023ecc7fb0fb12fde065806e907719a441d4bf58dd226aa5f9c3e30cad2fbe70480f097cb06fc1af4bd58ce21ce25e9c3bf1cb12f462aa8738979f12342c384ec8eab1d5438e4bcd8d263b825e5c675208525b614781f512d92f2630c8ada978f09e48514bc5835240ba3cfc2e50f3d2e2e3378b8a95ef026457b4ae98ab22ba2511d17f14452f0e340915a978319f483148a58ce622925b6c67f16d92efe2aa90868ae3016c2b84bbd850a3b1a5ddc05b1e4d191e0d1902088531ca4323423384662fca213c4290e6e109a5dcc2770ed61ed44a54bb58bf6436479d812497631e743ad806b000a085a428c139190e0f1476088510022000c80d469180fa3332238c4710d220fea2dbc5530b6d2eae02a8ed502191aae38786ab0e7d2ea602a8398974b0b0416c4ba38d3a41225d0c48101ea12743c38186973b1cfc3a08b9b86be0d745ccc28b219916de2be85b6972f071c2ce4b9584de09b4151824a97072e0c15649c9810a020c4e4442d8106022421643bd9cc6344c1de8d28968704a42758b6309d124d659a8b4292171b9c37480ec913b227449a83051215250e185830710fd22562e2838f0bc9145644a85110a2a222244ac8950a2e250a5c9c6ed0dca0bc230bc6170de12cfe33b85c3111e2cfa5b6c5c7040a179a5b3c1b302e92c562e38b6c920b123c1c046e38e321b8a443c90516ce221c58a4b45841e2d125c8c30313152e260cd819701fa2e225c7c2bb21591a5e34b8b830dad2b761978adc971b0e3c24484b697171a4432c46498e2a19225c4c08500692cfe0f48b3e96db19dc5b64a339466090a4e4c0b113912dc60448b70970f2e1c7148d8504aa38525c3cb87049e095c6c04b879aee094c7084af981660aaa123c287048d1fa657c87e8970b03041554b83850e0a2c32c4b7f850e090a5bec1b902592dee05e82aa826f365c0a3813719b92dde0dc80e302552dce017903296e30dc401a4b6f86e2414c1fc4b3f9dc219dc2e18b3f16db007401990de96d7190411b4b69896e2bae37782d8918b23145a18aea96cf221c5324b6388aa0ec2427ce0d1a5239246f7884f1c4d07a62e186771dc219740f48b3e918b0aec4624b57863a26225aacd0b1c860efc72243bd877a34625a9c49101d905860b0854a968b3a5459b8b4496a31c5c59a86f0969f0dbc59b4a03a33e280a5a6c2f301ce1bc25a2c0fd05b12d0e38c8648968344742f34b3f8cba1a5c1214b3d81fa00d259bc2bf058200d259ac2c51669136626c84cf0de12bd62468af4966b0b1c01a4b31889611ca56dc2910445217e42f89e30a2a302242fc50f0a0e27a214bc283052d062656d885f03123182597c84905b60afc01a4b2b88e61b5a4dfc665137d2c7e38c8491058e1bc258eca9d0c5e2a4258dca730c5e299a3e8c05f0fa12c6602a839902220aec7ad4905954624144cf4b15920a2612587caa3161b2a1c17f899e96170c2c180898696132e8c5308a6505fe2612583c70d160d037e06f80e10de12c1e16382ee8f771bd43dd4af78aca39f257ac5590a912bce0ed8192910f0c2444349f988be27e2578c465235e2ff24fcc3850a0a395a286caf715e913de5798af10a1a13dc60e450b8a16145c4fc4b05960a142c27a8c12960b314c27f8c0695ef2bdc50284f313d92be638a861e95ef143427b8c1895eb315c4ff850118192bce62d8a010a023042578c9f109e6281a577cde119ae0f146ee4aed85f6267a273c4eb1fd2139a4ebcbe51736046c4eb4ae982ce153a573c6e90e452b961b783b28bfb1a142fe415f82be0c9a259c56309652b8e38a86f11373172c88a49b3a32200d24d5c167064d0e2e1c584b6900315a44004861891e172c8c04831901614d240cc58d0e79203e13990448e0744bc2cf85908dc3158c8d3459f9dd61164897453980ce3d72299c033092d14be775828f2081103e2b1816722090abe230840e83170a444a940f193663fcc07841898a263042078c189031608b407841f7817e11ca0c5c189208e0af40c58326831306240fb8ae301e20abc5bc89bb0a72105e2868b60855f1c1c59082af16a620643a081531dd615a434184170a5e1b8220bc9b516b6144c20b452f8a5e26ac2998535137214242cd88d9103e18a487f4533901e20343a9881b0d7e40ec2cf452f95da2e32157cc7716420abc5b78ae916f62e5c5aa8b5708c60a5437a883920fe1c0c40d86290d06381c8b584ef10610abe2088c7716422b9c5bb8b4f15ca2da45be829507ca118c2978ca9193a11dc06082ae8a5f2da423183e5169e2b9414a83391072218441d8af120fe2d6c40d880b105a0f4c299852f0b352b9e3838c7716421bd45778b6b15ce2e345a884630e06) (q (ReplayFast.packedGroup 6 0x176432087f30fba0e9a2ecc405189114564c2899101f225d2216d0e921c609b2215c27f216910a619d91588843108459843e987d210a40e481c3143110a654d81c114390fa64cb898b038e25d20ebcd9318ca36520c3c3c5077234520bfc89702fd060e0e38186828b12148c04111820e158c5d340218042236a022c67d085900860eb8083010a05140c9811107d200841908964804339140a2801903ae020c0158021005a060c5c4855f07d23f7c2b28ced008a02140c9810701de1bcc190884b125a256c44c85d911ea0ccc6cc43e9828a00640eb8083005600840168183171215942af80850326041c676811101de39142148927110624a44958925090244341f287f910160fa4181856911722432214c1450032075c041802b004200b40c18b890aca212c2af80850326041c08880ef1c8a10a44788a5110fa23cc47683e5221a12043fc880b07d20c0c2b488b911c510a60a2801903ae020c0158021005a060c5c48565109617642af8ced008a02140c98107022203bc72286f30666233c214888b129236644a7442984620ccc0a2801903ae020c0158021005a060c5c485651096176467680451c8a1bcc82881d70106051400c802b004200b40c18b890aca157c0428197016a18a4744868308e61b4a0c1c1d71ff605160eb889b1c8a051408881831146367421488ff221e238449788fd04620c844844429861621fa0c1c1d7028a04447228ced030610a477d811122121c6c04180850a2a249c21588828a2b04446b191090e36020c0428343122a2204215d1191ada143c2928178885339140eb81450222060c1858876830710a445481831b3910a677d8e76830733b44908321109624cc11888e682af08c444841458856226c0eb802900320c840a2810b0a2905160a28677064210ac0eb8e450de602240438ced1096060c0ab8877114e22b445b88a104620f941998e031ce622d40e4842911521a0c4aa8e7682af33b40eb8089010a227c52888f510fa23941f281571bf2070c84988f2913f33b40eb80890106227c45980911206220c49683e51ae2070c849892a9207075c041808502ae08c46ae88990386424c7ef48b3924a08c44a8489f99da021c0428891124a222c0ab8df30386424c4a748918112020c0438085012235f46b083e502ae24b20c1cced0106021c44888b3129a23c40488cbd1ad6070c8934145864210ac44d81d700520064086851519da212c0a288b311e232f46ce414583ae226c21580190052043428a8ced0112021c0c18877114e22b445b88a107ca08c46da81451c05060e67681d7010602146ce81831262227c4ad8951125a23d407a809102ae34ba44fcced18ea0f945284515920e228c481890907ca060a215ce45085614540eb871b0cf210ac041802900320214216810d0a56227c0bcc17918ed24c6448888b07ca0c8444c41838112020c0428daf126237e40c18d669263022404180851b5e368a216c561072210b20ebc1d7113622fa497ce45010a24ba44dc89b1c8924be4b58df491370c2443d48859286221418488fe8bb3447c7178a5083af02c474081db03ae157c82385d901623a040eb81db0abe2e9c0838321109625bc0778e8f0e5a3914379889b110a24c449788e70a1e120419987fc91373914185889b0c622222747cced1c8a248418588829d0339dc77d8e81208e236a740c0b1005200640c781d90ab6043246dce4511b618c44654e7799da21ca2ecc5d9016244640ec45d98c52446404280890ab2153c37786eb0dce02c401490ed025a02cc016802b03b61764178822123460b32088d1090042020c0168029003200ac08681110ab22e22739c55b208d398e37486ed0c393946041808721f9392631483cb1ca133be05a80b12212147c28d8590997f19f442d4cbd925208c44b24c75846224a41f2892482ff05fc63a4cbb997a33bc65d824f197d33be129825519dd3916314893b11bd390e374913899ff154c2a74ced810e02148384cbd997a33b412b8cfe9aef1c3c2e48d769c2b19f482b4e118cfa1792703c5c118c2189a674c561072233a45e04de187da15ec2a44bf98cfe0e5c5fc4ddd8b8e08145e04dcf8b0e3d926ded10f002936ce2a38eb49b5b40fc0784da5981203e45204da18eae01aa6cfc58d1ff1365e095802f04512e6e0db81b312b919462cf912f17363baa2a2c3230a8a19426c2c4d11d7936060fa82449aef1a8430e4d0b8cfe082c6e44cd78cfe09ba66ac561072212c249ac9350069334645c895506be0d745ccc4591731163e388858f0e8117f631685fc833f069c0cf81ab1b9d1ec60d3819f19a907f6065827303c600f412782990f6207f23e4c0cb0d72318a0cbc737032d05be2a9855f02dd09ae39b826a870f0da41d387c9070d3336449847f1dcd32e633a823d06520c9437680e91f6e19725c5c5c9171532a633e85ec993f158c25b4c9d85c2325e1408124991b110c8a54c8b8d5a11643a04c8788920ed2392c51f0e4931d663a8d3e98f3007c03a4c779a8a36940bd8db298eb36b40bd8da098e719044a34c718276052c0a78cdc98df07d4121495788a2255a367c739083e1b3c23a4c6d817e11d2635c447236131a60de813098cb05140df8d931b3d21d66cd88748f4b34e469987a31a6d1e3669d8d2d1a5e34d43d28d36812706843c6809298c709cc14f4c6183de) (ReplayFast.packedGroup 6 0x79c11182210e2e0ba409388f4809334b403b8877009105063068222809334b40ce80bd196a2d2402480c904ee351425e81411d821d6c039806b07be0f2401e8d491a7e25846994285827e32d2024cd311a7606dc6a381b31a5e02f43e88223044201242f782df1a963c9422282850ef2255c3e28815019626b23e8cd311a7606cc69781f103de2d5c69b4277996a032409c87d11a9601240f381ef1a6634dc01e806b0eba1ed469d82771f36202a3e8ccb5027227f45c4803d0fa234ca5c4c13910ee03240ce8b8900d600248734b89969201640ce80c90d6e3c3a25eccb5017a35140a684bd097e351c69f81bb036e2e246978d311a9203244b088771e8e30fe01e8d3297bf02fc5e4d0b700e9012605e82230c1235245e48d3f009232d41e5898c977b3b0c08e4b89837a06dc69682771a612d5e1968b56901735244058d38829f06d40a78d30829b3514860814d036a34c25a4c14b1a6206d459cc13f1a59294669681b5143b052c69849fd8886111421f8d3f1a8e36146a049ad977a34e24b7c4c5043521de1718d3a901702fc05e86c70c123f7435690e91f8d1f4613b8d49196a032405e896121b634fc2f786091a96110c44684238bc234f213bcd3b05c625bc6a58cb50192067413b8d33007a3d1c0358d2f0eae06ec3b98d4710ee12ec262880b1a7d09de4b78d4b196a032469d87d11a7e0f2c13b80731a8e1d5c0dd8773084634ba4b7ccb50d6e34ec1718d3b0192067479a87c51ebd1f460f38bc884ef03240ce80bd0796131422087d110a20a1413b827d1a86352c69c8d370d92259612e82ac92b71acc14f495781b201f40ce82e317751ade1428d3a8c673f0469e45f780b20a0c2fa8bf1106600146d045f188ae0eda203c0211a7609dc1428d391a9611347bf404b8512088c024c0750092012c3f74317807a0f74472875d10560c5c6a586b10be618ca18bc0bf086a00f41ee88e50ebe1fdc3ab877d0f9a033422984591a82351c7ba8c15098a13042fb85f1097634b435b8469080e0c5a35bc0bf007a0f7447287570efa1adc18bcc7b18fa04b45be80d51a5e24f418b8d3a92a30b8c696494f9e6634ca4a6d0831a81252e1bc83b092930f5c451c3b106de34f242fc8a708e9034e6a586b50872034c2f78271018212ec42f8d2d00b606b44a18d35051a34dc45190dc928706b402d82e712663cfc7a18f45001e0862499c009001635e242fc3ab10bd24c603f81e512ed24be13882891a6a34ec0f282e7125b08643bb891e8af3352c06084390886111421f8d431a7e351c6a083ab125a17245c590bf0af211e2496c5871d9d0a5e21f82969257099c1278a4e9253078c13d8216924f04e4492c12b1a5923c625d84c511e1248609f811c922b138c6a3490d886e3a9a484c9731a6900460088013023e1ddc10b49078fa61f547608f17023e003c10b490380c2030a47fc3c50792350c2d48d4491fb01fc13e8f3e91eb3d6c85748f382a23d5c6a247df837a04b20d5c84500be34e4069803d00de1d5c3e68f230fbe34d413a81e1116608546a582df08b2114c6a38d4121a230540d781ab097634b48508d2e8fbf211469c80d3007a01bc3af87f70eba1ed43ab87cd086223cc2f7829b1a9611642298d471a82020460a84bb098a34b45be8d2f1a7606a43ef429b9a72034c13c86b521d20a6c1278d3691e710c40698f751a82114c6a586b504a3094423548f1826634b2476c0771969239e69d835106952396066806e90ff034c35c846a908b0f141dc887f1969150614784530ca644c41fd83fd0066150470482448adf093c14d436d86a2318a128c3c5088621147ba821b04a235042b7836d1a8d1eae32090a70f561f1c21548e387863af469f48e180fe3c4a46dc1a31a7522de0a588b7119f0b8469d48b7824a2fb479180011b4122d641688b381a60a0c456c3c5191922a620a8c6a914f105469e484d861601ca416cf3319691f9e6a185ef04ea1dc43b18435087210dc69f8d4b1a8e19146988d3b203a34b42718ebc8ee3000400587708c8b06dc22a80670c0e3524010864501851e7e04084330ec519963cf8d2c8c8b181c6a486191a6a17bc147869b1a7634dc3a88f450f663aac6a186b91295104e69690c11ef50db621a8413106a208c79e87f1074230fc1b3840306da34f2209c2790d6a10d4346436d92ae151c14ecd2f035234ea128c00d04f21ad4069843500be1db47b987c70d160dac1b3836d00260034069843500be31ec63e866508261f9c3f6882d109a1914128829d065e203a451c8150d1920a635a82790be610d441488350d1920a635a85f3078620a431948a18faa1d74852800700dd227e4158632913701d465a487f9e1234f242fc28508720ebc1d884bb09c6135c2f78d471a8a06c43468575102620da28bc5171a260f1472b451787720efc69145118e5221fa0c4c18910be2ce428b851113f9226616b8efb00a6043244bc88106660ce45a4489186aa3812445c4d5099a1bc2270c4db09c23bfa441c88319d604fc6e6488382a2369a12ac88304aa093c6aa48839aa2094c6e944e589ca1bc20b0c55902c1220619b833d06622bf243fc72b0e5a2f7a43ecd7313a60cdc4d6440b90fa36e42058d4290fb10342028d408fbf09dc61e45d9819a1f7c2ec487782720472405c4571792186401983b68fe7111441947dd880a))) (q (q (ReplayFast.packedGroup 6 0x20469b8d41050e113c06142198506016c21c85f703be3cfc7a282e504311e3e0d68d3a8f170a0c26285fb12591df621c8443087e350c69f8d4101122172312c28b0186116445c427d84fa34da2ccc05d03ca01fc2fb82e11e323e2c6978f45219e23f46a381ad1a5a038c7ab88f31f6235122cbc5fb074109de143827688df0a2c7a642378f423c8c3eb87570742001c038419d833a06f60d88d3a833b0f142fb844300be09fc03f88330eae06f411b85fb1a6a438c0ce423780fe09fc22185f7078a1d2a0dec05f0bee1db43eb83c5001217bc4b7821b1a5a12ec0968131058e039c59641b985120ab421a8451024e35047ba87d5102a06e469b827f0c821a3a0dcc4511a823dd43eb875f078a17dc12e819d9a6600f4037414f9a6e077c09ec27f16d5049e2fb80090bde01dc65a83c5024e34d414490e321d223e411182ad1a6634dc22c845103be093401e8d4b1a8209fc32082371f221e9a093c077196a17bc21a85f700be00242fd8d4b08b20a2c356863f1a76033c7c380c31a6e02140f28f4b1a5d033e14080631a5a06b44b940a980fe093c746404985ce449464b400f9e2e244a004c8ed0012003c6a185f7019e34fc0248d35017e0f6c1e883dd1a8a34f46a48e9d1f823ed42f786070976135c6a38d4b1a5a032c1418093928634ea004c00f1a8600242198d41086e351c0678d3f012636146a24093809234d40078d43001210dc6a38d3b037a34b417381b71a6206ec85985f70b3204f41a98092801334ec0078d430bee049c0048cb5015211bc69880cf1a7e012469a805d033a02fc14080af0f1e06e469681bd1a8e165c1a981cd029e135c5e4414f829e35120dcc0491a6a003c6a185f70502033c69f894309762f7a054c00f1a8617dc0678d3f009234d405f808100fa02a46a08d2f06ee06e46968d3b1286187e25d83ae801311bc698800f1a8617dc0248d350c3e01f400080091a5e06e46968d3b02721e2c806461f801e350c2fb8127009234d40ce827b0ec5108e2118d328c1f135c696446f801e350c2fb80491a6a067403b81b5196a34b42378d3a8bef033447641278bde049c65a80cf1a7e02fc63c83b0824f17bc0678d3f033a02fc09383b121060dbc6a08d3d010200fc61e41278092034613d8d34819f012469a80cf1a5a34ec140800f1a8606d469880d100ee32d41e2843512e2003c6a180cf1a5a06d469880d1037234bc03e819d009234d402e8d3b050206f46a38077196a0f1448686af0bde17e46a4912f0c79033e0078d43086a012469a819d019e34c40688127098a351c0dd8d3b1a5e42cc14082e700fa2eec09c88ec824f003c6a180cf1a6210d4068885111d9033e0078d43086a012469a8077036606dc65a8d2f1a8e34ec06684c510d5003e00788ec819711040658d3e801f003c69d40cb888a10f46a585f71a81003e0078d49009234d40ce80bf0502032c69681b9037a06d46978d471a6201f40648127019e34e436883530c1e1e240e6859308f1183e0248d3500ba067486888331a8211142208d4b1a7e17de1bb9110819f049c0658d2d036a34c406481b91a5e01f40de8d47001e35240ce80bf06aa17dc0e6859308f2012469a828100ba067435786c5019e352c3f987ae8bef049c0658d2d036a34c406481b91a5e01f40de8d47009234d4140805d033a1e243c78833176211042f7894d1a7d049e52880cb9692012469a82e70502067406581271a6203244b940cb8ef23c5c0248d3505ce003c6a4819d017a18948918f8b019634cc69b8d3904ef097478f400f809234d400780c91a6206d40d98d2d1a5e34ec1738b49024e3d543bc8ec1000a3c5c3ad82770bde325a0a6c6c908f1003e00780491a6a06740a68d3f0bf20f2c62d827b850234ea0a6cb49029a350404080491a6a255c6a3800f033a02fc05b80b10bee352c3be8d450c3e3d8c7b3806b1a7a34cc01b80051f820dbc74f8715099a17bc30786f117e225dc164827b1a72431469b461f8102012430f8d348efb012469a89571a8e0f7c039861f8eb211c68678d3a829b0ddc0248d3512ae18a405f80bd21063af476285ef029a34f401f83d700de1d5c79187511a6e11c476790d3091a05a428cc1f5049511c62e486530c3d053675e908306ee02fc20a81f708ea3b6c28c8dc50b92223a007c0bf014e1df46a589571a8e110421e8d3f1a820ddc00783d7210634f420a81f708e211d2007c77d1a96029c4ab8d47088234fc0078757087a35041bb807300de053401b803f1a7a3af420a8f8103ed255e0248d35033a06f40db8d2d12ae34ea3bec0a7015a012469a819d088a27f46a381bd082634ea007cf230efa02b40248d3512b617bc3a88217024a34dc0ef800f135a2e266968b5785ce34ea4d6c19d017e02f40dc81bd1a5e351c21e8d4106ee194c1258401062a3f5a4adc0a7009234d40ce8d3b129a351c0de81b71a5a255e89a8d30929b10f44a6480b817e11e23e8c0cb11d912f613c895a84ef01ac03880cd07ae0f2c6a182359a7a3a7c69f4127836a06cc6968f251a5d01264768049036a34c40a58127009206d469880c900b206f46a381b91a5e34ec0ce80bd00d61d5c3ae87591e921ed413b822118c2077c0f38d371a663e6c47e82351a72111421b824d055a352c3648d4284ef01240de88b8824f012405e80b7016200f401f8d331a7a) (ReplayFast.packedGroup 6 0x1f0c40a864112720b7c34785ef045106a60098d2d035a01fc02d80d105ce07cc218845508ae02bc6a38d4b0f8624e2073c0131a5a06b402d80d101aa00c40738d3505ce06a4218845508ae43746a382391a95039e0738d2f01d603a40098d2d035a016c017861b042e0304218845508ae08a486e8d471a960b7c11cc7c51271085e0738d2f01d203ac30d8f5883e7004c69681ad01a2035401882e7035306a43e0834c83533cb47a281231f52244a073c0131a5a06b411580d502a606a40ae852d03e6039c10b8d411d9e18fc3c6421781aa004c69681ad03520574068807f0a5a07cc0738d3505ce15c46a381e50062085c1db84bb1e86247c1f38856842f17bc14b89131a961e7432287c318fe34c20f9c455089e351c2988d4081cf01fc06880131a5a06b402d822b02a607cc0578ec121ba2054018802f01ce352c10b85ef0c2618347528d491a821acc3208688842f004c69681ad01a2035401883b709760b8c7a140e78522186407341f3802600c4017843103e61d8430c82c716a60eda0f9c4311a96111421f8d471a8230a475286ed1da506a60098d2d035a08ac03f805b01a200c43c180af0862038c69a87e107620a4421880310af20eba073c229076e0b7c25d891e81c71e047a281e505ce0852009c0d101aa00c407180e501ce34bc03e81a9053a004c6a5828b051e0a4469c8d3b1a6e34d43e8831d00ba085c11c8d3f106e351c0f98d41127a10f479042398352004c6a582911a6a34ec1478d371fb606a40098d4b052234d402e80e31a5e34ec1478d37063a07941458d390fa20a74060807d01a2035401887991e8a3ca43bf8f3f0472057421d863f07d5085e0d480131a960a4469a828f1a6e07941458d390fa234ec06080e31a5e039c07280d10bde185469f84e50f0a085a009c1a9002634e414382891a7634dc69a86030f321efc2f782e112251efe30187990352004c69c82891a6a34ec1438d370f7e34fc17088688f7f06a40608f588c07038c69781a9002634e469d82871a6e0c741448d3503ca0a7406080d101aa00c4794877f0472057431f864107d714b42008d40802706a406080e701ca00c401780131a6a0fac69f861b076e04a411243eb81c634bc0d480131a6a34ec1468d37063a0a743e8807d01a21efc65a8059088602bc3e183510691004e3e8829d035203040718d2f00fa00c41f58d47088a004c65a86031a7e3f143e891071a75180e3e885fb20ee253a009c29d00ba038c697807d01a23cfc79e876b1e2e00243018d3f0bf6259c5f6801305be0e9425d81308c070a740718d2f00fa03440d480c101ce039401880090be2180c7e18d4909ae1d8e1ef8d448be31d8c61e85ef0ae700fc45143eb806215cc21c84431a860fac69f45738fa234ec14e80e31a5e01f40d480c100623ee43f9429d81c60a721f5c4e31d3109f631f868e838b21146468cb4835334ec13e8d3500ba038c697807d01ca034406a802f0352071417587f10f061844218845708b2114c3b68d3f1a8e35043f28531127a0dac18e857307d513960d480d101aa00c40f2831d11c21d440ae843b0f3214b46a08f29080218fc11c41f38be207cc272483789c617c23f8c1c501c634bc0d4807d01a209f469a805d05d602bc3f0c02900461e9e00487698862030a327c64f0e761bc2175c023005200242fb80c3089a350a0e2c0e31a5e06a413e8d3501ca034406a8023005200bc0048d4b05d617dc0618d430892112c2238d3f1a8e35042fd8531038a20dc3f08c57063615ce31f83531a6d07162fb8d430896351c2238d410a62029c3c1881302b615cc0bb8593038a3b2469842eb9a96038c69781a904fa34d402e807d01a21e9c3f8876b015e3cfc78b88131e7a0bac25d88511a7e17ec1d280130ed1214625d80e31a5e06a401884e309ae351c6a285751ffa350a175c0e31a5e01f406881a904fa34d402e87f10ed6205401888511a8e0bac2fd83b31a7d0bae0688c570c7e0baa428c27d1a6a038c697807d03521fc40188ff10fe734fc2fd91068fe303940718445088610fc6a38d3f1a823b4c62f47a78e1e1e9a175c0e31a5e09f469a80e5005e0d4c69b82e105d51e9e07380e521ed0d4e193824a85d7244c3ce87c3178909f60718d2f00fa039c07280d1001209f416f82eb0de234ec0d487a71a7e017c30b82190b92352c3f8914f088634dc18e87f30ed61f147d3834f06a20d4c69c90f51a611fce8a78d37004600a400485f70186350c2238d410c822a323d3c27d01ca039c17586f1025200c430985f1076e11543a2461b8c26186c378427d805e0882068c6b71a9609f435080d104e2185e017822284fb09f435b8d4a84fb034413880d5005e185c226845708b2114c6a18d3f1a8e35043d3822905be211413e8d2d098a30447618c1484fb00bc06882710f4e08a407180e705d634ec4b6827c8fe30b1c07183268f4f1aa430bc2710c23008c014800901850866308861683e7114c32790d283e308642708d4703e207cc4458d4503de00cc00e83b11a9634dc2278d410cbe190444d84698b2a0f6c79c8c2a843300cc1d94025805e002449284390bee17342f786830066016c3c780251a6a0a240f7860d0c36254c69b8d4900fe09fc358876b106620543f886890c7e19046a0844f1d4a0fec246840311c611a2012c78f00560094004821900fe)) (q (ReplayFast.packedGroup 6 0x34479f8f450096352c1478f8b1a6d012e0738d3f01a217ec0924001801a351c000828d1a6e0a446a5807f01a20a2469c87d1002634b402d8d3b035a1db43f2806d10661e243b587c501820354004804b1a620d540d381ad097616442c981cd02360d2a036c07d1a5e039c69f852d0a8e0c6c6a0404b80020a3469b807f01a20a2469c87d1002634b402d8d3b035a1db43f282911a9603040068d4700fa34bc0738d3f009612ec25f8d450b5601b475a8d410a5a0c6a025c077196a00041448d390fa2004c6968d3b035a0a3469b807f052203040068d4700fa34bc06880d500123cac8608f970b56059480a4001801a351c03e8d2f01d603a40098d2d01a2035401782170002012c6a5821902b208a416f878f1e85012e000811f01ce34fc0098d2d01aa00bc0258cb5078a185c2f7821b0fa63b0411082df027e0482000c11f001a351c03e8d2f01ce34fc0098d2d01a200bc25d84bf1a8a000408c81531a96012c65a81391a6216ac0368d4103521d3a0a9c01300fa34bc07580e9005e08640a94001800223b2025c07d1a5e03ac0738d3f0062006c0118029005e08841118b510c0a352402588291a7100060098d2d0976047c0068d47042e034406a802f00021e3c3b3406d88a236ca000c0e71a7e0f140068d4700fa34bc0188009010200046a0806d08a2151c1fc875f0b22100c3fb859308cd047e0068d47004600a4004811e842f008c01480090bee047e061844b1a85003608f8d35005e34ec10b800d0fa234e4144827d035317bc111400d9a76039c69f80d5002634b410b8c110ef61f5c796811f1a6a06bc262807d1a5e03a402d80d1005e3d0c47e800d1a6e0e9414685ef02a708a438982f0823f047c0a98d3901ce34fc1428d4b0bf606a40098d2d035e131406880d504fa24cc7a141a981ce34fc0098d2d01aa0a1c69b8d3b05ce06a4608428582a634e40098d2d035e039c69f84c501a2035414582eb02b22d5c7a1415980fa34bc018802f00fe020469b81591a81054e0a988ec834f04ec795415d8bf6038a0a9c7d102a505662298653049605ac2004153802634b406881af12e5038e81b8c59074901f607182851a96054c69a80131a5a069c068802900120a2c175807d120625cc65a407d850a352c0098d2d034e01f40738d3f00b60344218845308b211343b68d411a8e350c3eb836b098a21141cf40e3802634b40a98d3505ca34e40718023005200243b481591a71038e3e882851a96054c69a80131a5a069c0738d3f01a2035401880c1051e34ec69b82e7063a038c14b815d087614b46a086a708010a160a98d35002634b41428d390fa20d0a142c3470182039c69f81531a6a17ec0098d2d034e035400482871a6e34ec0f2892f063a0b9c3c584bb097e21a41428d471a8a1e642fb877f1a8641a40ae434781ce34fc0a98d350bf6004c696834705ca09f21a3c0131a5a054c69a834385ca0a12171cf751a810a160738d3f0886004c69681a701a201f40a98d350bf62fb213ec0e71a7e004c69680d5004600a400485f70186350c22584471a8e21946a04153805e054c13e87d121aa34e213ec27d002634b4142828d051234dc69d8d3905c60a5a142c1530c2d09f60738d3f004600a400484310886352c14880c282b3004c69681a700fa034479b88ec82a7004c0a9890b005e05643e8827c82b3004c0a9890b005e056413ecd391e9e0b1c1784159802634b42f78d3b050a35243048d4b042e016c0738d3f0886069c068807d0ed6205414b8d3702b20c5413e914e82b3039c69f80131a5a01f40d380d501a23d0c25f8d45098a351c02d876b0f8a1d943bf8647068e0564698834f02ee3daa14bc0e71a7e004c696807d034e03540688f43097e35142628d4700b61dac3e287650efe3f4c18e8fa702ee191c1a78f6b1a610a1669d815301ce004c0118029001218a414282910ed2004c07381530c520a1414882eb1a5a069c03e8d3f00b6034406a8023005200240578ec1042e304475d8d46850b242c731861d0dd603b20f9c4491a85047e0098b8881cf07cc0098d2d050a047c14b81f305be004c696805b005e18643068f4f18c2352c6a48d391a6e1acc3e88d3b035a039c86e83430f6a318a08fc8ed002634b409f83eb014e02ac21882970bde004c69680d101aa00c403983af0976047c7608bb11a6a18643068d4b1a9227f43b143eb806210c406a80ab002634b43ab87730c3e047a1f3c0131a5a00a400483e6852f00c414b83b087cf34ec7bf82e71a690a5e0f982df002634b401780c104520a161728d3483e707cc22a8d47002634b421881af0892350c2fb80d501a2113c6a080811776006c03a828483e7006c44d81f31a7200c41d7849109760ec40098d2d01aa0a5c2688d47035e048c760813f0fa217bc0098d2d01a22ec469a861b0c3203a46a58d2f088a1a4214bc1f31a721f4401883b10bde0ebc2488ec5002603446a284e921820a5c760875b176234d43068d4907be01ca1a6c7d100e50a76037800504290a5e0098d2d01aa12ec26890c1024108e63b88bec83e7004c69680d50062184414482871a6a34ec69b83af076212ec2f7891103531ddc48940e7805200240738d39035234d40f98f7e842f004c4a841f381ce34e40d48d350512004c69681ad00fe016c068802f086211542278457015e1dac6a38d411a96) (ReplayFast.packedGroup 6 0x1dc65a894900ee32d42b9806e81270a0c0108077196a002406084310126071469f885d08aa113c6a18d471a820f740de879e838b0f2c4b8409380ee32d400080090006024c3ea8f171f7e04aa0d5c02100ee32d4004846f0516350c06185f70862115c22984591a7e35046a38f7501023cf4354902b007a34cc87184711a6906a648a8d2c834f135c09641598f6a2f1a08fc43507723db202fcd3f1a6a017c0ac8d3280bf09d402f85f70862000400488b51a96114c22c8d411a8e02041b58845023e1dac4198f3f1e2e1d5c79e839f11e20b7c14e882c823f000400481af1a5a01dc0088cb5182a1f543eb8f170ebe047c14e4159852601dc0d58cb48153352c2298d4108b2351c422836b0102077c02f85f7086231ec63e821303ce07bc6998d3704e6093c0de80a90ed63cfc40786b90f523cf4853839f0742190c26184c10bfe0c6469d41539a721ae43e88457089e352c6a0822303ce07bc69990bb1a6d050608e8d47086e17dc8718d33007a054c22b844f1a9635040a08d4907ba1ac403785d90eae1d7c69e87730fee0dbc23585951a8a0ecc25d84d7099a13546968eff035e08a416f8920828307c40a04153801223e208ec00908aa047414488f8823b427c6a283db08aa34e40a983b70976138c2708d2d21820d343ab8773044a0b7c3c7811c82a7427c6a283db0bee00cc1b2836f06ee34f46a0843321d22b6c69b8d4b0d6a1f720a5c0091efd048e86d8d32824304b4696411f85be04aa073c45d04ea1f442f7879f0fce3502065cd2d035a104a053c3c907aa08d2052ce9f1a7901c62e185ea80c300f413c87d1191a01bc69a875700ca3d240048279214e323469b8c1b1a6901760388d491a721b14226800900ba351405280a70186021c69b80611a6a182419086ac80c335143e880cb1e461d5c03b80608197233c7c540a58fa209c414782911a7634dc69a82e106a23e2c7a28f230f661d5c14c824f1a663ccc030ccb502a201cc1ea83c91a7a34fc1b7911080bb1b1422684791a721f4400485a90b66351c69880cb034a039c69a805d014a17bc030811f051e34ec69b82e11d9a23f208fc6ad0642030a030c06100c603a63328cb481cf002406ac2910c1223e2052c7d1001209d449888b71a6e32d4043828f120501c66a486c5089a02942f780770c12181c65a8d351a7e11d423c80d100e235142d485b31a8e34c406580c9029622343678d3c80e30f240a880d51a7a10546a0843b06d60e8411b87d70ea21d7c69b807104ee30fa06ac03f06ce00240a890d700e234b43ab80630f9a11bc02583a081a311d42ae8478814b0294053c06100c632d489d8d2c814b4064004832108dd028e16f86d1056201a67be8d3a802300040048fca800700842fb8d43001201a4024885d1a7e0f2c05380a51a5a2ce400184c51a8e1dd40328d350bf20b9411b812480072ce469680210bee350c00480690092217469f83cb014e028c05280031a8e1dd40328d350bf2004448383a080072ce469680210bee350c00480690092217469f83cb014e000c049896f00ca17e469a400387961f4c3eb8ec10ebe3c140018070815b00843e88d390bee350c00480690092217469f80a71a7602b469a806508de1dd43a140ad879617e411b8c9c809332d40648d310fa234e42fb8d43014e000400480c105160a241438d4b1a6a34dc2fa87510f421f5c0248d3f0796016c808823706d60d9c25d8d411a7a04b420a90c10b6611ca024ccb50fa234e41448d350516352c2fa82871a6e1d443ce88130f8634ec024806d80020024096812b0976138c16f8d47127215dc3cd83150a5a01b2024cd2d0fa234e41448d350516352c2fa82871a6e1d4479187570f3a3b0469d85f71a86028c09f804915aa12ec001807107ae444c69e4093801217dc6a180210fa234e42378d4b10ba030c69f844700b60dac6a0407d913e1d72036c1751a5d016e1e590a4802700240328c1b1a6e1d5c411802101863dfc1488d391a961acc21f842a801f32d405380ab015a004c0258009001e0a2c3ba404b800200ac00c802d011200846a08d49087634fc303896280270194484400f9a6232d469c87a7001b0a4469a901d1a75000601880e71a7e01f469780e901d600042188443088210ec6a58d471a82151c32784008003008c0148009001a351c00780011d76352a000c00f001a351c011807d1a5e3e146a180e71a7e000469a821701a201dc0e2400f8096000469a80e71a7e004c69680d1001e01b402d8d4a801f030402580011a6a039c69f80131a5a035405187d11a720f9c14582870246352c69b87790bf6003a036c04b000234d40098d2d01a203541478d3b1a6e06b41738f8e80b717ec049404b800234d40068d4701ce34fc0098d2d001212ec25f8d45009617dc3e882171a8634e406085a907ce0a2c14385911a9634dc2fd89131aca01b2025c0131a5a1e3c69d80e71a7e004c69680011a6a016c06882e70096047c6a581591e7e1d647a28121073a448c14e882d1a650486068800117da34d208fc0011a6a039c69f80d10bf62fb40738d3f000234d42fd8683001a351c03e8d2f006201fc04088d31a6e35042288547080219544ed404b800234d40068d4700fa34bc0738d3f00620304025807f010234dc6a0828f0a8e10046a586550bf6276c469404b800234d40098d2d00b6))))) (q (q (q (ReplayFast.packedGroup 6 0x34e401287511e461d5c0518d4300ee32d4219813c8297028c6a18077196a10c409ec5991a7501b60518d431a72004403380031a9201dc65a80091f0e01b42f0844f0d5e34f46a0803f07a21762068c0a31a8634e40088067004a002406887571e4624a44b48d371a96115c7c340d180ee32d401e85f7000200244728f6707b604fc0348d44814734e40018d490da20044224805d1a9600240338f871a6e09fc06890c90806009439c8419083e350469e843f0c820da41d387e3102a1a3a008c0250006352469f8011014601743688d4b08ea0344093813d055a100c2218077196a0a1c69b87390832107c6a08d3d0c820efc1d38f89074104f61b5836710be3502093c47501a23aba06ac41508e9033e03b8cb5079211e42d98d448147004469f80250012350c0518d41019e34dc0438f871efe34d40318d2d00ee32d43c7827b0e9d033e11580a31a8234fc03b8cb51a860f1400880031a9200240678d351c6a03547bf865f18e6352a067c02500ee32d47ba87d51e2e1d42051c0a31a85032614382b08147004400480891efe34d469f85f700ee32d409e8d4b0516030c0678d3a80db0a1c4b240119a7e000c6a480c101921cdc00880a300da3da41588d4b1a8604f469a86370859028e01280030146049c69a413d850604f2093c34f018202ec05a80091a760a041708c9d0f3a1e843e187d7024e352c09e8d430eea351c0d8834a827b01dc65a85f71159049e03b8cb500ba114c1718d428147004439b842d000635243048d4b00220aa4126802500ee32d40518d43037223ba051c431018202ec05a80090eea111c6a380a31a8100460018025086203046a48077196a3f741568d4b0da2350c2fb83c50e8e370c4b38d35024e34cc01e8f8d015e1d5c3e68f751a8211440088d46824f18dc87140c98006009469f8d4900ee32d40648d43024e3f742298d411eea1f5c3af80af007a3f646994127886234fc03b8cb5004a03246a185f7078a1d1c6e18d4b12ce34d40938d4108a2351c0ce8d3704be1ce2093c4311a7e009403b8cb50192350c1e285f71b861d1c6a589671a6a000c6a483e308b606e436687388193000c0128431018202ec05a8d4900ee32d4004805d0da21dd42238d4b055a351c6a080c9023f00fc01e8422819309340518d35019234cc13b8d370c8220f2064c9690f220322051c36b00220e943e787d31e521f0c0518f4f18c2053a051c1bd0d6e028a008c4c50021032612681e103fd00460088d2c815f0f14472409388ba0f4420585d906d2239434287570fb60e9a034c1a71a5900960128d350bde000c6a4806900da352c2fd8d3f2106024c6a186d121923a7c22482b301a239f2049c0031a9201a40368d4b004a34d42fd8d3f0bde420c6a0843f0102019c1418077196a016400080090bee024c1438f8722060aac158845504ba1abc6a38d330e72078401e80ad1a8a02bc79f8f0f1e8a085487a82df124e34c2057c1a51a6216bc4ac40ad87b616547f588e4812717dc0018d4900d201b46a580251a6a17ec69f85ef2106350421f8081050601dc65a8d3703ca190403e8d3d06de3a741d98b6301822e146a39103049a196c09e84690f52351448e860e80fb190422e843f007e0f44205838680db1b1c14582b080d3009469a85ef0006352403486af0d8e1b4415382a91a96350c14185fb1a7e17dc004877d069e01dc65a80590092420c22a8d411a8e020469d81b1015e1db43e187c706921a2c21583150c7e091c69b40698bde000c6a480691fba3bac31e40698006009469a82a300d2350c2f78d490c7a01b469f8127225d01b60018d490bde18f4004804908aa25e422b8d4a8093019c02480c280d317bc004805d1a9617ec69f844910ba012601683b0804b17bc0018d490512438c87480251a861b4480382ac804b17bc0018d4921d234dc00480251a960a2447c80491a7e01dc65a8e35078a06746a3812708a23ef46a08641155d009614488f9016a44fc0328624800701dc65a80090042000c2f780251a6a01940a590e31a66012469f85f31a9611bc0ef4049851201dc65a814103e500960018021001217d42fc8d4b1a7e0a2c29c4003800601dc65a80671a7e0f2c4a2800300ce019403186291c8645bc001806700ca01dc65a8d3f079634d4031890f1a59000e0d58d4b004218a403b8cb5001202b40018d350c420a0c0498f87018634dc024807f0ea234ec3ce8f451e461f0c4098757004a01cc0368d2d218206b417389fd0471009603b8cb507ae0f7c69e8d451f6a27f48678d46800702b40d58d4b004218a403b8cb5000200247bf8431004a34fc731807d1a86111c22584071a82351c03488431a6607bc095800280d301dc65a836b00b61f4c3e1808107960a2400482df037a1d2c0648d3100d243d203ec077196a0f2c01080010bee07bc699884303ce1c5c47a8d3d023e00fc3eb875f11c9009614480210002002442e83a91a8601f401b81ed043e009203ec077196a0a24010800910ba350c1ee86b100fa2392056c02100ee32d400481cd1a6a052c14490e31a6602b40f78d3f10ba05046a140ad80ee32d40008009000602b46cb812d02a21c646a284cf1dfe088a0f7c077196a00f48158d41088e077e18b8d42839b06ac6a5802100ee32d4004828301263e1c0618d3700921d447918757039a34fc22181c4839b) (q (ReplayFast.packedGroup 6 0x3af476284bb128634b42718744801b000c0088d3504ea1f4403b8cb5002600340658d3a801b004c6968431000e34fc033800300ee32d400489fd1a96003c6a38437087a350c6a08f2f2106003434d8f991a61003e4fe8d4b002634b40038d3f00061f4403b8fb509a234f40128d43001e1914865402580ee32d405580071a7e000c0088d3508660f446a080e718bd004e0038d3f00ce01dc65a8003002234d40008009025604b416f84df09ae138c6a28d47086e111421e8d431a96350402e804b06ee3cbc1ef828f1a6e3e2c791875717ee409401b8d3d166a45ec74f40078002002400380ab0049001e0008009000e0b7c4928877000f00f40098d4300ee32d400187d1002234d413a8049038a01746a58971077e34f409287a10f8e001c02f8bb51a82111c45480d50c7e3f8a02fc001001212ec08c8120800f004469a80131a86012403b8cb5000609d40928f230eae1e843e387d7007a1f440e2805d1a960004004806b000e236c1d28d31097604b469681af1a8e3aac357868c807b00040048025804a3f2c01e40498bf6012201ec02500c6017c21d84411a8200f46a3405f8026350c00180111a6a09d43e880e302ba01262fc805d1a9500f60098d43089601dc65a80091e5e00f41df88ff114e11ca01ec0131a86000c0088d3504ea01dc65a87d1191a352c02e828f0bf234dc3a887a11e461f5c3ab83a3000e2fda012c003002234d403b80e880270e6c00180111a6a09d403b8cb50fa20024459805f078a10d46a580131a6e021c14780c300c634b43c7887100b220cc79f8c3d1f5e1d5c7a2800500e6046c10a40139a76004469a81e500fe10d403b8cb5078a000c13a87d100b2000400480131e7e3ebc7a284bb042a0b9c0904013886a01dc65a83c50006004469a8275000200240d68d2d002608543d08f230eae2fdc003812d09764002009c01105c234d2008c077196a000c3e8801104e20a446a5828d1a6e34ec0098d43009234fc1e280251a6620a46a485e11a7a00fc03b803d196901260098d4300220a3469b82911a96030403b8cb5009230cc3068d3d210601f46a0404980220a446a580030026350c35a829300ee32d46a486d907ba2ac201ec0af0eba0d440ac402580fe016401e824f03c601bc3ab875d1e921ed48538f51004a0a641a286871065004e008828d1a6e0a446a580030fa201dc65a80491a921acc0098d331e22009431f86410f6635043ac88a9204a34f2009c00300220a446a580491a921acc03b8cb51a760a3469b80650002079c0098c411a7a0f5c0308ab11716420c55685f31a7d018603b8cb50fa222a469e90250eba1ed41b6401383ce000c03b8cb500220a3469b82911a9603040598065000235043208013204a34f402b803506de0dd469f865f07962aba024c011051a34dc03f8d3b0522352c138800300ee32d40248d3f0c1a291c7fe908306f6350421f864100c244f416f86e305d234b40d68f3680c334dc3e88d3306a21e8a024c011051a0a4402480611a823004454406180220a3469b82911a96190402484431a76030400187d1052601dc65a85e11a661e943d5806106aa1abc0678d30809301dc65a8d3d077e0124008828d1a6e000c1498069227a24ac699406980220a444aa404980220a446a58443051a030400187d100ee32d42f78605009235040348d3d007e0d9c1df902880d303545c588a88093352c69b829300ee32d41f186410cbe2abc1df8d3d0bc234cc133824f14b5004603280090022350c7978d4100d2012469f40698022350c03280090892030c01680211a9218347fe40498022350c032800907c601246a3844b1836030c69b802100ba352c3208069089601dc65a847911fe232a034c02100ba3524365865b11ad01260088d43000601dc65a804907960f2402e8d451a9606f413c836b087602043e88077196a016400080091e7e1dac79e87c500d20e9447882df11cd01a613c87d1010201dc65a80590eda1f9481a87af0eae00242f790db1a663d9c50e805b84f216cc798834f053e1abc342847b08060e9a024c43b010200446a1806500061f4403b8cb5009201746a58279037a1d2c61e85ef007a048a024c36b00061f4403b8cb500120084061844d1a9617cc35988a100b61ed441587d7097a18d43af884c8023019400187d1052601dc65a8059001200446a480210d72030c218804902a634fc4148d4b08b2114c6a38d41037a02045dc8d3a809301dc65a8d4907ba000c35c845d0526012469f86190db22ac2024c5ef086201dc65a83dd00061ae43e880091052352c22c84530d46351c6a08f750faa3cf43da87f510fe21b42c98d3103b60d3c3e482a11a6e093476f40118006004469f80490bde18246a5806900ee32d408f80ae80d31ad421a8077196a0f143e887570ebe1f343fb82508093004469f8003052601dc65a800921b634cc01e80af0eba1ed414d8223015223e2012c2730add004600187d100ee32d400080090c1a258408e8d331a8e00f421b80111a9607c413c86b5045202b416f81bd1a8a420c6a080811e6e01a2008c60d0012115c024400380ee32d469c80031a9200440518d43004a34d4144860d028100960518d431a720044033802500ee32d400480d11a6601b469b87511e461d5c0a5813d1a820224061828b1a9634ec21c8598827b0344699806d1a6e) (ReplayFast.packedGroup 6 0x1a1435d4319a316039a0c3c1871a4a2f4c730418b8dda1ba437786230316398a18bc6570cba0a3c63741879f06061c68d4315a1d2450a175c0eb170108de2b184b882ab19a40aa411d823a404a0d7c1af098a2ef411b42e38e3213ac6e386ef05410aae24584b685431b8c49a41a18de2067e24a8493006902361be8b8e811702340458d59081a379a08bc1170342067c0d78dfc853f13d42838ac4853b2b6452f82951545003e007845317950a6e3d88ce10342334a129ce0f1aea094c70942999cba38cc3208e5484e309c475b4297836a0d7c5bd42918e7e2e643a040fb81ae03ec792428d8976280c61784fd13e10a165018a07183a144c633428189e63b5c3ec83e084ff13e4241856b098d09f60e18509174109ee13e827b082e2de213ec9b1137614144da427b8a2614245ad42798e220dbc12783b084ef1a8481142758b861bc2139c4650851044e018801f022503b609480ec84e32d8c6e34267818a37c212fc6f50dee29aa12ecaa1133a0c1453b425b891a161c6fd8711202e13a20e4c97b1472072452042579162134c80b908c84ab1a4c6e742518dd21bbc28c424f8b1a42f2126c6a1217d045608a816d0b71091e33589de83473f940d1423984ea42c211bc44112dd061e1e18186846b154c627422b8cde1a52114c0bd1581086e3408eec843316942104217849a225a10ac561071508262a98de083ff0aa462a41f98cde2ffa0f9c555209d07c63388fe083df1c446cf41e59daa2c620f1c2c71699077e3378696839b221444e4143828613da0e2cb0b161906f62e291a88373162c8bc41b380a63bda0d8c10b021e01545df403d807a145c1e483c10776344201ec03d03620f541e68d16836339341ed8d0c807b00f472741ad835a070c0e48a3a835b25fc4ee41ab8ffe1a0c3a9807e8353156484041a78ab22fba0d2c67f2009068e74980f0833b20e4232881b220220042cd4185823637aa0bdcee306b901fe334807e82c3087c0fc415d8dea1ff20adc71312d60b0c4ec415981ea1d520a9c63d1c2100f601e8e5e82a318e440e414f88ea16d20a6c44d0299052e1a080911d0e096a0a4c71305dd050e0a184ff0a15050e0a185030a1e30120a1c9e309ea2792021c04304aa354a0a0c4eb01b6139a09ec63b027319dc2f3413795ce0b5a099c811101a1cd440d81850b39049615d88c481cf039c3a040718ce201c2091c4d316f904862698c68823f13e42b58f148017170c005867d00e222940278261013504762c78ba28233182411340e98e1e160c354873c81cf0d7c1ae8b990e7d038e0718a27065e2892071c339066628d206ac067169d034e68884091a1d022e0468dde8087022c12a8dd104ae375a020c0390082010c67840d186f20eba00ec01d005e0432067c10301fa26e2065c42f0aae100421340c78d262552057c0e113f502b615d8b8f136502ae807820b002100961058737004a41e416d40a9892a124c74a40a795e246bc62140a58afe0582051c673199d00ce019824304920a3c2e740938a0e3b2a03dc043018e05ec03d815a8103403c2f4407f88c61aea03ec16f0e710186081806080ef1a4c39f4073966e0b6a037c5e90dda0b6a036c393212901a662e8ff480cb1a04137406385763fd477d835d06be0bbc02990e480c30824835405f8cd22b2a02ec08900ca0a44890405b8112114486640598dce1bbc178404b873a1802024c0bd044500f628b83d11a3100de6388882804b0e3c1cb84af165d004e342862d0d75004633f85ea801f19d411e865c801b04248b1906a80170fc47f340098412042416d4007836628cc77980dd230d001637686e505dd000e09b814302a20522000c0010012001c69f800b000611546a381af1a5a009409640038016000c3c78d2c800700940078d43001a001c69f80670006004469a827500ee32d4000800902660b7c00987571e463e2c10a81251a6e00142f7808718be3eac0618d411a7a0a3c0498d4a802700940078d43000e34fc03b8cb5002618ca012cd3b0016001c69f81ad036206a2005c00f1a86003400180111a6a09d403b8cb50fa2009469e803f07a2004c61e875700163c8c4678214804b001c69f836f006e34dc043800f1a86001c69f80670006002401283b101860ebc69d828f01a500960038d3f089e3504040803d076617bc012403d8976000c0088d3504ea1f4403b8cb500b200340038d3f089e3504040876d0f8e205c0078d4308ae352c35a8e8d049a11546a380c1006e34dc2ba868b1a8a18fc26684d51b0100de0078d43001a001c69f8003002234d413a8077196a1f4402c807f11c2437479f85ef102a1d640098d3d06de420c7fb8d411a9619047dd4013807e0f44472400f801a001c69f80670006004469a827500ee32d43e8805900121124007805d0042030c1478d3700fe004c79f88e10eb217bc81280a48027001c0098d3e801f001c69f8013001e35040408037004b009469d40378006004469a82750fa2003c6a0808100ee32d402c800d0eda1f946a590350f5e001c69f84490be200242f78e9f0762321c0538d3d06ca351401f84d71e1e34b409c805b1a6100960068003002234d413a87d1000200245f682df05ce2492009cd3b035a06c40d18d2d1a8e34c47b080791d55003e0038d3f210617bc00880071a7e000c69d83770892003469a82750fa2))) (q (q (ReplayFast.packedGroup 6 0xc9c1928eeb19721512033d12f00a31ca4557800d001e03fc028806704aa0ffa07fc5c30ce2003400787290dba03fc028869300f207e412a8ee10146148475e888f1966329c314844321d2326c14185fb0d1e30d460b8c0b106a1c7479e88530b2e1fec1b3889280a3170c007831100a21c3c3508ee1180209942c385431d7a1bc41618e0680a303fc007810b0b0e18f4028410b8216170c007831102d212348958e9121060c8c2a8416981fe003418888b90e821d0c42a8e75228a432c850836c821703fc006800f0a42041638885870e8103fe2e18671001a003c2be855300ce09943a086e720ba152431e888e80cf154c3378738801b019c394800717d227b40e3800d1de60c42033c00f0aaa2f52006c00f062206c42568067001a014c03881a280cf003c033816901fe06c428d83110aaa06e43839109090e0414378810b02d604042a781a30caa0cb20d1c0070e520722085c00703ba1ca4096835513da30641468c8502362e4c5d9410585960af408540ff802e019c00781690e0e4424243800706221ca40b38107081e03fc08281a303821bc416483f703932fa44f681c7860a29d20e0c55522120d541bf41b1801e15542438311096201540d88167081e0dc414241b1801e155424384b100aa0c440e3806702d21c1c8848007038207242a7816b03620d5462241c9802e155424384b122120dc416482748383077439489ed183230ac14684fd192905a6383824080cf003c003834702d215f445c81c10e522fa40338c388383003c2aa87390afa192c3a14169868e05a40078555090e0c4429484b100aa0dc40e081670509070600b800f2212155424381690a5212c402a8311068e0dc4164817b000e1ca40ee8c9503920a342e186f10e26314464481c113ad0d1e0b4800f0aaa4424243800706221ca40f98ae90a9e15f40ee816b0a5205ec64a81b1057a00341468355068e1bc21aac0170ba10a360d68c2a82d3003c2aa80070622161c625816906aa00341b4826505190da62c38711116222e478e4355802e312c0b485550b0e412c0f98711168e4424243810b057a2b8c48d88b1006a3c740fa9098838f005c2aa8587209607cc3889109090e12c4895805506e2071a191c3231f390d1e39d8ee0851b1ca45f48a75060e30e2142c017138909062be8740838f446c84141c1838e07044f44113893a3bbc5cb40f585fe2632053c6a70e7d003e3958aa8800f0c44394872b014e001c2be85830482308a003c017014e0c44394872b01ea308c0898c2706320d7c12086e90dca1c4c060800f064a0c9c5d7800705fa2d7a07ac0a70622162407a8241802e462c18c835f0dd24334120832482f70a3414240f581ea029c2c385690e521b746158113187240b45f28da88227005c188918b0ca103d600b831101ea1c3c18c40f5802e0c448c58651002e18a4053858b0b12161c188918b0e5203d461c817b1dc6044a0bdc62900a103d600b80a70b1616242c38311231605ec07a41138cde1b5207ac6290e520144618862b186d01461888671226e07c439c8bd100ae15642ab853d0a760ffc2908cb908f601441cc9133195632b464081130812320c5ac8bfb01f228f2053c311164a029c07a835106d503d689787290e56308c6138c211e3618ac61240a7862244bc8c4872b06d21174053835506a222ec6038c13184e28fc27a834701ea279a053c31111722c9442a8e75231225748508743219644bc394872b06da0dac60f8c231e3619347ea80a686d70c4445c9189225e1d0c59290cb12ba428442a8e7506da07cc1b58daa86db0ffc2908caf1942326c6538c89098a0b9c5d6436b862222e48c4895d21421d0c89787290d2630ac60c8c39205a2ecc29489ed023632221b4c01706221d0c341895d2312462c1b5836902d22e8c3a086e7225e46246d5854903e6155c1ff852108f632b21b4d12f0e521b74397872b183e308c6098c271e3613ec1b4436b86221d0c341912f23121ca436e872f0e560d541a88c23184e3c6c5828369984a407c38e43518e821b9c592874310aa25740b581690aa615241a8807c86ab0c44592874310aa2574394872b0ab61ce43268c2303e60d466d586790a810d2e75e8d7686231cb454543018aae3e7a132c6a111dd066e5b3819a847319f475840d39ede08e205cc01702062cf2033c3010616270a013c0db0259008e0698cc0802f005c03383110046009c45e82dd026e147c82f8fcc80470c4401180270a3a2332013c8630621008e01183110696147c4314023804612ec4a0831080470c4401388bd00460c44390872300ce02e410585df055a1ce42d78362804722f40338023002e1ba416c810d0abe0754132434d877e38721a5cead06210d262df85fc868f1b7436f8754868b082c33f8b40868719f4741431191ba21e41818bfc80ff4524400807e84cb019c05c873906c6099482382ac846f0efc70540278c76411c39080270dca37020c9c55520dd05fe04f81928177041c11b40658132019205bc10715d6327a033ccdf016e231c05d806711b902ee18088c0816f1c4c6a64067927618e449d863b1dd624ec05b80670a3a21e4468831103b6232464c4067817202ec35688630ce23ab428f83430b8602dc03380230e7201f47bb80270b5e15742f58d9b10ea42a40bf43438046005c7bb810c863b04ec672431b8cc6) (ReplayFast.packedGroup 6 0x105609a8dee842b0eac313406d8dde085415f838700da091a0acc2110e5a1b7436f8729146e2f740ac89d48817260c199898885d71cdc37880df05d5101e103826487f3112c22688ee874f19f41d341c3838616821fbd11714590fd61af8b9b03b1024650f8a5b01222ada0e7c35d06be073c0dc43eb8e5a1ca454643b78dde0b04273430385ae0b740818246842f220410b8add15bd099615f8264842300841b483eb04220c0c1db43eb8c5e08440108a8087cf1c3c07486f1075e062a1c5c56907150f263408fd487830e3c15f8386861739246e58d0d079e345a17ec30b05fa0c0c4c24393848e0dae1c382d886172984184898684230844010836884a312440d842118c6201e401081c7950a0c0c4ce40a98dbe126a010c1c70152008410883f704a20aec103820f07e9071e05481c707d60edc010807706150d2e4f589ee832f027c0cb4331871a3842054c21107ee02a4355802106520a7e07480c28153084405483f684ef30047ce86a507f1088e87482228153071c31480a90ce209da10cc0df021902a612886291a160844010807705660aec596871b038e0a7c29084071fea02a40e387130e821cfc35586a9207a3ad484c840b043109de1a58276860f0cc454442f78b8220241b791a284a308444e38021060d086671588911c510846010807900ee0f020f7c72d0e522f620e3c1ef07ee1c4c0108741042208642ed8b1f024a071c16281e703d6137417b421987ee0dac33b862907921792108c1ef07ee0dac31483c9027107be1f380210b8201e458f89c7074a3fd20e3c36b03de163c06387130042015c10882c921020e4c0e382c304a2086413543e7882a0b3c1f383b6882b008403c8307860e01dc20344138b8a122476c440f9422199c4d3440b881618c45278aaf04622a2a205ca8f14b9101e5488631154110162e285c7070d09a637286ed05e2036c09680bd0791088e111828904d1100e73d8a5c87ef0fdc38d8df715610fde318862f15a10e6e14b835a853f0a7c1cd43f583462cb21f9c98d00462a921f5c5c10e2e008431487ef072e0e3c8d2828c87cf0c2458d43e187d216844cb43cba1d22b6c32c412982520bc21e4c5c7044600121e1c71916850f061db830b86162c721ddcf331e1217b21dbc98d0c5e26621d3c391211233521d2c1b10b8a04921d1d0e306b909c62e2827086531c4c1944393804218a433d81c70db5038e0718393066a0d0457e43a18036027a1cfc1cf06bd0a360d1828c87372af427d8abe870f04241c34181858606021c9c33b01c50e2e1f181f285c722e422c8954803b226400e812905c5052e336814a870f040401a42098af6152410488bb07e60fd47e8437f846a0a821bec2350de10dee05791808597123c165437581ba04320acc50f02b10db60fa824882272a440898a6686d71a7c4aa436994fa0c0c4c64367890a0b2a1a8c70f05a21bc20b4c58702d1022e17d8a7c8047022c09f80231a3a10142068cc4868f16143568742865b05d4194c5850e81066e0cd8198864b34a409f8dee82bf0b0c0af89ab0e050c8e1f8840e85630ac4134419596fa0652028c05117ae0ce457f4319820e2baa132c01d05b508ae8c5811d23160d8411581cf17ea099439f422ba3160d840e7826506321ef43a186e5089608ac6d64319a3761d02188c71306210aae2be8350802f005c15542e3802e0b8a0d0c0170341067e00b819e8623005c18c42a1802e0a820d9c01703650a4600b829081cf005c0734025802e0092040c017010101ce00b80728153005c05440ab802e02aa02dc01700b502be00b80ae85a3005c4dc42cb802e2b8a067c017019d02b600b80ac823b005c08e42c9802e23d2152c01718810a3e00b846e851b005c5a84285802e403a141c0170fd509d600b8c4c84cb005c5d1425b802e2e6212bc01716e1095600b8b44824b005c0924247802e2cda11ac0171669074600b8e148393005c86641c7802e0a920e0c01703a106e600b8ee28363005c74a41a7802e3a5a061c017018500d600b80348347005c245412382460bc20c0c96b16fa0bc20a7cf390b02400c226814e82fb15f482e416b8b0e44ba0b4c71104ae096a0b3d0090a9904ce2a9857d0482053c373823482270c144c6410b8ad6042c8858ef50ff205f4418410b830204cc29a40638e26018a04cc681013209b207fc017173901de00b8cd080cf00bc299405186660cbc581400f8e1e1a8439f400d872e240425b400786221ca4003800f001a0144383806717d2303403b8eeb225e15a42be85871856069c8ae8a43021629d482091330a7a38242a24077801a1ca40338c0d00a2003c897857d0b0e30ac8ae806700a2167c775807722821ab203bc72900ce003c028912f0afa30ac2b48eeb001a30340038be906220a3c2978a750216290c0b3832880cf0144383915f00a21c1c03b8051001a003c003831100ce15a42be80ff0ce23bac3418d5f1972044c180816b17d605a4607416b801a001c397873102d6068c5f08a3905a22f8c07c87ba83471cbc0d1810b172e2fec589881f08c60a5487841a38e5e28a451e829508c6452417c86be82d7014400680070dbe2f9c52b8c091b4a12743ff8753145e091a089ca2f022505a6616810b1489044e5a58b6114622d945708b9705f2091a085c6df01f2044a07fc0510e0e003c18882bd1356)) (q (ReplayFast.packedGroup 6 0x24e000850d01ae024c3938117022a266a049c09301c218f410585d708a6101400a80e90e1e03fa049c0010a1a035c04987270416045c6588727080a0ccc08a8a13140a282c0728306822f084456b411586da0c92072ca110cd62692049c00101c2082c06b863d0bae114c314836d080a0ccc07280031426284450289ff141627344d281590e0a19ac04940e58c7a175c107834081c33ab406bc0010a4e148c1b680d708460b5c16e8fcd009a10c41a1848d0482104406240d78a4e24ec29185df09060d7a062c99b00462ada03ec84306b9000622d81bf084606fc070871b0286084429381151a52083c10585db0bc6018c0728343024e2eac76a83990142223c6f78dbf06de36440008e69026a03141438dbf01ae0d3c1678c6d0b623a8c03e8e0d022e05e40e540e581c21c6c2938143037e178c39c820b00c6083c2038211022a039471f8369038e0cc420e841b078e39a48d0825a838f0e6423d836f078d06fe08a81bf223a17a20dfc0e10e36050c1088527022a082c03181c70416018c070871b028608442938115037e0da2143ce6b078e10244f040e598c203941228e271bde0a1c1a68e4b05ce213a12dc6411ce1071e1a183691cb634a41de83d1218e39aa0dfcd291cb60ef41e88e6b07f2321a08ac0e10e3618f42e085270862114c2028015037e0b5c16e8fcd088a1ba400f80551ade1cdc08a85bb0b6a096c1ae411587ce0d8c08a8368837f038438d863d0bbe112c0df84370e7106fe22581bf01c2083c21884050e3618f42e085270286114c1b686f30e521c3c10c8003132e0da40e38663081625f2225c36301c2177c218871b0c7a0f9c39c835f086f169c59243e7892a0d7a1a6c0bd03b10d063878218821711ec43381d081c3042c07082d705ba1bb47e680550bd10386085834d0a4e050c1b68345041e466422d899f18e2000c19282d5021a00c4070834106863b541f383b3077a37dc61d43e78b822cb41f3434182861ca41a0436d866a0aec21f434195b22b0c5108ab314be2b3c37a834112f904567648437075e00f2085c10b022a0a4602382dc822b3ccc085c34d0c521ca414882d71fea3afc16e86ef0dd20b042228fcd0a4e050c21883350032007c02a804d23320db46a7842d0e6e042c2da81150b7623dc67f825b170e112a12dc25b0e7d042e16e8fcd009a01547fa83350286149c24785270526042c01b849583b202f4156410b8286042a247cb87162e2c9c59989f91645111616e8fcd086201542168fa106b90a46148835c83db182c1bc81ed01a10a461a6820b2332177c2f0863d0b8203dc2478527080a114c19a8015092a3ac439c85530e1e0a4401b89f1142a111450044958c7a1704293814308a6005419a82930c521ca43878291006e042e4f88a151302281c500810b132d123e1058f1f1f4203041a18478869b0d3449d42a5840e0a921a6c34d05ae3fd475f86e90c720b34073448d9f4216cc1b143b999e633d41dc8cf0891733ec67b83b919f10d3610585df069a0d8c7568523090716bc39c434d9fba3baa01cc03907a20f1470d4039869a3882000c03b00720002239ccc1198e0ee4661430b9a0e0ee468441878616061a18ec13f08e22bba066c31d15dd01ae18987b90eb601ac13380cd1b160efc6c3447187a20efc6f2446f80aa015c16e446b88d60f441ee8d8888d7363c1eb8d8688d3348468286411a55112e4d48b2908962bea233c4670a2613e45034467941e1404633445d8e6e353a22dc04708b33ccc16e431f81823b2418f445790863d3c16b891705b911561af8f97225d0dae37685cb06d504c684e90cb22d5049e0988c69017a02fc0e983610b72049c15644539df610ac38b80de88a3046c563444b8236112a227cc690e81112e6f483e595760f9456444458cc6281c4fb8a0908c20e1447583e50ad9110e3168ad28217119437a907f0d8621043fd88eb0dea042c3a48a0920aa27da1fcc3f908f1110652c86c2887f0b5c16c80531d6510f630982f288770a2c35644398bc20f0416b44379d9211e221ac6611faa2c82219cd5b095a0022218cd5b0416108e21182dc885f118404dc38505010116142823511a9005e67480450722158433e8b8d1b76013c00b8ddd01350c1e37e84fb1d95064e1838a6480e7082c34082db00e61bb459d40738416212c16d80730dda2f0a012c39103250026012884b041600248368b8d072e091a0e8c33103620742216c67d1ade32a2036c06d05b1071658581c514f504466b785ec81930eac29584e6813314ac1db406580ca032404c40b7816e04441c7825484df09b45ba826e880b0af475f83759de60c9c107837486a70e3c12341c58e3607145c841b588ca0c6a072c12f02624284072802f017a0d4a0bfc131214231440da817e81572f04022840519d1002642480ab00221bb400442718b8209c213cc27915c9074619881d084831ba4120424f8e22093a198c5c50661047e395811e88570aec44c44298cc614da009c6630025009642580248157212c0554283a3160a0a1a4c7010691095612a8302884701547e6433598a22e940974333866a0d041998a36866b2c0419a8a2a828b17040a2442186720cbc4d04319820e0c64259441f883e2c441998bd8883f0ce41978b00842b1c543768215048d105e35480fe86d717341b5436799da0af4779810106cd) (ReplayFast.packedGroup 6 0x8a45e6824a818f000404785650abe1cdc031807b018e178406686d30d3a073a066c35d0d922cc43a140c7811e00042b1856500c601ec12a83731daa2d742378257050a01e4097855f0ab21cdc16b8ebf05ba1ba40c78317006e263401b81ca811f411c00085630abe148c000855f08ba082c04781f11b8203c42e280631b7a0952047d185011e096c84e8742811f117410580c700c601ec04782d8818f000422e820b00c6083c2b2817f031e0d8c01b86d1007a263204ec1d9069a0882049c99f08a22a1a040ce6b13de278423189e880df01bc08480808003116c000403f822e283423089f28003024c01f913705ba0004190843900e1024e0008093208e027402b84af1df63bcc16c8dbd06a5027601f81f10126000401f866f2126257c0fb809d0a52037408481010416031c03d835503be081c0fc83f50485028675e90cb1dc1027631d8093807e082c13f403f813a00fc7fa807b05ae023e37480e680fb0b94035caef08e2023a01fc00100d639cc01f406b80d6000401f855b03d901ae000803f0ab602745b4810100d642442448063036201ee676801480d701ec00080a1066a01ac01f855b16d2128c28f809d00860b541a7807d040e08e406680d3012603161b48ab28127061c75e83b5213a432c06081f3055a031404980d98422110c56c4093853211a41e880931bda0b9471240d38b821c3c37840cd848a092405e80c104e9028604e80628127360c235809304220f5c1ee83e51ca5024e14c83d11c8e389471d823301a501ee01f85b306bd01ae000803f0ab63c32021c0f7031900fe04e800100d63fd416b8ebf05ba00541e0806b05ae000401f86ed0dde010c16b86ed027a14a201fc00100d60b5c16e809d1fea3afc00a83c100d60b5c37686ef000200fc021c4b10e6e17aa020cce70126033201fc06b05ae1bbc3768001057e0b74084809d1fea3afc00a83930a5212ac39c807b188e18a438d84ef06ca092419a8499069e0b3c18f80d9014218e41da8225007e293c0208043197604fc4c64041852610d4897856915622a945558463088100fe01c803f077211cc0f0804104021e4c3ca87b90f960c3c1728aef19b610341c440d980d602ac00040938276023e8138cd880f711ec23c841908920e02035c08f000202740358057208e081c1c784af07263bec779801480d701ac047800102f214a48c281e880d7023c00081790a52257c04e81f70cee18dc2f08bd101ba040403583b3036200f409a406b800205e4294808f208e178406e84a70bae18dc33b895f03ee01ac0a580930dad01ae00081790a5204542eb85e101ba023c82384a70202257c04e820f014219dc5e882070c6e07dc1a782cf054e438c1228063066a0fd40b982671d7a0ed484e8ec9006e01ac1f98157024d01ae6718cdd1a3e33246898d2700d60a6c675853101b201ea133c03d07020ff47648037131907de36581f682f3023c0bc907a83ef1b440fb81bf06c505e6047800102f21c8437486e505b212b46e041798c76023a01fc039063a00fa047c08f0002099c0bc809d0c7a07a402b8ae5040e0e9c1c7847b07260f1c148d109026b33b409a41e981ba042416a82070522104c0f4429184d23b6437381a3050f0bbc05990da84cf3ab4047c001011e12a40f6c5e30e71023e0bc8001013a14a418f83b508f2023c49d41e9872605ee67682cc811f083c103831f0e3e177c2eb8bd102f60d8c1a68eb5011d05ee07b90fb0726068c1c0882f07f9045608a817a82f30d7404e800121f605e402b8207071e0e4a0bcc001013a43ec1b5817901ba07a4084820703463b620f4c1790002027406e8109040e170416a810103d207b43878fdd0c4d07a614482ac82f3450429441598ab6420204ec001041619fc16b82bf1d7e2e5416b82dd02121bb45e0809c82972efc78183fd1d920d8a08bc45f08ca27d208aca0308cd037657584b480d7344c664840d1a4500fe18987b90eb6045c0358267007d000606e828701ba052c0bc91510002411c0f88b3f083607a206ec35d01ba0994000817905521b1c75f8b7f180103761ae80dd1de6056206ec00106ba014c16a810d022a037419390c4850f44dc000417982f20004211807082f305e40a5c2bd06e9001e0038a1b154e293c55286f5029500fe01f82e51aad05e60bc8001068a09fe2e1867117060d720bcc35d02b30004862811584163f746004001800204540bc81588483396c72b83dd1a2507667a7836080ab015410c41cb8a22267c4cc89891326266c4cb8987132a1bcc2df82b904fd045679980010cee09041b6835f02f2072c0ec87270286000436d86d3041e439417680e104b60f1c5db89c30422045212dd1a121960dbc8c24241800219dc1af836d02f2072c0ec87270286000439c81bf0b6207dc1ae841d041e461470890e5190e2e4c07083bd14f9076600085230b5e411a0e5d151000105e60bc835c837f16c40ec417986be000436686c71d421d0a0acc2d70dda04e20abc11705ca378c6f54127824e33f209bc6f10b8a06ca09ac947126e248c47488ab02ae24fa093ce1f07a2388a08bc76f061a1ee43ad82671af60f446bf40e181c20b941708dda81c3375470c40d78a7e1bc2049d0cb0701000600082911e66000201cc0390915000606b8093026e000421182dd086211147e6801f155e00f41d780c121f1)))) (q (q (ReplayFast.packedGroup 6 0xb5c37680d50bd5002600e82a900f60a9c036800900021c541d681b9052e010c16c86ef06be14ac0e484e880870074154807b00da000438a8009000e463c037800107560eb438a82a900f60a9c33c8ebf05ae1bbc37680d5024e31bc5c580cb0da205343f4401d80da001c040801d01323a6c02182d90dda03540a94043813a420c021836f0762082c18f4043884e082c021409d8c7a007416b86ed01aa384204cc0070102007403680010756026409e401d810e020c676801504d60072040c06d000e3a6c73b808105ba0b6407b82c101aa109c1bb81b08103001c0368e9b1cee0264841808101ee109c1b783b104160452040c63d010102660368009000e000404c871500dd026616b80d5085901b673b806d01230474000406f85aa069c09b86f101b614ac138406d9cee01b431e8007012201bc16c4091801239dc00081a70a561c440a0408185ae01be16081d080db0004004806f01020b64029820700d9020600480010e2a0262037c0010e2a026416b406d8e2a02bc2958140803b33b400e80148013001c004817b00da001c004817b0ac23f2431e810103a10026000800901550076340885a801305fc6d840078002001c7fa8efb00d20aec38c80091e02207410c843f05e618141d140098002001c38c82bb00d23bec0048379003a01bc5b1852b043210fc75b406f8002001c77d80690012007438c82bb043210fc21e401d8576235408081bc8013001c0348efb0002007409d847b000e3fd4000806f1df618f40048101074a082c190829080df000400380691df60074026c2bb0289007608680290039001e00080070e1641d47808721009a1334268808100de420c10785d70bbe086437887391de60b042b3855102da0d7a037c06f00010206000907509a21c2c3908f0105ba3f3400f91110e790136003813b009a02041ae408f8bae0862040c0011e0210c4000870b0e423c0487d820f034e175c2ef85e10de21ce416082470ace241429d84ed052e04aa037c70b1e81013600380011e0204ec23d834f059e3afc16e82651f9a108c00f804d013a356c038831f04920fec03783631f460fcc01c806b011e0b94525406f80023c042118d5b07cd015e5b183b100ae13a2004c187025e0f1a003c35d052604ec00080090122033416e8ef305b207ec16690c50dd21bb4160806f210603541058f9d022a10ec003863d08f60204268873c80df431407b81fb0526082c0d8811502120a947ce843b000e18f423d803f01b2363c71d8e6700de39ba084c1150c7a07c448285e507fa1cdc0b440cd86ba024409d8009019a014c084810d086200c408a83b0821311ec2958bab007a0312066c63d05ae1bb45d585e881230024000871501220b7416c86ef05820afc0ab409186ba04ec00085c10122014c16a8207041643ec05d40918012000416b80910fde052c5d4409180021c541ae82d7001204ec15f8ebf08f614ac0c48bab1f9a10c41db8071003e013408a8b7f22220fec062803f1cda363471c8e6500df190404840098276002431e806f05ba3bcc16c82cd058204fa037c13b001218f41ae8001021204041a290fb050a033416a83c100dd033631e834521f6033416b400986ba115c09d817905ba0b641608185001243ec09f418585b20b740008009041e43ec7ee821482f30d74000813b02120d9c0bc817f85aa05120bcc2d7057e00040bc83ab10e60e1a0bcc10100021c5424284e7086605ce87d80e682af000429584e7075610c4107807b0069052e1d5818a827f06c444a8737171904ee1ae82a900c604ea00ec2bb0a56007209ec2dd05b20b040d840d588de035209dc35d00020aa403d811c826b36fc20a8d28825f12b45d541278512254a08bc36f1ef20ec4369811581820ab2066ce91137a0942063c3c71f66020604080cd07be0f4c1ec8d1081771924165803481270f441e28e40811f32ec04783d1078a390471681fd1c2d023e65d8b551a0207f41294081819a02041ea83cd1a49020668a83db1cb1015e05f8f1c807f00fc22f8465157100fe56684611569000601f8459000100fe02380018002417c000803f016e148a01fcead011e000405d803f0aca417c1c68cbf04a900fe01f80bb0002023c18c81431daa031c02b820b0bc60e648338f77005a11ec0e38093015a045408b80370696020208bc39b0259045677d909b0001024e00080bb0632023c01f80c700ae050c2f18f77038e3b540978092818f02ec00083191daa050c01f808f1fea04bc82f846f038e024e1b4847b018d00fe05d808f0002417c01f85650bc20e3465f8302807f02ec2378001011e0c641cc836f0bc23fd476a812f20be11ec08a8117131a00fc6f58e5f0126261c4ce899713261bfc2628edc822f000405d85e105ba0c6476a8ff5025e177484d803681a7170413440bb822e034c00080bb0286023c82f8d5b066a01ec12a80310662042c0668369018f031c4f840d381a6045e7fa820b00c5034e06980c481bb4274865873c81a700046ad807b04aa034c01e808f0c7a182c1d480fe818f30745db80c70309034e000905f0002023c7f9847a819b090406683cf07a234a2066cd2307ae39aa063cc3b1806118c617408f8002023c06386770c7602dc7bb832a818f00048c68526811f41ec823808f00021cdc2b185590aca157c5ae80c704160aa40ff8b6f0456) (q (ReplayFast.packedGroup 6 0x124407640438ce6121c19183f119961d3482e816506aa028c39d83168067016c8a3402b805600cc0ba403d88ca070a01dc6690b7900de832855f041201b200ec753003900960128222803b0554157868317e50016002801d0e36221a016c713062a4262014c7fb00510046242838f07860e5c1c78044800b00b41ae80110e2600148c681a502e50016016803b06ba1c4c4aa828b0e36001433f82a90222322c5ae8311172a020c20b4005805a00ec1ae871302e61ccc58a800480670e8447d402b83aa157c4574011807600b401585c1009a004481880330cfe09b404385c100221c5c5fc838f00862e5401e81f48067013433f802b0b8200441ae903104da0a8c016871700762d7476a824b00661ce401b8566809b0d74015802d0e6643ec03b402b86ba00ec016895511720b8c002835f036e10ec01581b8800b1c4c4aa828b19161b1c56d80050271010e11d828c807b129439c403b805a0c8403b40378586035c4b540338e7225ac1af81d302dd00b600e82fc805302a441c4025a1d20874158401d8e36001a007c5530a95001e06482bb009a013c00e800719da25ac84c8163001e018411d82d1017600663898180801f003c0784007803a032402680190aca001c4e48eaf00c5001e02680191f9e013c064871300ee001c06c806501fa0aec10180b90592023457b40078192001c02883a501b5001e02780c9009a1c4c15d800701b203f408180ad0043087c1774007803a013400c8fcf019201dc2b2804f0bde1c4c15d82df004203bc07e81070206033c29283ff06a2022423e80671d72001c04683790066144406d867d1e661094405812d00523aa4012802d006e107c21089a30462274a01bc15d132100b66818e311c6e376471e83bf035d0096207866301c9008602680c9003a00642b28077032a0b747e782b3009e05dc38982bb05be0b3c05b8b2d0cfa081c29283ff1e6600b401880eb1cfe06645cf895905ea02f4012840101a2109412285e1078e00ec010829d01962c5a016c67d016e159415d8059036203dc405808d084900660808018805304b40ed803680330134064801d00c600642ac89c9009e0aec596849304a900660648063003a013c026802d016a2be44e48737019a0324389804d016e00b4014801900ea00740428063016203ec05a804f08ee042c021873d0a56079446584db0079010e027802d0192042c026801d00c602d423b80b70052272439b80430c12419a021c0c9009a006403a801d010a018c05880fb0e260aec179852b03ca232c26f803c8053032402782bb00522cb2016c043005a0146064804f05761244596402d8192013c15d804310c2013405b80d9019e02e415d88610e2606c40b081e5005a027a021c04f00f2032415d8713009a02dc00e83ff0a4a018c02780d901de03f408180cf06a2022423e8067092e0de406d80811e662c84288847b007a01440ae8aa6803b032402682bb003a25ac7f681630149007602780e9009a3ddc2af80c90e260aec35e80b7165a170433f807906860bac06d82070bc6177c021809d06f601d40a784751116133c0c3801c813b01e433f8b2d01d21aac389809d065a00a40e0819681f7020c579403b9b7e34a47008def026a00ec07d405982ea2e7a027c0db0192013438982bb01b203f414382070e260aec1d281370292012401380588087010c5d381088087066c027804282170aec59640ad833e02b2040c6710101042614281a081ef176c044408186420202069c5871171013606482bb01ee034c0268b2d092210aa026c04d019103de06980c90e2603dc06d90db01660aec09483a48203082c06d40d381b2032438980db00a60404069821882030aec08080a481ef032438982bb05dd036e7fa80c8805b0c840d88070805300a4016849681b33bec06440d58bbe3dda03fc81b108201fa066c6991655032e1ff852118722f6c1188e28804b1724387824d013208fc637802f092d005e01280168193000403740c5817a02fc1a3406f838a2c3a00ac06f002a008c4e0406f81260d6403740af8a3e3be2049cb5501260c2a053c59b05f21b02052c71305e21f7c3a0409f9d161cfa04ec527026502660538242812305c40dd874081133d6c6b4400786aa001c01a408186aa00d448c86570cba1a9c121407d863620fc37d407b8afa45dc0be406f99ce37fc1e8823680db02940614043813e066a020c5b3032d001e0198006804701f401c401f8e221a9440c400787de3f9a000c45b00023fd410580630003001c82f80070002082c33f82dd0e72063c1af401d8112020c4448023126d0006000807b023a01ec00382550b8a00040d3801f0e162364378804105ba178400e404180f6001c12a801f00820d8c00088d9034e1c2c2e286f1031e1ce42ee801c8083007c08a80010e1601ec07f401f80f6001c12a803100820744018810b003e001c05b852b018e0312020c07b000e095400081a7016e18f401887150191007637686e90dde03fc1ab824f0701005618e8040800f001c7f68000800f001c000845520e900261f78f9c800f001c7fa820b00c6001e00e8007012233b47288014800f00740368007055201ec004908300860b7416c80f701aa020421340438012007415480070cf201b48c7804300de020636883311ff901be84184270bc2045a021c01d055201b403d80070cf2) (ReplayFast.packedGroup 6 0x1448a08998801700dc02289970cfa0e4400589af133601444cc40358cd208bc4c740339d5a00da018c001130900be437803680231b840088034805b08b4007402b84ba0034542800115420bfc4ce40298c5a06d200dc0030659005e37a8028801f26740078aa105fe005a007c99d001e005e0068a84801f0bec0008a76800b29548858a52800715f4897802d223215f42a982ab000a003c0ea81d31fda059c061912f0e821d0c35386e718a6402c0b6803107f6000c2da81d5002e149a001c0050afa003c0ea85530556074c0b391190e86030c35387410dce314c0b6803107f6006c80586f90d3e017489788b91fda012c02b85b30b5a22a420c814300ea038400189cf13a22a0c4e5821100f9003e2be874306b616dc002857d22321b241478b25018a01ec23a400580d215f41558553018202fc00285b7088e11b4226802b02cd001605f80c100d215f445c82ab0aa6075402d8167088e0d5c01985b5000e1b9c0078b73000a00ba034c553210101968a0803680c718ec19540618b46420202fc22d006d01660068f94806f00b4000803680af074c355829e806f003417e802e80571cf401586e7006d012e5bb8c69153e152a024c6ed0dd212b402a4045808a0004533898d001a022a022c00d14fa03d45484035890a146c38586e109660e3c02b8140805f2a1c5768a78805b0034037402782323baa012c121225d00763f6801c804311fc279805e8013170c11e8bc300120a0a007c5ab02da003a00cc2271dd5003600c800702a20aec00680b5016602c447c81488033006400681cd0e1a3d040104019801a00940a88001003100960008021801a006400680b501660c8484786ad12a9006645f887b0612237a006c00d00323fd403482070176049200cc019001a45040034019801a001c006870d05763bec01382071fe90036006802d004100360128021001a00bc40e88870cfe372400c904d006a1e5c1cf826311f500d6010802f103a009438b800d0cfe17042f282f71b92083444383bb02b2149c0878e851ffe0ba4001835f03a606fc063898c805f009431c8058804b0084012802d8a3a0162012c025103a0162012c0590042003403b811306520094054806300c100960368081073a1c0401080af010e423c12e870d0e4613bc31483831126333414087ff0ad21184413916b013e1a0c056804b04260bba010c059004a1c64390863900420094780908f001a00bc0548077009209740898085010e1194016820d0bae3ccc01a809f08f619a41c28d11163e0a840d490b9058602746db917d028e21f201ac0211d260032016c025001a008401680a90cfe17ac0228095017500be31c8021004a3c04847800d0706178403b804904ba02140438065013e19a401781a9013900be8be802d00f1009603b800d0042069405e402180ee028c01a800d00ee00844438719058a2db410285c70cfe18e401282f309b23ab2010c035058a00bc38b8020805f00d40068b6d0c7a1c34391800d006a2db4054802f014a2d72017c00d006a2db431e870d01520b142e3802f0cfe3774776808880c72b6c77540458cfe01c41374035806a01dc0a88886806b01dc0368049110e1c340ee825d022618b4031825f010a02f401a809f0cd200b40414035801a021c12f810f00da0974089862d08ca0234443870d0cfe00b4756893b020a0fdc04e80910e5601140ce86630192025c5e185eb054201d401a81fb0dde0ad404c81ad14ea168407987b705a5026600483ef04c20e0465b84d71b26262c4c480991309025e33f85c3050a175c04b826e81930e341ca85d506fd02f64a0888680c701dc036825d022618b40248465110e1c340068f010102018c1ce801902620fdc1e4809f08f619a46528ca3033902ee2e28719046a04a401a40a98cfe171c10285ea814b1c4c2ea80a4801b00343898077110e1474390912d211e02043148639010e0974089806d073a02a4217809e81530d0c00640a3a11e221a022c2c7008901f638e88590ea601f204cc0f922161e1c0c14067890e458c8ce400d801a016603b888680a318b4028404f9e2a0e2c41d400d80ee1c348478ead127613bc314804904ba028c3358113001a3c0412f804f033a1cac069809c809f085c4b582c3024622e2006c0770226028c0248ead211e013c291800d00320974232866b127618a475684ef225e15a42208067052a07ba006c93b0c723ab438686710b8602ec054800d00e201642b0849f0aaa3c2c0ad827703d60262033c66b08823c5414a86f714c9003638680a90bd6019c78586ef0019016633885c301761c340388f0b017a01640d98c9e817b079c1e540bb8e1a00bc1e581e2810b044c13d85050109003600682348173100c335866314b502b61c68395046902a638680a5872e12841c7837c8147260c52483051499027e549898f060a29a204ec99515320c14537408d92ea285c1828a18810f0214535406d80da2a72042ca95060a2642040c08114d9020e03c819d0e5a2a245318305131102064c98305152d01e60c9832f066e298a036c999060a29ca033c2ef21b60bc405e812c80c726dc0318305132613e44c640639316144c5484049932e29c41828a9a804f0bc41778049004d0186583825880b715ec1f6816680b31c3437782ee80a306d44128348809f288c0af8216809b2a548858a98808b))) (q (q (ReplayFast.packedGroup 5 0x66000800d0022001c010801d1fe611ec22d80170032356c01680450566024c0358023007200ac02c8295149500460068001002e0094010801d003e0042016c007213e44ba00fc6ed08b60af40ee84ef0056000c02283e908ca075c16a80491ab601c42f580e301720fac33e847b192625f2008c00712760004006801900420074383908b0566007c29180dd005a0b6c0558047095a11ec0088044805b001c3838207041e175c37881a319de44ba00fc001003a422c0068017000e24ec3148025004213bc383851b003e2f3c01782db008e00b2017c0070e0e175c37884cb225d00b60ee802b000601141f481d708ca03bc2d080059036207c3fd8753009a39e40024027804e24ea012c02500022a6a012c025001a29fa012c2ff000500867568006803f001c383824f129500761168006802f001c0128eac80230034756802503ba0052005c481056e0e142828569093606ac39e40038006005c4c240038006002c000898b06760ce400840178006002c19f833d002325d484b8982800700dc00889930016017c007801d131e000c4cc804508c20e74316809b225a2642001c01d131e002c00189950e561c1c008899300be003c31c8725002d00761a1800a802f26440108044802300dc28e800b932e00dc0058991005a13bc01880330c521c7c022801112ea007400f898f0cd20e1400b807e803f00dc016800b0066148c0088975003a00c44cb804508ca1c7c31484ef13221bd443d802f0cc619ac4cd89830b862f0c10c830100e6265428a910b0ff6206c00f80ff07c100be0ce816b0e56265200ec33f067600ba008c031132e00dc019804508ca18e44cc802d0016148c31484ef132200444cd831b0d0a16fc423842910420f8c2cd856915ea26544df8ff3131d00460188011006600b400580450c5213bc4c885c30ce23f944c783851abe265483e801d0ffd00ce005832b006d00c6005803700c6003a016c037005a41ec007402d805a264c01b8709133201140058991006e265c23284f10ba6200a017c031131500b683a8036802319a4335898f1d26260a005c03710f6002c0088993005e00b2008c51b0e120042017c037228200dc00581a5016e1c1c022899708ca261437b8983067a00d408f899500ce12ec357802f10f6266406e839d00a2266c0218071131e11ec1c18ca5009d002e01b8707005e01144cb89750066146c4c9802d006a002c000898b07d207748a0899901ba0e746478c9104e5002e01b899712ea00cc28d8993005a00d40228465045a00bc4c286f7067e047c4ca800b131e11ec025899b2282028489789990ad20e74652803a809700dc02289971326) (ReplayFast.packedGroup 4 0x1e00386c305260d7200ac045001a0bec50b8011006e005c53a805f001e001440f87530052005200bc00d05f6285c81c8a49208e011400682fb006e00440078465000a19ac40f875300ca29cc31686bb0d063baa008c00d05f600dc0088015a28229ca008c00d05f600dc538851d14da3ab428f8a6b08fe0114277870502360e742648805100e1fec413874911d6285c534855f1fca29d47e48349001d003601b800d0e0e001c46180e6800f003458440058a2600f2000c00d0002001c002893b01aa005c0008053000a001c383912d011e24ea000c005000e3ab4383800100c21d02000c007000a005c02380010022007415980451d5a1c1c75f87ad0a3a113c49d914101ba007c06f801b068600647bb81030bba010400a4019802e001c383801f000a14748a080dd00023ab43d680470022113c89680550031007e00380050a3a1c1c8a080dd00023ab43d68017008e0044227893b0baa006600a85a9225d005e16e8007000a3ab438387ad0a3a113c79981d700050016003893b0c720012008c027000d0016003800d127618a4012802109de0074000801700223fcc05b8523020a00642f085dd16ba09e423783991d7e0b5c16e873906e23e9407781910ad2001466b826f05263b843418045005600fc05340058056011401f80050b35)) (q (ReplayFast.packedGroup 2 0x14022805f001e001c2918a6d200a45043388a7300a229d2003c0450022017c0078005001a0bec01b870b1e021c8453586291fe629a40b5800b14dd001601b822d002a011400682fb142e004401b800f08ca001440f8753228229cc316801314ea001c334866b14d229242b0821b001229ac537827d14c5) (ReplayFast.packedGroup 0 0x400180110b26003417d80371d5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25663 : (runProg 6 (evenMask 217) (s25663,get4 s25663 0) p25663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h72 h76 h84 h94 h95 h100 h114 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25663 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z888 u20 20) u50 50),(R Z4866 u76 76),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1923,(R Z5659 u100 100),Z1923,Z1923⟩,⟨Z2638,Z7393,Z2638,Z2638⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3992 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5097 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z6087,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z2818 126)⟩,⟨⟨Z476,(R Z4268 u100 100),Z476,Z476⟩,⟨(R u28 Z1401 28),Z5231,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2251,Z6824,Z2251,Z2251⟩,(R u57 Z3032 57)⟩,⟨⟨Z658,(R Z4749 u76 76),Z658,Z658⟩,⟨Z1706,Z5383,Z1706,Z1706⟩,⟨(R u127 Z2433 127),Z6978,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u84 84),(R (R Z4919 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1965,(R Z5682 u100 100),Z1965,Z1965⟩,⟨Z2662,Z7613,Z2662,Z2662⟩⟩,⟨⟨Z298,Z4056,Z298,Z298⟩,⟨(R Z1208 u20 20),(R (R Z5124 u20 20) u84 84),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2164,(R Z6587 u95 95),Z2164,Z2164⟩,(R u127 Z2862 127)⟩,⟨⟨Z517,Z4372,Z517,Z517⟩,⟨Z1472,Z5265,Z1472,Z1472⟩,⟨(R Z2289 u100 100),Z6872,(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z710 7),(R Z4770 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,Z5435,Z1788,Z1788⟩,⟨(R (R Z2480 u46 46) u64 64),Z7061,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1064,(R Z4995 u100 100),Z1064,Z1064⟩,⟨(R u7 Z1995 7),Z5728,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2735,Z7705,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4130 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),(R (R Z5153 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2200,Z6723,Z2200,Z2200⟩,(R Z2903 u64 64)⟩,⟨⟨Z555,(R Z4486 u100 100),Z555,Z555⟩,⟨(R u62 Z1520 62),Z5317,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2330,Z6895,Z2330,Z2330⟩,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩,⟨⟨Z770,(R Z4800 u76 76),Z770,Z770⟩,⟨Z1823,Z5460,Z1823,Z1823⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7173,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R (R Z5073 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2042,Z5772,Z2042,Z2042⟩,⟨Z2772,Z7825,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z422 65),Z4192,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1346 28),(R Z5196 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2232,Z6764,Z2232,Z2232⟩,(R u57 Z2945 57)⟩,⟨⟨Z629,Z4596,Z629,Z629⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5356 u100 100),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u126 Z2391 126),Z6920,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3376⟩,⟨⟨(R u1 Z814 1),(R (R Z4838 u76 76) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1839,(R Z5587 u100 100),Z1839,Z1839⟩,⟨(R u114 Z2602 114),Z7267,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z907,(R Z4881 u76 76),Z907,Z907⟩,⟨Z1928,(R Z5665 u100 100),Z1928,Z1928⟩,⟨Z2646,Z7463,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4004 u76 76) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5102 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z6219,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2848⟩,⟨⟨Z486,Z4300,Z486,Z486⟩,⟨(R u28 Z1410 28),Z5238,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2255,Z6832,Z2255,Z2255⟩,(R u121 Z3046 121)⟩,⟨⟨Z679,(R (R (R Z4754 u20 20) u76 76) u84 84),Z679,Z679⟩,⟨(R Z1737 u50 50),Z5392,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u127 Z2441 127),Z7014,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3795,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R Z4925 u100 100),Z969,Z969⟩,⟨Z1973,(R Z5688 u100 100),Z1973,Z1973⟩,⟨Z2666,Z7639,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z309 7),Z4072,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1223,(R (R (R Z5130 u20 20) u84 84) u100 100),Z1223,Z1223⟩,⟨Z2173,Z6653,Z2173,Z2173⟩,(R u127 Z2868 127)⟩,⟨⟨Z535,Z4392,Z535,Z535⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5283,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6879,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z719 7),(R Z4782 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1803,(R Z5443 u100 100),Z1803,Z1803⟩,⟨Z2485,Z7071,Z2485,Z2485⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1074,(R (R Z5057 u20 20) u84 84),Z1074,Z1074⟩,⟨(R u71 Z2010 71),Z5736,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2744,Z7728,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4142 u20 20) u84 84) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R (R Z5170 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2213,Z6727,Z2213,Z2213⟩,Z2914⟩,⟨⟨(R u28 Z562 28),Z4516,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1577 u63 63),Z5327,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2342 u125 125),Z6899,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3319⟩,⟨⟨Z777,(R Z4806 u76 76),Z777,Z777⟩,⟨Z1827,Z5468,Z1827,Z1827⟩,⟨(R u121 Z2544 121),Z7196,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3635⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,⟨(R Z1124 u94 94),(R (R Z5077 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2053,Z5812,Z2053,Z2053⟩,⟨(R u62 Z2786 62),Z7838,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4208 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,Z5204,Z1381,Z1381⟩,⟨Z2238,Z6788,Z2238,Z2238⟩,(R u121 Z2957 121)⟩,⟨⟨Z641,Z4644,Z641,Z641⟩,⟨(R u1 Z1666 1),Z5363,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,Z6928,Z2401,Z2401⟩,Z3386⟩,⟨⟨(R u65 Z843 65),(R (R Z4842 u76 76) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,(R Z5594 u100 100),Z1894,Z1894⟩,⟨(R (R u114 Z2610 114) u122 122),Z7279,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z911 u84 84),(R Z4898 u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1948 u46 46),(R Z5670 u100 100),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2652,Z7508,Z2652,Z2652⟩⟩,⟨⟨Z267,(R Z4020 u76 76),Z267,Z267⟩,⟨(R u71 Z1174 71),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),Z6323,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2852⟩,⟨⟨(R Z490 u76 76),(R Z4324 u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1417 28),Z5243,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2259,Z6858,Z2259,Z2259⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z696,(R (R (R Z4758 u20 20) u76 76) u84 84),Z696,Z696⟩,⟨(R u114 Z1755 114),Z5399,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2449,Z7032,Z2449,Z2449⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z4940 u100 100),Z1032,Z1032⟩,⟨Z1977,(R Z5698 u100 100),Z1977,Z1977⟩,⟨Z2683,Z7663,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z324 71),Z4088,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1233 u72 72) u84 84),(R (R (R Z5135 u20 20) u84 84) u100 100),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R Z2183 u122 122),Z6695,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z2884⟩,⟨⟨(R Z544 u76 76),Z4440,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u62 Z1507 62),Z5294,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2310,Z6886,Z2310,Z2310⟩,(R u62 Z3183 62)⟩,⟨⟨(R u7 Z725 7),(R (R Z4787 u76 76) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1814 u100 100),(R Z5447 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2495,Z7077,Z2495,Z2495⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1078,(R (R Z5062 u20 20) u84 84),Z1078,Z1078⟩,⟨(R u71 Z2018 71),Z5750,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2758,Z7801,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4162 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1302 28),(R (R Z5184 u20 20) u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2220,Z6744,Z2220,Z2220⟩,Z2923⟩,⟨⟨(R u28 Z566 28),Z4540,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1611 28),Z5344,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2347 u125 125),Z6903,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3328⟩,⟨⟨Z788,(R Z4811 u76 76),Z788,Z788⟩,⟨Z1831,Z5490,Z1831,Z1831⟩,⟨(R u121 Z2551 121),Z7203,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3645⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z3927 u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1129,(R (R Z5081 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2070,Z5833,Z2070,Z2070⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7851,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨Z447,Z4224,Z447,Z447⟩,⟨(R (R Z1390 u92 92) u95 95),Z5211,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2243,Z6798,Z2243,Z2243⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z649,Z4716,Z649,Z649⟩,⟨(R u65 Z1692 65),Z5370,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2412,Z6940,Z2412,Z2412⟩,Z3413⟩,⟨⟨(R u65 Z851 65),(R (R Z4847 u76 76) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1905,Z5618,Z1905,Z1905⟩,⟨Z2616,Z7294,Z2616,Z2616⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z942 u20 20),(R (R Z4908 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1953,(R Z5676 u100 100),Z1953,Z1953⟩,⟨Z2658,(R Z7601 u95 95),Z2658,Z2658⟩⟩,⟨⟨Z293,(R Z4036 u76 76),Z293,Z293⟩,⟨(R Z1203 u20 20),(R (R Z5119 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,Z6429,Z2136,Z2136⟩,(R u127 Z2856 127)⟩,⟨⟨Z500,Z4340,Z500,Z500⟩,⟨Z1458,Z5258,Z1458,Z1458⟩,⟨Z2269,Z6865,Z2269,Z2269⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4763 u20 20) u76 76) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1760 u100 100),Z5413,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2472,Z7053,Z2472,Z2472⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R Z4979 u100 100),Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R Z5703 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u114 Z2694 114),Z7678,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 Z328 71),Z4112,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R (R Z5145 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2188 u122 122),Z6716,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z2897⟩,⟨⟨Z551,(R Z4476 u100 100),Z551,Z551⟩,⟨(R u62 Z1515 62),Z5310,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2320 u46 46),Z6890,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z742 71),(R Z4791 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,Z5454,Z1819,Z1819⟩,⟨(R Z2505 u128 128),Z7158,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3585⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1090,(R (R Z5068 u20 20) u84 84),Z1090,Z1090⟩,⟨(R u71 Z2023 71),Z5758,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2767 u125 125),Z7810,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4178 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5190 u20 20) u84 84),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2225,Z6757,Z2225,Z2225⟩,(R Z2929 u128 128)⟩,⟨⟨Z620,Z4564,Z620,Z620⟩,⟨(R u28 Z1623 28),(R Z5352 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u126 Z2384 126),Z6911,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3353⟩,⟨⟨(R (R Z806 u72 72) u76 76),(R Z4828 u76 76),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨Z1835,Z5517,Z1835,Z1835⟩,⟨(R u114 Z2592 114),Z7234,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3653⟩⟩,⟨⟨⟨Z194,(R (R (R Z3978 u20 20) u76 76) u84 84),Z194,Z194⟩,⟨(R u7 Z1139 7),(R (R Z5086 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2081 u72 72) u100 100),Z5869,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,(R u126 Z2812 126)⟩,⟨⟨Z459,Z4248,Z459,Z459⟩,⟨(R u28 Z1395 28),Z5218,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2247,Z6811,Z2247,Z2247⟩,Z3018⟩,⟨⟨Z653,(R Z4738 u76 76),Z653,Z653⟩,⟨(R u65 Z1700 65),Z5375,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2428,Z6963,Z2428,Z2428⟩,Z3428⟩,⟨⟨Z859,(R Z4859 u76 76),Z859,Z859⟩,⟨Z1919,Z5647,Z1919,Z1919⟩,⟨Z2623,Z7301,Z2623,Z2623⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,(R Z4869 u76 76),Z895,Z895⟩,⟨Z1924,(R Z5661 u100 100),Z1924,Z1924⟩,⟨Z2642,Z7428,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3996 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5098 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z6155,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2825⟩,⟨⟨Z483,Z4272,Z483,Z483⟩,⟨(R u28 Z1404 28),(R Z5235 u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2252,Z6825,Z2252,Z2252⟩,(R u57 Z3033 57)⟩,⟨⟨Z663,(R (R (R Z4751 u20 20) u76 76) u84 84),Z663,Z663⟩,⟨Z1712,Z5387,Z1712,Z1712⟩,⟨(R u127 Z2435 127),Z6987,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z4921,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1966,(R Z5683 u100 100),Z1966,Z1966⟩,⟨Z2663,Z7623,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z304 7),Z4060,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,(R (R Z5125 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2166,Z6633,Z2166,Z2166⟩,Z2863⟩,⟨⟨Z518,(R Z4376 u100 100),Z518,Z518⟩,⟨Z1490,Z5266,Z1490,Z1490⟩,⟨(R (R Z2290 u76 76) u100 100),Z6874,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z713 7),(R Z4771 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1789,Z5439,Z1789,Z1789⟩,⟨Z2481,Z7062,Z2481,Z2481⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,(R Z4998 u100 100),Z1070,Z1070⟩,⟨(R u7 Z1996 7),Z5729,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2738,Z7707,Z2738,Z2738⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R (R Z4132 u20 20) u84 84),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u121 Z1274 121),(R (R Z5155 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2206,Z6724,Z2206,Z2206⟩,(R Z2904 u64 64)⟩,⟨⟨(R u28 Z556 28),(R Z4488 u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1554,Z5319,Z1554,Z1554⟩,⟨Z2332,Z6896,Z2332,Z2332⟩,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩,⟨⟨Z771,(R (R Z4801 u76 76) u100 100),Z771,Z771⟩,⟨Z1824,Z5461,Z1824,Z1824⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7185,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R (R Z5074 u20 20) u84 84),Z1114,Z1114⟩,⟨Z2044,Z5784,Z2044,Z2044⟩,⟨(R u62 Z2774 62),Z7828,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4196,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1347 28),Z5197,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2233,Z6775,Z2233,Z2233⟩,(R u57 Z2948 57)⟩,⟨⟨Z631,Z4624,Z631,Z631⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5359 u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2393 126),(R Z6923 u95 95),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3382⟩,⟨⟨(R u1 Z817 1),(R (R Z4839 u76 76) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R Z5588 u100 100),Z1871,Z1871⟩,⟨(R u114 Z2605 114),Z7268,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u114 Z908 114),(R Z4885 u76 76),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1931,(R Z5667 u100 100),Z1931,Z1931⟩,⟨Z2647,Z7469,Z2647,Z2647⟩⟩,⟨⟨Z247,(R Z4008 u76 76),Z247,Z247⟩,⟨(R u71 Z1165 71),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z6245,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z2849 u63 63)⟩,⟨⟨(R Z487 u76 76),Z4308,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1413 28),Z5239,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2256,Z6834,Z2256,Z2256⟩,(R u121 Z3047 121)⟩,⟨⟨Z685,(R (R (R Z4755 u20 20) u76 76) u84 84),Z685,Z685⟩,⟨Z1743,Z5393,Z1743,Z1743⟩,⟨(R u127 Z2443 127),Z7017,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z4933,Z1023,Z1023⟩,⟨Z1974,(R Z5689 u100 100),Z1974,Z1974⟩,⟨Z2671,(R Z7656 u95 95),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z315 7),(R Z4076 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R (R Z5131 u20 20) u84 84) u100 100),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2175,Z6659,Z2175,Z2175⟩,(R u127 Z2869 127)⟩,⟨⟨(R Z540 u76 76),Z4396,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5287,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6883,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z720 7),(R Z4784 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1805,(R Z5444 u100 100),Z1805,Z1805⟩,⟨Z2487,(R Z7073 u95 95),Z2487,Z2487⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1075,(R (R Z5058 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u71 Z2012 71),Z5745,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2748,(R Z7792 u95 95),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4144 u20 20) u84 84) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R (R Z5174 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,Z6731,Z2216,Z2216⟩,Z2916⟩,⟨⟨(R u28 Z563 28),Z4520,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1578 u63 63),(R Z5340 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2344 u125 125),Z6900,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3322⟩,⟨⟨Z779,(R Z4808 u76 76),Z779,Z779⟩,⟨Z1828,Z5474,Z1828,Z1828⟩,⟨(R u121 Z2547 121),Z7197,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3641⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3878,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1126 u94 94),(R (R Z5078 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2055,Z5819,Z2055,Z2055⟩,⟨(R u62 Z2787 62),Z7844,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4212,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,Z5205,Z1387,Z1387⟩,⟨Z2239,Z6789,Z2239,Z2239⟩,(R u121 Z2961 121)⟩,⟨⟨Z644,Z4656,Z644,Z644⟩,⟨(R u1 Z1672 1),Z5365,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2402,Z6934,Z2402,Z2402⟩,Z3388⟩,⟨⟨(R u65 Z845 65),(R (R Z4844 u76 76) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,(R Z5595 u100 100),Z1897,Z1897⟩,⟨(R (R u114 Z2611 114) u122 122),Z7283,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R Z4899 u76 76),Z917,Z917⟩,⟨(R Z1949 u46 46),(R Z5672 u100 100),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2655,Z7517,Z2655,Z2655⟩⟩,⟨⟨Z269,(R Z4022 u76 76),Z269,Z269⟩,⟨Z1182,(R (R Z5116 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6329,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u127 Z2853 127)⟩,⟨⟨Z491,Z4328,Z491,Z491⟩,⟨(R u28 (R Z1420 u20 20) 28),(R Z5248 u100 100),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2260,Z6859,Z2260,Z2260⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4759 u20 20) u76 76) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1756,Z5400,Z1756,Z1756⟩,⟨Z2454,Z7037,Z2454,Z2454⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3818,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,Z4942,Z1038,Z1038⟩,⟨(R u7 Z1981 7),(R Z5699 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2689 u20 20) u50 50),Z7665,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨(R u71 Z325 71),Z4092,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R (R Z5136 u20 20) u84 84) u100 100),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R Z2185 u122 122),Z6699,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z2885⟩,⟨⟨Z545,Z4456,Z545,Z545⟩,⟨(R u62 Z1509 62),Z5296,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2316 u46 46),Z6887,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z733 71),(R Z4788 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1815 u100 100),(R Z5450 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2498,Z7078,Z2498,Z2498⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R (R Z5063 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z5753,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2761,Z7803,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4171 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1313,(R (R Z5185 u20 20) u84 84),Z1313,Z1313⟩,⟨Z2222,Z6748,Z2222,Z2222⟩,(R Z2925 u128 128)⟩,⟨⟨Z599,Z4548,Z599,Z599⟩,⟨(R u28 Z1612 28),Z5345,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u126 Z2377 126),Z6905,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3335⟩,⟨⟨Z794,(R Z4813 u76 76),Z794,Z794⟩,⟨Z1832,Z5492,Z1832,Z1832⟩,⟨(R u114 Z2587 114),Z7204,(R u114 Z2587 114),(R u114 Z2587 114)⟩,Z3647⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3942,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1132 7),(R (R Z5083 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2078 u72 72) u100 100),Z5845,(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,(R u126 Z2806 126)⟩,⟨⟨Z452,Z4228,Z452,Z452⟩,⟨(R Z1391 u92 92),Z5212,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2244,Z6799,Z2244,Z2244⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z650,Z4724,Z650,Z650⟩,⟨(R u65 Z1694 65),Z5371,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2425 u63 63),Z6942,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3422⟩,⟨⟨(R u65 Z853 65),(R Z4852 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1908,Z5623,Z1908,Z1908⟩,⟨Z2619,Z7295,Z2619,Z2619⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R (R Z4909 u20 20) u84 84) u100 100),Z943,Z943⟩,⟨Z1955,(R Z5677 u100 100),Z1955,Z1955⟩,⟨Z2659,Z7605,Z2659,Z2659⟩⟩,⟨⟨(R Z294 u72 72),(R Z4040 u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1205 u20 20),(R (R Z5120 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2157 u46 46),Z6435,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z2858⟩,⟨⟨Z503,Z4344,Z503,Z503⟩,⟨Z1459,Z5260,Z1459,Z1459⟩,⟨Z2271,Z6867,Z2271,Z2271⟩,Z3071⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4764 u20 20) u76 76) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1765,(R Z5431 u100 100),Z1765,Z1765⟩,⟨(R (R Z2475 u46 46) u64 64),Z7055,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,Z4987,Z1054,Z1054⟩,⟨(R u7 Z1990 7),(R Z5705 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u114 Z2703 114),Z7680,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u71 Z329 71),Z4116,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1265 121),(R (R Z5146 u20 20) u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,Z6717,Z2189,Z2189⟩,(R Z2899 u64 64)⟩,⟨⟨(R u28 Z552 28),(R Z4478 u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u62 Z1516 62),Z5314,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2323,(R Z6892 u95 95),Z2323,Z2323⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z746 71),(R Z4792 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1820,Z5456,Z1820,Z1820⟩,⟨(R Z2506 u128 128),Z7163,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3586⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1102,(R (R Z5069 u20 20) u84 84),Z1102,Z1102⟩,⟨Z2024,Z5759,Z2024,Z2024⟩,⟨(R Z2769 u125 125),Z7813,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4180 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5193,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2226,Z6759,Z2226,Z2226⟩,(R Z2930 u128 128)⟩,⟨⟨Z621,Z4576,Z621,Z621⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R Z5353 u100 100),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R u126 Z2386 126),Z6912,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3355⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R Z4831 u76 76),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨Z1836,(R Z5530 u100 100),Z1836,Z1836⟩,⟨(R u114 Z2596 114),(R Z7261 u95 95),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5089 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2082 u72 72) u100 100),Z6029,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,(R u126 Z2813 126)⟩,⟨⟨Z461,Z4256,Z461,Z461⟩,⟨(R u28 Z1397 28),Z5220,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2248,Z6813,Z2248,Z2248⟩,(R u57 Z3020 57)⟩,⟨⟨Z654,(R (R Z4739 u76 76) u100 100),Z654,Z654⟩,⟨(R u65 Z1701 65),Z5378,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2429,Z6974,Z2429,Z2429⟩,Z3430⟩,⟨⟨Z864,(R Z4860 u76 76),Z864,Z864⟩,⟨Z1920,(R Z5653 u100 100),Z1920,Z1920⟩,⟨Z2632,Z7303,Z2632,Z2632⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 Z897 114),(R Z4872 u76 76),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1925,(R Z5663 u100 100),Z1925,Z1925⟩,⟨Z2643,Z7430,Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4000 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5099 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),Z6175,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2826⟩,⟨⟨Z484,Z4280,Z484,Z484⟩,⟨(R u28 Z1406 28),Z5236,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2253,Z6827,Z2253,Z2253⟩,(R u57 Z3034 57)⟩,⟨⟨Z664,(R (R (R Z4752 u20 20) u76 76) u84 84),Z664,Z664⟩,⟨Z1723,Z5388,Z1723,Z1723⟩,⟨(R u127 Z2437 127),Z6988,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3784,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),Z4923,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1971,(R Z5684 u100 100),Z1971,Z1971⟩,⟨Z2664,Z7625,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z305 7),Z4064,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1212,(R (R (R Z5127 u20 20) u84 84) u100 100),Z1212,Z1212⟩,⟨Z2167,Z6635,Z2167,Z2167⟩,(R u127 Z2865 127)⟩,⟨⟨Z519,Z4380,Z519,Z519⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5273,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R Z2291 u76 76),Z6876,(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R u7 Z714 7),(R Z4780 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1790,Z5440,Z1790,Z1790⟩,⟨Z2482,Z7064,Z2482,Z2482⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1072,(R Z4999 u100 100),Z1072,Z1072⟩,⟨(R u7 Z1997 7),Z5730,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2740,Z7713,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4136 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R (R Z5158 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6725,Z2207,Z2207⟩,Z2910⟩,⟨⟨(R u28 Z558 28),(R Z4494 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1556,Z5320,Z1556,Z1556⟩,⟨Z2334,Z6897,Z2334,Z2334⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨Z773,(R Z4804 u76 76),Z773,Z773⟩,⟨Z1825,Z5462,Z1825,Z1825⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7190,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R (R Z5075 u20 20) u84 84),Z1115,Z1115⟩,⟨Z2047,Z5794,Z2047,Z2047⟩,⟨(R u62 Z2780 62),Z7833,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4200,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1349 28),Z5198,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2235,Z6785,Z2235,Z2235⟩,(R u121 Z2955 121)⟩,⟨⟨Z632,Z4636,Z632,Z632⟩,⟨Z1659,(R Z5360 u100 100),Z1659,Z1659⟩,⟨(R u126 Z2394 126),Z6925,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3384⟩,⟨⟨(R u1 Z823 1),(R (R Z4840 u76 76) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,(R Z5589 u100 100),Z1879,Z1879⟩,⟨(R (R u114 Z2607 114) u122 122),Z7273,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u114 Z909 114),(R Z4886 u76 76),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1937,(R Z5668 u100 100),Z1937,Z1937⟩,⟨Z2649,Z7484,Z2649,Z2649⟩⟩,⟨⟨Z261,(R Z4014 u76 76),Z261,Z261⟩,⟨(R u71 Z1167 71),(R (R Z5111 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),Z6281,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z2850 u63 63)⟩,⟨⟨(R Z488 u76 76),Z4316,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5240,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2257,Z6856,Z2257,Z2257⟩,(R u121 Z3048 121)⟩,⟨⟨Z689,(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100),Z689,Z689⟩,⟨(R u114 Z1744 114),Z5394,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u127 Z2444 127),Z7027,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,Z4938,Z1025,Z1025⟩,⟨Z1975,(R Z5690 u100 100),Z1975,Z1975⟩,⟨Z2672,Z7660,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z316 7),Z4080,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1231 u72 72) u84 84),(R (R (R Z5133 u20 20) u84 84) u100 100),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2177,Z6675,Z2177,Z2177⟩,Z2874⟩,⟨⟨(R Z541 u76 76),Z4408,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5288,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2295,Z6884,Z2295,Z2295⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z722 7),(R Z4785 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1808,(R Z5445 u100 100),Z1808,Z1808⟩,⟨Z2489,Z7075,Z2489,Z2489⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3839,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R (R Z5060 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z5747,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2749,Z7798,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4154 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1282,(R (R Z5175 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2217,Z6732,Z2217,Z2217⟩,Z2917⟩,⟨⟨Z564,Z4524,Z564,Z564⟩,⟨(R Z1579 u63 63),Z5341,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2345 u125 125),Z6901,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3325⟩,⟨⟨Z783,(R Z4809 u76 76),Z783,Z783⟩,⟨Z1829,Z5481,Z1829,Z1829⟩,⟨(R u121 Z2548 121),Z7198,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3642⟩⟩,⟨⟨⟨Z163,Z3881,Z163,Z163⟩,⟨(R Z1127 u94 94),(R (R Z5079 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2058,Z5821,Z2058,Z2058⟩,⟨(R u62 Z2792 62),Z7845,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z436,Z4216,Z436,Z436⟩,⟨(R (R Z1388 u92 92) u95 95),Z5209,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2241,Z6794,Z2241,Z2241⟩,(R u121 Z2962 121)⟩,⟨⟨Z646,Z4660,Z646,Z646⟩,⟨(R u1 Z1675 1),Z5366,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2406,(R Z6937 u95 95),Z2406,Z2406⟩,Z3390⟩,⟨⟨(R u65 Z847 65),(R (R Z4845 u76 76) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,(R Z5596 u100 100),Z1899,Z1899⟩,⟨(R (R u114 Z2612 114) u122 122),Z7285,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R Z4901 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1951,(R Z5673 u100 100),Z1951,Z1951⟩,⟨Z2656,Z7518,Z2656,Z2656⟩⟩,⟨⟨Z290,(R Z4024 u76 76),Z290,Z290⟩,⟨Z1197,(R (R Z5117 u20 20) u84 84),Z1197,Z1197⟩,⟨(R u121 Z2128 121),Z6335,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2854⟩,⟨⟨(R Z492 u76 76),Z4332,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1447,(R Z5249 u100 100),Z1447,Z1447⟩,⟨Z2261,Z6861,Z2261,Z2261⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4760 u20 20) u76 76) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u114 Z1757 114),Z5401,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2459,Z7038,Z2459,Z2459⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3821,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,Z4966,Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R Z5700 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2691 u20 20),Z7668,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z326 71),Z4096,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R (R Z5141 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2186 u122 122),Z6713,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z2888⟩,⟨⟨Z548,Z4464,Z548,Z548⟩,⟨(R u62 Z1510 62),Z5307,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2318 u46 46),Z6888,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨(R u71 Z736 71),(R Z4789 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1816 u100 100),(R Z5451 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2501 u128 128),Z7112,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R (R Z5065 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z5754,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2764,Z7806,Z2764,Z2764⟩⟩,⟨⟨Z387,(R (R Z4172 u20 20) u84 84),Z387,Z387⟩,⟨Z1322,(R (R Z5187 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2223,Z6749,Z2223,Z2223⟩,(R Z2926 u128 128)⟩,⟨⟨Z605,Z4556,Z605,Z605⟩,⟨Z1614,Z5348,Z1614,Z1614⟩,⟨(R u126 Z2380 126),Z6906,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3337⟩,⟨⟨Z800,(R Z4822 u76 76),Z800,Z800⟩,⟨Z1833,Z5503,Z1833,Z1833⟩,⟨(R u114 Z2589 114),Z7223,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3649⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z3974 u76 76),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u7 Z1135 7),(R (R Z5084 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2079 u72 72) u100 100),Z5848,(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,(R u126 Z2807 126)⟩,⟨⟨Z453,Z4240,Z453,Z453⟩,⟨(R (R Z1392 u92 92) u95 95),Z5214,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2245,Z6801,Z2245,Z2245⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z651,(R (R (R Z4733 u20 20) u76 76) u84 84),Z651,Z651⟩,⟨(R u65 Z1695 65),Z5373,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2426 u63 63),Z6954,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3425⟩,⟨⟨(R u65 Z854 65),(R Z4856 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1911,Z5628,Z1911,Z1911⟩,⟨Z2620,(R Z7298 u95 95),Z2620,Z2620⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,(R (R Z4914 u20 20) u84 84),Z954,Z954⟩,⟨Z1961,(R Z5678 u100 100),Z1961,Z1961⟩,⟨Z2660,Z7607,Z2660,Z2660⟩⟩,⟨⟨(R Z295 u72 72),(R Z4044 u76 76),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1206,(R (R Z5122 u20 20) u84 84),Z1206,Z1206⟩,⟨(R Z2159 u46 46),Z6509,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u127 Z2859 127)⟩,⟨⟨Z514,Z4356,Z514,Z514⟩,⟨Z1461,Z5261,Z1461,Z1461⟩,⟨Z2274,Z6869,Z2274,Z2274⟩,(R Z3092 u64 64)⟩,⟨⟨Z705,(R (R (R Z4765 u20 20) u76 76) u84 84),Z705,Z705⟩,⟨Z1773,Z5432,Z1773,Z1773⟩,⟨(R (R Z2477 u46 46) u64 64),Z7056,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1058,(R Z4991 u100 100),Z1058,Z1058⟩,⟨(R u7 Z1992 7),Z5713,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7682,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4126 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1268 121),(R (R Z5148 u20 20) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,Z6719,Z2196,Z2196⟩,(R Z2900 u64 64)⟩,⟨⟨Z553,(R Z4480 u100 100),Z553,Z553⟩,⟨(R u62 Z1518 62),(R Z5315 u100 100),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2325,Z6893,Z2325,Z2325⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z749 71),(R Z4796 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1821,Z5457,Z1821,Z1821⟩,⟨Z2507,Z7167,Z2507,Z2507⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R (R Z5070 u20 20) u84 84),Z1103,Z1103⟩,⟨Z2030,Z5764,Z2030,Z2030⟩,⟨(R Z2770 u125 125),Z7817,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4182 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5194,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2228,Z6760,Z2228,Z2228⟩,(R u57 Z2938 57)⟩,⟨⟨Z625,Z4592,Z625,Z625⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R Z5354 u100 100),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u126 Z2388 126),Z6917,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3357⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z4834 u76 76),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1837,Z5547,Z1837,Z1837⟩,⟨(R u114 Z2598 114),Z7265,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3984 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z6031,Z2083,Z2083⟩,(R u126 (R u114 Z2815 114) 126)⟩,⟨⟨Z472,Z4260,Z472,Z472⟩,⟨(R u28 Z1398 28),Z5222,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2249,Z6814,Z2249,Z2249⟩,(R u57 Z3021 57)⟩,⟨⟨Z655,(R Z4741 u76 76),Z655,Z655⟩,⟨(R u65 Z1703 65),Z5379,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2430 127),Z6976,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3441⟩,⟨⟨(R Z885 u20 20),(R Z4861 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1921,(R Z5655 u100 100),Z1921,Z1921⟩,⟨Z2634,Z7304,Z2634,Z2634⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3721,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u114 Z899 114),(R Z4874 u76 76),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1927,(R Z5664 u100 100),Z1927,Z1927⟩,⟨Z2645,Z7461,Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4002 u76 76) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5100 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z6213,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2828⟩,⟨⟨Z485,Z4284,Z485,Z485⟩,⟨(R u28 Z1407 28),Z5237,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2254,Z6831,Z2254,Z2254⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R Z675 u46 46),(R (R (R Z4753 u20 20) u76 76) u84 84),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1735 u50 50),Z5390,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u127 Z2439 127),Z7011,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),Z4924,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1972,(R Z5685 u100 100),Z1972,Z1972⟩,⟨Z2665,Z7628,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),Z4068,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1217,(R (R (R Z5128 u20 20) u84 84) u100 100),Z1217,Z1217⟩,⟨Z2169,Z6639,Z2169,Z2169⟩,(R u127 Z2866 127)⟩,⟨⟨Z531,Z4384,Z531,Z531⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5275,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6878,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z716 7),(R Z4781 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,Z5441,Z1791,Z1791⟩,⟨Z2484,Z7070,Z2484,Z2484⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1073,Z5017,Z1073,Z1073⟩,⟨(R u71 Z2007 71),Z5734,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2743,Z7725,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4138 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R (R Z5163 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z6726,Z2210,Z2210⟩,Z2911⟩,⟨⟨(R u28 Z560 28),(R Z4500 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1574,Z5324,Z1574,Z1574⟩,⟨Z2336,Z6898,Z2336,Z2336⟩,Z3318⟩,⟨⟨Z774,(R Z4805 u76 76),Z774,Z774⟩,⟨Z1826,Z5466,Z1826,Z1826⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7195,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3876,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5076 u20 20) u84 84) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2052,Z5800,Z2052,Z2052⟩,⟨(R u62 Z2781 62),Z7835,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4204,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,Z5200,Z1358,Z1358⟩,⟨Z2236,Z6786,Z2236,Z2236⟩,(R u121 Z2956 121)⟩,⟨⟨Z635,Z4640,Z635,Z635⟩,⟨(R u1 Z1663 1),(R Z5361 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2396,Z6926,Z2396,Z2396⟩,Z3385⟩,⟨⟨(R u65 Z840 65),(R (R Z4841 u76 76) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,(R Z5591 u100 100),Z1885,Z1885⟩,⟨(R (R u114 Z2608 114) u122 122),Z7278,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 Z910 114),(R Z4887 u76 76),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R Z1945 u46 46),(R Z5669 u100 100),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2651,Z7507,Z2651,Z2651⟩⟩,⟨⟨Z264,(R Z4016 u76 76),Z264,Z264⟩,⟨(R u71 Z1171 71),(R (R Z5112 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),Z6321,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z2851 u63 63)⟩,⟨⟨(R Z489 u76 76),(R Z4322 u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 (R Z1416 u20 20) 28),Z5242,(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2258,Z6857,Z2258,Z2258⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z691,(R (R (R Z4757 u20 20) u76 76) u84 84),Z691,Z691⟩,⟨(R u114 Z1746 114),Z5395,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u127 Z2446 127),Z7029,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,Z4939,Z1028,Z1028⟩,⟨Z1976,(R Z5691 u100 100),Z1976,Z1976⟩,⟨Z2674,Z7662,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z317 7),Z4084,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1232 u72 72),(R (R (R Z5134 u20 20) u84 84) u100 100),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2180,Z6691,Z2180,Z2180⟩,Z2878⟩,⟨⟨(R Z543 u76 76),Z4432,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u62 Z1504 62),Z5290,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2308,Z6885,Z2308,Z2308⟩,(R u62 Z3181 62)⟩,⟨⟨(R u7 Z723 7),(R Z4786 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1813 u100 100),(R Z5446 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2493,Z7076,Z2493,Z2493⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3840,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R (R (R Z5061 u20 20) u84 84) u100 100),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z5748,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2757,Z7799,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4160 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,(R (R Z5176 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2219,Z6733,Z2219,Z2219⟩,Z2920⟩,⟨⟨(R u28 Z565 28),Z4528,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1606,Z5342,Z1606,Z1606⟩,⟨(R Z2346 u125 125),Z6902,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3326⟩,⟨⟨Z787,(R Z4810 u76 76),Z787,Z787⟩,⟨Z1830,Z5483,Z1830,Z1830⟩,⟨(R u121 Z2550 121),Z7199,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3644⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3914,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1128 u94 94),(R (R Z5080 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2059,Z5832,Z2059,Z2059⟩,⟨(R u126 Z2800 126),Z7848,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z440,Z4220,Z440,Z440⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5210 u100 100),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2242,Z6795,Z2242,Z2242⟩,(R u121 Z2963 121)⟩,⟨⟨Z647,Z4712,Z647,Z647⟩,⟨(R u65 Z1689 65),Z5369,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2408,Z6939,Z2408,Z2408⟩,Z3412⟩,⟨⟨(R u65 Z849 65),(R (R Z4846 u76 76) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,Z5608,Z1903,Z1903⟩,⟨Z2613,Z7288,Z2613,Z2613⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R (R Z4905 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1952,(R Z5675 u100 100),Z1952,Z1952⟩,⟨Z2657,Z7539,Z2657,Z2657⟩⟩,⟨⟨Z292,(R Z4030 u76 76),Z292,Z292⟩,⟨Z1198,(R (R Z5118 u20 20) u84 84),Z1198,Z1198⟩,⟨Z2131,Z6383,Z2131,Z2131⟩,Z2855⟩,⟨⟨Z493,Z4336,Z493,Z493⟩,⟨Z1450,(R Z5256 u100 100),Z1450,Z1450⟩,⟨Z2262,Z6864,Z2262,Z2262⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4761 u20 20) u76 76) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u114 Z1758 114),Z5412,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2463,Z7049,Z2463,Z2463⟩,Z3498⟩⟩,⟨⟨⟨Z35,Z3822,Z35,Z35⟩,⟨Z1046,Z4975,Z1046,Z1046⟩,⟨(R u7 Z1986 7),(R Z5702 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u114 Z2693 114),Z7669,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u71 Z327 71),Z4108,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),(R (R Z5144 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2187 u122 122),Z6715,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z2890⟩,⟨⟨(R u28 Z549 28),(R Z4472 u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1513 62),Z5308,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2319 u46 46),Z6889,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z740 71),(R Z4790 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1817,(R Z5452 u100 100),Z1817,Z1817⟩,⟨(R Z2504 u128 128),Z7147,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R (R Z5066 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z5757,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2766 u125 125),Z7808,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4176 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5188 u20 20) u84 84),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2224,Z6756,Z2224,Z2224⟩,(R Z2928 u128 128)⟩,⟨⟨Z609,Z4560,Z609,Z609⟩,⟨Z1620,Z5349,Z1620,Z1620⟩,⟨(R u126 Z2382 126),Z6909,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3351⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R (R Z4826 u76 76) u100 100),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1834,(R Z5509 u100 100),Z1834,Z1834⟩,⟨(R u114 Z2590 114),Z7227,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3651⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z3976 u76 76),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1137 7),(R (R Z5085 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2080 u72 72),Z5850,(R Z2080 u72 72),(R Z2080 u72 72)⟩,(R u126 (R u114 Z2809 114) 126)⟩,⟨⟨Z456,Z4244,Z456,Z456⟩,⟨(R Z1393 u95 95),Z5215,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2246,Z6810,Z2246,Z2246⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z652,(R Z4735 u76 76),Z652,Z652⟩,⟨(R u65 Z1698 65),Z5374,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2427 u63 63),Z6955,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3427⟩,⟨⟨(R u65 Z856 65),(R Z4857 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,Z5636,Z1914,Z1914⟩,⟨Z2621,Z7300,Z2621,Z2621⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R (R Z4917 u20 20) u84 84),Z958,Z958⟩,⟨Z1962,(R Z5680 u100 100),Z1962,Z1962⟩,⟨Z2661,Z7608,Z2661,Z2661⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4052 u20 20) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1207 u20 20),(R (R Z5123 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2163,Z6515,Z2163,Z2163⟩,(R u127 Z2860 127)⟩,⟨⟨Z515,Z4364,Z515,Z515⟩,⟨Z1469,Z5264,Z1469,Z1469⟩,⟨Z2280,Z6870,Z2280,Z2280⟩,Z3105⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,Z5434,Z1787,Z1787⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7059 u95 95),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1062,(R Z4994 u100 100),Z1062,Z1062⟩,⟨(R u7 Z1993 7),Z5715,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2719,Z7683,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4128 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),(R (R Z5150 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z6720,Z2198,Z2198⟩,(R Z2902 u64 64)⟩,⟨⟨(R u28 Z554 28),(R Z4484 u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u62 Z1519 62),Z5316,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2328,Z6894,Z2328,Z2328⟩,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩,⟨⟨Z758,(R Z4797 u76 76),Z758,Z758⟩,⟨Z1822,Z5459,Z1822,Z1822⟩,⟨(R u57 Z2518 57),Z7168,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1106,(R (R Z5071 u20 20) u84 84),Z1106,Z1106⟩,⟨Z2041,Z5766,Z2041,Z2041⟩,⟨(R Z2771 u125 125),Z7823,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4184 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5195,Z1341,Z1341⟩,⟨Z2230,Z6761,Z2230,Z2230⟩,(R u57 Z2943 57)⟩,⟨⟨Z628,Z4594,Z628,Z628⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z5355 u100 100),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u126 Z2390 126),Z6919,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3359⟩,⟨⟨Z811,(R Z4836 u76 76),Z811,Z811⟩,⟨Z1838,Z5562,Z1838,Z1838⟩,⟨(R u114 Z2599 114),Z7266,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3988 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5095 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z6053,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u114 Z2816 114) 126)⟩,⟨⟨Z473,Z4264,Z473,Z473⟩,⟨(R u28 Z1400 28),(R Z5223 u100 100),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2250,Z6818,Z2250,Z2250⟩,(R u57 Z3022 57)⟩,⟨⟨Z657,(R Z4747 u76 76),Z657,Z657⟩,⟨(R u65 Z1704 65),Z5380,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2431,Z6977,Z2431,Z2431⟩,Z3443⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z4864 u76 76),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1922,(R Z5658 u100 100),Z1922,Z1922⟩,⟨Z2635,Z7329,Z2635,Z2635⟩,Z3712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25663 ok25663)
