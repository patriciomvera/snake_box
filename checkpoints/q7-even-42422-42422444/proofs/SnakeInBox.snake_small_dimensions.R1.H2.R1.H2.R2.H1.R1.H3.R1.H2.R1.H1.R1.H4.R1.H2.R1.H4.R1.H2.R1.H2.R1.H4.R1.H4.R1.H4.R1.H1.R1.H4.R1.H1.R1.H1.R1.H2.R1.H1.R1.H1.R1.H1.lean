import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s39948 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 81370839957524) (lf 90117)) (node (lf 15235063971) (lf 981894680130830408) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 136352864600136) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 1130514567882424352) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10268844169) (lf 3252619) (lf 122052099489814) (lf 10268844169)) (node (lf 90068884532267570048622602) (lf 128653330300956) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99739700883462732043010058) (lf 8486529204579442917448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411994799) (lf 1103503966845255736) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403094675) (lf 12483387450) (lf 8191237164420267802660) (lf 10403094675)) (node (lf 1450033) (lf 9150620983040286703660) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1053967665586847844) (lf 14295916691) (lf 14295916691)) (node (lf 136905708437688) (lf 5903651732698609958920) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 981886983751221386) (lf 119856096591962) (lf 909828285704781880) (lf 981886983751221386)) (node (lf 1107989974220161190) (lf 123157516910646) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305051) (lf 137998641578004) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 5903624713299868942348) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1138823) (lf 3424597) (lf 828743702276407316) (lf 1138823)) (node (lf 125906229436579) (lf 1117009266021957716) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 128657088397396) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 134701181108260) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000834017453136398098442) (lf 9060728843) (lf 765696603746287642) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 9150395803058917769260) (lf 1417261) (lf 1417261)) (node (lf 1495237412451287052) (lf 8412724216084984234060) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974899) (lf 1130525565414785092) (lf 974899) (lf 974899))) (node (node (lf 117110136283283) (lf 14630871130) (lf 828753596807315494) (lf 117110136283283)) (node (lf 3959857203) (lf 117659824472116) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269653364884) (lf 134699301388296) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1126034063100707004) (lf 738665111585325064) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 121506572230797) (lf 819740904289386524) (lf 104460584681534) (lf 121506572230797)) (node (lf 1116994424628740248) (lf 8634112154473037873206) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 69825364451407) (lf 1103503964429336596) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 765688905285681164) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 1071938082557329428) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 123155503890528) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8412670172896167501956) (lf 14630764634) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407411765419) (lf 1130534359494672422) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253959) (lf 136349643530360) (lf 999883786651680794) (lf 253959)) (node (lf 103915728511117) (lf 128654404042796) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 9150593983432754987092) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056371) (lf 138002266128458) (lf 2056371) (lf 2056371))) (node (node (lf 7822230220957885309060) (lf 1138814) (lf 999890383721447462) (lf 7822230220957885309060)) (node (lf 31339638464533) (lf 8412634130898297126964) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348821) (lf 134699301928968) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 792708305905909768) (lf 3195139) (lf 3195139))) (node (node (lf 4228128799) (lf 1080958478770372652) (lf 1071978764487606342) (lf 4228128799)) (node (lf 9224227824150620029098) (lf 131953878499386) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6913040483) (lf 16844898326) (lf 6913040483) (lf 6913040483)) (node (lf 3260721) (lf 7453223273088327909388) (lf 3260721) (lf 3260721)))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 91265370996758) (lf 7231862348606289805445)) (node (lf 12416589989) (lf 7822230220953321111580) (lf 12416589989) (lf 12416589989)) (node (lf 57729259986953) (lf 136355146301546) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906480301) (lf 138000521019440) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473609) (lf 963864887317676076) (lf 1071944679627096096) (lf 3288473609)) (node (lf 4228243499) (lf 8412679162496524402732) (lf 4228243499) (lf 4228243499)) (node (lf 16175079569) (lf 8634112174264247173210) (lf 16175079569) (lf 16175079569)) (node (lf 7986798679) (lf 630578720528236552) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 1026937272333533268) (lf 882802289893998640) (lf 1269787)) (node (lf 1499191) (lf 1026919679543509044) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 1103475376589717516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 882780299661443080) (lf 3178765) (lf 3178765))) (node (node (lf 88521223381137) (lf 102264782962746) (lf 88521223381137) (lf 88521223381137)) (node (lf 11732412989545260630046) (lf 9150611983537613340730) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1603338648727339076) (lf 1130511268944838682) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3440955) (lf 855760901994168332) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155659) (lf 3457353) (lf 6789122476433113088020) (lf 155659)) (node (lf 8338730055520019054755) (lf 1053952274168889416) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1017928978064244931) (lf 119860458373196) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 135255904018658) (lf 137999447556128) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 221195) (lf 3473785) (lf 122052099637270) (lf 221195)) (node (lf 129204361732267) (lf 8043681221830785957916) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206375243971) (lf 1026930674659786824) (lf 129206375243971) (lf 129206375243971)) (node (lf 131957436268718) (lf 1130511271360757822) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 14161240211) (lf 981886982677020730) (lf 90166933372964) (lf 14161240211)) (node (lf 11216124826914795126800) (lf 1053936879261270060) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569923) (lf 8855491124144743727206) (lf 14698569923) (lf 14698569923)) (node (lf 2056427) (lf 693629115311538184) (lf 2056427) (lf 2056427))) (node (node (lf 15944730714125) (lf 1117015862219309152) (lf 1071957873766629432) (lf 15944730714125)) (node (lf 1405189058262908980) (lf 131953610063926) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 15101305045) (lf 1103473178103300116) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 6493920523659648335884) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204363) (lf 3424599) (lf 882786895523250196) (lf 1204363)) (node (lf 12148056197) (lf 1035945572240769110) (lf 12148056197) (lf 12148056197)) (node (lf 125908377215173) (lf 119861129461846) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282160193960349040712) (lf 1130500274633703462) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112710479126669) (lf 100065759780918) (lf 828746999737548826) (lf 112710479126669)) (node (lf 26941055082509) (lf 7896044227642150830124) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480331) (lf 8486529206778466173004) (lf 15906480331) (lf 15906480331)) (node (lf 1666396739890462770) (lf 138002265882694) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516071190661) (lf 15436177510) (lf 855775193363628070) (lf 99516071190661)) (node (lf 12282405043) (lf 126455917625396) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 1103473177297993736) (lf 1761367) (lf 1761367)) (node (lf 8523735103) (lf 747672309632122888) (lf 8523735103) (lf 8523735103))) (node (node (lf 103914654638221) (lf 954848893110747164) (lf 107758045675588) (lf 103914654638221)) (node (lf 1414164371814629418) (lf 1053942376819408950) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123160269373654) (lf 1103512760522489876) (lf 123160269373654) (lf 123160269373654)) (node (lf 3309863) (lf 6272586616372495335436) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3342687) (lf 84667093172246) (lf 4630683653)) (node (lf 12282355879) (lf 125354527146084) (lf 12282355879) (lf 12282355879)) (node (lf 56630687899719) (lf 131956428636256) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224444023324234301610) (lf 1130507971483648042) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81605370723245044590002182) (lf 954848891969896476) (lf 747685504979615776) (lf 81605370723245044590002182)) (node (lf 6936768500368374268044) (lf 7527172396562072010796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 9150621005030519259220) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 138004682096728) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256777044239291965446) (lf 1026930675263766600) (lf 828755795830571050) (lf 10256777044239291965446)) (node (lf 1387139475112755220) (lf 8265096207105371308084) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 66526963769431) (lf 137997836943368) (lf 66526963769431) (lf 66526963769431)) (node (lf 3285391) (lf 7010591485112017682440) (lf 3285391) (lf 3285391))) (node (node (lf 6375596059) (lf 12080840756) (lf 122052770775128) (lf 6375596059)) (node (lf 9224227823600260169882) (lf 8265042167208377647162) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15772459235) (lf 134705073340438) (lf 15772459235) (lf 15772459235)) (node (lf 3424565) (lf 747674508655378444) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3441003) (lf 909820588183601174) (lf 319495)) (node (lf 828759099600830600) (lf 100066027552796) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57730333745161) (lf 16644030584) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826572574827) (lf 1103503966308384816) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11879456909) (lf 1116987274916986924) (lf 7453232293481722200100) (lf 11879456909)) (node (lf 7449600047) (lf 963864886713696300) (lf 7449600047) (lf 7449600047)) (node (lf 131956429389968) (lf 1053962168028708954) (lf 131956429389968) (lf 131956429389968)) (node (lf 16712130743) (lf 7231790284410349322248) (lf 16712130743) (lf 16712130743))) (node (node (lf 85231410240267290920763402) (lf 1008923973335646294) (lf 909823887658270768) (lf 85231410240267290920763402)) (node (lf 65424767508503) (lf 1080962875072053300) (lf 65424767508503) (lf 65424767508503)) (node (lf 1558295504352788506) (lf 1103483073171226636) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162383) (lf 999873890375745544) (lf 3162383) (lf 3162383))) (node (node (lf 88521156264080) (lf 14362542166) (lf 88521156264080) (lf 88521156264080)) (node (lf 105015911309487) (lf 1053944575842664506) (lf 105015911309487) (lf 105015911309487)) (node (lf 125909316706469) (lf 1130525562596212762) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162431) (lf 8191237151226128269324) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548883) (lf 3375437) (lf 738671707447132180) (lf 548883)) (node (lf 55528894341157) (lf 954875281389813836) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 131955086458956) (lf 55531042054213) (lf 55531042054213)) (node (lf 135255904018598) (lf 1130496975964553252) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 1269899) (lf 3219847) (lf 6789122479731647971354) (lf 1269899)) (node (lf 129204361715875) (lf 1026906485403975708) (lf 129204361715875) (lf 129204361715875)) (node (lf 1053954476615417994) (lf 1080973870188331080) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856913457) (lf 138001460691006) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182836931262867980292) (lf 1116994971498381370) (lf 7453250308979743342630) (lf 10182836931262867980292)) (node (lf 16174686383) (lf 8264961099116549947444) (lf 16174686383) (lf 16174686383)) (node (lf 1531272257522516036) (lf 1117019159881777254) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056413) (lf 720650711867850760) (lf 2056413) (lf 2056413))) (node (node (lf 1279038238836817932) (lf 1080990363466727526) (lf 882809987549134910) (lf 1279038238836817932)) (node (lf 136901614297269) (lf 8265042165009354391606) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832803997) (lf 1130500273425743892) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 666609715362562060) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3227993) (lf 909808493555925012) (lf 1597587)) (node (lf 125905692565637) (lf 1008926173499752538) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289221) (lf 128657222615126) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 1130511269750145062) (lf 1925227) (lf 1925227))) (node (node (lf 7526974222789667537028) (lf 109961364430920) (lf 882790194058133530) (lf 7526974222789667537028)) (node (lf 103915728511147) (lf 109962706092076) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 9150621000632472748108) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 138003608223814) (lf 2007251) (lf 2007251))) (node (node (lf 117108525670533) (lf 16107044875) (lf 8781505954281794551846) (lf 117108525670533)) (node (lf 12550856883) (lf 12080627764) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 1130504670667014152) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040505) (lf 8781397851398063046664) (lf 1040505) (lf 1040505))) (node (node (lf 6936696433977169445004) (lf 1035913686403563548) (lf 1071964470836396100) (lf 6936696433977169445004)) (node (lf 105016045559979) (lf 112162668904506) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967062742) (lf 137999715434518) (lf 14967062742) (lf 14967062742)) (node (lf 3244331) (lf 6272613637970259607564) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3424613) (lf 999887084514967574) (lf 11074084997)) (node (lf 127005875364007) (lf 1117021360649863274) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768226848774) (lf 131956697071716) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906726117) (lf 138000118513706) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433739) (lf 1116978478555529244) (lf 828750298272432160) (lf 1433739)) (node (lf 8707709974640019669132) (lf 8265060173910305767468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101173961) (lf 1117009264277127252) (lf 15101173961) (lf 15101173961)) (node (lf 2007221) (lf 138004682096744) (lf 2007221) (lf 2007221))) (node (node (lf 101715094446217) (lf 1026932874287022156) (lf 855777393594843178) (lf 101715094446217)) (node (lf 103916265447573) (lf 9150566944242804670516) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426865737) (lf 134699569823756) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 828737104132898824) (lf 3449251) (lf 3449251))) (node (node (lf 1318945) (lf 1116991673835913268) (lf 1318945) (lf 1318945)) (node (lf 12685058221) (lf 8412670162993851039802) (lf 12685058221) (lf 12685058221)) (node (lf 15504007363) (lf 1130491477735243802) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 765688908372852748) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3162479) (lf 101160975794198) (lf 1122313)) (node (lf 101166882275464) (lf 8633913981795782049820) (lf 101166882275464) (lf 101166882275464)) (node (lf 13490487432) (lf 8265096218100487585864) (lf 13490487432) (lf 13490487432)) (node (lf 69826438324327) (lf 1130534360165761072) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187977) (lf 1116991672695062580) (lf 7453250307880231714852) (lf 1187977)) (node (lf 16040468655) (lf 981879285223211052) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 8634103170363527299168) (lf 6107603027) (lf 6107603027)) (node (lf 1117028512710705334) (lf 666607518621007880) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 102814874558611) (lf 1117010364392734806) (lf 8191210153817619808312) (lf 102814874558611)) (node (lf 105015777091751) (lf 8633913996089433210934) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 134699570216972) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 909801898499457032) (lf 3293455) (lf 3293455))) (node (node (lf 123156108083344) (lf 15436284006) (lf 123156108083344) (lf 123156108083344)) (node (lf 12819284142) (lf 116561655005256) (lf 12819284142) (lf 12819284142)) (node (lf 1099004218327990436) (lf 1130493677161185312) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3309887) (lf 76972793839628) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 747678907909849108) (lf 1138821)) (node (lf 12148056227) (lf 963886878691082324) (lf 12148056227) (lf 12148056227)) (node (lf 97926681115941660810297348) (lf 119860995244116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273498697) (lf 1130507971080994852) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 42334217805837) (lf 10201653259) (lf 738675007189975066) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 1116978477951549468) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 954875279644983372) (lf 1679437) (lf 1679437)) (node (lf 16175194289) (lf 1130534361105285182) (lf 16175194289) (lf 16175194289))) (node (node (lf 99516071190675) (lf 13422911560) (lf 7010591501604692099110) (lf 99516071190675)) (node (lf 16174686353) (lf 9150422829054728552500) (lf 16174686353) (lf 16174686353)) (node (lf 121510330785941) (lf 1117024657439916144) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007229) (lf 6272631650169745866760) (lf 2007229) (lf 2007229))) (node (node (lf 103914654638235) (lf 1117021359777448042) (lf 1071961172301365310) (lf 103914654638235)) (node (lf 12416622745) (lf 8265105215404137693238) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034775) (lf 1103489670777962516) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 666609717644263436) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 3391835) (lf 909808494495481876) (lf 872488965)) (node (lf 30239724199971) (lf 119856969007194) (lf 30239724199971) (lf 30239724199971)) (node (lf 7822338331541218279556) (lf 123159932829786) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630361895557480490) (lf 137999850078246) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 253969) (lf 123155503964256) (lf 909811793030365210) (lf 253969)) (node (lf 103915460059277) (lf 119858310889516) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758931085) (lf 8265105231896812109908) (lf 13758931085) (lf 13758931085)) (node (lf 2023635) (lf 134703731114058) (lf 2023635) (lf 2023635))) (node (node (lf 7822122132367603810436) (lf 16643981323) (lf 999890383050162214) (lf 7822122132367603810436)) (node (lf 12550824083) (lf 9150485879449511854132) (lf 12550824083) (lf 12550824083)) (node (lf 135254830145746) (lf 1130511267736879112) (lf 135254830145746) (lf 135254830145746)) (node (lf 991329) (lf 765686709349597192) (lf 991329) (lf 991329))) (node (node (lf 8117414155484147122316) (lf 900814493675225132) (lf 122052099637318) (lf 8117414155484147122316)) (node (lf 103916399583387) (lf 123157785346106) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321377) (lf 134702522892310) (lf 15101321377) (lf 15101321377)) (node (lf 3522861) (lf 7453205258689818394636) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221601413) (lf 3359079) (lf 90165859352598) (lf 13221601413)) (node (lf 11208532105) (lf 7379472334386467536924) (lf 11208532105) (lf 11208532105)) (node (lf 57729259987013) (lf 131956831289446) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175177933) (lf 1130534359763107882) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140957193) (lf 837764098019508268) (lf 87966836375584) (lf 1140957193)) (node (lf 3288719399) (lf 918828890439909420) (lf 3288719399) (lf 3288719399)) (node (lf 16174915729) (lf 9150611998930776129622) (lf 16174915729) (lf 16174915729)) (node (lf 8121147447) (lf 6493884492663606050824) (lf 8121147447) (lf 8121147447))) (node (node (lf 101165808427156) (lf 963886877818667092) (lf 93465468256298) (lf 101165808427156)) (node (lf 9002857885867424759956) (lf 9150593965840568942644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691900403601495457864) (lf 1103472078054785036) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3227913) (lf 855758700689211400) (lf 3227913) (lf 3227913))) (node (node (lf 10625756950164884652048) (lf 12483493946) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1564735) (lf 8634058113476532584506) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 1130500273828397082) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277113) (lf 828739304229896204) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1188989884648439812) (lf 3359091) (lf 104460584468502) (lf 1188989884648439812)) (node (lf 32438613270563) (lf 117658213859356) (lf 32438613270563) (lf 32438613270563)) (node (lf 58829979623499) (lf 8265105225299742343240) (lf 58829979623499) (lf 58829979623499)) (node (lf 110621361578709332299202606) (lf 1130511270958104632) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1204243) (lf 12214255627) (lf 7453277329477995986980) (lf 1204243)) (node (lf 12819226791) (lf 9150611975841031946284) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 8634112179761805312100) (lf 6107586579) (lf 6107586579)) (node (lf 8120901689) (lf 909801896485765128) (lf 8120901689) (lf 8120901689))) (node (node (lf 837755303000948874) (lf 1035947770391609434) (lf 8781532985775163473976) (lf 837755303000948874)) (node (lf 9076653869361651925158) (lf 112162400469046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 137998105247756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162391) (lf 999873891047030792) (lf 3162391) (lf 3162391))) (node (node (lf 2886000675) (lf 1245310) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 125357748158536) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 1130504672277626912) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195205) (lf 76972793987084) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 6789095454835348815892) (lf 155653)) (node (lf 11476983971) (lf 1008916277895102536) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 13422805064) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798886) (lf 134700912541728) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13490135177) (lf 3375481) (lf 6979895318) (lf 13490135177)) (node (lf 90068884532266470469812234) (lf 131951865233436) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99740291179273090748661770) (lf 8634103157169387765832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436268774) (lf 1130525564609478712) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12013707411) (lf 954865384644313146) (lf 909817289648947236) (lf 12013707411)) (node (lf 62125695672337) (lf 1035922480751755308) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698602707) (lf 9150666049822886068324) (lf 14698602707) (lf 14698602707)) (node (lf 136905708437688) (lf 6493947543058389352456) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1286173) (lf 1026943867054456843) (lf 909828286778523704) (lf 1286173)) (node (lf 1515577) (lf 125356540198966) (lf 1515577) (lf 1515577)) (node (lf 14832853205) (lf 1130488178797658132) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 6051198665889813790732) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204359) (lf 3473749) (lf 7231979442191768993812) (lf 1204359)) (node (lf 12148121765) (lf 116558434123860) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182403) (lf 131955623329876) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454227529) (lf 137999715991588) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81000834017453136196747268) (lf 85772108619804) (lf 765696604954247194) (lf 81000834017453136196747268)) (node (lf 26941055131685) (lf 100067101294636) (lf 26941055131685) (lf 26941055131685)) (node (lf 182524098150412) (lf 8634085144969901506636) (lf 182524098150412) (lf 182524098150412)) (node (lf 811091) (lf 134703328591940) (lf 811091) (lf 811091))) (node (node (lf 86321931657349) (lf 15033491552) (lf 8191183122324250886182) (lf 86321931657349)) (node (lf 3557187619) (lf 119858847760436) (lf 3557187619) (lf 3557187619)) (node (lf 1098995421161226388) (lf 137997836271624) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800671) (lf 738665112659066888) (lf 8523800671) (lf 8523800671))) (node (node (lf 88521223348365) (lf 837755302798901276) (lf 1071961172301512766) (lf 88521223348365)) (node (lf 1531963) (lf 8855473083357955145782) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 1130525562193559572) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211559) (lf 792710503452557324) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3211615) (lf 999880488116797460) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1035953268822163556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47833655337027) (lf 125359358771296) (lf 47833655337027) (lf 47833655337027)) (node (lf 129207851638955) (lf 1103478677137915946) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385055) (lf 10201653374) (lf 738678305724858400) (lf 385055)) (node (lf 130304007577741) (lf 131952938975276) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 8486529211176512684116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859795) (lf 1130534361910591562) (lf 1859795) (lf 1859795))) (node (node (lf 10256632915856606773254) (lf 918844284206678088) (lf 8781650069469870669862) (lf 10256632915856606773254)) (node (lf 1387139475112869924) (lf 8486421107193269551156) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48934106603593) (lf 137997836812296) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 7453277314084833198088) (lf 3227907) (lf 3227907))) (node (node (lf 6375612447) (lf 1116987275789402156) (lf 130849266532422) (lf 6375612447)) (node (lf 9224227824150620029082) (lf 136351925076026) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181475939) (lf 138002265882646) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 738667310608580620) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3342697) (lf 999890383049900054) (lf 1105927)) (node (lf 11879620745) (lf 8412526031313100505116) (lf 11879620745) (lf 11879620745)) (node (lf 57730333745221) (lf 15704506474) (lf 57730333745221) (lf 57730333745221)) (node (lf 8855504637150434525356) (lf 1130514568956166192) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288604689) (lf 1035922481355735084) (lf 999887085186564128) (lf 3288604689)) (node (lf 7449468971) (lf 8486466138791496826924) (lf 7449468971) (lf 7449468971)) (node (lf 131956429390024) (lf 8855473103149164445786) (lf 131956429390024) (lf 131956429390024)) (node (lf 7986667575) (lf 630578721601978376) (lf 7986667575) (lf 7986667575))) (node (node (lf 50029725442067) (lf 1117009264881107028) (lf 96762929397808) (lf 50029725442067)) (node (lf 34638441930791) (lf 9150620987438333214772) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558297154224275530) (lf 1130496974353940492) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195149) (lf 882780300735184904) (lf 3195149) (lf 3195149))) (node (node (lf 123705863938201) (lf 13423018056) (lf 123705863938201) (lf 123705863938201)) (node (lf 11732696719070832476190) (lf 8634112156672061128762) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1603338648727339044) (lf 137999044624410) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3473723) (lf 882782497476739084) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286731) (lf 3490121) (lf 720657308937617428) (lf 286731)) (node (lf 1351717) (lf 1080973871933161544) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 123158993305676) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 1130534359092019232) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 352267) (lf 3506553) (lf 6980042774) (lf 352267)) (node (lf 102815948431523) (lf 9150539909450900865052) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314784459) (lf 8855473093253559795784) (lf 129207314784459) (lf 129207314784459)) (node (lf 131957436235950) (lf 138001460543550) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 945853788618653843) (lf 1008908577555300363) (lf 909817290588504100) (lf 945853788618653843)) (node (lf 1369155862660497424) (lf 1080958477025542188) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14698569875) (lf 9150639029324633423974) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 693629116385280008) (lf 2056411) (lf 2056411))) (node (node (lf 18143888187405) (lf 123154363039840) (lf 1071957873766760504) (lf 18143888187405)) (node (lf 171531867463734) (lf 136351656640566) (lf 171531867463734) (lf 171531867463734)) (node (lf 15101305037) (lf 1130494775867523092) (lf 15101305037) (lf 15101305037)) (node (lf 3277083) (lf 6789068428839538032652) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335435) (lf 3490135) (lf 882786896731209748) (lf 1335435)) (node (lf 15369412773) (lf 1053959970750283862) (lf 15369412773) (lf 15369412773)) (node (lf 117111478853765) (lf 123159664394326) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196222757368004680) (lf 1103483074916057126) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 95118293049477) (lf 102264783036474) (lf 855768597501820954) (lf 95118293049477)) (node (lf 1351104630041640972) (lf 8043618180232095678508) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13758980237) (lf 8634103159368411021388) (lf 13758980237) (lf 13758980237)) (node (lf 2023669) (lf 16442392646) (lf 2023669) (lf 2023669))) (node (node (lf 117108257235077) (lf 15704612970) (lf 855775194571587622) (lf 117108257235077)) (node (lf 12550840499) (lf 128654940913716) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 1130496974085505032) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523604031) (lf 7453232278088559411208) (lf 8523604031) (lf 8523604031))) (node (node (lf 121506840682637) (lf 963856092365504540) (lf 107759119417412) (lf 121506840682637)) (node (lf 1414164371814629402) (lf 1080963974583681078) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269373654) (lf 1130534358286712852) (lf 123160269373654) (lf 123160269373654)) (node (lf 3326247) (lf 6789095450437302304780) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 84668301131798) (lf 4630814725)) (node (lf 15503581351) (lf 1053968766843306086) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 136354475212896) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224435015574619766954) (lf 1130511270018580522) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1187979) (lf 963856091224653852) (lf 6494019613846566944800) (lf 1187979)) (node (lf 8707709976289488486564) (lf 8412616112101741101100) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989319) (lf 9150639019429028773972) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 134705073422430) (lf 2040053) (lf 2040053))) (node (node (lf 84023517546408279781031942) (lf 1035937874518523976) (lf 828755796904312874) (lf 84023517546408279781031942)) (node (lf 103915996995749) (lf 8412670159695316156468) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526426882121) (lf 1130534357481406472) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293443) (lf 7231952413996934955016) (lf 3293443) (lf 3293443))) (node (node (lf 4228112407) (lf 900818891721736244) (lf 130849266532440) (lf 4228112407)) (node (lf 12685107381) (lf 900822188511789114) (lf 12685107381) (lf 12685107381)) (node (lf 15369789635) (lf 138003608223766) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 747674509863337996) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 3457387) (lf 96761721258006) (lf 581639)) (node (lf 101166882275492) (lf 102265050841116) (lf 101166882275492) (lf 101166882275492)) (node (lf 12101532535098123534404) (lf 8486421118188385828936) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129856929871) (lf 1130525564072607792) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187981) (lf 12080701492) (lf 747687704002871332) (lf 1187981)) (node (lf 11879702699) (lf 8412697176895033917484) (lf 11879702699) (lf 11879702699)) (node (lf 131956429357200) (lf 1080983765792981082) (lf 131956429357200) (lf 131956429357200)) (node (lf 16577781975) (lf 666607516339306504) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590831888008332066826) (lf 1008923973604081750) (lf 96764003287088) (lf 85232590831888008332066826)) (node (lf 30239992635415) (lf 1116991672091082804) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350219) (lf 1130504670935449612) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211535) (lf 74773770584072) (lf 3211535) (lf 3211535))) (node (node (lf 1008894837687255184) (lf 14630977626) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 105015844192430) (lf 1080966173606936634) (lf 105015844192430) (lf 105015844192430)) (node (lf 130307497435301) (lf 137999044902938) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211583) (lf 8781532961585907662860) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548899) (lf 3391821) (lf 738671708655091732) (lf 548899)) (node (lf 10773132750418740527108) (lf 963882480644571212) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042086981) (lf 136353133035596) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846502) (lf 1103478676735262756) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1400971) (lf 3416479) (lf 720660607472500762) (lf 1400971)) (node (lf 129205167055019) (lf 9150620974244193681436) (lf 129205167055019) (lf 129205167055019)) (node (lf 1053962173263995018) (lf 1117002667207360584) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 7584210993) (lf 1103503967247908926) (lf 7584210993) (lf 7584210993))) (node (node (lf 10182981046450943836164) (lf 102263642112058) (lf 765703202024013862) (lf 10182981046450943836164)) (node (lf 11879686289) (lf 9150404814656219037748) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522515988) (lf 9150666053121420951658) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056381) (lf 720650713075810312) (lf 2056381) (lf 2056381))) (node (node (lf 1279039888305586188) (lf 1117019160485757030) (lf 104459510792254) (lf 1279039888305586188)) (node (lf 12416639129) (lf 9150485880549023481910) (lf 12416639129) (lf 12416639129)) (node (lf 14832738461) (lf 1130504671472320532) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 7453151215494289850380) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597603) (lf 3277145) (lf 81369766608916) (lf 1597603)) (node (lf 125906229436549) (lf 1035947771264024666) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311429) (lf 131955757547606) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 137999849930790) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046280383705464964) (lf 112160387686476) (lf 909811792090808346) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 112161729380396) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 9150639015030982262860) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007219) (lf 16442523718) (lf 2007219) (lf 2007219))) (node (node (lf 117110136348821) (lf 16107266160) (lf 882796791127900198) (lf 117110136348821)) (node (lf 12282388643) (lf 7527172400960118521908) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 1103486371437723656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040497) (lf 6494019600652427411464) (lf 1040497) (lf 1040497))) (node (node (lf 8117288054694580748428) (lf 1116978479696379932) (lf 1071964470836527172) (lf 8117288054694580748428)) (node (lf 105016045559963) (lf 116560715481146) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 137999849668630) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 6789122472035066576908) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221568645) (lf 3457381) (lf 747687700647411734) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 128653062029418) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 136354743648356) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726093) (lf 1130525563669954602) (lf 15906726093) (lf 15906726093))) (node (node (lf 1433735) (lf 1116978478823964700) (lf 828750299346173984) (lf 1433735)) (node (lf 8707709976289488437388) (lf 8412634126500250615852) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174915785) (lf 9150566962934502342742) (lf 16174915785) (lf 16174915785)) (node (lf 8523817079) (lf 5460866824533992112136) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715631349897) (lf 1035940073541779532) (lf 882798991359115306) (lf 101715631349897)) (node (lf 101716973625493) (lf 981883683269722164) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769417) (lf 137998104707084) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 8191183105831576469512) (lf 3383707) (lf 3383707))) (node (node (lf 53328528793629) (lf 98966248079412) (lf 53328528793629) (lf 53328528793629)) (node (lf 12685058205) (lf 9150539925943575281722) (lf 12685058205) (lf 12685058205)) (node (lf 15504007331) (lf 1130493676758532122) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 792710504929165324) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188959098322862084) (lf 3285391) (lf 104458302767126) (lf 1188959098322862084)) (node (lf 101166882259080) (lf 109961632350236) (lf 101166882259080) (lf 101166882259080)) (node (lf 1663051) (lf 9150539933640156676168) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 1103486374658949176) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11879587985) (lf 1116991672963498036) (lf 765702102512386084) (lf 11879587985)) (node (lf 11745452199) (lf 8412724198492798189612) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 9150612004428334268512) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 792708304429301768) (lf 2039929) (lf 2039929))) (node (node (lf 120407060603027) (lf 1117010364661170262) (lf 855785091249979448) (lf 120407060603027)) (node (lf 105015642841255) (lf 9150422830154240180278) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 137998105100300) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 999873890375893000) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 15704719466) (lf 1335331) (lf 1335331)) (node (lf 105015844192430) (lf 117661166649416) (lf 105015844192430) (lf 105015844192430)) (node (lf 9003074083391570215076) (lf 1130494776672829472) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3350935) (lf 909804096448970764) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3539277) (lf 765693306419363860) (lf 1204357)) (node (lf 15369281699) (lf 1008922874964869204) (lf 15369281699) (lf 15369281699)) (node (lf 117111478853827) (lf 123159530176596) (lf 117111478853827) (lf 117111478853827)) (node (lf 66528037642343) (lf 1130514568150859812) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 80999653353768227677749252) (lf 85771235328007) (lf 6789149501329412243482) (lf 80999653353768227677749252)) (node (lf 8633913991695816810634) (lf 6715425585324827770924) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 42336231399437) (lf 8265105227498765598796) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177905) (lf 134703328313412) (lf 16175177905) (lf 16175177905))) (node (node (lf 117108257235091) (lf 13691347020) (lf 7231952430489609371686) (lf 117108257235091)) (node (lf 1080961229026328720) (lf 109963242962996) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 117112149942421) (lf 1130480481410842632) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941725) (lf 6493992579054663139336) (lf 1941725) (lf 1941725))) (node (node (lf 86322065875085) (lf 1117024658043895920) (lf 909831584239665214) (lf 86322065875085)) (node (lf 16711622837) (lf 9150548930943806783542) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 134700107087892) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 8781316788803793485836) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 909808495569223700) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 1026943870544150624) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412634141899923931268) (lf 128657491050586) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13355938164155175485482) (lf 1103503965637296166) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 385041) (lf 126454038847590) (lf 999883785980543002) (lf 385041)) (node (lf 130303739125901) (lf 123156845821996) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832738445) (lf 9150548947436481200212) (lf 14832738445) (lf 14832738445)) (node (lf 2023603) (lf 138002265997386) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957885309074) (lf 16644137080) (lf 91266445000742) (lf 7822230220957885309074)) (node (lf 6863008549520194945170) (lf 900818889976905780) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16510542034) (lf 134699301781512) (lf 16510542034) (lf 16510542034)) (node (lf 925793) (lf 765686710423339016) (lf 925793) (lf 925793))) (node (node (lf 8117414157133615890572) (lf 954857689203769388) (lf 6980042822) (lf 8117414157133615890572)) (node (lf 105015911276715) (lf 125356808634426) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101304993) (lf 138001057775638) (lf 15101304993) (lf 15101304993)) (node (lf 3178801) (lf 720652912099065868) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 3408231) (lf 765703198936973334) (lf 11074183301)) (node (lf 12416589991) (lf 8412490002516081475612) (lf 12416589991) (lf 12416589991)) (node (lf 40136939708425) (lf 136354877866086) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177901) (lf 1130504673351368752) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 11543085063) (lf 87967910117408) (lf 2214731789)) (node (lf 4228259887) (lf 8412670155297269645356) (lf 4228259887) (lf 4228259887)) (node (lf 16175079625) (lf 1035945570495938646) (lf 16175079625) (lf 16175079625)) (node (lf 8523800679) (lf 6789032397843495747592) (lf 8523800679) (lf 8523800679))) (node (node (lf 101165338624136) (lf 981901276059746388) (lf 93465468403754) (lf 101165338624136)) (node (lf 9002839869819446395028) (lf 1008905281033994292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691900407449987498056) (lf 1130493675819008012) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260681) (lf 855758701897170952) (lf 3260681) (lf 3260681))) (node (node (lf 1297089471455674396) (lf 954865385785163834) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 69823216705591) (lf 981886981804605498) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 1103483074110750746) (lf 1876069) (lf 1876069)) (node (lf 3309881) (lf 7231979437793722482700) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1188989885118226438) (lf 3391859) (lf 107756837699606) (lf 1188989885118226438)) (node (lf 58827831877675) (lf 119857237147676) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829174300739) (lf 9150548940839411433544) (lf 58829174300739) (lf 58829174300739)) (node (lf 132507192090855) (lf 134702523007032) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1543675923) (lf 12214951990) (lf 792723700276658212) (lf 1543675923)) (node (lf 16040452263) (lf 1026915281496997932) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 8855473108646722584676) (lf 14430150867) (lf 14430150867)) (node (lf 66527500640313) (lf 74772696449032) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 981870491076804746) (lf 1053962168901124186) (lf 101160975908920) (lf 981870491076804746)) (node (lf 1107989974287311026) (lf 116560447045686) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9224371956933029609626) (lf 1130525561656688652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211543) (lf 1071931485487693832) (lf 3211543) (lf 3211543))) (node (node (lf 11208532131) (lf 918844285347528776) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 126457259802696) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 1130507970812559392) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227973) (lf 999876090070286348) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 693635711173345300) (lf 286725)) (node (lf 12013887651) (lf 1026930676404617288) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 116561923440716) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 137999447425056) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7379382255801213173892) (lf 3408249) (lf 130849266253846) (lf 7379382255801213173892)) (node (lf 90068884532267569981440010) (lf 136349911810076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 8855464086054305038408) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317913796782) (lf 134702523285560) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161191059) (lf 963872583899070522) (lf 90165859631140) (lf 14161191059)) (node (lf 1369121227842879504) (lf 8855491092258906521644) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134467) (lf 1080989263351119972) (lf 14430134467) (lf 14430134467)) (node (lf 136905708437688) (lf 6789095448238279049224) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143888236565) (lf 1053965465221333003) (lf 999900278654959672) (lf 18143888236565)) (node (lf 66524279136309) (lf 126456051843126) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853197) (lf 1130491477332590612) (lf 14832853197) (lf 14832853197)) (node (lf 3162395) (lf 6124985642184786214924) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335431) (lf 3490133) (lf 855765298966937620) (lf 1335431)) (node (lf 11611185285) (lf 981902376712224854) (lf 11611185285) (lf 11611185285)) (node (lf 117111747322053) (lf 136353669906516) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500738633) (lf 1130534359360454692) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95117487743109) (lf 94568201642028) (lf 792718202718519322) (lf 95117487743109)) (node (lf 26941055131661) (lf 819749698637578284) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980293) (lf 9150593979034708475980) (lf 13758980293) (lf 13758980293)) (node (lf 811059) (lf 138001863475268) (lf 811059) (lf 811059))) (node (node (lf 99516339658901) (lf 15301959780) (lf 828753597881057318) (lf 99516339658901)) (node (lf 3959873587) (lf 123157382692916) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 1130488177992351752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800639) (lf 6494001586253917896712) (lf 8523800639) (lf 8523800639))) (node (node (lf 103914654638229) (lf 10470227996) (lf 999903577860980798) (lf 103914654638229)) (node (lf 34638576050203) (lf 1035927978309894198) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658223678075989245982) (lf 134700107366420) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227943) (lf 76970511745036) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3277151) (lf 1071938082557460500) (lf 4630618117)) (node (lf 12282290339) (lf 1080989265095950436) (lf 12282290339) (lf 12282290339)) (node (lf 47834058006599) (lf 126458870415456) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224444023324234498250) (lf 1130500274902138922) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 647199) (lf 819740903148535836) (lf 6272640670563140157472) (lf 647199)) (node (lf 103915460010125) (lf 136350985551916) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 9150611997831264501844) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 134705073340504) (lf 1859763) (lf 1859763))) (node (node (lf 10256777031044682629126) (lf 963880280480464968) (lf 792726997603581994) (lf 10256777031044682629126)) (node (lf 1387139475112869908) (lf 9150503893848021368884) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 66526426882133) (lf 1103503963624030216) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 792708307113869320) (lf 3252619) (lf 3252619))) (node (node (lf 2080595991) (lf 94568201568300) (lf 999910174259609674) (lf 2080595991)) (node (lf 9224227824150619963546) (lf 12483280954) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181492323) (lf 16442392598) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 8191093036038052151308) (lf 3375413) (lf 3375413)))) (node (node (node (lf 73735) (lf 3359083) (lf 91266444738582) (lf 73735)) (node (lf 12416491657) (lf 9150395794262824747036) (lf 12416491657) (lf 12416491657)) (node (lf 48933166948361) (lf 136355548954736) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 134701986283568) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 1053936880133685292) (lf 6789149506826970382372) (lf 9731940489)) (node (lf 4228243495) (lf 8634040091381441675308) (lf 4228243495) (lf 4228243495)) (node (lf 123158994157712) (lf 1035947769519194202) (lf 123158994157712) (lf 123158994157712)) (node (lf 16712130791) (lf 5682263782215928414216) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738724379) (lf 1117009265149542484) (lf 999895880608301104) (lf 50031738724379)) (node (lf 34638441930775) (lf 1035926878798266420) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558297154224275482) (lf 1103478675124649996) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244301) (lf 8781532959386884407304) (lf 3244301) (lf 3244301))) (node (node (lf 123705863938193) (lf 13691453516) (lf 123705863938193) (lf 123705863938193)) (node (lf 11732696719070564040734) (lf 8855473085556978401338) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1603336999258325028) (lf 1130514567479771162) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506491) (lf 7453367388276404027404) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548875) (lf 3162443) (lf 720657310145576980) (lf 548875)) (node (lf 29140078338083) (lf 1117002668952191048) (lf 29140078338083) (lf 29140078338083)) (node (lf 46734412161093) (lf 125358016593996) (lf 46734412161093) (lf 46734412161093)) (node (lf 130857387704486) (lf 1130494776941264932) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 614411) (lf 3539321) (lf 130849266401302) (lf 614411)) (node (lf 129204227498147) (lf 963856090620674076) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314768067) (lf 9150620998433449492552) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407344877742) (lf 1130514569895690302) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220629) (lf 1053944576446644282) (lf 90166933520420) (lf 1220629)) (node (lf 11879702701) (lf 1116987274044571692) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 9150666050922397696102) (lf 1744981) (lf 1744981)) (node (lf 2056379) (lf 6493974564656153624584) (lf 2056379) (lf 2056379))) (node (node (lf 1279039888305635348) (lf 1117018060974129252) (lf 882809985267433534) (lf 1279039888305635348)) (node (lf 12416639157) (lf 12214845494) (lf 12416639157) (lf 12416639157)) (node (lf 15101304989) (lf 1130496974890811412) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 7010429357724455305228) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3178841) (lf 8191237155624174780436) (lf 1597579)) (node (lf 15369281669) (lf 1117010365533585494) (lf 15369281669) (lf 15369281669)) (node (lf 125907571875973) (lf 125358687682646) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196226605860044872) (lf 1130504672680280102) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 112711552966797) (lf 1245195) (lf 8191210137324945391642) (lf 112711552966797)) (node (lf 1351106279510409228) (lf 8633913990591875072044) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121509793849541) (lf 9150611993433217990732) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056437) (lf 16845045830) (lf 2056437) (lf 2056437))) (node (node (lf 117110136316053) (lf 16107044871) (lf 8191210143922015158310) (lf 117110136316053)) (node (lf 12148170915) (lf 131953475846196) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 1130500272620437512) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826438225983) (lf 747672310840082440) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 103914386137229) (lf 1008892088639291420) (lf 999906875724726340) (lf 103914386137229)) (node (lf 1414164371814563866) (lf 1116992771602710582) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15034212570) (lf 137999044263958) (lf 15034212570) (lf 15034212570)) (node (lf 3162411) (lf 693631313126834188) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3375461) (lf 999883785980035094) (lf 9463472261)) (node (lf 15503646887) (lf 1080990364607578214) (lf 15503646887) (lf 15503646887)) (node (lf 98531217785703672605851654) (lf 15033417824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444022773874507946) (lf 138000118366250) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1187975) (lf 1026906486007955484) (lf 765699903489130528) (lf 1187975)) (node (lf 8707655931444491223180) (lf 8486403088396713525292) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 9150666041026793046100) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 138003608305758) (lf 2007269) (lf 2007269))) (node (node (lf 88520954912905) (lf 1117002667811340360) (lf 7231979454286396899370) (lf 88520954912905)) (node (lf 99517816152213) (lf 8634031088580233429044) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332425) (lf 1103463281961631756) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 828737102924939272) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 963869286505037876) (lf 1071978764487688286) (lf 6375596055)) (node (lf 12685107373) (lf 8043699252721969889338) (lf 12685107373) (lf 12685107373)) (node (lf 15369789603) (lf 16845176854) (lf 15369789603) (lf 15369789603)) (node (lf 3506485) (lf 765688907164893196) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122439) (lf 3506539) (lf 96762929217558) (lf 1122439)) (node (lf 96768164659336) (lf 7527109337371195686940) (lf 96768164659336) (lf 96768164659336)) (node (lf 99135754527523827993837576) (lf 9150503904843137646664) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 69826572574823) (lf 134701986414640) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805715081) (lf 12080021515) (lf 7231889378995314442276) (lf 10805715081)) (node (lf 11879702695) (lf 8486484153190006341676) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1117012562812010586) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 7453151213295266594824) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957989897477251082) (lf 1035945571099918422) (lf 999895881279586352) (lf 85232590957989897477251082)) (node (lf 34638307581975) (lf 102266795671606) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733439179) (lf 1103486371706159116) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244303) (lf 1071931485487415304) (lf 3244303) (lf 3244303))) (node (node (lf 123156108116120) (lf 15033630816) (lf 123156108116120) (lf 123156108116120)) (node (lf 12819316918) (lf 1116994970625966138) (lf 12819316918) (lf 12819316918)) (node (lf 1099008066820260036) (lf 1130534358689366042) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244351) (lf 909804095509413900) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440973) (lf 8191093040436098662420) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 1035940074682630220) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926090784102505085681668) (lf 13691240524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 1130500274499485732) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1663115) (lf 3359103) (lf 720660608680460314) (lf 1663115)) (node (lf 129205167022243) (lf 9150666010240467468316) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058123378647646346) (lf 8486457149184428113996) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584161841) (lf 1130525565012131902) (lf 7584161841) (lf 7584161841))) (node (node (lf 10182981059645083369476) (lf 102263910547514) (lf 6789194543922755797030) (lf 10182981059645083369476)) (node (lf 16174686381) (lf 102266661453876) (lf 16174686381) (lf 16174686381)) (node (lf 1531270608053633044) (lf 1080992561886003306) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007277) (lf 720650714149552136) (lf 2007277) (lf 2007277))) (node (node (lf 88521223397525) (lf 126452897923174) (lf 999903577189695550) (lf 88521223397525)) (node (lf 16711622839) (lf 8265060179407863906358) (lf 16711622839) (lf 16711622839)) (node (lf 8265136760400524181660) (lf 1103486372243030036) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3178785) (lf 666609716570521612) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 999880487445512212) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 1053962169773539418) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182341) (lf 136353804124246) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098570) (lf 1130514568285077542) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7527046286980976582794) (lf 116558434197588) (lf 84668301492250) (lf 7527046286980976582794)) (node (lf 103915460059301) (lf 116559775957036) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832738501) (lf 1053954471447314508) (lf 14832738501) (lf 14832738501)) (node (lf 2056439) (lf 16845176902) (lf 2056439) (lf 2056439))) (node (node (lf 117110136283269) (lf 16643981319) (lf 882796792335859750) (lf 117110136283269)) (node (lf 12282388627) (lf 7822320306140008218676) (lf 12282388627) (lf 12282388627)) (node (lf 135254830145746) (lf 1130507969201946632) (lf 135254830145746) (lf 135254830145746)) (node (lf 1040481) (lf 6789167505832317108232) (lf 1040481) (lf 1040481))) (node (node (lf 8117414157133615939732) (lf 85772108546076) (lf 111056580591686) (lf 8117414157133615939732)) (node (lf 103916399648939) (lf 117660227125306) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690018337) (lf 138000118136854) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309867) (lf 7231844329804901122060) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3506533) (lf 765702099425329174) (lf 10000375941)) (node (lf 11879637157) (lf 136349643423864) (lf 11879637157) (lf 11879637157)) (node (lf 1646665) (lf 15301853284) (lf 1646665) (lf 1646665)) (node (lf 15906726061) (lf 134701583761450) (lf 15906726061) (lf 15906726061))) (node (node (lf 95667176423558) (lf 819749699241558060) (lf 855771896036704288) (lf 95667176423558)) (node (lf 1433647) (lf 8486421102795223040044) (lf 1433647) (lf 1433647)) (node (lf 16175079629) (lf 981902374967394390) (lf 16175079629) (lf 16175079629)) (node (lf 8121147495) (lf 5682227753418909384712) (lf 8121147495) (lf 8121147495))) (node (node (lf 828750302635262088) (lf 1117004867103031372) (lf 909820588183830570) (lf 828750302635262088)) (node (lf 103915996881045) (lf 8412724202890844700724) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691792317210438565960) (lf 1130488178260787212) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3178761) (lf 828737105206640648) (lf 3178761) (lf 3178761))) (node (node (lf 53328528777233) (lf 12215058486) (lf 53328528777233) (lf 53328528777233)) (node (lf 12684992669) (lf 963872583295090746) (lf 12684992669) (lf 12684992669)) (node (lf 15772442819) (lf 1130494776270176282) (lf 15772442819) (lf 15772442819)) (node (lf 3178809) (lf 792710506137124876) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9740205138888510980100) (lf 3309935) (lf 104459510726678) (lf 9740205138888510980100)) (node (lf 1400875) (lf 112160655638556) (lf 1400875) (lf 1400875)) (node (lf 58829174317131) (lf 954873080621727816) (lf 58829174317131) (lf 58829174317131)) (node (lf 110621361578709332567834670) (lf 1130507972423172152) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1319057) (lf 98965107228724) (lf 7231916400593078714404) (lf 1319057)) (node (lf 12819226795) (lf 9150593961442522431532) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 1026943868799320160) (lf 5839151171) (lf 5839151171)) (node (lf 8121147449) (lf 828737101985136648) (lf 8121147449) (lf 8121147449))) (node (node (lf 120409073885339) (lf 117656200593419) (lf 882806686732550200) (lf 120409073885339)) (node (lf 135802505322663) (lf 837769594705231926) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410684874907) (lf 1130514566540247052) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 74773770731528) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 16107372656) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 119860189937736) (lf 1597507) (lf 1597507)) (node (lf 1099008066820014244) (lf 1130496975696117792) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3547567) (lf 909804097522712588) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 792714904183635988) (lf 1335429)) (node (lf 99517413499043) (lf 1026937273474383956) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907571876035) (lf 125358553464916) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454243913) (lf 134701180977188) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000833945388945089052676) (lf 117656804573195) (lf 747682205236772890) (lf 81000833945388945089052676)) (node (lf 8633913990596238000266) (lf 98967589650476) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 182524098199620) (lf 963882478899740748) (lf 182524098199620) (lf 182524098199620)) (node (lf 132507124990128) (lf 138001863196740) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 99516339626131) (lf 14362402902) (lf 828753595599355942) (lf 99516339626131)) (node (lf 1466419) (lf 112162266251316) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1103463281693196296) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941693) (lf 6789140484234552836104) (lf 1941693) (lf 1941693))) (node (node (lf 103914386186389) (lf 131950456062064) (lf 909831585313407038) (lf 103914386186389)) (node (lf 136901614280857) (lf 9150566945342316298294) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825498701911) (lf 1130514567077117972) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195173) (lf 738667307118805004) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 999880487445659668) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 1035951069798908000) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670170696942895236) (lf 131956025983066) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407546245347) (lf 1130525563401519142) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 647185) (lf 131951596986480) (lf 84669375381530) (lf 647185)) (node (lf 103915728511141) (lf 125355869110316) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906480269) (lf 963886876946251860) (lf 15906480269) (lf 15906480269)) (node (lf 2056419) (lf 1103503968053215306) (lf 2056419) (lf 2056419))) (node (node (lf 7822230218758660702340) (lf 1106046) (lf 999890383050309670) (lf 7822230218758660702340)) (node (lf 1482805) (lf 7822338320538517733428) (lf 1482805) (lf 1482805)) (node (lf 16510599383) (lf 137997836664840) (lf 16510599383) (lf 16510599383)) (node (lf 3162371) (lf 6789194527430081380360) (lf 3162371) (lf 3162371))) (node (node (lf 2214846491) (lf 963864888458526764) (lf 130849266401350) (lf 2214846491)) (node (lf 105015911211163) (lf 126456320278586) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709958095008) (lf 138001460477974) (lf 123709958095008) (lf 123709958095008)) (node (lf 3211569) (lf 7010501415318493364236) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 828753594659684374) (lf 13221666949)) (node (lf 11879637129) (lf 9150359765465805717532) (lf 11879637129) (lf 11879637129)) (node (lf 57730333745223) (lf 15436071014) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676941) (lf 1130507971886301232) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 11543863340) (lf 909815091565248544) (lf 3288473613)) (node (lf 7449485359) (lf 9150539918246993887276) (lf 7449485359) (lf 7449485359)) (node (lf 15101141137) (lf 1117010363788755030) (lf 15101141137) (lf 15101141137)) (node (lf 8523800663) (lf 7231754255613330292744) (lf 8523800663) (lf 8523800663))) (node (node (lf 101165808427144) (lf 1008922873824018516) (lf 828759095439196208) (lf 101165808427144)) (node (lf 9002857884217955877012) (lf 8486529193584326639668) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 1103473177566429196) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 855758702970912776) (lf 3293449) (lf 3293449))) (node (node (lf 10625756950164884652048) (lf 1053944577587494970) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823216705583) (lf 9150593969139103825978) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139264581) (lf 1130504671874973722) (lf 57731139264581) (lf 57731139264581)) (node (lf 3359035) (lf 855760899712466956) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10268778629) (lf 3424627) (lf 107758045659158) (lf 10268778629)) (node (lf 90067113590792198824411146) (lf 123155772080156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979639883) (lf 963880279876485192) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192090799) (lf 1130514569493037112) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1812111379) (lf 1035927978913873974) (lf 828752497295687716) (lf 1812111379)) (node (lf 16040583343) (lf 8634112148975479734316) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 9150621013826612281444) (lf 14698586323) (lf 14698586323)) (node (lf 13872496543862660726840) (lf 999873890375352328) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 981886983818403978) (lf 1117012563684425818) (lf 101162049650744) (lf 981886983818403978)) (node (lf 1107986675685277862) (lf 117659958689846) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224362949183415074970) (lf 137998105378828) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227927) (lf 666609712141336588) (lf 3227927) (lf 3227927))) (node (node (lf 11476967587) (lf 954873082366558280) (lf 11476967587) (lf 11476967587)) (node (lf 6644392003) (lf 128656283091016) (lf 6644392003) (lf 6644392003)) (node (lf 57731273252903) (lf 1130511269347491872) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 81368558256148) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 693635712381304852) (lf 548869)) (node (lf 15235113123) (lf 1035937875659374664) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 117661435084876) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941351) (lf 1130525562998865952) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 106507) (lf 3449251) (lf 111056580591638) (lf 106507)) (node (lf 102816082665643) (lf 10470015004) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221763) (lf 9150611991234194735176) (lf 120410282221763) (lf 120410282221763)) (node (lf 1080995317913796782) (lf 1130534360702631992) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013756563) (lf 981886982408585274) (lf 999889283538534436) (lf 12013756563)) (node (lf 1369155862660497452) (lf 9150638997438796218412) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14430134419) (lf 1117018060370149476) (lf 14430134419) (lf 14430134419)) (node (lf 16712106168) (lf 693629114103578632) (lf 16712106168) (lf 16712106168))) (node (node (lf 18143888236557) (lf 1117015861950873696) (lf 101162049798200) (lf 18143888236557)) (node (lf 171527639580724) (lf 128655075131446) (lf 171527639580724) (lf 171527639580724)) (node (lf 14832853149) (lf 1103472078591655956) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 6272559594774731063308) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597575) (lf 3539285) (lf 855765300040679444) (lf 1597575)) (node (lf 15369347237) (lf 1008923974476496982) (lf 15369347237) (lf 15369347237)) (node (lf 125907840344261) (lf 14228111444) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642313) (lf 1130496976098770982) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95118293082253) (lf 98966248153140) (lf 828746998529589274) (lf 95118293082253)) (node (lf 24741897609229) (lf 102266124582956) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738507) (lf 1008918475173527628) (lf 14832738507) (lf 14832738507)) (node (lf 679987) (lf 1130534361507938372) (lf 679987) (lf 679987))) (node (node (lf 117108525703317) (lf 15435874315) (lf 8781478932684030279718) (lf 117108525703317)) (node (lf 3959840787) (lf 125356405981236) (lf 3959840787) (lf 3959840787)) (node (lf 1098999269653250196) (lf 1130491476527284232) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8523735135) (lf 6789149491433807593480) (lf 8523735135) (lf 8523735135))) (node (node (lf 121506840682645) (lf 900805697582202908) (lf 1071961172301643838) (lf 121506840682645)) (node (lf 32439015923739) (lf 8855491097756464660534) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195735) (lf 137998642249748) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260711) (lf 76971719704588) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 855768595756695574) (lf 2483200005)) (node (lf 15503515811) (lf 1117018062114979940) (lf 15503515811) (lf 15503515811)) (node (lf 56630151028807) (lf 128657893703776) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224444023324234498218) (lf 1130504672948715562) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 647215) (lf 10470121500) (lf 6789149504627947126816) (lf 647215)) (node (lf 130303739076749) (lf 11543756844) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 1026937271729553492) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 16442523736) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044238822162438) (lf 1008916276754251848) (lf 792726998811541546) (lf 10256777044238822162438)) (node (lf 1387137825643986964) (lf 918833288486420532) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348809) (lf 1130525561388253192) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260675) (lf 792708308187611144) (lf 3260675) (lf 3260675))) (node (node (lf 4228112411) (lf 837768496938434612) (lf 111057654448202) (lf 4228112411)) (node (lf 9224218816401005428890) (lf 8043681238323460374586) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504023779) (lf 16845045782) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 6789149493632830849036) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188423) (lf 3391851) (lf 792726996127137814) (lf 188423)) (node (lf 12416589961) (lf 810733703289798684) (lf 12416589961) (lf 12416589961)) (node (lf 57729259970569) (lf 16107159664) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856929895) (lf 138000521166896) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715085) (lf 1116987274648551468) (lf 7231871364596804927524) (lf 10805715085)) (node (lf 7449468967) (lf 9150548925446248644652) (lf 7449468967) (lf 7449468967)) (node (lf 131955087179920) (lf 8855491117547673960538) (lf 131955087179920) (lf 131955087179920)) (node (lf 16712130775) (lf 5903624711100845686792) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738740763) (lf 981902375571374166) (lf 96764003139632) (lf 50031738740763)) (node (lf 31339772698647) (lf 9150639001836842729524) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558297154224209946) (lf 1130500272888872972) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293453) (lf 74772696842248) (lf 3293453) (lf 3293453))) (node (node (lf 123705863905425) (lf 14228324436) (lf 123705863905425) (lf 123705863905425)) (node (lf 96114251522628260181950494) (lf 1035930177333149754) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1603338648727093284) (lf 137999044771866) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3522875) (lf 882782498684698636) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 7010501419716539875348) (lf 286739)) (node (lf 55528894275619) (lf 109961364357192) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505183301) (lf 128656551526476) (lf 55530505183301) (lf 55530505183301)) (node (lf 135255434215590) (lf 1103475378200330276) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 1155211) (lf 3187075) (lf 122052770775062) (lf 1155211)) (node (lf 129205167038635) (lf 9150611967044938924060) (lf 129205167038635) (lf 129205167038635)) (node (lf 981896882577490058) (lf 9150666034429723279432) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1974385) (lf 134702925807678) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 1053944576715079738) (lf 6789167522324991524902) (lf 46732801187861)) (node (lf 132503030849709) (lf 100067638165556) (lf 132503030849709) (lf 132503030849709)) (node (lf 48933972254741) (lf 1080990362862747750) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056429) (lf 6789122469836043321352) (lf 2056429) (lf 2056429))) (node (node (lf 1279039888305635340) (lf 1117018061242564708) (lf 882809986475393086) (lf 1279039888305635340)) (node (lf 101717107974297) (lf 7896107283534492270646) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832804045) (lf 1103478675661520916) (lf 14832804045) (lf 14832804045)) (node (lf 3473693) (lf 7231790286609372577804) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3211609) (lf 882786897804951572) (lf 1335443)) (node (lf 99517413499013) (lf 117657945751638) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 126458199326806) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196226605860028488) (lf 1130507971215212582) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 6346382602072256233604) (lf 1245323) (lf 855768598575562778) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 837764097147093036) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 1026932873683042380) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007267) (lf 134705073340486) (lf 2007267) (lf 2007267))) (node (node (lf 99516339626117) (lf 16107233392) (lf 855775195645329446) (lf 99516339626117)) (node (lf 12148170899) (lf 136351522422836) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 1103483072902791176) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884494345342271550) (lf 747672311913824264) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 121506572181645) (lf 1026906487148806172) (lf 107759119564868) (lf 121506572181645)) (node (lf 1414162721943142426) (lf 109963645616186) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15034212566) (lf 137999446966294) (lf 15034212566) (lf 15034212566)) (node (lf 3195179) (lf 693631314334793740) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3391845) (lf 87966836064278) (lf 10000343173)) (node (lf 127005875298467) (lf 126454038773862) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821732469624815622) (lf 128658162139236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177963) (lf 1130514568553513002) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433745) (lf 1035913685262712860) (lf 792721501253402656) (lf 1433745)) (node (lf 8707709976289488486540) (lf 9150485875051465343020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 1080980467258097748) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 1130534363252768862) (lf 2007253) (lf 2007253))) (node (node (lf 101715631349909) (lf 954875280248963148) (lf 7453340383171314171946) (lf 101715631349909)) (node (lf 103916265447589) (lf 954862085505450036) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769429) (lf 1130484879725854732) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326211) (lf 7453313342881852227592) (lf 3326211) (lf 3326211))) (node (node (lf 6375858207) (lf 1035926880543096884) (lf 6375858207) (lf 6375858207)) (node (lf 12685107357) (lf 8043735281518988918842) (lf 12685107357) (lf 12685107357)) (node (lf 15772475619) (lf 138004682096662) (lf 15772475619) (lf 15772475619)) (node (lf 3522869) (lf 7453250294686092181516) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3539307) (lf 999895880608120854) (lf 1368199)) (node (lf 101166211170440) (lf 8043618171436002656284) (lf 101166211170440) (lf 101166211170440)) (node (lf 13490495625) (lf 7896161336625625464904) (lf 13490495625) (lf 13490495625)) (node (lf 69826572574799) (lf 138000521297968) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879456905) (lf 1035926879402246196) (lf 765702101304426532) (lf 11879456905)) (node (lf 12819243183) (lf 9150566939844758159404) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 8486529217773582450784) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 666607517547266056) (lf 16577650871) (lf 16577650871))) (node (node (lf 85232590957989897410068490) (lf 1035945568885194763) (lf 855785090176237624) (lf 85232590957989897410068490)) (node (lf 93696104730989123407855654) (lf 8486340043499488362550) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733373595) (lf 1130507969470382092) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260687) (lf 909801897425715208) (lf 3260687) (lf 3260687))) (node (node (lf 123156108116112) (lf 15302066276) (lf 123156108116112) (lf 123156108116112)) (node (lf 12819316910) (lf 112163608428616) (lf 12819316910) (lf 12819316910)) (node (lf 1099008066820260004) (lf 1103472079396962336) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277119) (lf 76971720097804) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 6789149498030877360148) (lf 1106053)) (node (lf 11611185315) (lf 1117004867975446604) (lf 11611185315) (lf 11611185315)) (node (lf 97926681079912863791333380) (lf 117661971955796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 1130504672546062372) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155085) (lf 3383707) (lf 738675005982015514) (lf 1155085)) (node (lf 6862972516324592599178) (lf 1080949680932519964) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1053962173196812426) (lf 9150539935839179931724) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194349) (lf 138001460822078) (lf 16175194349) (lf 16175194349))) (node (node (lf 86321931657363) (lf 13422878792) (lf 792724799788285990) (lf 86321931657363)) (node (lf 132503030833297) (lf 8264979113515059462196) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531272257522401300) (lf 1117021358905032810) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007261) (lf 6125057697579801018376) (lf 2007261) (lf 2007261))) (node (node (lf 88521223397517) (lf 126452293746699) (lf 104460584534078) (lf 88521223397517)) (node (lf 136901614297241) (lf 918834387998048310) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 1130507970007253012) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 8191020978444014092300) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1089541) (lf 3359067) (lf 81370840350740) (lf 1089541)) (node (lf 1368103) (lf 1117012564556841050) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 14362329174) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1630363545429098538) (lf 134701315194918) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7527046286980775231620) (lf 117657945825366) (lf 84669375234074) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 117659287601196) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906480325) (lf 1117004866230616140) (lf 15906480325) (lf 15906480325)) (node (lf 2023651) (lf 138004682096710) (lf 2023651) (lf 2023651))) (node (node (lf 6641530511650192507012) (lf 16644104312) (lf 91265371258918) (lf 6641530511650192507012)) (node (lf 12550824099) (lf 8412616116499787612212) (lf 12550824099) (lf 12550824099)) (node (lf 14899929298) (lf 1103489669972656136) (lf 14899929298) (lf 14899929298)) (node (lf 991345) (lf 765686708141637640) (lf 991345) (lf 991345))) (node (node (lf 8117414157133615939724) (lf 11543969836) (lf 111057654333510) (lf 8117414157133615939724)) (node (lf 103916399648923) (lf 119859250413626) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101321437) (lf 138000520839190) (lf 15101321437) (lf 15101321437)) (node (lf 3457325) (lf 720652910891106316) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3539301) (lf 792723697592205334) (lf 11074117765)) (node (lf 12416508069) (lf 94568469331996) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964805) (lf 128658296356966) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177957) (lf 138000118644778) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 837764092583575559) (lf 882793493800976416) (lf 1187857)) (node (lf 3288719403) (lf 9150503889449974857772) (lf 3288719403) (lf 3288719403)) (node (lf 15101173905) (lf 9150593984532266614870) (lf 15101173905) (lf 15101173905)) (node (lf 8121147479) (lf 5903588682303826657288) (lf 8121147479) (lf 8121147479))) (node (node (lf 87971199090824) (lf 963886877550231636) (lf 93464394514474) (lf 87971199090824)) (node (lf 9002857885867424759972) (lf 8634085131775761973300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900407449987498068) (lf 1130491476795719692) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3211529) (lf 7231979435594699227144) (lf 3211529) (lf 3211529))) (node (node (lf 1297054836638056464) (lf 1116992773347541046) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 851282596235411612) (lf 8486484160886587736122) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15772442787) (lf 1130496975293464602) (lf 15772442787) (lf 15772442787)) (node (lf 3227961) (lf 828739303156154380) (lf 3227961) (lf 3227961)))) (node (node (node (lf 9740205138888510980100) (lf 3482023) (lf 999903577189629974) (lf 9740205138888510980100)) (node (lf 32438747504683) (lf 116558702215196) (lf 32438747504683) (lf 32438747504683)) (node (lf 50032947060803) (lf 8043744296414825070664) (lf 50032947060803) (lf 50032947060803)) (node (lf 110620845065368920025317422) (lf 1103489673193881656) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1450129) (lf 12214919222) (lf 792723699068698660) (lf 1450129)) (node (lf 16040452267) (lf 8486529189186280128556) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 1117015861346893920) (lf 6107586627) (lf 6107586627)) (node (lf 8121032793) (lf 74771488489480) (lf 8121032793) (lf 8121032793))) (node (node (lf 120409073868947) (lf 1035947770123173978) (lf 882806687940509752) (lf 120409073868947)) (node (lf 855785096552530086) (lf 109963377180726) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9224371956933029675210) (lf 134699570364428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227925) (lf 1071931485487562760) (lf 3227925) (lf 3227925))) (node (node (lf 2885984291) (lf 16644243576) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 123158724870216) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1130500274231050272) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 999876089399148556) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 828743701202665492) (lf 1597573)) (node (lf 125905692565667) (lf 1035944472729141332) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289283) (lf 126458065109076) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755017) (lf 1130525563267301412) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000834017446539126980612) (lf 123154362793995) (lf 747682206444732442) (lf 81000834017446539126980612)) (node (lf 8633913991695749628042) (lf 7822230229749414133804) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 182524098199564) (lf 981896877409255500) (lf 182524098199564) (lf 182524098199564)) (node (lf 974931) (lf 134703328460868) (lf 974931) (lf 974931))) (node (node (lf 117108525670547) (lf 14362435670) (lf 7453313359374526644262) (lf 117108525670547)) (node (lf 3691421747) (lf 116560312827956) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 1130484879457419272) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1810621) (lf 738665110377365512) (lf 1810621) (lf 1810621))) (node (node (lf 103914386186381) (lf 136348502573176) (lf 999903577189843006) (lf 103914386186381)) (node (lf 16711622809) (lf 8412724203990356328502) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451415) (lf 134700107235348) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227941) (lf 747674506507763724) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 81370840498196) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 1117015863091724384) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 136354072559706) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407411962027) (lf 137999850209318) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 253963) (lf 136349643497592) (lf 1071941381092212762) (lf 253963)) (node (lf 97318390243469) (lf 126455380754476) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 981901275455766612) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056403) (lf 1130525565817438282) (lf 2056403) (lf 2056403))) (node (node (lf 7822230220957683957892) (lf 1032203) (lf 91266445148198) (lf 7822230220957683957892)) (node (lf 31339638579237) (lf 8265060178308352278580) (lf 31339638579237) (lf 31339638579237)) (node (lf 135254830145746) (lf 1130514566271811592) (lf 135254830145746) (lf 135254830145746)) (node (lf 3187075) (lf 7010555456314998652936) (lf 3187075) (lf 3187075))) (node (node (lf 2214846487) (lf 1026915283241828396) (lf 122052770775110) (lf 2214846487)) (node (lf 102816351084699) (lf 128655343566906) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859683) (lf 16442245142) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 738667309400621068) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3228009) (lf 91264163037206) (lf 13221798021)) (node (lf 12416508041) (lf 98966515908636) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964745) (lf 131957099724906) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 1130511270421233712) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731785) (lf 900814492534374444) (lf 87967910264864) (lf 2214731785)) (node (lf 3154468903) (lf 954857687458938924) (lf 3154468903) (lf 3154468903)) (node (lf 16174882961) (lf 9150593986731289870426) (lf 16174882961) (lf 16174882961)) (node (lf 8523800631) (lf 630578719320277000) (lf 8523800631) (lf 8523800631))) (node (node (lf 828750302635262088) (lf 1008922874092453972) (lf 855780692129726512) (lf 828750302635262088)) (node (lf 9002857885867424645268) (lf 9150611980239078457396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232909905947) (lf 1130494775330652172) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326217) (lf 882780298453483528) (lf 3326217) (lf 3326217))) (node (node (lf 1297089471455674384) (lf 1116994972370796602) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 69823216705567) (lf 1008908579568877626) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731139018789) (lf 1130507970409906202) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 855760900920426508) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13490004101) (lf 3506547) (lf 5906153494) (lf 13490004101)) (node (lf 90068884478223274941366282) (lf 125354795368476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979607107) (lf 9150593976835685220424) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192058031) (lf 134702523154488) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812127763) (lf 12482723847) (lf 882795691616272420) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 8855473077860397006892) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 9150639028225121796196) (lf 14295916739) (lf 14295916739)) (node (lf 16712122612) (lf 74773770190856) (lf 16712122612) (lf 16712122612))) (node (node (lf 8043618171440365453450) (lf 119855828156506) (lf 1071957873766481976) (lf 8043618171440365453450)) (node (lf 1107989974287311014) (lf 119858981978166) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9224371956382669815962) (lf 1130534357749841932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 5682263784414951669772) (lf 3277079) (lf 3277079))) (node (node (lf 12013838499) (lf 963880281621315656) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 131954818023496) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 137999447277600) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 81369766215700) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p39948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39140fc82e700d20d8411d87a70e921dfc3d287450eda359c04392d50e161b0435f86b51616032406d80d91bee34b48f78e6b06fa36dc1328e151cde0a9c2fd8e670a7214b457152d5899a398294bd1ef1bed2c2e1b08e2900d236dc95a81cd24aa39ac07c92970a52051a57fc70915fe2c143388b0aa5a701cc0018142a5a31d8c3dec8910f794b3e04a80d4a59b4b1406452c1a5820322965c8810ef94b263848c6718be19c462c52c781c64992962c77d258722043b652c18ede4afe90381428f871d343e152bd838a07246e552bb800e113295cc0890116375a95bc2f924d14ad66ec81c51b6d4ace6eb81c51b69497604781a324b91f560338341070e050c3ea92b1911e1de2957c067007a037c953c07324bf032492f87548f1721cc3c552898e1a1c24101829ea41f0bd41f74aa9a41e0c12060d28915520304389870f06024a9616592a385ea49a294ec36107d94a2e38692a507d949ae93587a095534a749518e0b255237b493c8361254e352c032928b0e7e1de46e78aa9255b07140a1528ba51649e494e80c1057e39c49538d4b01c201949518e0b0e1a1b0435a875500e600ec6d583ef029e4aae17c837ca51749e41b0929d01820afc73892a71a96038403292a31c160adc72c82d725161c341f781e905f2068c7208dab24ce00ec93987a0a553065c93e52a78e1a0fb41328259254b1b0435a837ca54749a417c8e41253a030415b8e5903f201a415f8e7101c60b5c150927906c20c14907823aa543223c3d0529f91221e1a94ec0c125224a66389870f0e1a1c2416782d301260bd494c529b85a64a660fe829ea52f1c2c2d85295911e1ff2949c8910ed54a46386928f85de0fba946c79503b14a1e0719286a5171c3492b5289a4d20bbc738528783ae0324942d25f0f2903060609283a4f21c3436086b525030df493fc2f907dd49f6386870b24f702440be52798e1a0fb2939c73f0eaa01ca060c0c124d31c341f740c18e1a0fb406780d10ea2396406082ef1ce20a8c71282a51afe015c05782f91c8207e416a83611b9e09946a592691c16065c0d19272a4d301a411d87a10e7e1d54070926924f2000c039527980d2050c93bc23b24eb1dfc43987a6a4e737b407f81c500d236ac1328d4b00760384938c14300e649b63bc926b911e1d5292cc79723b322443ba40c18e162ae40608ac695cb225c43c47518e1a1c24049926a86e312ac24940c181821c343858dcf06e23b3c1f782f50b6239642948751155303e407f925890fb025424b43719b9e0304386870b0b3e0dc42b08ded0122060493680f91cb21d46033870d07da0fbc1b082d505f2052c72087238f0207e411d83a78e9a1ea21b8c59f0b2e0dc455e870d0e161c2435f86b51d860254936853f1cb22aa457285c30c6a21a43a8887d074e37b42afc1810062125a1d3c55f074e1c8c8ec48679126219a937c7a901921d343b8526d8e1a1c24935c2f50535030638680c107dd49a60df8dcea4cf07e411d40c181860304386870b01a20be417a92671c82396476781f90b6214a41f6836104761e9c3a4877f24d237b40c080f9028e373a934c1c51b9d0dc6386837107d9499e0e68dcea4cb0c14931c0c924c31eec92fc88f0ed1497602a80aea4b7132c75b5257819e0fba1b8c6b50d5a3b241b892570dfe3b44567845d1d6d496692a8deca4af1c3c38587090d7a1ad435685ed0dfe109c20e8b0715de23a456b849508f23b0a92ac70d0e16494e048818086e30dc47208ec90d7e1af435a8dcf1da2182c29d870b24a614b42d88ecea4a72b8c2fe8eb686e33b241b88e870df63b42928c70d05fa0fba927c6cf084a163c28f523fa47e1f72926c6cf0e0506360b2818c8f8f224c3e352478da2491a925c0f503dd492637084490a65491e1948358a48b07fc01a5243879e049492147d1912e1f42921c6cb06560e741ac52418d9e13ec2c881270a4148fe44b87c4a47b1b3c195812d06b148ee2c28720a47321f435452378f1a20864438820906f1b2c38047538ea620dc2b152358aca0eac919c83f10961f92918c81d245f225c41b522d8d961bfa915c70d07860f1419b82988f93221c3e45229805e00c42ec52278b2602a40f281b6a44b081c17b8298a4470bd414b522185e60a6290fc6b70d5e1bfa90ec6cd0bda1c6c28f521b8a8648662778510a42f006c0188438a42b0f0c906809303fa0bd414c521383fa0ad414b52118612483e3d0888f0f750f1e38683cd078d483638683c68fd3223c3f4520b80da03b40a68084a413200c903c8730efd48161e5832b06ad07fe0ff82010d91480e35b86c30a711c163728704a40315748f791f2a3ff03340f751fd958e0f345e251fb958a0f345e147078d961c1a8fcc0f30635123e04a848e8a7b14f435c8536a3ef16ec39051f58b6e1c828f9cd3f0ac2351a8f8c6d1045617d28f5c09507fe47aa8f7c5b90b5947b603680f108de02128f5c4a5091d08861198221006947a633086bf0d62164c1ea8720a3cf164c39051e585ee0a6a8f1c203052d4786442884f9126213a8efc58b0e414776126837ca3b711e42b451d98b861aa28ebc4dd01a9225644b8894a3ab1ae435883970e05474e084817aa3a313fc28080349733080c1798252972316642798562971f2e445c7855317312e462a4854b1721473e61a8c4b0a8e3002235c44908d5) (ReplayFast.packedGroup 6 0x24438587090e1a06049548023006237ec0df92af01aa125c178933f9d1a132474c533b81221c24386933aa65339d404882a10e121c3470c834304ca098469a8e5d265235bc1528e4903fa0a72994c0e1264e36f49928d9701f62ea498e93288eeb0d8493c8dbd00ce024415086ad0d6a1c243868e2f06de0e0c99f8e1904b207ec12a8d35053a1c0472e93271c92038415280731ade1d5c99288911b2e1dd407d9329070a318299fd2550d821c4c356838304160d5c1b092790e1204046cb834116554cf61b083ad0e1a377c99083f2a6770a7499cc02f24a90c9e1d68326a66f185c63053358d5a1af438787090bde2e1c1c68b2b0422313a1d6c709075a4cce1ed8c62875b0f641d6532f8d821ad4384932e875b1b0435a8709075a4cbe1bd8b86875b0eb43848b870e120e543988c60875b1c24631432787560eb41938325064209dc995d32b26464cba998c2a31ba54cbe1508ddf1a6a4cb46b78dbd01ca4b8c0cb8dfb037e4c946cb806702861de43bf888f10e61dcc3d3932924ce011c71782591c314cb615382a51c32098c72e532ba646377c9968dfb255235bc06c932aa65b037c995d32700ca01cc3aa8757111e22443d0877524ce38bc9948d6f054e0a9470c82551cb94ca6048870b0e1a4c946cb8111030605f2992c0910e161c34992532781221c2c3868039007635bc6cb93258202066c0bf5323a4d24c8617e82ef0e894c7e19283db07554976073925ca63b1dd44488756a3e7375c3198de4961347cc6924ae98e161c245848af115d22b6429884791d514c6e38591eea6331af435a8709262f183c3465315860209c2989d2510e894c2e2658e32a5fb039497152f9820249526c1d2f91b06353c0c28d549b07062c0c38d82a5f336146e881891aad4b8670081bf1b8538fe1908e3ea5274c2c6d681bd1b5d4a0e06492930f5d1eb644787ac9ab74a0c6ad8d62a54b1c2c3848493261e126401c809ca53322043d2528b81c2037468d528385520a947084d098f322f964408758975301a49834b038c6638d257fc4cd1c651d4603380c9258a052a3a4c70b15fd1d1695b80c10e1a1c2c384874905ba34243a88e351b664bf404a80671c6613349518e2701160fb41b08497006249546ea81c501fe03243b687450efa052c57fc5290a6216c471e4751a56e1d449454afd8e1e1af435a869d0c162ea4760475180d24a0c68480c10e920b7495b870f0d7a1ad43a882650d3a182c57e8ec10d2217ec93482f51c9e2f945814afda5f22bfc57e8371253138fe1a1923f0755388e44b87dc95ff4be49518aff0d224b8413d8e5695ff38fc5264751a50634243a492b701821c4c38786bd0d6a1a7430587511c464a8c34885fb059638445f28afc8ea31af4356870f0bde09b4389875125460b2c57f86910cce395c1518afc95ff025457f82a3055239346b18e570bfe03940268cfb0166177c2588e4a8ea31c4c38793030ea24a9457e475185420a8c3a88e4ea623117c75d5283a56e1ad435e80c10c261c3c34e9282a61f1c2c3848095092612ac6b9530d81c6038469352c998c24ace3988c629a1303046848633256e1c3c35e86b50d3a182c941c70918ae4b243368c629c7f1c341c983ec9a1303043a48e3f250634243a892b70e1e1c3435e86b507da0e4c34e860b1cae1a442fd8a4c9a1334249418e3f00d20304264808d0e920b74389870f05424a6495182cb04ca395c695869101c2498c0df92b3255237d2985c1bf038a3742684ce3f01821d2495b8d09254636d2684c6331a114c263d78dcd8f7a0c22684c70f0e121af435a869d0c16373434885fb1a11356e1518d5aa417013c9054ba98d2217ec5d14ba78e122ea45d3866d17414c1e01d80729c7f030495b87490e1e1af435a869d0c1638fc982c69125914c0e71a93018bfe3aa297fc8910ec5498e9318308a5fb037497dc3711abd4be62ff85fb1d694bde6ea85ff1bc54bd62f18ae58d522b9442652f38e4e33a2978c0eb00ae02ba3d1c08b00d207e467c827f0f464bbe44887aea5874b0c3d252ed80d233e25f2c70d0e122f9468452118cd23392581ce351a7e33e4070921095fb1c2457e8b030cd22bfa975c1bd030e032404e92e98ed2223c3b052e788be3942972c0dd05520c22971c08f009a02ba970c70d0e122f9c3348be2a5771c4c388804d009e06e23a6c4c9099a3aa239fc7a10f521cfc3a68755100a4aea96fc74525bb1db406452bf81921da43b6873f0e8a1d5440092bba57601da95ac88110014a7672b8e510df6391a67cc1f904790dc6047870b0e120dc23a4d2b501721d2406092b71c520b9c0348db7254639140fc8cf91a5a037c6fb92a9253a376411d80ff257e1e9a67cd2b701821d2495192b501ae4a2c0268e291c8a023c389870f0d7a1ad435682650c1639bc70a85ef059617ec67c80b297cb09ec5f24cf98e1212e42558e5f1cc6177c3198cf8a5af0fec2988452a56b1d2404792b71c52030496e92b525ad4b7638687090112022c6ec8e4524aa0bd496cc02f053d4b5e96a82e700d21c34064876d0e8a1e9496c836107e60bd472281f925ad4b66034870d0e1208ec93381f31c8a0bd414f529d8e1a4a7295ad2d9256a4b6e9548df68e931c343a483eca5b306fc6db52d7847a2c2e2fd8e6e95c71af435a860a8e934adc06086bd0d6a182c71492990ea2)) (q (ReplayFast.packedGroup 6 0x86386802107de3a52010c7090e1a0e949ed8e53004a008414f416782ca059c044806527564f7c16a82f105fa0bdc9d18e49272e397406c8039054a4ba404d53df8e161c2434493df012a124c24b84d927c3009c06a53dfa756158438693d387de3a329d5c5610e161c2438683a527a60094010802701a60a7c9d553db8e261c3c384870d074a4f6c72953dd89b203529e9c7130e1e1c2438683a527a639349edc09305ee0a6c14f81fd0d12035434c93d981d60b4a9ebc70d01261c2417b829f00661c2c24b53d58bee49ba9e9c3a50ac205940b3808900ca1c2c38484cb27a603d49e88e4f2702025424980d90072035424c809d05aa4ba29e9c4cb0ac20224032870b0e124f447278df52702025424980df0072126497582d505b64f1434453d18d7a1ad4384809326864f3e17b9316a79b1c2434486991cc14f2e76785311b9d335635f86b50a7e1c2c7248db51ca63964298872d19a94f261b88d7aa78f0dc46bf53a39d2a35bc2b093a2a703394c6b1856127014f1634c8e44a5e74bcc74653c39b9e3a6407f93c1874a05ba6ffcdff0e9a061c98753a79b7a370c9d393b0a7530e94384870d27514efe6e585611b854ef69de82e11d154ef69b28e4ca7774dfc72482e31d314ee60648769111e1d5403b53b78932124a9dac06502894ece0be91f31bd94ec63198484a6ff0b849bf53af8ed2223c3aa8065275b00fc22d8076a757125c72753a98c661ca45f453a785c20e94008801302de11fc14252bf88c219be03292be8cd71c24335866f18c51d363a68eb7098a3b0a9d2c76901914e8e1b88e8ca7430e94553539fa64a0b6c724539da572375c9cdc1f924dd4e662658de2a4c30324930830aa72f132c7455395a72a0b9c1748e2ea72b39041728e98a72702247188d5f007e061c04e53918bfe33e2969c5ff25a54e3e39683a507c549be937823ca5e718cc979538d8c66392243dc89310f61aa29a3c09b268e1ea2997c881265d4e2e385870d16fe31041ed8bb6a70b01949c25389874a0f829c3c06500f54e1601e8072a707037c16c9270a6c339649b08e24a7030dc4727527380ca49ca992c2e105ae39726c5c0390076357c9928d8aa6ff0ba472c537d9c920d94723537b9d1a0d9473e52d388b61132938c06525a6211c3d4823b001e001493852d380ca1d743c092d2a4b7133c92d52c3a58609029bcc8730fdd4a16064928503bd49ce9398768a6ef39741b68db6a6eb0bbc1f9537381fe071404583a506da05a49ac9371a5961e223dac77104fa211c3da536fa6de37b29b0c1fd26c14dbe1d28e588ff722043fd536d85d6389a403c7f3100d4dae04787090e1a0acc14d52e9a5d203229b4c76b01914d9e72283a51cb94d960499342a6c7107411053618e121c3404982af05394d7e68481d6a6531af435a870926514d7603280d9013601d49adcbe50ec94d6607f8142a6af0e9413e5355811609f299ad33501914d4e92a810103754d46389870f0e121c3416982d1269f0bac14f53438e121c349a147df91261f7a9a6c06501be06fc0eb814326974b2c3cc53498f6a4d1e4238766a687080c179829e8e97211c3a55341803601340dd817ea66b21cc3b753338d321a22944c73318bd20e644988389b9b1dc4064481f9126207a472c321068909de19083aa82fb09dc995932326664a246de93351bf606fc0338e5d11ca1c4c388870b0e1a06040be802f004600c408081bb268637349a05345892e3a329a0c0eb01a9373672e8e4905ae022c07188e50e161c2424b8e8d26820bec71787a303f217dc13f86830f5e1a3c6e653419cba392416b808b01c64d0474c53439b7a06fc07180670e161c24386933b053e02b416a82f709263a64746808d2683132493186911d2d4cd647292891b7a019c72e870b0e121c340c0817d255200bc0188101030635bc6cb808701ba010404d876311221dac99a829f05aa0bdc24b8e991d1a132406491ef039a3a5299ac7130e1e1c241678ac0a5134cd447287130d821ad4387838106f60924944825705964cda999d3231bbe4cd499993230d821ad499ec24907014cde3848ac0a6674c8c9958277266623943849289267a093456087130d5a1ad438787090596095c11387011bd6313c99b8c56a67b377c99ac7090e1a2e1c5df48e58e261c3c3848093011e0b3c4725333a64637546ef86c10d6a1c243868dad07020db45c38b70a65f1e9411d532b84ee4c8c3ee86c10d6a4cac12d8381265e2e1e38493330e122e1a997d32b1d2e1c2435e86ad04c21c3c2f7825b0d6a2b046278315061a317c30a932918ad4cae384932b062a2b02995c6c10d6a0dec3ee86ad0d7a1c3c3848b8718be318c1ed8dbd1cea0d9c71782550e0217bc74b8c610c42313a994c6890c15345644087a524cd09de13b87dd8e121c345df47d399f21dd62fb83ad86161a3c34143698e6e345213bd32304ed0c9e190834284ef0da41d682771cba0c9c13093351c310c9e1b4932e84ef0da41d68ddf1b7a0a8499d8e4904ee0c9c3ee88970f8a0a8c1528d6f264a365c07d932b06420d0c1c1932e86d30eb419387e1110e1f4c3ee88970f8a0a841b08325267a49e46de933b1c9209dc9948e2f268239d41b48774a683095c12d8e1905463972994c36124f20a8499d8e49011636f41b38e7526520a8c1538e5d1ade099c69a80e91b7a) (q (ReplayFast.packedGroup 6 0x2f2c9d14be78ee224545e4c2ed17a919e60e48089074a2fa4176867917d20bb4170925b00ca03245f3876f0e5a2f225f4cbe9012a01bc718c0d701a92fa6170925b00ca03243b788730fde2f549cb8be7a4b60b8403280c90ed2223c3b08e71012a1c2c38493c717970a949db8eb4922b02843b88021179624545f380d927460bbc33c4be780421dc40508bcb122a030404a870b0e12125c1ff83f505aa496c0e4808900ca03243b4876d111e22043aa880117ce0bbc99792df0bfe4eb47184be7804203040328e8b1c5e4b4c7444915812a1c2c384849707fe0fd416a86b50d7a184c13a925b03920224032870d07b20e9417f89150192036498793c70e5a2f9c2ff92fa922b1ad435e86130e121c3448a872d17ce2fa4333831117d524563b6888110021ad435e861324b601947208eb71d4e245422d859f08952f2e3b88bcb254a03649d192910cf14a9605080211796030417187090e161dc404a925b0392022403280c90ed21db444788810ec24a94997837123d6124c24b8499004e0fd406a93eb01ea17fc9c98df2a65f1d1474552a597aa1dc274cc36107e52f2e01087710142072404483a51d321cb4386870917d21ad435e861317ce199c5e58bea9d333a6406c93c69d3339040fc82e10e121c2c04a925b00ca03243b4876b111e22443aa87af04fa2f5473893af054a0ffc6bf84b109292f56384870b012a03dc9f08496922b1c345f389138bfa3b42050c70d0142244c9b2927f1c91244e01080a101821dc404a925b0392022438587091226245416a82f505d6125c7458e2f1cba0ffc2ff80e127ba3a2248ac9130ee21c2c38480950e1a4cba060c0c11d31244e0108e591c4e0b9c3b880950e161c2424b83ff27c502863b880950042496c0e4808900ca1c2c384891305aa125c1ff80a126ca0bb47268e4b1c8a00fc22d80e1277102863b880950e161c24489849700660b54386891505d60a74050867986e24fb2050c2a100421ad4384870b0ee21af43098095092e0ffc249925b03920224032870d0d7e03243b4888f0eaa4ebc396837101422fa45f3866717d613545ef85990a6a2f52050c08900ca03243b4888f0ec21c2404a870b092612640b280a1254a357c6b385ff0cf14ebe0328eb7275a3a9a48ac0211cb2245406c938092271dc4010925b03920224032870b278a244c9b28e4d26fe03248f593af1c954f1604a87090e1a035c06c9381053e4e3e01280d4922700841ec93950e121c2c3b8809524b6072404480650e1a03243b4888f0ec2244c48a932f853e00cc24b4eb58072027a48ac72d0042496c04481c907b24e5403280c90ed2223c3b086b50e121c2c3b886bd0c2602543868e4d1c4e17fc5f38165270200e49db809c92270254044870b0e121c3472c829b053e0a8401981fd092a389424c84ab007a027c6bf47718ac2244c9c785610ee2393c48982d500423b0c92d81c9011201941d2872d122a0bb473180e101921dbc5e4c8730fde0f8a48ac0210ac23b0c39687711c9e0e9448982d5039238d40fc891500ca0f9c99787ec922b0db49df47718042496c04481c912260b54032856105d6398c07080d126863b0c17a8e8d0e5a4c0c33cc0c90ee2211c43a86930cf1244e01085611d86496c0e4808900ca3ad472782e312263a3448a80c90eda1dbc44088730f4a1fbc95b8bc8922b03849ef49139c9e1c341d2872d122a244c06a80f727b53ad601085611d86496c0e480891d6a038406c8e6326d635d29c7d3211d192f26171870d1c6a4e3c74683f306c22f229c7c2e303924e3a9cbc72d07c53ad603287090e1a024c9a1829f1c6a07cc173930324dd2f26032926680430224032870b0e1200845e48eb5012a4f5c24b8eb11ca60ffc750803f08b60dc46bd80d9257a0b5417882fb1cd638f415281f904fa01dc5f287b0a57b02543858709092e009c9cb86889d6b2f2404480651d7e3ad416a82f105f60bf417b8e6b1c7a3a5472980e103f2071c75884c524de17f47664eb597923afc04487090d121a6473581671d9a394c95e82d70e121a342fb8eb11d53038426292be979302240e493c505aa0bc417d82fd17923a2c72e8e2f27ce3a5a5e4d3c505ee0bec17882d501a215840e4802101121c2c3848ea909260dc4252849707ea4f8c9f693e509aa134c5e48ea51d3a119c75a4ea588c2116c75253e580ca1c2434185f725be4f9471952df80ca132c96f93eaa7db038406c8d66a7d7019440087a5089a116c67c8e30a7c7072404480652702393472580d90072132c9f14ea985f60bc416a8e631c6a3b049f38ea88eb31d6444093e98f7e0c2a9f3c0e1099617f495f53e583f21c2434185f7047a49bc3d285a111021fb41f153e388b64ee29eec45b0cdd4f4e347830aa78b1584384870d278a1a249e98bcb8e161c249ee4bc98e1a2f2c2cd8bc8a7bf4a4473153c58ac2008438587090d121a3434c85f702ce4f1446c93dd812a125c013939691b31c24344869902ce4f6c46c80d500de4c6246cce630e261c3c38688d8a78b07240448e4d27024f1472b84cb01b20b6c95f41678e121c34049829f004a059a46cc08f1aea0b3c15288d8a7b7398c72787130e1e1c3407593d99aea0b3c9d5c2a527414e5e3858709012a4f7424941678e261c3c384870d01260a6c14f80d503fa4f62010c1670042034c17e93db1d29) (ReplayFast.packedGroup 6 0x4d9c0b780ff1b6d1dd6044806501921da444787bb0e12389c3ba93f499cf39ac2988db699c71c2c3848ceb19ce19c46714bc99cba38e4738497992f22f241768bd508ee1d325e4cbc925264a4498d8bc6979325e4176870d07de2f244bc82ed26ca01bc1808021011201949e693bd01921db4440877d12f64db4750898092f7030407b8bd512f60352750c70b0e1a4d2a4c0c70b1cb2392439680f71302035271cc70b0e1a0e943968bda97934a444bc82ed26ca0084044806508ee4eec064876b0eda2244440880f10024e5c75092c30ee22f2471c931107f63a747644ea1811201944bc936505da11dc9dd80c900de0084385870d26963a829cbce4901822f5474e8e8c9d4300843858ea1271b1cb4620536f8a7616c24bdc97b1d194db6176936500de0084385870d1d6216c4999934b874a242495253338a5201949cb8db4a5871db444088010ed62244407878712f24d94010808900ca1c2c3b885b10a522f242258e3900224f023b8c02101123b3c72987711d3a3afa756d34b03bd3a761fd93b09c731db4440880126ca4ccc7274bc7838e072474a49798e1a4a3c4bc4aeda58603224bfc2df24cd25e64bf80f7004211dc4bc8e8a92f71c2c3848093271a25ea4bcc0c11c5e1c2c35e86b50e121c342ff861312ee25e46708bd719ca035433482eb19c63924187827b15d925fe010897f1c7211dc5e38dff8e1616b401081610e261c44384874d012a124c1b891eb23de13440db8e9d1bfe3ab42328a88978f1c2c2d6802102c21c2438684cd0e9a02542498bd523d613441758ea526de2f1a71cc47724b63b3c26693f692ff071c044806512fe11dc9ca80c90eda22043be932f12fe071c044806508ee4e540648769111e1e5438585ad0b6616c4294816323de077c6d7497f80421c2c38684771c7238f4720872d01ee2f6c4bf898101aa0e949b64e39838e02240328477272a38e406454079ca64fce07b93fc9c73008438586bd0d6a1c24386861327ee501c2ff897719c22f5c67283a50e5a19a472993f319c5169671c85a4a80f0084385870d1d9e3a84a02c3a528071cac5ed54018ffe4ffe448880ea7fb024c17580d4a7f7025424953f981e603529fbc70b0d7a1ad4384870d1d623adc309872d19ca2f6c674897f0cce0e946758e4d27e70bac9f953f580ca03243b4888f0eaa01dc002926ea7e71c24386809305360c5e18b80d48b4b1cb42d246799c4e19e46af53f19ade19e47244e398a5638e2962c0c9258a05129f7c0c90ed21db444788810eaa200403a800708954fae38593e4a62f1af435a870905aa4c5a9f2d1ef1bf500869f18020a527058494953e38e164f862d886b50d7e14ea9eec4cd0e1616c4294806527ba0fd41fd93df26064c4422853df8e161c2443e53dd899a1c2c2d8852900ca112c229845f0bfe38e248ac06f12294a5e3859296a7b71c2c8f78df50cf2355a9e4ce590cf235fa9e3c2fb25794f1604a870b0e12125c1ff85ad09260e9438684d11d4a2eba3eec47d0fb94ede3ca81dea75b0bc495253a38e1616b42d981c700ca131498891ef1c0201ec68481dea7371c2c2d8852900ca373c9cbc0ff02894e4e03293d482c7071c0448162a6d701940038076a6c34c0c9cd4ec980ca1c2c38485b10a52112c229845f0bee1a347644e4b812a1c2c384849707fe16b424981610e261c447268e4b08b60dc48f784d11ac606dc6fa818714e54cce9b283fb00ca1c2c2d8852925ce112a997c0650e1636cc2d880ff0a52051297dc29d05420c1296fc06526ee05246db52d383e649ba95bc2eb053e0094952c0f701a94a8e1748089038e1c2c71392a31b693a9e7538452a54716c407f836d1d6b14a43a84ea78a5216c2750c76d11021e9472c8093268639041ec939500ca4d840fa823b06da373a5f4c36d24e12f9e33793d11c9919be262866e97c70b6c1728e28921b1c2c2d88529038e02240b38e2702c636d20b3c2f702cd19be9e88e4e88ef1c24178933282c703fc050c36d0ea1008601080a102c619bc3b884771d291dc64868089038e1dc2486c0d927911dc676782e30e121c2c75884cd012a01940648769111e1d843b88e6b06e22f2c6bd47719d9e3ac426682e300ca03243b688810f4a2f2476782e31d62019471e81f90bfe090c1b68dca8cdf00840508ecf02c63ac426680950112394c9a18e3d05ce17fc3b892a31d2a071c33747718142394c0b180e1278a0bac735466f8ee219bc75847718e163ac422d91eb1d41058e01080a11d9e0224384870d1d7e058c06b80e101b239ac6bd9291011e3a5433c8e530c660e944868771122b0bb406a477181c239ac06c8d7b0cf2394c05d8ecf1c7a07e414287b111021e943b885fb1d991dc605d806519f11a4e2ff8be28cf30bac9b5416381423afc0b18e95004211de948874482c700840508ecf02c64d949d48e5282c700840508ecf099202240e3806505d203243b588910f5e38f40b18e530c660e940fc828482c702840108ecf099202240e3806505d203240b18e6b0d260ba4930416381261dac44887410ed2223c3b080a101120194384870d05d64dac14d829f1af60a840f980391d6a026c23b81630029028601087710142245433c8be701b24adc9d14be7814200843b889150cf20304171809524b6072404480650e161c240648769111e1d845f392b71cba)))) (q (q (ReplayFast.packedGroup 6 0x2366048927d0302008c08080d501d203cc0dd4493a52a1d521d6c0210e161c243868ddf1c92024496c818082db072c0e78dca804300849899291004305b407080df00420eb424988d9252e2f2473548d980420eb446c806f05da25ec010816d11b2124c06b870b0e1a0e94484891491b3124c010816d01b20eb406f870b0e122c0c9f58d6f01823a541b892f28cf339044898eb68b4b0de49c54493804205b407083ad01be1c2c24993ed252e39747388e45011e39ac9a1872d1c5216945858ce48b4b05b40708493075a4fb40478e4526862b8a249c02102da03641d680df27b64fc4249806f26ca0bb44c08e52892705b406c867901be4f6c1d693c900424fdc38586bd0d6a17fc309897719ca1cb4a0343ad82da038401084771cba4e2c23b816d01c20eb472e83a50e1a008438580d727da023c48380d505f62a220b6c97902da1d14928816d80421c2c38685a502da11d61d28bb682db05b423a925b01823a542668dfe88eb16940b6849300de0bec95e84751d16131474644758e121a2495e80210e161c341d288d917b2242423a80d509b22f32249c49316063a2a544c6c10d6a0e02249cbc70b4a05b401081610e261c443858709098a132c5ed8e951d1a16b49f591ef012a0dc48f5849309a206dc6b78ea5030e2a225edc16d099613144bc8021074a2f6c9e293a297b709d4389870b0e1e1c3475f8371059e35ec5e5c2a515552f1e0b68979178e0bec9e692bd098a398a5e3c9791cba2c0e010880f8d821ad43e9c381271516960b680210b4a496c3b884cd1bfe3ac23b8c70b0d821ad40608e5901264d0c9c589eb07260de2337d2d51ce116960b6897902ce3934265866f1c96394a1d6c1671c8905b64bc816d0e8a49440b6cea112f200840448065178e0eb49b2939f01921dac44887870f5e203c2d28b030ee23a2c9cf8bc701121c2c38683a5121205bc0b6800f01fa03fc0c1827d05420a94151930f274e1f4a3b8cb030b4a2f1c04480651d4225e41d69365273e03243b58891101e1da4447876100421c2c384877101823a74746809506e22f2c6b74771960616945e3808900ca3a844bc83ad26ca4e7c064876d110220043b58891101e1ebc3c380210e161c2438683a517b22f6c484816f02da004400780fd030609f415082a505461f4c71c86711d4e1dc23e9cdab1afe389402d87d2960716945e3808900ca3a844bc83ad26ca4e7c064876d11021df4010870b0e1e39647248b03266616c4758872d0d3a395c5ebc69119d52c0e1d693651c9216945e38ea112f24e7c010938b26ca0224385836119aa36d42d880ff1d6916965e3808900ca3a844bc83ad26ca4e7c064876b11221ebc3c3870905f61694581868d0bee3a2c95f8e9696070bec037802101121c2c384870d074a24240b7800f04fa0a9495e868d01aa23642fb80eb1afa3aa46b945a585f64d94384868d0bee393495f8e56875b2f1c750808900ca0eb49ca80c90ed21dac3b6888f112222043dd87870f5e1e942d28bd71d1600849ca8bc701121c2c384870d074a2f640b7800f04fa0a949878ce116063902670cbc7011200841d2870d0e162f6c0328cf91c1a4f0a5ebc5a51d162f1c0448065075a4e54064876d11021df44bc80210e1e2f5c720932f252638f25ebc5a5178e022403283ad272a03243b4888f0f763a844bc80210e161c3c3848ce117ae3adc7068ce90cce1a746754e0d8cda0c2a670c5a5075a00843858e5925464e347584bd7812603243b4888f0f761c24386926f03e64bea2d2cbc7011201941d6939501921db444087a50ed622443d787870ed2223c3aa8ea10b4a2f5c1d28e2f272203025ebc6b50d7a184c01080890e161c243868bd917b624240b7816d17ae003c07e81830ce209f46d593af05420a9402e8d7f0fa703ac05745a58d6a0eb435e8613272a2f1c75080210112019438587090e1a16947178e490182024c2ff8ce124de33940f986690eeb0a7415092628b4b00841d68bc7011201949ca80c90ede21cc422876d110220043ba8e4127ba169471e4775875a2f1c0448065272a03243b4888f0f763a849e986b50d7a184c010870b0e121dd42ff921119c51dd6044806501921db4440877d1d424e6c76793e71da10eb65e389790fa61dd49928e8b01120194064876b11221ebc3c38ea100421c2c38683a5121205bc0b6800f030609f415082a50546383403280c90ed2223c3dd870927260eb23bac9790eea4b7e0b38e488eeb2f1c750897905b6059c3ba8e5708d239425e3c1c7037a4fac5e347d3a5be25e49928ea100420224032870b0e1a03243b588910f0e1ebc3e98e2f074a24240b7816d001e060c13e82a1054a0a8c706cd5f25e238323e9c76d11021e943b4888f0f76019438487d2a5bf3a849e893171c92071c97387749d4325e4750874524a23a864bc8ea11cc14a4e396869d0e161c2467486bd0d6a33ac3338ec98c163392750c9791cba071c0448065252639c417480c90eda220440080211d4239c49ee8ec8a52725e472e81c725263a869b28ea0a52725e472e81c700420224032870b0e1a2f8c71480c90eda22043be816725264d9ca018e6a9d433a8472252c380ca4992949c70b0b6214a496f5211a4223382764c6b50d7a184c3858e5d1c5239c4735872d0bfe3392750c08900ca25e499280c90ed622443c382750042) (q (ReplayFast.packedGroup 6 0x4a9a24bc4c51d1501ee03b8dbd00f607340df93eb1d2901ee1d680771cba00846de8ddf0e161c3404881810202365c4cb8ba90eaa223c3bc876905b2023407c80650192051426385290b623a5203bc3ad00f601dc9b288d9278e2c0c384870b012a008438684970e121c2c04a870d0abe0084032870b1bb236b495c8ded01c21334064876d110220049ef83f507fe378422d844b0a5214c42d88de880ef2c0c1d68be300ee398471980e117b501de1d6807b0e121c2c04a870d0abe2f8c03b802100ca37b46ec8dd525ee133407093df07fe378422d93f50e7e002c11e4077804201949eb93df00620ffc92a8de11bb2378c6ea8dd7007e116c07080770eaa223c3d0890719f101ee010817d00f61c8c9b28ae300f61c8c9b28bd50e161c34048818102020eb44cb802102fa4dfc3a4806500e21d3475b8d9d1c9e00ec04592730192496c3398ebf23de055c4fc474d80f61c8c9b28bd50e161c34048818102020eb44cb802102fa4dfc0328071011a1d3406484c7099211f476791ef02ae27aa3a6c02102fa4d940328769111e1d543a68633260e36323a6c769111e1d5403293071b551c8e3858aa5075a01ec9ca874d132e2dd403d9395075a1d34010817d0e4609d43ba84c908fa1dc23bad33b011a1c2c3868091030203e44cb806501921db4440877d0eea02345e4477580ca36dc4c08e288e471c2c3868091030203e45e387228e9b00846f68bd51bb237946ea808d09921d340e58dac8e9b0384049802102fa0194384870d01921db444087a51b5a0db4576823b0cce07cc3ba474980f60eb4010817d0e924d945ea899715c64dfc9f18bd50e161c34048818101f21d34010817d00ca25bc04680c90eda22043be897b122618cc9e58144922701944898e5292f72a246e7496f80ca393c6e18ebf011614c496247fd9cc639143198e708e932c0c38586b50d7e4dbc03d9395075a1ff404889970e161c340c080f90e9a01944b780c90eda22043be874900f60eb49ca87fd12de1c2c3868091030203e436086b50702265c3a6897b132a4cec5e4c2a1258525be35f86b50a7e1af4309808d1d86370c75f93030a6225ba4cace6326ee36dc673808d0ea125ee3fe89970e9a01944ca897712f6022c9b047fd8e9a00843858ded1bca37543fe85ff011a00846ec80e1257e37aa03dc0210e161c3403d8bc900de0bec6f1809124fa060406a810117b12f263858aa5075a2f24048927d132e1c2c38681810046040466a82f701f22f8c0328ceb0b6214a46708e271b6638d404581450efe21cc3b78d73019135f61b6814a9ae71b0435a8381004205f423e938a99d70eb45e4809124fa265c385870d0302008c0808cd505ee2f8c0328ce11c4e362c71e808b26164a9a670c3ad00f62f244cb8be317b533565ec80d497b72fa46e04bd98e261c445ec4bc997c600846ec8dd501c236b40e58be880f71c4c388870b0e1a01ec048927d0302008c0808bc905f603545ecc0f501d606ea5e4c07b16060eb44cb8be326320bdc4ca8b759c6a2fa46e14b038e162a9635a86bf26de05b24cbc0df01c24b6c9f6499587f613140468be30e161c34048818101f2019406487690ed61db4447889111021d543a0877d0f4a26544cb87499b661d240a249978e161c340488181020203e403281f9002a00ec6c0836d24cd2656385870d012206040808d8d1752389a03dc3ad00421c2c3848dd91bca0b6c046807b05f61a342fb8deb1d521ff60e0816d23de374203dc3fb098a0eb40108dd901c226546f3870b0b6214a4032845f08961ff4447875500f526560108dd5011a0b6c0b68de927ce37aa46cd325273e39121d6c02102fa1c2c384870d08ee23646ef80c10122060401883ad0c664d121d6c8d9075a0bac72448d988ee26549b282ed11b22f224cac0210e161c243868995132e025424bc4971bc600c40c04997932a11dc9ca802102fa019438586c10d6a1c344cb8091030223641c080f905d62a942d885290e462c0c3198e351b8607e41b681470efe21cc3d3930104852c0e7278db503962f1a391c0651b9e396472081cb06da1c8c5814aa585d61c2c3868091030203e4010817d00ca05b44bd8bc71c9a3ac471a8dc303f21cb41b68b75028609ec3bf8aa510e60c3c3d38bab0cce090a5e3c70b0e1a02440c080f9004205f4032808d099218cc7138db506da050c3bf88730ede032406f80d91bea4aa46b1497b82da1c2c3868091030203e40328e591d9e2c0c045925b0efe21cc3b7897b0191265e0108de2932b1c2c9f086b508ee1af4309939500420194385870902da265404a849700620fd41ff92551bc237b46f492f708b61334396844d132e2004440876d019203641b88d54932b1ad423b86bd0c264e54010817d0d821afc3a6899511b20e0429f82eb12ee022c5ec863326063afc6e1872d178d2f66385870d0122060407c816d1b9e4f2c720836d0ea225ee06f80d912f5265635a86bd0c2600846f68dd51bd22f5407b872d0bfe024c175899501a9236638987110e161c3446c4bd580424eca5e6c08b0ea12f26010817d1bda2f548f94bc78a62336a4bbc6b50d7a184c729897912ed2c0e0328dcf13023902571c1cb1b9e370c544c6331b6926061b6814292f7382c9548d7e92f339642ff8e2692ef39647138db50e5a0db45d249138a620512483c5fd1bd5) (ReplayFast.packedGroup 6 0x1ad41c08daf06da1ca45c6466f97c6071c044870b01c619bc7208aff0b5a157c3cd88730ede03240338db28cdf038c0e380890e1601a433784c915120322337c06901c6071c38585ad0b6214a42af879911021df46e780ff1af9157e2d981de84fb19e403d866f100209f42af48018e161c3c7058e070ac21cb434e8bd71c1109f6400827d0d7a1ad43098eb10bfe1ca462e480181c601a45f181c701123b3c92d8561019216949c5876d06c222043d28265047607d4712466f80421c2c6a58b09271a351a0b1cbe3038e1c2c7148df70cde01a413e8e6b02c616c429488011b6e4ddc07f92770295200604987090e1a07cc0fa829d056e38523f5c0690479058e3858d6701b616c4294816288eb024c389870f0e121c3494d829a85ff19e403d82ff108a01b423a808f100111d633c807b0e26203c388870f0e1a0b3c0db89070fd611d433c8be30e1616b42d885b3132d241e5f18e271bea358c034818712f2235e39a8a86908b0084384870d1a9634ac31983a5177d11d623a855e901f39149d48e7080f719e40b3807a9003039406a47eba756357a3dac7130e1e0b3c0108d2b14f634b22afce3d04fb1584407407b8cf22f8c0e380890e16157c71a8e4f00d207e41d287eb04fa47bc0108d3f009a0e9471a806917c6071c03d88910ef61e1c0a98dc326f64d623c3c0ed00da02143da81f080f7008469f80ed01121e1c3d7807b05424b8c92e81831002367213ece4f1cc61c4c385870f0e1a0b3c6ba82a501ba2aac13e8aaf0f5e22443b580c90b4247bc75f47eb9c9e0e947318be3038e1c2c3868e0101c62f143ba85ad0b66077c3cd88730f821ccc18547b58d7a1ad438484db12251dd6385870d176e2f143888ebf0b3616f45dc46939c9e398c389870f0e1a4f622afc6790e261c2c35e86b50e1e1c2448691ef01ea21144848775011e157c036804d0d2616940a98aa48d270e9407a870b23de2f8c0e385610f6a22443f5870b23de071c34993888f6b02243c387af120e01ea2afc70b23de00842af8d468eeb0e9433c8be3038e0224389870b0e1e1c2438682cf15c61dd415280dd1556235c556856108fa38f406481f90f692b8e010870b0e1a2c245e58d1a92130e9407a870b23de0084389870f0e1a1afc6968e6b00da15842d2890902a609941658e1515560a9c6b3804d0166497404291ed249e364472f8e670a1e2f3a422c0f50e1647bc5f181c700421c4c35e86b50e1e1c246958e451c4e394c0368069098e15842d28153108a023c0268aa5810a0994165860f0166134c3414845804234ac0a9870b23de394c07a80891ac6037406487690ed61dbc447889110e61d843c38845154a07ac2d985a31ca214b46da4aa581ba02240c1816b04ca000c6ad809a921b19e45f181c701121c2c384870d121a389c7148df3074a038c47f8bbf176e11f42b080c91c7a2a263b485ad111e16cc9db490d8cf22f8c0e380890e1601a423a85ad0b6216cc4cb890d074a07e4544880f154a3814384870d177e11e45d884b909a237f45d784631c112a9603487090e1a038c5df847908fa2ec426a93d50d052a2633c806908ea2f8c38585b10b5a16cc4cb890d074a399c40787090e1a2efc23c8bb10972134472f8baf08c639ba0b1c1631b6d243638585ad0b662f8c384870d1c8a37d4071880f15122efc23e890c9513071c04486c10d6a05940ee879b10e61dbc064847d07022e1a4cbc52900d2071c04487130e221c3c384870d059e06dc4bc83a503f2265c4c08a891aae0a9406e8aad04fa11f49414a89874a2604384870d01c64e845df82a508fa058c6a94a7b80421c349d58d1a932f0e943868df71ace061c5354979838e022438587091c8a358c6fa818701ba07745408a7b0f3611f499a47ef8ede032223ac0690cf22f8c0e380890e121c3423a896f12f20e944cb880f0ac2381c0718bbf08fa03243b5876f112221cc3c387af0fde01ec9c482a306c6387c1328e82932f1b0435a8e6b132b15843e94979812e1b0435a93810fa525be38987110e1e1c3416781b712de0e944bc89810ac24eac6bd49818e161c345db49798e161c346fb8d671cd6061c2b08a6e92df1c2c6b18df51ca6061c2b08a7a88eb0084385870d1a562c2423a49138c1e1a0a483c2a125c649740c18da3100303f40b447758e261c3c167870b0e1a359c6bd85611556356c13285a58d821ad42d2477180d24dca33cc70d0cf21c2404992b68e9b4ba404f46938ac24efc1b68e3c8cf31dc423b86c10d6a0e0401086bd0e12184c33c8d351d1a38bc74580c11b7a17fc319874d174119e635a84770d7a184c3b893b30d820e0438683a50cf238d46e18ec326060db45b746798ee211dc9d986c10d6a0e041d286790d6a1af430987090e1a1a4c7208633177d1a4e384870d06da37046e7897b0d2519e635a86bd0c261c243868b7116de18cc33c477188ee1b0435a83811c92389c6da836d1cb21af435a8e4d0c2625e43948ba48e9b0d9c1338e748e9336cc1b18dba8e470c4406a46859a2a1fb22afc56100421c2c38694051a690eb671a83631cf901ee13e800f03f205bc71a85611c7901de994868480430084990870d07de0086010870b0e121c3403b8ddf012206040189345004201dc6de8ddf0e160eb44cb9327011a01ec717936511b2125c2af81cd037e4f9474a455f80ca))) (q (ReplayFast.packedGroup 6 0x4fc418a80db00ee4e54060933f0bf649ba13ece490c6611dc060416380f60244384870d02c609f21d6c5a5271509f603d86c10d6a0e0413e826708ee098c07792f902b21af436082090eea01b40b0817d01221ad435f80850ef2102429d803501f21f749708e7d1c36370c1d687d51b391f76385897b0e02072c33c84d10b561da43198dab1d0e1f5471247d381f61f523dac10100691dd602780910e261c44385870d26811da64bb8e4c8e034e2c4bd847916f20db471386331c8101de38480768b4b11e42d2867916f11a4e23c8b788cf30d941b68e2c8b4b36cc6dd836316f10c0e03380691b6509f60b0817d01220084384870d1a7e11dc6a586331a56058e1759339053d01ee01087130e1e01ec9b281631bbe37946928dd71bc6131413e8dd90606096498d8dd3059637a4151872b158d0c0e6ec8de300d6377c9b28dd705c2008469292b91ba2070407182592662499213ec16300f6008412e8d2482c701ec9b280210e261c2c387827d02c634d47468e490606397412c8e1905960a8c55c856126363a52181c0210605058e13e807b26ca1c4c385870f02c616941d2867904b20b2c38091ef0d251c063868e630ed2386a349c3a50e021a4c3ba47878546385a3bac70d1c3e1da61518aa68e0339ac349c561130119e62d283a504fa1c2c3868bb7004248022d2c07b26ca058c46c81c704fa4ae401087130d5a1b0435a870f1a563914727825f04b21c0472382cb1c220d5c2d2925d1b1a0d0494e8b2e8b4b1c2c6b18d5b01ba4cdc55c88db08fa49922afc033087d09f603d93652572157c13e8e8d1c921694060863301824d947248e5d004234d4389870f0e12096434e8e971c320b2c34882a31609169672e8dfb01c606f49b288d90e120bec24b8e8b00d61a24347926084fb157c03d936500421c3c384870d04fa34fc7278693074a2f145df87750b4a3b0c334869d1781169602693650e261c3c38482fb0d121694335c259059509f6389855f00f64d94387870d0cd619e43b48259059609f49d48e2505464e823b4c1c726ca236495c870f1c8a39646fa84c901c61a7472b8691125a498233cc07b0abe1c4c33581c726ca236495c870f0e120bec344868d0d1e19e43c383a50f6a093412c938b05961f4c3ee85a50ed220046fb80dd1aad200607180db1acd1f4e38688fe8b4b03c438586b50d7e023c05984d50b491da60648769111e1d843e98df71c2a359c0c38043054e026a3e9cd5b24c51ed6388870b0e1e1c24386804f009a4aec0298d83098629bc538847914d91e1e7228df517ce3934071806b24c119e617d80f126ca01bc4b7808f01a919ae9b280210e161c243868d2b0f6a0e9442282fb177e2edc3448d3d08f22ec46a484d309722ebc22c8d388abf01ec010830302c701ec010816308ee01ec12e855e8b4b14ec2d5455fa6ca2112181c25d1a69058e12e8d3e80f71c2c33591ef0cd601ec6ea8de5011a19e46ef86c10d6a37a40b18ded0e5a0c0c1bc855f1bb90c0e6f68dd90042349435686bd0e1e054c13287791ba61a746f585ef1bc21a442ef8d0482c737a46ea8ddf0d821ad435f816306f237742d28363171a167c29c8b7c82c737546ec8de9273205b40108d2517c61ab435e870f02a609943bc8dd31bd617bc6f085df02c60c0c06e8d55009a1e1a181c1f500d21c2493792630bee0a8c3e9868c82c73764389870f0e121a3c0b1868906060bdc1658abc8fa70bdc6eb466b80f637540348de5011a19e46ef8be31bb205f4384870d1ba20704071866b276637b404984c901921da444787bb24ca0c2c150866725a60a72335cddf1baa05f436086b50cd611f43e9466b81c60704046866b0d1e058a335c0e3038201a4930416380d21c24344868305ee17dc9ce407b8cf21c2c03d8e8d02c647bc335870b23de3a542b088011cea1b0435a83790ac238bc356870b1d221c0c74b86fb173a0d9c6de4801804234d435686bd0e1e054c13287791d1217cc9e88e191cba1c4c385870f1c920b2c1518aeb0bbe3a5a3bcc05323d9058e03d86791d1a058c0608e5d0d7a1ad4387869d0c164c1474b466b9d2a15840608e5d0d7a1ad4387869d0c163a5c3488ce282c739746fd80e3037a38bc16c80690cd63a540b181f925bd058e0108d3501e20b6403481628cd7022438587090e1a131c2b0926512422edc61d82a104f64794724416382c61a3c335466f85ee1a32335c0e3037a008469a870b0b5a16c42d985291b7a03fc0a28779111e1e543dd81d90612060c0c382a125c635ba0b1c1bd00d21c2c38486830bee16c411e85291b7a1ea407f88470f02051203dc70b02c647bc03d455f86c62e3217fcba30ce22e9a03dc07b0cf20bfc7618ebf0e5a3b0c7318e350d7a1ad4387866a85ff01ec33c866f05fe157c35e86b50e1e1a7430593051d99157e35e86b50e1e157a337c6c10d6a2654767466b8d3a182c76086910bf6343a2afc69d0c161c2c38485610e5a338c674866719c90bfe7388e6b0ac21cb47388e290e161af435a8b0b1d9109f6384870d0ffa4d9c5df41638cf201ec5f181c701121c2c0b18e351cc63b0c700806901c609f475f85ad0abe1e6c439876f0f820324335830a84fb380476181c701121c2c386925b0e5a03246208bc50ed20594447879503ba16d475d41638cf201ec17f816304fa19bc7058df30d82) (q (ReplayFast.packedGroup 6 0x15f6385857c8aef1c2c2bb408580da0212058c08f016102be04780ae816b023c05a45ed8d9a17b22fac6cd0be917c636685f08be71b342f945278d9e149a291c6cf0a45147e367851e8a4b1b3c29246498e121922326c7090c991916384864486b31b441ac435f8da20d7a1abc6d106ad0f2638683c8878b1c341e243c18e1a0f023b7c09123a505ee048817a82f302440bc417f812205fa2bfc70b0afd1db623980c08ed71b9491647638da248123a4c06f17311c3e0108d428e07008469f4701804234f237fc0211a711a160108d308cf300846a44673858a1c82335c2fd01a901ce9af80728b4b022407e818502d1125e2ea803488ff194c390447d90ee1eda0d9c0e1175106c60d9871f036111ee37386fe88eb0b6c071830487bf1ef43d743ad838e01a41b693588607053c0f442ff8b661a3c275427d8b7216a211ec06500e506062d685af0a0615f20bec0f509cd05b642387f082cf0b9403481c70d0a4e22064c7a511021fb2060d29100ed01ee447878480ef008438986c10d6a1c3c386807b02c201dc11e837b02fa030469f8dc326f62db406493651c9e09ec3358aa281931b0435a807b047a0dec03b870d0182370c9bd8e631d1a2db403382db02c205f471a81671c024aa46ba80dd0192393c23a82f715fa3b0a0b3c0c100ee398c11e8e350d821ad403d837b1b864dec7468b8d0e1a2db447c81cb00ce0b6c0b0817d01c60324727933b05424b1c33981671d850326933827b1551030603d816102fa0244010870b0e1a0eb40c08023019234d4076816d26ca3924319827d018105b603d83ad255203246b7927d032a365c0208dbd00ce01dc72e823d1cea1c2c3868091030200bc0c1808d0d821ad41bd86bd0e1e1c24717836702da392414f82f701821a743058e970d220bfc5d5416d85b2037493382a5268d03261d6807b24fa0654954808d02c21b0435a823d06f605f403b87130e1e1d249c5847d08f203249b288d9059e05b403381cb060609646ad8aa306ca385c6c98d6b008e03743a6430380f601dc1d6816102fa03249b2874901da1c2c38680910302008c3fe827d85f603520b6c7130e1e4d94167808d0e1a36dc6c08d531b6a010406e82a50e022b1c55383df0e99032603d81610d821ad411e837b02fa01dc9c5847d075a1d24385870d0122060407c927d2552023438886ad0e1e1afc181827d17c6169426191ef0ef211bc0b687030a72078c23f81430efe21cc3b780c9092e037423d8d78892f39ac733852d171e2e6a23fc6b50d5a1c0c6e3847b971e473a1d6c08d00f61b0435a823d06f601dc33c83ad1b7a37ec73a8e5d00ce06fc23d8e2f26ca096446c8e491c320a8c24b92c688f705846de81bf00ce02340be870b0e1a0d9c16c8b7f16da11f496382a104f64cec72443ad80f601dc11e8679011a058436086b506f605f49c5847d075a4d9412c88d908fe49540e588d902c21b0435a837b02fa03e4080876b08f637e46f887631b0911ee0e5806701c611ec93283650f0e4df23b5c1cb1cb638546c8876386ca1f5223fc08d0e021d8a1d6c07b0d821ad411e837b00ee19e41d6847e88f71c34071926501922db43b6827b110236343be8162875b05840be83ad0eea024438987110d5a1c2c36086bd0e1e1c3493e8181005e04040dd8359015a08d425c85ec847b01dc03d8021047a34fc7468e631b86097c1328be300ce38d470d836d03ea08ec3d488470ece11ec954927d1aea060c3b4c08701ba0aa4021809a88f701ec03b823d004234fc12f8e3504ca386c0fa8e8d17c6370c033836d04761e8444787bb0d821ad41c08e6302c205f43868e0101c62db4182827b05424cec727423d8e261ab436086b50cf2097c1328381047a054c93e819506ba1ab435a86ff074108f6181847f1b7a38bc6fd8e5d1d2e38640df80e324aa07d416c808d02c205f407c81011b2e011c3b4926f047a11ec3a547698bfa3a2a23fc6c10d6a0e04046816102fa4e2c23e847f06062f8c3b180910e161c340c080f902021da46f98df11b0a0db40fa804704761d2e00a874b0f511da6385870d01220604080927d0306072c5f18303250e0c0c7148d911c2a4ddc0fa927702c51d8e6d78db71b620704071926505420a8c99d8db48cf3008469a8d2d0e920b6c33c4749811a49f40ca8183255200843858d2d1a464a2c68d8d1f05b6019c0e580410e92026c3b188910ed6032426391ef1a8d1d2601082a1054a4cec695470180d6370233cc0211a5a4c346918d2703964be468f80fb0042348c033808d0e1649f40c181d70f321e6c44088730efa1dbc0a280c90a52131c2d88d4682c703ec0a1407780f6058403b932b04ba01dc9b2816288ef00c421f434181224a9203bc07b0122008438986ad0e161b0435a870d070201dc954927d03020654017867908ee36f469a8e2f1ade365c724826704c64cb473a83591c324d441b3834088ef0244385870d030200bc33c927d032a4aa40b0817d0e221ab435e86b50e1e1afc0b1826326a217bc23b91ef0a7214843b4869309861c047618dc31aea386c75f82a70e5a2ba2349c031003611bc21e434186822a6a33cc7090e1a4d3a2d2c693271509f633c874882c7008469f8d2b0c6611dc6a5407780f60c0c0b0817d0042058c6de8d351d1a38bc6fd81bf011a098c70c8e9703ea09f413a933b05d6) (ReplayFast.packedGroup 6 0x37e635b85ee9bef1f3c1a14df58b0613f42904df3865648326f8c81f109e178435185109bdb10bc2924deb84560d6a6f4c8210a21379e41986389bcb1b0c2f785ed00be100421c4de389f614826f0c32906b5377e377837a9bbb0a3c1e34dd990421f826ebc5c90c8937562c2848b0aed374e2c38dca9ba320044084dcf8dde14e26e5c1750af1371e214921c9b8704c42924dc18b9a172c01a4dbd89fa15da18bc30f062d36ee1e6872083cb079406a4db782660d726dac1270a4136ce08781909b63206c3dc82aa9b5f08ac1ab4dad851e191a6d5c5c90bdd368e14783c09b3b205c41e4d9786420eba6c9c1fd05313646046808b1b15363627080d49b17170c31c4d85826614826c1c4f10ad1360617a83bd07e535fe40b878e9afb01a440292b5074e4b7400587ea9af70234264883e9af316142be4d7580b202c26b9cd75038a35ca6bacd75208e07348564d758396071c0e7904c97af03d45eb4d738392071c83b4d6f87f611846a94d6b81ea03526b3c18b0135358e16d83e09abf173c3224d5b85b637340b683e09aaf16340dd4d55807e116c6a9c44d1a97124c03a4d49809a02c26a3c2f10d321a1a6a1c0cf154a173c3444d3f86ca050a5d1c09b174607620ffc6c903fe00d42e5823480e707040394d3d83960db40a14d398a0616042d385769a6b04040ca817892df0b7c0fc896e974319445d04d3182f249ec08485769a5b00f403a44978bae125a695c5910e41349e1e983569a4b0db41d692750475338e1b68ce29a47224c21c47af86da1eba68fc4fb0a3d29be1618a6e9a37212468ac83b0ac5343e194835699f301d4675d35b013933a6329864a99cf4ac49464ce58b9217b25eac3ef07e20f3c5ea47af80d21ebc0b14ce381f6050c3d7c781074e1eba670c36302cd335624c809c97cf1a6418d469b8d361c825f1c5c10bc92c2e06c8b0a97b70b8c96e4bd981e61394273869b23ed2f5e2dc81ee97ab0cc49064bcf87aa196c1684bcb85de4a925e4c0ef178f01b406a4bbf827205040818356976f1a2c34485cf0c952ec627d924e97530fdc2254ba787460fba5d1d2ff0f2d2e862e4864a973b1ddc3b24b998c9e192a5c7c46f09c92e1e68481d896eb01ec0b5492d97ca1ddc965892d00e92dc601c8187037a01ca5b7c32107512c2e01c823c96130514582d2070e8d2c0e0d6872095ff033c1f841af81d606bc25d80b095fb00cc21d4aed8d961c82575ce3f02212ba60a292b10ee52b8e298814a955f20fc9464aad8bbe0852555c02f04692aa62878112954b0bf43454a9b8b1e1c82544c1ff046929ee36886cb074129c63a787c494df12f405942cd8faa0e1a164c2cd0e3a0b22536c2d7261209fa4cbc05701ce0b140d480ae932b0bf41f8482b90561aa24c0d2b10f5125fe07f81bd0eca1d84965807b028605a41b083a307d525ee07584b9016525e607580ae92ef1954167496f81364d2413f492d8226150c0a249138072243611e89098eba1f0c182490786c20fc247fc09b11b7221c3b248d9835206ac39048978b1607ba449c40308021b22260c057058e13040594673858e19ca448c23d24da1ea2447c2d70609221e5f2823c910303d4272487f8b7207c21bfc2a108e90dde1bb86bb06fd0e2e37d838a8e9b021c3a6487980d249ba43bc06915d921d606d92ea90e70234754487185b24f9a39fc06b0e7d21ae0df92ae90cb022c9ab486385b60c2a430c08d1d39217e26392d690b3021c9ae48538e1a48520b1c1bf02c521460df93b4909706fc9c147a385be1e8a03cc06500f101d6032807482d302240b4423b80d208ea04fc087013d028e04380a28507022c141427f811609fa0b5c08902d505be044816e889f01ac227444d80d6113204dc0870135120e0468482889701ac225445380d6114a228c06b08a108fe034823e848701a4121424180d209020a5c067029505160338144828f019c0a3414980ce05220a1c067028512060468480813b021c04e428581160a12242c08d09090a06045828088f71b2c23d4849910e48e2414c8871051211e44388509027224c409474391021d0a422c88110bd20c644088308faf22043eb479f91021e7a3bbc8810eed20fe44793a48e7b223c39e480d911e21c23fac88f10191f9e3fa87e68f9f1fd43e747b98fea1ee23c9c7f50f2520d6425883e9057212c41548259096209240cc84b1031202e425880a8f23212c3c8483390ee21aa40bc877102d202643b8808901f21dc429474f912e1d3a400c89710c91ff644b88588fe71fcc43147f98fe621223f8c7f310691fb642388748fbb211c43047db908e1f6a3ecc87310651f5643987d88f3721cc3cd474191221d023dec8910ff11e76448879c8d5321fc354474f90f21aa200ac74f00291d1e3a380148e871d0c00a47418e82005239ec73d002901ce06f806500e51ede1d281c705c20f823d7c06912fd1ea607f8067255916960de85a48f4b1b9c92647a1879648f23c3c09324491e1604992208eff024c91147058d961c123bec093242502de04780b68167023c05945ef8d9a17ba1adc6d106b50d76368835c892302542484495812a1252323c7090c8d094e0378252853f024c14f429781260a5a14cc09305310a6e049829a8eeb024c8f1429d81260a721e1c70d0785148636785208af31c2c2bc464b8e12192a2bdc70b0af5))))) (q (q (q (ReplayFast.packedGroup 6 0x414a9a1c5c70bdd21d60218874a6831b0c35b853aa3cf008c00b813d02721b448f3533f9016222a99dc08910e94cd639c9334a6730234435533785ca2fa299ac7dd126d4cce3759050918722fc39888c2a663118422f903ea65f1f1c1a44611a06e11a4819460d8c221adc306532d8b1e378a995d32b08d2117c8be532ba2f611848c35329801a114a993c03911b602725cec18b1739424e993909303123eda993c18b030a3eb26f6c4fb0b1e37b297ac6eb25e94c961b682e51c794c860fa92eaa63b009c00b86590cae10ea98dc3cf07dd12061fd84809e03008c0bd92c524a5263606983f091cf239c478821113193b9e39c89369dcb3b547738ed3030e3b9276aced51dae06247804ed58316061476a53178422179a5cec09d173a044a6a9c013000a354a989c5c510554c4632b85ec882f105c3de8756a61f17042f0530d8cbe1c826aac6e9072e20da4a3c3f71aa925164a385410a9a25124a3c9470a8625a289ecdf71c4d44e60368f770bfe3d9a3eec7dd20c73bf491648b1917222c42a388b6a0a313ec29d4efd8dce16ba3eec06f0fba44f4844870701a64c2c1ca88a906da0fc48cf47dda6121c1c89c839f1dfa420422f80cd03e2414406f88b11172150445a908100de418c37980cd00da4e1c238908f0eba10942fe87dd09d21a3c3165139a61214bc383930b072a01bc89c80d311520db41f89194a6170e7c3834efd80da3dcc77e852f1ed14c2629e891ca60f44f42979062a60b090c93a814aa4771c2c06684e5238248ea981c6510921473606681f0a3830334275865909c9450e34c8270a28347048a091390bf2450a8e0d1cd237e17ec8e051cd8bfa17fc8e64e2f87aa38ba980c30104d94bee1e58720a3cf0f4c8f352f98b0e1c8297bc32906f94bd603792498b8e183a415c6e110564922979c6410c8618226b1c1c11ac54bc616c8d7ca5d70b6443c473f8e7e1faa974c6c30d8e0822973c33125c70f341e152e187ee115c22552df83ea4b6e17387eaa5b304f409b92d78b22147a96ac04d01ca0212969c0cf0d1912c625892cd87fe123a963c0fd031205aa2b8c57124a54b161e791e6a587071407f814aa57b019c0e68dcca577141495cc4070d914ade16f8242a55f072c0a552ad833a0502954c10124a54a8e419883c8bbb1f143e7874f111a177437e48a7914622d408788a6832702640c9529d89f64a6e37786c8a52f13fc21d52938dd20e5441b51ed88221a862e185e08d3f1a7c35091eca5230e3c71c453f8a0614fa946c40f0c4a1782945c4111be14a1e38e871b036e06d402a80b2a507122c261527d8b8e17b293bc6190b821784939c49d246f206442a4dfd8bde17b402f8dfc885b200431a441d883a10b401a4193832648dc28a4477803611da937c059016d499e793911b08b64472930d10f223e18cc893525d8b86178c6fbcdf710ad496e2058522a4ab16e4272524d81a2025404986b70dca19328b8c6190bc144b68b8907706ce44b291ec09501221ae42d7857ea473104c912c6a9244720942885221904a1aa290ec6570e411936325864d0c9e1a2a804c67b0d39400e8049003030e3e2a90ac80f0f95484e18f8344a4231bac29d52058b12378a8f1c5c30bc518de13d8636a29f11e42b15111812a02442c191e2a0d309ec23c914f20d20db488852018b8609ec8f9c4790c7147b628991e5868a1f3c41351e389fa15f28e9c39f1d85473e41987e2a15b203c2f04d6f898a35ba3edc7db0eb942164438798a0a710bc11a504d8052006436886cf027d411e04780910b1a3b460f181b69d9f1cc44a04ecd9fae061c8684ec983123eea761c6e7106d3b0602c80b2840b081410386c89d7f37fc1ea80b0890b13141fd84532802121239ec06903ea1cf275dc4c907f617fc2294eb781fe394275ac08d098e20fa758c0dd01c63b5a109c1f504253aa6094835e856703a415980b29d4f0ef40bc4ea585d60abc750c1fd052d3a768c9937522c53a5e02880849d2b10448d74e918e623172645c6250c42322a642c61b0c3e185c6424c918e6e1cc46484e8d9d1631a43998c649d171cdc3988c669d0f140c6e54d858b1a13ec6c249518b8617924a4ce6301aa024490649439292250c20889509293104c20689489d0720844344e7d9a96112a738d083210a17ec82f4e6f83ee414a735c05b0279399e0e280ff02d1335606c803917ae16e4272818319a92aa60248aa89cc7024c17a80d49cc3038411e4e5b88ca143c72d80749cbf03ec07f8f7e9cbb0bbc1f84e5ba63a044a72cc4bd0166196c2744e5787f21d043ab4e5386c22bfa728c0672589393e07d81891c9b07140b493710289392e02f80349c93174437686c89c8f033c34443df85ae0c141ef93549c8b0b5c0fb82a304fd390626685f9089938fe96883089c7b06fc96681489c730ca41e983589c6b0ef43bf4d7f8dd20e4441b44a38132128c6bf819085870b0c719c0e9016538be2c980ad037538a6890836520c1389e2e085e29c4b13bc2a085128ffb1ff44264e1f8b824bd270dc58d0b79386609283589c2f16243904e158b12147a708c6e9106d38362818578828304040bc413b8282006c09d4e0b8d8617b2704c2f507e1381e27e851e9c0b193c3904e0187361c1a6e8c5cd043e17ba220cdd1094110de21b801f088137fe07580b29bfb0ffc21c4dfba45a) (q (ReplayFast.packedGroup 6 0x442489d908321b646dc267c4cf05ce4ce25d3c5970a7a1154066806d174e22942de84eb0d32399c7b38eb39dee3c4429685b512d1399e037860d0b2e14f40368bd91df63cb489c853112d92f66036852b08ba25a42da8f14974f01b44c8cf4d1ea211747aa4215842a08324a9c953235211a48d5495388ca119c8dd421588aa08549af8ed910eb0d443b6ceab08ca3a6a1a8c45b08c2117c8d742158eda165c22a8721042a16f48e042158eda1c8406980cd17b21a6c330831a841b11549a2934f26ae083410a845b08be21d41a8845508b6117c43a879d08c200848d788e10e42254c99580d3019a01bc130910d21be44fc845803d01be06fc11e87550eb64a843cd81d913220c6c34c91cb0bfe4b7a4c8c3cd05824ab47fc8187217921d643a85b7235925860fc887886a34d3c9ab820d042a117c1a8895308c201bc86f913f211645ac06f81bf10960b645f48361131a46824a9c5b9114a46124a7c2110692230e90a85e686a3115422d845f06a21e769af8e9e86a3117c230845b0042115439088e1235d08569ab820d1186008422a806f0b6e16e41a8917b20fe44dc86c8eab01be06fc8dd846723522384390821522c60b644258be906c2464c4ca869d0c1a46f42fd8691132108561309105007a01bc89b80d3019a08f43aa875725421e7410a831b0d3246f42fd92de842b07d415082b1042a455c30c88e385be4bb21a8c20d26560834234846526ae4d3c46185b90b6e115486d91ab06a2238c4c6919691c7420c0df80df00de4cdc89d48e1819a12dc98e84e686a3420c0df80df1d6601bc89d802101a60334011801706c2212c8b3839311c2139c25b872106a204dc1ea831a91c3420c037913b0d32470c1739270919f152c2a18962912300e444848c3a37211a48df48a5829e008c00b8351034a04da43ac027002e14741d6c58b087108369ab896100da16e41068f4d1dea3d440ae934b1d86230a106d357269e25842dc85b727c64d1422a80cd00de01b40138023002e21d4273820d114a11742318d3b1e523c447af8f33087210ec98e8edf23ea0eb434c860d1eda17ec4a988bb024e233c04c818711c6235678383cd02f10eb69f1806d1a7647d41a885b91e2201bc7948ef70046005c77988e1044e0eb4783819d02f20ee409b83b31e6e0e4c7ac82a506da23521d6c0db00da3bdc0df806f1e52034c0c381d90f321e5c965929f075a399c5d38f5891c301bc036826c914b0834066845509ce16dc9f1806d114a238476c8f331dbe115c76e48e1819a139c036935f1e663b8a452c06f00da3cbc106806d1e863dac9f1845526be0334273931d23ea009c00b8439010e16e403680631dfe3c5429781bf01b6229434c8f7b05ce13342ff894e914b01b42dc8f1501b63bfc2978455263a008c34e8f471ec6414c79d82a5114a238409385a702f647ac75b505381a6009414b82990772190475b4f6380da16e478a80db1dfe14bc1e683d5255a3c2c75b818723d6169c4654f4380da3cfe7b584571ec5253e728934711df0044229420d80da3d9c791806d27c616dc066845509ce35047998ee1004e005c21d8f7527c616dc79f83510b7201b478980db1df606fc10682a1079a4ab478481871746010c1138f20841b01bc0368f2d1ece17f49f185b71e7e16e478980db010e3bec0df894f1de61a643068f7704c2238c47782e7099a3c841068878929f01bc0368f2d1ece17f438e80db010e3bec0df80d3004a0c0416c869d129e0a9479c829705320ee41e7867b1e12061c467494f8d1e018c471926325ea253a79fc06d1a823d9c22a87211eea4c7422c8f609e67033400b8ebf1bfe3c3632d872090eb01b443a8f0d1e4b3d9c791cf6108b23dd2786c8751e0701b47588f5f08c63daa758c06d1d613b660368d379a8234ec22b8d369d63115c22e8f6290eb4d5c9a789610b724f8c22a8023002e009425284b9096e4d7c8fa835110ea09847798ed91e0604fc2178235056a0f349568eb09e07034c01283d5033a0f3c14b8eb09db3008c00b802523ce414c09b4eb180da3ac4069806f07260fac7928eb71df63cb47898ee11e123ce47918f5a90eb4d3c9ab89610932129425c84b708aa4d7c9f191f506a213542dc80d3019a008c00b8f031db24ab4779831b05620f5409b80d300de01b4031839307d63c947868f2d1e263dbc7708f211e1221d47ad4f2580de01b477b8f291e223b7c7838f371eb23c8e0c387709e1b01bc036806308ba3cbc78a8f711dc63c8c7858f5d10eb0b9443a4ef380da3bca76cc0d3019a0f3418d8ed89e0701bc036930090eb023426288749d6f01bc036845d1dfe3cbc78a8f711e1614bc16c81bf011a131475b4ef39e8e3d0422e8f449db301bc03680631e823c947a28f0d1de63d0c76c81bf0a5e023426280db264a3cfc1d983b11e063ccc16f8eb6a6c30a941548f189e373b6478d82a71e654d7e01380170d9e1b3421e535d804e005c25a851d087125860368f691ee611747bc476d80da009c9ef87038eda1c0a4a7c44511c1250e4a1894f081e25829adc027002e10f432e8438a6b30d443905357a68a4d563ee898b930e1cc44c5534fa69e01b43088eeaa69f4cc49a753519bea16c2993c187264d4d3e036934f1de31174778534f80da3bba9a5c52f116d4d1e40192b5240e4b740048144a68b16cc99a505387aa) (ReplayFast.packedGroup 6 0xdac1d183b90b4a3eb21b5c0d300de01b401282970efa0ac4136416381be00ec031823d0eaa1d5c95892a125fe06847d28ff11fda3f3407d885102c611a416f828525da0dac75a84f507fa20aa46ac0cd08aa0f9c27280a3119312e44a943e7814607ac06f803b210a16cc05181eb01be01bc01181d90306062c1f38fc921263e940bc84c107660ee47ee8ce31f9913060c1802303d6028c1f3909302f616040c58455098223847f184651fdd13066b88ba687cf060c036870108aa033400b80b10b1612e425583e709823a6c75b44c180da1c042328eab019a005c058858b08aa3ada1f3c0cd0306005c057818501be00ec037806300460ae416283cd02f242cc84b90a12162427482483f9270a03ec1428756814701b40f58f4d1db2028c7b341a183160682142c08b03f21d020d0c0db0139028e0368455019a009c00b81a10a1a15342878f5f08721304142889701450a16036810d0046055c75988b711723c1c29e85a702f5028e9ad806d1a761c04390806d1dee03ec0378f2901a6008c77481450ef61e04977816d074e028c78381791dba0e8c1dc8f591e6e0b941b683e703f20a1412186710c6217dc3468f6c814701b477b80fb028a1dec8ec92ff004e005c21c8499014612e476f40a381f601047278189014604441d182a1067a0f5a260c45503421434013801700da143c7af843909324d6c2a68ef701f6043406980250306164c2608edf008223544648f07037207141e783d5028a0a5c3bd8f3725fe027405180dd170d23560368edf021a3c440dd80db11a923260368d3b0e02066439044c188aa009c00b84b908710686036810d0046255c5748edf09823c1c0bd81a1032e055c45a8de3116d1306036810d12ae2ba476f8d3b0e02033400b84c1016202bc33088c90976240c4b381651b762412481c661265a256c0b28dbb12052326465932d11913ace036810d1e22055c0c288a2898301b477b80fb038a05143bd91d915d23b7c0868183022601240238f5f1e3e13040ab88b5116e16446f144c1819a13040368d3b0e022362574c06d1dee03ec7598f07038a2ba47754eb3808201b477b80fb00de3ca4011817b24a6060c08987730eee4ac43b28d3d028a3d6405c83bd01363acc79b49579bea255c29e85970b4e1f744aec95d0aa6258a775c0410312044a76ec0231db93ba60368ef70046072c0e28f591e0e3b760cc83b302f10eb601380170b120eb246ac06d1dee06fc07d806f1e52034c03188d503b21e643cb92cb253e058c69e83611eb20fac1d183b30b4a3c1a46ac06d03163b7c066806d0046005c0c1818511aa02ba76cced903d6043476e4ee78936027276ecedd00da3bdc7b381570a5a152c2a18f69117e22d42db922d0d721482771c04101b62e7276ec06d1dee16e47b4852d1ecd3b660368ef71db23d9a236c6fd267e11b276cc52d0a8e152c3ee89869d6f26443904eb3854a2e1e1538f4104c23c7a4c8c0cd097a3ccc273494580de1bac307494388aa250a467c183113922c61b6884a913b2e1c11e46118552027a267c1f5047508560119253079e05ea106c8270f9e0d220f5c455019a009c00b821503d6083426784b50872162427244cf80da0e747a6846522e90e7622f84571e9508360f5821508aa01b480f8f5122f64d7422d917683d7085410685970a7a11540138023002e07ac2c5858d0b1210e41ce84cf027e0e6409c439d8046005c308813f02720e7446789570aa225c2308c06d0c223bac23290288c23117c22b8ee883d7085410685970a7a1154066806d09ca12d42c981eb099e22c48ff8156899f01b4777903308b640aa0f5c2150e221c6c22a80cd09ca1c5c38f923b1e0212ec2c9858f096a126410685970a7a01b4011801703d6479c09f839d0c22133c44e85311df6116c83e489d9dce25a2308c455128a233c4ab44cf80da3d9c86c8fef216a037c99341eb819a069c0a781ea842b133c308846108be422c1068215099e1844230845f1322165c29e889d22d52646037913e8c23133c308885fa0fe11a48414611899e083410a885f1322165c29e86110a5a2472308c02108aa40cc75586110e42399e4708952913b132c03181cd0a6222745ecc0e105b220fc7288755000608f24c8c5970a7a264422a80cd09ca01bc0318e6708c20d448b5913f2116129425c80e105b207348e38bd91ff1399e2cb853d1322115406684e500de018c8b1907f226e254c07081cd05b2129425c91b51fde2f6675a80390eaa08f24c8c45508d2117c458899112d216d481b814f21b526462a3854b073e261a42fd32b099f01b44c884cf042a08342cb853d08aa399c42f88b1029e2f640368eb290bf115406684e500de01b40318f451ece3bec79684cb039a3dd422c85fd1ec2129425c8f6f1dc2217c06e92f09ccf08340368e671ece35043878597099e184422a8f7508b23d8447087209ccf08342cb84cf0c2211540368f0326be2384733845d0cf21c82733c4551e064d7c5d3c06d0e021c824b6c45d08c63d7a452d26900ed184645285bc899f01b4308421580da085426786119dd63bc477744cf842a4cc43084215841a08545d3932b0b2e14f422a80cd00de098445285bd09d6139434c860d099e118422f913f2116472c29885ff12d9133e0378953094a399c234910521b241fc89b91bd099e46d2733c06f2386))) (q (ReplayFast.packedGroup 6 0x15cc0bd439d87621df20f5c1bf01c639420d9c3611b01027e04f80a308c2116c22f91af01460e740f5809f00da04341f3815708860eb422a845f08b61e742308021036623848fa90df00da04340ab85b30076169410a8df50e0222ac1e783cb114d1c060df80df00460e8c46781788b4b01b408681570362228c223c18b030a3eba221c5970a6214f445b43e7873a16e429e80a3013e1c041d6c0a308c2117c8e4439d81460e742cb853126110e7605183ad266a261c1ce87dc875b028c39c9355073b165c298853d12d1027e0f5839d014614bc04f810d075a0f9c22185b92611110e22a80cd09ca110c4b48553073e25c2221c53d265a165c3ee895d0a9a15444c343e7916e14f42cb85b907cd0eb6297810d08aa01b40ab88b70a7a165c9f183e7240a169c7588027002e4d7c0d988e1075a3c0421c43e791721f742a988be875b04340368ed50362228a1cec1eb01f6028c086845500da0e747898157037e0eb42238445098a22ec45b81451ede4ccc3bd88cd116a4bfc7b0840d009222cc0d084ab1dc10eb603681eb021a0e740ab8f131a8201bc796870f013e028c22a80cd00c60eb41b0836d1eb63dd422c8f61119a06cc7b78ee107f608e40c58499114613946ab83e703610eb644c81bf00da350438780fb08aa018c45484432582036c1d68ee0888701bc0368f2d05b20b9c7a28f770d323dd445e83950c4e22fa1cec455019a07ac051839d09ca126427591c100de01b479680fb013e07bc3b681830b4a3b8402084430a521e2c3bd878125fe0e9c04e80dd1e8a1a647bb913904c24b7c790478b80da35040378f2d0e1e34f40a28f5b038a3c2476e8720888701b405180cd03d60e740f7845509ca1db42d28ee1010e01048e08d4100de3cb438780fb01a6018c01287f91ee609f42ae872103320f541e78f09052e07149638f390f121e2c0fc92cb0e8e110c0a247f981461c06298891c8b4b01b46a0870f08aa0eb60d98f22873b03ec066806d0046005c2d985b90a7a3dcc0e684cb0a62058c45b878303c61fe446585a30aba05ec78481890ac23b847b782c3895602c204fc06d2656028c04f839d1ea1027e0f5806d26563bd407d806f1e4e34bc34280a308aa033403181b31db601042d28499094a12d47a784c507f60b0c27582391e1e027c3bd8d3d075a3d240e28f051dba0a1634d8270813f021c037806d1e4e034c031802527fe4bfc3a08285090607d479a86311e3a0a6415082af013e037479e43ada65601b40f58ef5014603ec0a2852f1ea108e6020808701f606fc0d080db0eca1d849658743107e08e40a142c38b4a12640f5806d265611543428d2f03663b6c0208ef501f60eb478782c3037e06842948765259605121d6d32b014607ac086806d0b723d440ad853d0759169699580a303d6043422a80cd00da009c00b84e50872481416185b91ea2056c1d6cf530a5622da161c06d26563bd405181eb021a05549a58f508367238406680170972139475f83ad0e41058e0e685310289028e051932b02c6028c0f582c30366458c2349166836711542d2935f02c607ac05181b300da1c0422a80cd002e232441584e51d7e47da0d9c85f01c2043422a80cd00de018c44b88cd11aa11a489d91b705b206cc3aa875725fe335444391be91ab0384066806f00c644dc8da82d903661d543ab92ff19aa221c8dc48cd804e005c44ec4a523d637d421c48979fe211a47f74887839a3ad2109c2a903ea0b6444387650f3e4a64109823b067a0d841d048878552026a2d2c95301450b0e41585a5058520ae22a8e668587043422a80cd004e005c161895309ca10e421d85bb0a421b0c3b8c2610bdd0b0e3b682c3060201b4380845501a603340378023110e1dc40f781e917ae13548fc82b1079a0e4c0bc83eb105635cc234913b2106456467191968ee30f543b84887819a47dc34d84ea8ee3060c3b682c3060201b438080d3019a01bc012831b0d3613540cc91cd079e0e4c14b83eb105611a489d908322b242dc3b89196905701bc83f8fef1d3a44dc06c84f485872324161476d819a164c44b45a588aa4d7c3b642c388aa033400b80b1058602cc0d583d5174e1b3c366935f12863a6a0b1c0a302c6436c23490d889eb072c99b44c18a1a044a1fec0df04790f9e06983b307d50dae0df80df1139058e0698163037e06f40e0904920e60dac1d983ee86d7058c0df81c3210236fc05181eb00da1c04086845506d647d42db84c102ae26440dd88a286d7037c01d8455019a139424c908308ce41ec11e84b90eae3e9497f81a082c7028c0f580df00761154066802307ce13948e0849902c60dac1fe84f5174e164c2c284b502f6424c2d2846710561d940d08ff09057037c01d88868b4b034c7f1907b2162068407d897f0eca46349658d3c89eb043422a86cd0e2e4d7c6df8e9b1ae206ec07d818b173a104446643fd819a11548e084e5097212ec3b68ba686d7033422a84e5014607ac037836b1f9212e4899846722750dae037905f01f60334272849901be00ec0c581a10eca24b489b416391aa115406683e709ca126405181eb01be00ec0b1846706d63fc20b1c8d508aa03341f384e50932028c0f580df007601bc0b18fc906d7236c0d0416391aa115406683e709ca126405181eb01be00ec11e87550eae01ec97f81a106d63f8c252816286d7) (q (ReplayFast.packedGroup 6 0x18c2138613984e1ccc611442789aa08e611c8c1a80c7018c4ce8d510b0a15e428586c30d721ac42768e0d090e1c2c13a809508e62c445f58cf51bae34a42ba8a9703fa17cc20584270c260a843908d6d0e662ffc5e08c33175631642a183210e564c4a6b6cc37180631748fe83212436171437092208c771714338863a9a5309d415087211a521ccc5e08c3318a20c8436e85c30c73212443486389a5331548fe8c370b860c8431c860b10d23174370884898cf319c39a87331891319e633873b189933d638585851aa21c8415893cf0d39333e61b873518552fae4c58bdf89aa2f766b68b2497572f045ff8b6f1bb2486a5b4c8210a292d5e208921a962323d426a899a952f0a7c54ac0d3006923d647a8c46933f0e0c41b499d8b0a258e2bc86b10e1636ea47ac73518c51f8e3e792128aeb10cc11885f280c7018c1b4c1610b0a1c2c13a809508e62d5c2ba89631a52354426a8e1911ea375c1b48721056a266c4ce87331782365c3f184a5106618e42df85c30be631424cec16108e62f146cb84a50fc620cc31c85bf0b8617cc62a499ba512318a1b4c6cb0d661aac366838106d22674399873113362a540878ccc933b267439b8d0717da170c588499d97d62eac6678d19152e0c846cb8385021e1f843e4834486d30da439987311a250da61b48d16933736846ca872d1b5115d62c2870b012a0f3439086cb09aa15d44cd87330e6e267a4cdc99d0e62266a5acc84910d12d5e26a898b965a1ccc59848c58e621cdc5b4457589ae3932031c0630b0a1c2c46285750d9a1c8415a898a9623365c6f387e2931712942fa4575812a258c70c84730aea09d40b08d511316311c5888cf50e6233ca588c5c30c7221bc3f38d9717be1cc45ee45758e1616142ba8b110d961c841588e4f0dca2c5e337869c962331243998c4c93172c5c5aa8b570b8618e443787e7075e0c741928b1107021ba45ac48c58b0a1c2c1e68721051605dc1e680630956121c04a898b118938f60338e3c93171b2c4c54d3388222542106c20d0a2d018e03182398e6a309a0eacc2703a71cc4612406380c635444b18d29094a23d404a8e19095615d42c2870b09320a8469982390d561c8415881ef1ada075472c81d30e722a12730c73118a907563738e6111ae074e087900d203240f4812901d206607540e9806905ca132c9324e618a9a15045f94d6d8e6a2cc211cc96309d634a447a85750e1607bc7278e5904721c646b642399aa21c2c3908e9f1b3e35dc7558e371d8a3714701806b07ee132c11c4e598a6e23c2727c6cb0e4235b610282b1053e357617b869c9a67134c6994d5184060bcc14f4d338e761cd46334d29803605e24b1c0cf053e00bc0bc48f5820204fa478c54d0a9e150463d48d18a9a15044ff43bf8a922862031c4ab0b0a121c385809505420f340bb83bf077a0a2c3908063118b393401a80f70e9b089416940638d561b2c24c801700de04fc1c084a511e2258c037806d00c61b2c47a874d021e23444628d291a3b0e1404f474d9b4236546cc8d891b3634740e7804505ca132c06c874c91eb01bc6b68d4d1aa23574087836d118923c647a873111e1258e39c89629a5301bc0368859118a34cc694836d1a4137a62778de910d12d665ac8b5b8e622d6a726c28701a9386617a8ea7004603526ebc2f70d11372e5978dab8e622cc25d1c0db1745364620792769ae3037c0ec4d2585ca3492455c08f11551c0632a870092a703f47754611808618421a8c35112a5359e2c292829aa71b3c94e4d4981d6396269fc1e31c35322e30b8c8a9a770bbc9fc4d2f81fe3932671c0411acd33560e58d3e90cb0b84432486381c6218a430c4c510c1216601c88589323161c4c84c8587a638620d0c04103413206373923c974f03ac75f4b9d8b0e3a1a537c6571b5526160758a6e914b1c2406980270e1621f4452491d865624724c1c6511bad0e7617a839c92e3049494841af80aa06ba3c3c63f0f0d1dd617987749217260c485898512e2473c6c84b878cb6193c32c898f27f612444c3801f016d263e4b4898e95d34fec2488033080a372c14e49a98bfe1cfa4c8c1750af5263e059801f0921261e38e871b12ff05d42bc86c7241925c6044808b1b2d25a60678299006612424b3c2f701a92576399893e92b70cc41bc4957881638524a1c6b9245924761e583c0920b4fbc000800d1cf9240e362860e91ff172432885ee91e7038439f48e18d8e0df246dc3f7089d235607580b48d0f0bdc32086868e7f354c39f48cf83f24ada466c05b027d232e8c1918b0c66452a464c41312a122fe479898f11a6255408784131b3122f64d489a70aa226ca223c4471d92425245dc5890a4122e637086d70dba344245bc6230c3a189c67e48b58c2a188c3108c8c9167321c6428c808fbb00e43ee4571821215c2455c06d01ca19aa454d2750291228e22e85fd047e1e9c3d59207100e05240628450913307d4172823a912f03946a4488789fa15e242fc6c9112620ae2e980348f0b080c3c247f985ca0d8c43b47dd81b223fa3cec5730b591e2e32985d5091219123bec58d07aa3c323b6c03b1cc11c3e0fd82528e030a3c16545a5a6e205ba051c5ff25b5027e051809f0b4a117c230908a8b4b01b477d845d1dfd12be2c785248887065c05843e789e214421d8c027002e12bc981843a875b) (ReplayFast.packedGroup 6 0x1f461c28df711911bde3988a648adb161c1e7897e86df3c3c143836f1656043c0c18473256615b4560809911ea313c2c08413103515b61438ca3156632ac65a8581172d127e20292b886df3c3c1b74407961a1cd457a436f880e043c450828708e63c7455e849f0e6a322438f85810ada15bc1e2920d07b20c7435d86c506622e5404c86f719e62e7c36f899f068a1f2c3e288330fa23c341b78cef046e183a5cac735194a32845ca8ef30b861b7c3e2874f09de393c64d4c89850e101c24f8abd08e63c7408781831912026437b8c9d9036103469484db17f132266068b978422227c143870d18262bb42488033003e101409f82350af240541d9872b201d127e55e8473050e22842038f1d021e322438f85810ada15bc906831d0d760cc45cb80990dee32741a287cb102e127a64ec3831e212e5e65b8caf194e2e5c3e688251c4a393c64e4c89957a11cc14384071e3a043c0c1889f1b66026437b881b081a322426d8d289b6732dc6578211092200cc00f84051c9e04fc11a8c9d202240542959012957b11cc14388a1080e3c740878ab3157a1c7c2c0856f241a0c7435d8db31e3f1cd455d4db3961a2bec209899f068a1f2c40b849c957b0a1c20384731e3a2acc08781831b662af4209889f050e1c345628aed0922007c20283ff027e15e481683b30e56408a6d9c287158d206e08784a1102a206c41087930a2a36cc27681610af13c763988f15182a026462a86f78422104c37b4f158e622b1a788c8371a0d101e2038f0f9d621242786c5c50ce218d2203c287030611cc6e58bdd164e170c58e8413153a026425088151022211c40085e10c6a199446a84db092210dc2038fe31fd239342fc872716c93c1e04c84a09e0b15e4781c6b10e413c0610880990555328e651873519693bd63e783469de72e5c39a8b951de62b425cbcad9172e3bce108831f068d3a76683873519e532866508735195d2cfe5a38735167d2d565b0873516a935760f1813c91430a1c24880330e9b357414c436980ae02c2143c3cd0e1a1d341b4828711422bb42b783c5241a0cc474e83f0914307543a6828725920da44504edba42a0d1a450c3cd1cce372c45086cd1db6043c76fcd6d15093b6e76f8c131db6314a76fc731182a315476dc4131db62324353c85510ae1f3c41286a7068d3b6e105831505953a76067830f09220b3c00f80b09bcf0b2c1678b1780ae2c5a5c8c315044e0b2a353c6a70a292c5e07580b0933b209428b490b8dae30da37bc8c9246e1282143c28703aa1b2c4508238850f1d341b483cd0e1a1bdc3658aed114215b42b7890b11ea09d42398bdd1a52362c4368819133a29f43b5810f08e609d46948d8b10d2211c3e4828b0bb20a1c3a48b811816484c464838304160c541354287850e0cc46f345d9880e17624cec735182a104c24e46f78dee1b344508e668def4b2413a874d06d211cc37b8c1318a6362c209886d1032127237bc7311b9630545438c550826043c2e18d8b10d2211c41085e10dee145a485c90b162e0abc4b1c5ef12bb101c248493184e6225c169490b8b8e17b4476c3ff092122862c08dba913f142c0bb85788fc7043c3f144b3882648621b4c58702ea258a031c063079a0da41e68ede86d312cc1b4474d879a1c342c28eda8c7731045c88c3686d30c5416740638c761c2c2c2874d00c60da44ae893086d30da474e806306d223b444f84d51215227e39a893e86d318ec0318095050e0da426c80d511421cd444f436986d22672778c58f094a147c27f84fd10f936ee3868dba9dd702548e8851f0a420ffc08f80349dd3167c2b14ed9908e25423dac0950a3e14841ff87b49dab0ffc28f4dc38b1e10c46e14e9b820204da68ecd350b7923de49b88f71a3a245a031c0630c7718ec2c983d5015a3ba476a9253037206dc76c81e31d36319a774c3d50b261c3439086cb1d1a164c1ea8edf8e1a3b6e39086cb1b071354733498b98821cc461f463b9db6184c76d863b04ea11cc4c58edf0e6631045438d8317893b7e5e08c3d1b062a0a76dce9b0c7718ec1e6870d0472162c57681d48c770f34386863b1d1a1b2c390858b18cd1cee39d8c498e721cdc624473b98ca1cec625463b879a09d476d84d511ea18ec733ce671dbb1ce43988c4c9ccf31a439a8c4a8c7711cc23d8ccf09de399c6268c390b3e158c41e88330ed618ec6224e678e6a2a1c620810f1ccd3b6e3868bdd0b162bb46e54b5b965e1ce45ad4ed99cd604f4169801d05d60a7a76ac03110f93b262a88b3a9d7f00c400f813c9d6f00bc9294eb383c204f26c1c1651b0648cc6cb4e9b9d661a741758e9a9d6b209442a4eb385ee3a6a758c40707fe17b274ece9d053e35761758d5c9d3b081c0fe85ee9d370a7c019887c9d0f102c2f64e7d910a1f1c40f83450d4e144a733cb912462389272cc2270be9393e37385349c9b1b943044e1984ce0b4a6f3c6cb0e1a1b2497186e907e137663e483489baf043c4da4c6f8a92154c6374da9806a0ce46d0c5070d9136562788d83246214426b6c731150d2fae08789a49757167c8964b118d561c82031c70b0b0a018c3a6c3d50e9a1c8454bc6cb1d191d363a6858516211d3604a8487175602b41ea817317d60a7c54b82eb0e9934a662a8735188533d66cb923f064d2fae01281fd062e0b4a5d5c58502ea2c468f4857880c7)))) (q (q (ReplayFast.packedGroup 6 0x44e089925903b1310e366921c97bf1b3438683370b9a1b225cbc591079e1b3438687210cae319a5a3c591168d2e5632b8aec970f17b464d85f496c70e145c04b618d9a19745334b5d89e63ba2574c6e906620f3c1e08785070115b66808413196902a62c3856d15d219740544b5587fe12525a6c4fb1c9d2d2e0ca817a969301540574b47824e149a5a1c65b1b7509a6188826880c7018c5a193fb0b1e21f42028ed49687018c27e858316863b542484b4380c612945a0c5831c0d2cfe7868c44967b10bc28f4b3b8b3e166c66b4b378f0a0f02450c331114204049064b35a41a0f0c17a8298966716447754ad1a45e18ea565c6c5078121be3e48847068e2b2c2f2479390de21b43c9881915a12bee8f086fc95ef160c27e851f1bea2bce1ff805d08752b862e6821b0bdd2b6632b927c95ab305404c8ac695a7102c28f4407880e2542568c09909420644565c40b021a1492564c58309fa017c02d8524850f195c758406380c60a1c4ce823895831b2c38683310dd21b2255ec6571d62125255dc3f107812a7e19883c8953b0c541694a99863e48e2540ca750d4129f6277841123da29d6911885491af13c42778cd29037195c40d47ed8e72310a031c28700c619649fd442d8fda2012031c287133a29d43658063085a235c533c70d25891bde37b8a6694ef324c39a8c7e94eb0a1c4ce8e6694bf017c21e4a5b882637c2031c063050e23d44cec4d527f5261e0c484a080c70a1c031881b9d6221f2031c42d00c6206c08789870e6a13546948e67157608445ca8347172e0c7c3748b80930f10b4031881b09aa134c6948ac7042226742088c0280c70a1c03193fa91430cc40bd920c90372f7c216c28727f5109e55a8c1d183e2dec1088617063e0e1489e4287884e3084143865b0cb2261c2138a77085a0a1c21384731036170c450821114b6026452b840f14bd29861c1870694bf08e426d8bf094b7196460248a18cb62ad240dc657183910b6143865b0cb2261c2138657170e11cc54f8b3d169a29845a78b4b0132170c39a8b4909b610dc59a840f09423fa440887270859199613a8d8a884f0a1c32c865b08e6261c2138a810cb21c6c595866510362284607481b8cb2195c38d8cab1a02026439a881b19e2103426d8c828ccb196c560442788e6109c3328a5b14be084420992731191297e143865b0cb2261c32b8a5f14fd298e8f2851694bf296c2138665050e195c38d84730132327252dc2870cb619644c38a75084e199414386590cae296c6068211133a104439a865917de136c6054a5b8cb230524cec10f0d4e2542434c99d10a91996143865b0cb2261c213866510d21cc432d876b158921a652f82868ccb11cc3328a5b082611cc52f87350b86196c55f8abb1e1a136c4348ab1108e45c252fc65b158d296e32c865b15aa2b6478688690e6a211c56884db15322b22332c6590cae196c5698afb14b62bdc0878f0d10d22084398873515f22bcc26d8acb081a486c28a8ae109da393a213c2870cb619644c38a5f08e60a1c32d86570cb2261c53e8427164e2a7420985c30132128440888010c6a199432c8dcb12ba3932213ca63084e297c209809909422f7440a881109b6211c4008abd1e1a2ca2531c4270cb22d1c5a18f0d10d2211c59f84db15322cca213c6590cae2d045b08b5d14c63c3404c886d1032109a54ec659163929f6143865b1539261e38d8ae9130d109e2508b55081a136c59b436f8c322d8a143c287084e0dba44fc31f0685101e90a8348850f0dbc1438407167629f4054c3cf0b0a227c0ba856d0af21b0c3638853078617cc17a8433053202a40128e6299371b144294b3b86de135459d4c8984920dda627c331173f1bb41be4b3b812a1c341b78585113e101c26986cd090e11cc5ee8e6711ea1c840878b9f0e6a248c59d85030dce383441b83b707061b242e685c7006a31142198f0d0bea21a41058dd896771cd45fb8e67199e4a4c27786dd0a862e04289831f103a209c3a787cf16752e7e7338bdd021e11ec6268e67199e4a4c2778e25171a209c412831f0dc61f3c3548b3b868e16fc10585ee880f0dbc2c28407167629f626a88d791ae29f25b2c0fb03d52cee38683cf02ea3c12054c0a9036e3acc0dc440786de101c26a88f4880f0a1c1b78bdf0b0a2bd459d8b65080e084426a810f1b062e541a3831f171a1cd45c0440789aa1c341d1840715da3c7c8fe4b958f96203c4a88411172a1cd42698bf6972f267c1a44b95989a1f344128e2508f6333a5b2d2931b052cee26a8d2895eb1bcc6c14abd96ca2cec54cc61923d92a465b5867116c51c8e18c8722951b18948f64a57894248dc2f248a18826026440d472b894248dc350436f914215b41b78a771e1e0dbc58f872b14ad299602b80b68e5722842b682870e1a075411c8ab5180a30742c08491013208445768033003e101405b82350af23f141d9872b1f79295e1b78287114225fc58f856d1932334456f8cc7013208442488033003e101405b82351c9e3f147df8cbd0a563f0a4bfc6f303a90dbe450856d06de2a047878287114215b41b78a5f12fe295c2398a7514ca29fc2e1821108262324248884d0066007c1ff8801046a4404393863494cb29d454c8a910422104c24888c90066007c20283ff10aa08d472790ff2202209454684ef0a5614424bfc56d1ad9) (q (ReplayFast.packedGroup 6 0x304a2b6c3cf02ea0f0c90682f5166a009400e8cf1079e02a42c6817514050e462078c84840f02a4103816102ea0e4461d8c210ada30c4278859f0aca20ec41083e70826303a2b6c4f10ada0f9c40e922f0aca165c69f8a528723081c0ba80a9079e16343868aed0cc6380440d8391182e199460343918b86081c0b083cf09e60e442cf8a990cca159441d929316f2212458e4a99a52613cc5cb8b1e872313cc103816101520f3c1c88a758cca305240dcc290b86206c60c929309de1b746048b7f15322c8a40dcc9f15e232fc5a9841309de084453a439195be326461e91db1076211c4a8840f09b631d2103c0a9079e16344298b35241a3c8c1038ac123aa206c1c883569337266c7a64b9b8dba1b7c5cd4f4d8152316626a8e8c95d30f3c0ba8f2d07860fa47a74a818b6234fa4cdc70d079e02a42c68dd313362ba438683cf015216346e98f5309e248b437284d115022ffc7a68c5895031ccc60184110c462a027a9c70d079e02a42c68dd30c2530f61058211169e0e6c1ab4ae98e1a0f3c054858d1ba63d4c57483e91e9e30f27a9c0a9079e16343868f2d1ba630f6620873318793d3e1e78cf1015205d459a9227271d31b62088c6c972f30146108b7b182e476c2e18b969e9b104430c8a80997713c42798cba981704bc6054f4b813e245a7a3c4d701a93c163638f049e834a8c8ed4c4d989a0d0a76dc2111db6254279ec6352546159a79dc6eb0d9220ae2e8882a8bbb1b642ee4f118ba6091c3074d29a3a2107c2924d158dd6217a667c8470f920d241a1810d0d4a3cec2924cb9843208a41c68cb8990b254423c884d245e159a638c219045200d2054c0a91ccd30e62828e489193104c4648c2b9d6a0f9a3fac7f50ec1302e114835c8bbb0c7c1c2874f244a177444183430bbe1bf25cbc84910752e061cc8c84966f15145134ad38cb2299a568cb9712a123d678887c48c7713b456940a9815234a423d8ad11e8e18ec59b88f5181630e423c929318722e042798c2a989b48544a84b818b862f7461c8c4d18562e042cf8d1495a318ec92189ec90df3ad44a8463b8e6a2b442c88c71166e310460a88f5158e11e47a08b31042218ec3d283831e7918ee39a8ac71662084447a85c3199e18ec41d886f25262e327a4cd9d093931c65688591079e1c346384ad18e6a3d1c11c8b371e92310460a8b3111ea2b1c20984790b8608442f2847b15a221323a9c75310993d2639a8f4094eb29d44644f47879e1c342c98c719ba6319a59bcf4718e1256e1988b3712b534564248d14994f0f3c0178ca69e8f140c7a1486f863e2124276886e90930c7c37188489e871b9c29d4f41a48627e279ecd1f1bc6102c08684069e77102c2f2459b8b3616745124dd38cb22bb2638c175079e374c35c86c709fa483463887851c120e5c1be4dd38b5e374a638c58702ea0f3c4298c710ec60e447044f3784224c5c1558f358f72215a799c48719453cb60ba8f23879e3822782cdc3083e328a779c21124b931c61e78c7116693ba695186349c4f145475a86a09c4b18647134d9588f21272419c211113d199623c841307ce36544118161106619949064cc18b2204cc293835d00be224c21d4b97a45e21325cac41307ce2cfe75a85e6907b104c54040a98152399a40dc01d005e3ba2054c8f501521c341e78c67172a161c61c8b6118162e5c11c881b02c213c423c91db107a20cc3b58b3f1899206e66085118d7648b2054cb97047214445b080a91cce1cd447a8c671882305440d847908f6333c2d585410b3247125c3c6e112d313bc9124511972e08e44b4873516c223d46338c41127a30542888b87180525a65b0896898373bcc4fe4a039bfe35ac0db498f9e0a280a4b4c3cf065605d4429835d024a483459a89691c1238942d749698b0e15ec4c78969145502a61e78175172e02a460d8e090d8e1aec29d85ae9983195c6604c9b81ea07c25c3c3cf065633c41198c9b0cae2e1c98885ef02e24d8a78fc5050d913c768ec87fe9e2348bc2b24f058a86289a779c547143132e61e7832b19e200d465c80d307e22472119c12f04660d72774c13d19e53ace35d88369c13483470483c298370f3c0ba8c1b0b0e399c5cb833115823ba459a850b072e3aca774ce111ccd31c600e802f18e13ace00e8c709c9f0fc49154e258a061bbc5ef4e07881a486a054c1750b0e02a42bd4b878cae33045c38337067210726fbc1fd188917c62e385f09be3195c9a14dd98cae17d2288c4f108f2153420685111b671274680c817104533ce0da81b901ce02ca677c4f123b5335e00e80330871331e029826c9983306c42985ee995708b42fa4c9b8b9a172c6554c7f8b9a086c2f940c981920f8260dc6c50b9a2cd22a9c553183531c609e8c9a8aa7154c5f84c6f99ae27225b1cb63189523c663888f118de33ba63ccca3078131c66388c7918fd32e66638caa98e332e4660854b18e131e62a2855118f133c6048802b1669335e64189f698ff31fc2a18cd699df32ec2a38c72974b1b4c36c86d51749331e069829899370f3c64d4cb787860f140498ca2996b024404983c4995f15242a989fe99570f3c6518035194f05c459a4ca59406152c5134ca3866e0ce401a4ca18122023c0dc4c9d8db21b5c5be4a2b83e206da509ca2b08f2284a64dc1b50372039c0f84c83870a2752622c2eb0531) (ReplayFast.packedGroup 6 0x4f7c03b4405880a123a76dc7311c9f304c61f8c01165e2f0c62d8c25081a0c8436d84f12449380626a8dfe9b870bf43464beda1be3dd48b5908b109644fa586cbed161935762e486571306192c0fe8cc09a7f0ca494d4d298b0e142c0b98c0696cb02342648b6494631c341e78a309a2b1bb464286c899e32f1413d8c62995f195c14e8cc1130532966578ca497db345c13d8bec99b71bbc6d04cd38bde1b141ab4cc18c9619f414b4cbf8bde1b142e585cd06ba32e608e8034994f0c849124c9f865a0cbc01a4c858666321264cc06f01a62d424bdc05912f5321619a803499073bfc2988f6a98db2b4c34e8c5fa4a201da5ecc06917b130f65e183db171530ee9078378985316746694c2187de0de260dc13306bd303e3778507066a1b22604c59123a200d408f852094631c842c68e66944f1bbc1be4553824a0d7a2a6c553180230942a68c4a8aa7154c2a8854f17ed166e2cd8a310b3e289a468c8d1183528e651c8599145d24160358904973b017421c813d0652224a5bdcbb307b62dea5cdc103020a1b225cbc6550e121c825b3c6d3173507860f080d496c3161c2bb4b5187de0dda5a2c50b0af12c3e36a8cda960f2c3c1ed8b1495d30f542e48655051e191c5748175078a0bf45ea4ae996c2172432a828f0c96123c1ff82270be52b5e32a83d50e122b4e2c6872095a31eb43ca4a999446283c2a18a2e91bf279c46f89e2876302a426a83b09523300c2a58c3687630ec4540d2931d19282e4fa873313f10ec605484d50761230e5bd8385163d21be04181568fa326ec2a889b88ccb00a4332451197e2152c60b43b187623a32254c4a90e410ec6288847b01520f3c2c6870d15da0ec436384b70a3d0ec605483cf0b1a1c3457683b10fa23c8a1d8c0a909a2163427e8f2d15a2101c1d8851e8a2311ec103851110de02a45748a810c26230c46fc54313d1230e5058733141d21be26880a88723230c1a14207840e02a42c6839115221b1c1988521024e2c1c5a2820707222a44054858d0d8e147c2908127160e1bcc437833107420cdc0988235190643f410888df079e1c3426d86cf0b1a2a6246fc3311906109446e88df1e092b463638dc302ea2e72548c3910de621bc10386cf01520f3c6078ad318122c1c39892c913162b1c60a93fb042211e4885885315a2490454883a115ae4602568c1610d9e02a45698c150b1a30ec61b819509e6149c8ed840b15a12d163798c830e624b245c68ac718060c7c3128ef2960f0e44379886f1b952a4636780a915a61634386920509f61bbc0988a910a3d2bbe2e1928c95af0e0c64181e31841237e04f88de91cf1cdc62f439190de081c36780a90b1a303c56983910d8e0c7435d83370662148428f810d024e04c4205922d046a0e8463790fd11ce2b5c7759181080e2bbc583821116cd2bbe23c8b511db62bba203c1750af90e4610386cf0152303c569858d0e1a0e4490284fb0262147c20386ef1523224c636440790de1c3410386cf181e02a45698391240a04c42c684fb0a3e11ec205810d2482302465383cf19e21c8461483a118de434449b899d0d2e1de46c68d15230246247a882d518c241c40468a91099221ac2034391840e1b3c0548c0f15a630244378c3b187a4b245cb8c8519322d140b084db0721326605483cf032a0f0c59a83e9004a2522642c0a90d9e2b4c6048c3b03c6163461483a118de22ec29390fd09fe017c636c4db087530f60548c0f040e302c3678ad3181230ec9498c28987702a42c68c318b6216f2607cc0f1d19302605483cf09fa05d459a803318111f462d887d098530f3c0ca8e089843049c0ac4c0f8a22303a60cc57d0b61303e94980a9079e16343868aed0cc6081c60784b71a3d303e0548207079e16343868aed0cc63c8c3e881750b61302e4a188ba87230e444c54c098b1a301e248857c973b1b1c8888f330af92e5e597821115892d16054858d079e2cd400e8cf28fa316343e881950b792b5e56b821116892526270894895e3170c31a4ab984e23a5c1354a758c323432437c20714ea21ba1c8cc35182631a4600859f072129d636780a915a60f3c19581330e1a22ec35c84db19812536132815690df081c1e780a90d9e163438687210cc60cac1e7813306ba0d646538cf101521634605886f004e32e2464c09f129921be10c8d2918e11f4625b85268adb221437e4207840e1bcc964856d06620cac359831d040e170c5ce8e8b15a621bc53a87d109e22e5c5518b79042223223e8cab916fe302410887d094eb2c8c5878b1d09e21b6491c486f8e1a02a42c686b3079e1c84569886e8adb081c37992c915e2081c5ce856d01520f3c26a86f30e6229d44c54b9d92fe081a2b6cae90ad92e5e2e185dc96a70c7c7794af19d16081a56fc08302bd2b0e638835693371cdc56148498e6e308a103c2070a2221244cd4ac1882631b2424c70d0152163435983cf0e422b4c195886f184a372c630898b158a08444248a038826304a4cdc2070a223a32437c33106560ce436380a90b1a0f3c0ba857d012a393c24880cf003e4a1c6ae8cf28ccb006409e8ca0840f081c23d92c91406081c437847b0152266c1e786649533198c39046658cca262a501c20708f607524cdc5a7173921be103847b1e99212643783e690370e5476142079336081c1e781d50ada262c96486658cca))) (q (ReplayFast.packedGroup 6 0x1af417682531cce40448a540d38cae2b8487c81ff03ca164434280d315b2171c2118e6709c2380483d88cb181201bc87e8b4e91973b3c49d40d383fe1a142c881e50cae2b8434e80d30bda1b0c2e585c90a4a1a3408f80d11529034e0f286570d3a07fc3428ae10846232c34680d101a63022465c1ff08461a140f286570d3a43e457085c91982278478242878cae1b346368ad3050e4f7a342c657086a32aa0f2c65703ca4d0c12a86990c19079632b90f90622079414d81ff0b22399c50786cd0d0a146c7d288cb034a06742de857d0b6224a6377853a9197030456946858cae43e418881e51cce1a140ff48c998ba1714631468591761ae436186c70bde09541308c20853717d42f6825504c2428210ac6c50d6e0dea0f2c1ff0b22195c0f285ed0d86147a0f2cc7f045a07fc10d842319ea079408f8215119224ec01a42158e6241220f2c1ff18fe098c13086850cae1b347338ad3063208b4059859121f241ec507829b062237d455e868d042a232c46488c103c9232e7a589f303ca232c494861f123108560d8821514a533d663f826304c20c6411680b304aa43e4507829b1f4a440263fc311063207fc2c890f90cae17d42f784351d8217341298c7f20f6399a63fc3a1010a09ba507c1ff21f2195c2e485ed0bde108c21a821b1eaa27867a5894da22230220ffd0f90cae1b346f28a6f141e32ac56c85f50bda1b1435b89e103fe1a743468dc3267907fe35e86b70d8a399c34e92d30d1a034406982fb03fe2d3c0f18117129a05625a7c3a11571278632b8a0f0bda1adc36285f521f20c4412a826118422d3c32b8a0f0bda27849a08a4e93c3195c50785ed0d7a1b3487c8a6f18fe32ac2fa820b0b96399c5698b4f063202cc130825504c60a744f0813d1a522af488049e187da060c4f0819922ee3d448c391491fae45bc80f90a901b200e42338075074a03f40e38169253e1d5a5a7c657141e17d413082631cce2a660f1815c941f43e45378657242e33d434e8b4f22121a346e18249141e0174814813c941f399c32b90f914de33d434e8b4f2212370c346824912f6485c6f29029141e2a642dc8edb9b9e293a54cc58d036216f492985a7149f443454c4a0f99ea2d3c87c8a6f1cce195c34e91090d1a09246e186cd1f4a01dc56990290b1a379450781990afa3b6a507ccf5169e43e453786570d3a4424346824912f6370c814877904da082c1b081b102c22fb47a78731149e187c507502987260dda657c5510a8a31f25a7c65719ea1a7487c8a6f1f4a485c6f286cd169e1de41f683a100ee09c413981fb05f617a419d868d16c3181c3644b4f9cce195c67a897b09c21a7487c8a6f1f4a163490b840b1bca1b34842871307da2d84814810d00ba40f421c80330b960cec65785ef0d92082c5a7910d0dd61a3417d92c913161cc48accb8b1786304c8348ac4969f2d3c1a487cd104a262c0ea8ec989e214525a7cb4f1d922daa886c73120a7414c0ea502983c616342de86cd0cae42143899157242e06c4048925301aa169c33f915896c3195c2058b61021a017421c85cb0bde082c8144b618d9a195c7338cf512f643e42c690850e26078c270869d22ae485c53781b1221a19fc9298b610b4e4566378815902ae099403e85ef0d8a348a886c1e3227533d68ab8e67242e43e418c8cf51d8244348968713185330a48a55157802e009c21c514b8622195c3668a5307de452c2f786c50d6e348c00c81e4a29709541308376a25b0c4418c8393193244b421c802d1b1944ee0d891398122035276dcedb22724b242e28a4ea2734b2439891338b8a316a76dcedb13f144b600c80d4a21b163432b86cd0e421af46fe80c099eb0c44733910d045a10e401680271b19294e1a081b093c306c40b08f4f0e62278452989c519ea274a886c3111cce195c36693430bde1af436286b70b9a348c129805300ba09bc1d081e302ad442e124868c94df195c2e48dfd14dd44262e39105849a43f2880d18722f645247eb8f512302448426284610bfa036416f873ea1fb1bb430750f98d9a195c51850b3810209c2858c4fd0a02494a850c6c50d6e308266fc67b0cfe0a7a614c05d02792cee59d8c2919bd427635e8720a10b078c7995081a7f601da65bc03502e232da83fc50508113c7e3778f1e961f22e4587507b824e078c2de81b10ae21482829cc010a8630d231bcc5b158a2f0c33885c50c6d4126548924113f140f602e819d087210042be502d8b4e38340cc85bc8a2314442a2855117e538362d38e0ca053372c10681d4a02b1cc44fc50118e1a0f3c569500f824e37d27f6c44919b93fa63e7888d0df93f7633d86469b431bac6d04b45968a172c2f74d5d8eea1832537cd5d14dd3f067e090f9054a43c27e4c6570bdd3ade75b82969457032c5154f2d812a3cb25b0c6571bca3e945b04fc5a2d63fe415482a5221a3d7c8ad4fbd9f7a451c7ea82a721f53ef67de82a305523f427decfc3054a43ca5a2c3d30bde17d43628233087105ce0b98b4485370bac14d4fad8a064a6a799cf330e4106060c0857a9f4b0a1c2484f6985d60bc43234ea58b92195c9a1867b1d4a191a1d4c27b07513d8e32b90089ebf07f414e4f559e0a35727a9c32b06b13d3e4ef8a5113a2270c67ac27b19e93cce9a981b69e5b0ffc01a4f2381f60512782c287091d3bfe319827e9dd7) (q (ReplayFast.packedGroup 6 0x16448424637809a18da915c0571bfd27761d2863313b93bae77583ff00ed1d4e27885c30826178423c8752a3fb48142c4914f80ba147a848c4f3229d33d62e78cf49f5747f47d581892121489e25580551bfd488e2c885249a1f0e346874d5f8cf6357a910c36323f14876049921b85ee35aa8ffc7190e2e06d28fec18b1f5547e61728240a3d331745de83db170926a626689a8a3cf14bc5fa4417807e0fe424d841723cb036403a51e185ee0a7a8eac40f0bc1411607a85bca01717f42ff90449f673ecc7c850059f2a401c0c3900c9f67402c0c390049f573ecc0c28faa8d130bf434441dd83ba473e3cd87c0a39b00bc09b51cb805a10ea8e2c0390135470e07f8144a383131441f51b981fe05aa8dac205052d410e2c485bca06f410c2989036a35b15740bd51ab88d2117c841488f854a223a201c403087546a68d4845f08ba3c2a8d4cf0908c242f28c5c5fd0e7d46262978554a30b00e403a51818132270a8b8c01b22e145ee19283aaa2eb17a489643df83ee0a8c1ef4e478cb2194c7235171806210ea19dc03300620cec449516f837e3ab40a1516785ae0c2a8acc4b9112d04f6027813c8c5317ec96f87ab0fe618a28abcd7d089a19de006801310f110b621686769e0b19447825155891635e28a5cb79070a2c728a4c10f242544ee17d870ea267017c2af8234a25b017c11a4df9873608ac75983570e3a37e287ec39921f9443664f803502320d62885c3570e3a17ba880c5d10c1d43f632b822b15c247c42f7835b0806017408c803492bb04cc71c48438d8625742be45a38b4605ac94f884294df17b466084a514dd43e62e7860aa10b474428f50698e3e14826fccdf9106d41262468576a07b141c29d502980be3cb280fd2330ac923ce16c88f29fbb02446b5474787f2012c3a34015900e00527e2c06527713d560e6852d1e453d4e26592e0822b1dec8ec8114978f03c45e34f5181260bcc06a4f4f898a0fec2254cf988ca126c67c4e5b8076396a571c1cd15c53c9607584ab0162007c2474f058b92191a443c583110d393e1b6916e9c1b038403a4e018b9e2262491c1750d8e0f0a448c0d911211d0639a8922841f083c3a04dd1879e0f0a6dac429262136b6190874e9b4714ac8304d67879a368a6adc899051e2b2a44cc6551b591d2e0fa874b113133d63278fdc8aa70f4c2a944078b0e101a671c5911b6915d6330857499b7197c72c4701879a1c02308c0dd0c2132fe3298d66994f036c6714c998b0238320b9c58702e531fe32f8dd098530f2c7a9421381b2084a45fc6cd117d228e29788a29843019c9604bfd8382356a5fac1bf1e452ebe80880a896ff0c54111827296c7017490b813896b3013c0424b4587a2088c1ab4b258bda2b8420e4b23821e239255ec3d10e4128ae02e843884673c24855909f266e412a00bc6cd0cae005c1e9822b19a617bc1c183990d7a1b14569823306ba04cc5a2859314563d2c65f4a2b8122023c51540179b06005a558c08f012a130a54cc091012a15f254ac3511e49294e8e491b908c23dca507c2fd0d3927ce6428cda929b2e341c28b308e071c0c59148f786f6230612483ee8e070e145bf41e58d721aec08540d38cae10cc65540178cae1b3400b83d5044e0c542f782d30d7a029c56984e4802f195c57086cd01a6005c342829b1cce40440f2894d01a6399c32b8ae1002e1a1414d86cd2022079447b8c6f13f21c0c7d288c122121b3432b901115c21c0c14e89e30e6230fc61a8ac518c2316c6098bc308f2112413d915491ef164483d808f1811230636686571cce404457080170d0a0a6c06981e52482302445cc9f90e622302381c6570b923d542f7463781ca02ca0f2c3831932079214dc5cb084617b200bc0d30cae005c56c93432212455c1168439005a399c14d869d0cfe363214dc38311ee31ba143c9f31b95005e32b80d307061b3400b8e670b1a0a1c31b829b0e162b4c81686f920a51bd666e8c930a86334214dc6cd0cae404464c8a6f03fe2af43818713141e1b3432b901106320c44059829b242e44b461446378d9a195c733901101a60e0c1438c9914de005c37a863711721a74969910b157122e632b86cd0e162b4c808858d1bca2b841888a530536066490b8f2d0af918de73386570d9a1bd480880d307060a1c64c8a6f002e078c5298fa51bfe34e454a8c3518d231846128c5b165e2f0c31b88b909de17141908b588c6f18dc6304a958e62300c62e8ac70c3e3f12529c6570d9a1c2c56990110b1a2b8418c831101660a6c89d92171e5a40f237ac2870d9a195c733901114de034c1c186f5141f1a744f0c68d1b86322237ac6cd0cae399c8088a6f0dea283c96446f58d9a195c0698e67202229bc14383110536102c4c58dcb03aa1cc437a84f1178a2324653470398da2b4c1318702850f1b3432b8e67202229bc570829d01a60e0c1f68c6f13c20a1c7d2869d0d1a0bec54a8a5315324b248ac898a9533230c2a88bf5175e2fbc5fe8b7720d22ac254ac6570d9a40445378fa503c616346f2857d033a0562529c0d30cae399c366901114de4b246e589f3141f31a48998e4e93e71cc41c28b8c93c3195c73380d318de005c0ff838311ef098c54c48eb96c62c920ffc5f50bde172c21c41e591ee23aa00bc65701a60e0c57086cd002e08b4655805900a601742f7826f04e6) (ReplayFast.packedGroup 6 0x18ac7ca84630c52098c1328f891f16090637d862d10ba4a8440692210fd609047c689070c6219d2315cf8f1f323e142fd86911f12099c1318f8b1f064bd496f87ab0fe63e5423186fb0c5518a67c192f50c511f560fc82d91f32054c7be8f8b06ce08ec3d387d507154dc617c80ed00da4dbe47d80d4a60b23ec17c80d492cf024c4b34241817609043f581f51f0609947c583671ef9090e0e5806706da4c1496e87512532003c12153058012002c98252c385aa0bb41778f851f1a07e41b6824324ea4b0a935d26b00e9394e7298f8ca6db03d47c0536b8022004c0a292750fd520164018805240e0e9c0a2800f0fd54d9e1d19365830605e29b1c1c105b620fa9afc08b05c24b7216fc2d905be3e249f98f86a6bb13349add33d05fa3e6a725c8931c9523be0378d4f1a9a4e1411e8f83006e07ec01f803511263e3a267c5fd1f31051e2678f8511de200c40392070ebe4b0c0a381491efe000c05c81cb012208f47c68ed305f22f1a477c4cf1f0a23bc76980e108be4e143aa92b1028e052400880c5089523be47784cd1f360bec99e48efa5c23e3c029846f1f3211747a7844b1f260fd444e44cf85b20d9c47784cf1f361e9c95092070eaa4b0c0a381491efe000c05c81cb012208f47c68ed305fa2f1a9abc00f047523be16e84cd0bfe0d9c12087a70f56481c40388ef028d4d562978f94a6a70bdc320868709224fec019856f053e2d0c14c4961811625829a7c08b1cc63e1a9a2cf99268a3e6434885ff099a09947ca8f8b0df618b442e92952542113400980a2a6973e3c9a3c4a511d94d1622e8f94a68701b4078933f91f619aa99ec4c51f2602545e353398cb21a7299ac1bf1ef9241e34888fb05b207cc00281f91f0e0bd414c82a106121efc5f280751da60bd45e346758d2217ec16c8675267207e47c382f5266a241c12053398d2217ec16c87eb25324fa299ac7ab0fe61cc43164be997d23df23aec8050eba4dac720532d9da64cae22f8f94a64f26547cd53258bfe0fdc2668452a0af11d40eec1c103b9400e15f897a814f0f5405381ba9f57148467181409d3b0c6407882728fdb1fb474e4b839f56400a553cb8307b62eea551caa3154e0f6c5634fa3987a31a27cec0df03ad290652082a705463e8a520cf9d054a415a511ca411849274e4e98a22a63b32146ef531389e6158a984c4db1ccd4c0e9038746a6030fdc720523580be10fa8f2c055027d43e602e813e8abf1b34367801d0abd3ba677482d09b9314bc2958dc8a00b19ec87c4dd78022112a4e9cdd713a53ea62d6818101a92d660788b589dfb0844563409fa45a3bf4926809f0d6e3634650c64f1ed219f434e496b82ca48d24afc3b324ad2566638835a8ad737f421b44ad895a15ac9664917806610f204fc91714c2027a495c133125523761268270918f231c46e492b87a616446504921812a024c5cc45498a9215142a7896a8a9325642a4895e92374ae4068868c8a2713bc2a28512918f231c495892112362404487c27b012a023c049809101323f3c7d4847902ca243a223c4472009382e2148e0b1c29424e2148d1e979f023c0498bce9dd300640158ee891f73b3c47d49338e6e24ca774c3150469158e23c8ee90ac515fe04a8093012206042bf871b19031b0c32541818e16025404881808e0b0e6c3824bb78d761b143044bab807218bc8f287f30ebd23ee47d893a92832edc32448fb91f60e7c45748fba5262504849890101a20fbc01588fb106e0f6c37286e71902094c2d8891f17562482849c0d10126024470883f11d660f227b6c5fd1ed90f1e049809106620f1a7d9d0931f65240e35d8902a5eb3e0c2ef8f8e9903025404886b919024bc62c0857c8c9b034404a80930c994bb60c381d8a5b7024c04883cd078937ce0498091079637ca885c6b70d76442a963c65d0bd94b1612683150cb609ac136839325aa0b2434e80f119be00740424d79806214240bc8d78a58300c4147833917420f1c0bb848ea573024c04a8ba0a56f0a3c1e68701255b0b4407480b0a5471cdc6194f3588261a82156c2ad1e6a179294ec1e31dbd4a6e3988c36a52303ec0a3423f83ea08fa946c6a506854a2694a882ca50f10b4228449389263d3a941c5c124fb2b942f05277897210da939c49300f149a62d984e8a4cb1f64931c5550e721562666c4b91ae92d7e36686cb0da22d7c0878a8e995f072c7914a43952e497426d8a429187230c6124a43a4b2290a526c7150d39290e52187310d961b3c8294a438d961b3c66e8caf1979283e1888a0e947b0e4c0ad4a3b8d961b3c2a64a1d8d9a1b2c3678cc5199a188c639461b8d9a287451d84db149a290c30d8a449477153c51e86171475287636686cf143e185c50e525d8d96399a51ec54f1479293631086171499496635592518d6214ea520ca85021e2cba51cc67f1ad5286633f869c939b27344d5810f1431166e2cd8a3914810326172836d0192090279ec4791e79490e08083aca47f1b3c1ea8d2a95fb007457e523d80aa02da91dc2270cbe17ba59ec58f167927ce4f980349323122c4c84c5784d609b404183a0977b140c2024abf957e315c13d8bbc9def0194033806b1ded1fbe03280e105ae1fba012c0330056009400e83cf18f124264849384a47313ec49452378d9e1c2c2c18720822703ec0df8112a4671c6c38f82cea10b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dfc0068f970ae63e4c2ae8109020e3e147c88f7d1ade17fc12184851f1a18cc17a8f8685e704240068f971efa03e405c885d1f12455c17882eb02963e6c7c3877b27fe0e9c7bf8f910aba15cc4308f92820f3df47c89355020e0bb47c4885d1efa0be47c681cb05e63e1c045845282133e449aa8f7c820f38c47c88f7d004600a46b58f8101aa06fc0788ed326aa00347cb83a71efe3e447be8d6f01f23944482808d08b63e4c7c7857323d500361d38f7f0212041c7c88f7d005e353c6a68531119e3e143ea82f9001a0d8412986051f36190c42e8f8904aa09747c18f991da600f42284643874e3dfc3ea800d06c236047c3808b176d114e6b78b60801b233c7c287d505f23df40e68f910a620e9c7bf8109020e35bc07c802f1a9e35345718783100e38c43a8808b011a00347c38f9308a60ef42fb8d5104a6190c1ba86c88fab233c7c287d510ba3e241768e308fab3e347298f9101f23df43ea8ae30f06201c96588cf1f0a073429883a71efe041c0338d6f005e1d449af800d1f0e114c17985f71afa094c7cd8ddf0e5a25d2729c7d51f2203e47be8ae30f06201c4678f85039a14c46b7825b1ca63e24225885d001a1d423eac8cf1f0a3df40e68f910a6235bc1b087d506ca3e247c5885d04be095c7298ed31f0600f403a875f20163f1440385f72651394e12f932c919f3bfc7c48f911ea23e6c2ff88cf1c62394a467cf911efa03e417582ef1f0e3e341b688cf15c53d4677f8f891efa07347c885311ade03e41788e311ca235f61d38f7f006200bc045808d1f0e35f47c94eff90ba394e7be81cd1f2214c41d38f7f1ade00c401786770bfe3e6c5db808b011a3e1c7c982f71afb190414f817710f92ede7be8d6f039a3e442988b6181f2394233bcd7d0cee114a1d3cb61074e3e6c011802927592d867be8b611f0a394c1b68f8d06c23e245db83f09ca73e245db8b611f0a3e447be80230052394c99e80d501ea3b4c4258f809ca73e2442e9274976f21741d38f9b16c23e140b081e51efa07147c88d6f01f20bf417b8f8d1f0e0db41d28f5124ea05bc265855d1f2e40f42d843a796c23e147be81c51f2235bc2ff84cd074e394c7c4885d176e0db490d8f8c9ca70e9c7c88b611f0a17fc7be82eb1f0e4d5496143a79c623e442668b611f0a3df40e2808900ce35bc6e683a71ca63e2477f80a31da649ce00292a69ca73df45b08f85176e0d9c7c58f91099a07146b7808900ce37341d385ff04c24b7c7c14bb79f2213347be81c51ade02245b08f850bfe21da5b0c02916c2035c42e89151f112d860b08b61176e3df40e280891f2235bc9398f9b1ca60be47c6927506ca3e2c12f8f991da617e495f4e5381123df40e28d6f02c22d845db8f9101f200bc729527381123df40e28d6f02c22d845db8f9101f200bc17d8e5384a60d849394bb79f2200bc26684cb1f363e5c17d8253066a042c28585070b612d865db82f91c623df40e28f9101f2008c0148f9901aa2d843aa92b11ca52ede5db8f98a4eb3e447be8089038a03e46b79273a6aa1d425dbc1611f223df40118029176e0bec71880d501ea2d8407b80f11f021d547c492b10f520d8414c4bb783ca2edc30492218d86042a90dc2ef05ea3e247c3885d12c1459e4ca8f8ca2af3df40118029179603dc7c6891506da3e12805cd6f0e923e1c0458fc4919f49d446747d58faa3df27a8c789253207e411dc36d04753bfe42e85ff26424d147c149a9a65626a2718c023005238c26b7cf7d1f22030c07c8d6f1ca74d540a24d6f80520b5401180d51f323e4405d92070eb62d860788ed308c24e1a302c60516c132367c08f8b037e3354729814298f70e8c7bf936503ad2fee06f8074800f1eac95088070eaa11340038078972709743064acd85c63bfa17fcf9501e23e441208f8100da3e6447d845d01aa2e4c7c480e3159a4d0c17d82f71f1a3e147c381c10bfa238c3d392990f361efc0ef82ff22cd2b367cc8f911f3617e47c4806d01e223ec06a82d517f63d4412c824b1f0e0b247c182a315992fee7cc8f911f3617e426682411f023e240718f85266a455a5c9c06d01e223ec06a8f91122a0bc47c2900b0c1a2fea454c36d115247e2483c3a7119d228e34c84ea90bb038c0708f8104823b4a185c2dd0615203607093848c5711a47ca42999da63e3416d80df0c563e0c01e890905420a8c7c382030e920a647c885f70c8235bc7c947d586ca19d612d8f8a86171a44185462b83a23e3412b8f8b02aa0d944ea44518bf2118493984508c530b5c1c5c0f71f110c1e03788fb060e17dc3a48f8705ae3e2407b866a860f11841fd80c7089a201c3af80bb270d0b9e07b8914828f3e54297814684833e64120806d01da23ec06a82fb1f3624547c4869105aa3d447c38f7d04b20b9c7c187d705461efc18342e784824dc47c68f9904be3e2c1b2838b1f2909067ca824111f601b4173921b1f0d0b9e7c28f991f2217f412082e71f1e118c47d80ed00da35ac1788f890faa238c3d5880711b614ac43f8f9685cf3e643bc81531f161bec7c28f7d06ce020c3838f910bfa11742978c8d172631ec4818a2684833e647ca824108ba3e42120cf990c523e543bc81531f163e147be836704823e0c0fa88a31f2109067ca8f991f0a3e6c2fd82e704c609947c48f8b0d220902314cf991f0a3e6c2fd82e71f1e) (ReplayFast.packedGroup 6 0x35c06780c91da6022c04480bf000200247c38f7f047a0ef43aa92b11d32050a002c00b1efa001c01380730009028e0038f7d00e706fc9b6400580263e247be800701ae03247698065107e4b749538bd90eaa4a6400293870fd611247c840279efa001c06b80c91da6022c04480bf1f0e3dfc0d99270802703dc003400b9efa001c06b80c91da63e340e581071efa0324769800700163e240798f811f1a035c12a8f83007a21ac11e80090eaa4ac466a86748017001c06b80c91da601947be8f8d0396002c96e92cb107e1e540138f8506da004a013c0271efa3e340e580c91da6019400380d7001620fc3aa80731f1e028c01b803d1f0603be0fd8007019e03340648ed3001a094c2fb8f2d1f263e444398f9881473df47c681cb01923b4c032800701ae002c953407381923b4c01f80a280173e347be80010012002c0398f8301461d5495892a104763e1412b8cd51f15028e00380d7019208f47694073800e3e349b680c91da602247bf808d1f2600240008f7d0396001c06b800d00e64e140c187550eb605e41d687e925621e6c1d18f9710a2077c2ce83e2804f3e34003838b004e02247bf800906c23df40e5800701923b4c00680f51f02050c9a68781030605b4051402786c23df40e5800701ae03247698065107e4b743ca92cb00273df40e5800701ae03247698065001a03d407b8f811f121ea45fe8f7f26ce3e72003cf91000e03140134007828e3e14267800705b20324769885d0025009e00381471f0a0b640648ed310ba3df401385f702963e6c7cc88fb08c203bc2658f97014216e49aa81671f1a19ac2d781eba68225120b3c36d23f21e9c95092070eaa4abc0018e0c829703247698007028e3e1416c885d1351009e00381471f0a0b640648ed310ba01940138f9b0bfe1334493927310f1009e7be8007028e3e1416c80c91da621747cc85fd08c2249c479887310e23e4c7cb80a1004e3e1c47192a10295009e90e86870c82009c4a584d30921052e3aa9386828f001c0a38f9901923b4c17d8f9b10ba3e4418584610f861d720a3c06f26dd001e0038f8880274cac39f40079f3223ec00382e71f09001e00385fd1f21001e0648ed3000e01bc7be814b1f0a3e44230814702ce23f41b683671f1a3e2c1308f83007a01d43aa8013264d059e00380c91da63e44230814700de3e140a583612526264c0b38f8304c23e2c37d8f94828f032476980071f2211840378f850296240c0a383610dda0df41308f8302cf08fc01e926a828f001c4c680c91da601bc7c2814b1f1a0b940f5400791f6032476981471f0a4ff406a8f87000e238c9508755270e03243158ed2828f23ec48a40ef88c21cfa064c0c91f12098c7c1825d1f0a3e6447d806d028e4eb47cd85fb25be1e9c9bc80b90176099c7c580ef048200345c993fd17923e1c177830d1f1a0d8c0b383e107ca3dfc1d1872d02f2494c55f8f970b0e06ec2b9871d0c91051e47d80c91f122f240648f8904ba3e147cc82411f020b5417882ef05d63e6c7c68f870bf607044b084cd1f21028e051817881933e447be80f110ba3e641208f8100da06fc0a3826504be3e0c7c281f505be17f43f587a70f3603247c6934f26ba4baa064c1bf10ba00346928c7b0191051e42e8f8b04863e341b2829904b2051c7c142999f163e341b282411f0206fc7cc8f8506ee17f44ea88f90ff222a4041844516ed090e7c582411f0206fc078885d06023e64036934f04863e1413582df0bfa0d9c9a2935b10ed090e03680f12609028e1d18d6280274a8494a80a3002639020f5cf7d03962fa20b7c5c90be5052e7c88f7d26aa3df447d885d1f1201c40038f9108c202f405c80bb254a01bc7c285fd26d6201422640079da621747c480bd05e20bb41758f9b1f0a3e1c2fd88e31f221184003410988c23902050ced3017a031406380a100de3e140848f8d132a0d849384109817a03140378107a66e3e12050c8fb275a3e047698f89017a03140848f85020e3e340a58361014216cc8b781df00061e645f28f9126622fea050c3611f023b4c05080c51a9e35342d785ad03d614a4377855d0a06397c7bf81490ef61e0494f816d0f8605bc3db83a31f0e0dfc8da414b9da6028414c8f98820f3e0476981091f0a02840a5810703d71e747c984c51f21041e2d78529014202f40068e5f1efe041c1d1885107e6481c1b983750eb623ba0a5ced31e8e475c6c68f9502ae2a943038f912662131429789ff1f262ef429d4109909622c41b09166820f03142d785ad0a5215742d2885081430bec17e8f8511623e32006c029004600c47be8f91074e3dfc00684cd099613147cd8f971f2615cc24791ef0f3a3e047a384d105f60bc417e8f851f123e3417f88b11da500361d38f7f1efa35bc07c80230052042400680a11f3635f406a80f506823e040f58f8881433e440838f850bfe003471881091efa35bc01180290cee06fc6b58f80801b04240838f851f223df46b7800d029602847cd85ff04863e3417a8f8711c61eac4038ebb264a3e4c8f58f8e829704240838f851f223df407c80b910ba3e248ab82f105d6052c7cd8f870f0217fc48340a18212041c7c28f7d1ade03e417e82f71f1a3e1c0e5836d1799003608481071f0a00347cb83a71efe3df46b780f90ae63e4c04682f308a23e6c17e8f8d03960282228c2f3074e)) (q (ReplayFast.packedGroup 6 0x8fc4024975890e35e2447c0dd111d1fbe04587ee92df03849c349618b1a40b21d8c5db0761081e2ed82068903131424048a381ee228a173c6eb05cd02861e880a0800f03dc0034201840245d24acc0d9230925363759100929714ac7a948d18de623424a3c5831b7912160d18484928b1944672492d8c9e357a493c4fb23f9229607a88a5267d245e0758ccc920f16242934905a42e2e7245fc6d1117d23f607d892c91f30f3c65b4335866a0df2479c64f198123be2c6907a91c71b4469f48e18e163eb2468c6d3161d1c0e32f8b9088871c0c61f40e781ce110a467c05b248922de0df81de916b036c97648b3838a470a454c15116b121f6965929926ae34f243cc2a5238921de02d8035026e39ac11a842321091006029846f0ef2456425c897b044e10ec21b840119c521ce2b9887c90d70bdc3208d9290c3037471f809a90bb1164980484b8d72238208fc131023e20aa3d1c5c10c2e15143d148318cb648fa402c0a90cc2299a3d1c7a324311fe63d18b568fd7049c0af47e98dd613ec29a47d596824d1c6de47d18cc236ea3dbc4fb0a6d1eae3678e168f4f10dc8d847a3a15a208a3aec40b15b1052607181488eb34114273474b86aa04ea1a9c3530e920f0228bc10f0a2d1cfe48b82348cdb2cb45c4838518c919a63348d0d0ce2344a334c6690cda342a333c94d18d10e3e6888d190cce345a094c38f221a04a492346038b8a19c43014689984e043c543467785a60b241e691e08b3b192c32282f70d151466468898f143513762c7851e872f4d1c69c436b86420d1a1a9c2f904a50a0e7598356849f1b2c35c86bf0a324d6441b423f8ca6299a0b7c65102dd084e108884f0f8e07ae94685e283bb0e5c7614171892e2e620a4c1dd10c500de3a582fd07de0f3c3ac81750b6200dc92c81eb154a0e2c6e1403785fa1d2c3ac83ef02ea16b404880371b1a2a9201bc73f132a0bf43a5875907de05d42d886ef0e1a0cc43ae8715029200dc36441498d2e350a01bc74b05fa1d64048899507de1c340ba8171077a0f3c0dd85b10b5a1cfc3ae83310e2a30e42288e47091e035c2d986ef0a520e8c0c184fb178e03dc26e84e1173a1a243188655049e00d401b805b049a17dc1b0837d2526084c141823f02923e7c52087a2847f3ed476b8fb90b3a3eda109c23f04260d4a11fcfb102923e82109c23f0cee0dac8628213219519de79c86770d0f1f444e14353a1e23c648798cf921d90a0e141835312de19dc1528fc11f7a33e487a43539e2e439c8748cf921d50a0e15381f701364d24141423f8d0e026c3b2876125321eb411f896f1cde0a0a11fd055047e416a0a4c1bf19ce0522127c24f25d20d4c1be475d85fa1d2c3ac83ef02ea16b44ca85b1077a02443ae85cf0c963d1c3d347a9837e07623d3c6ef080b101429d475d85fa1d2c3ac83ef02ea16b40488d8d0d111d6698d81b68e97161c2c685ac8e7f0bf43358e6301222f521c8c321072119762e480a30cba05bc65f8057056e25e2396c61722791bee812901d1ffe3bbc80688b120311a1e04b8a4120aa0aa48334677812e4d8478d4675803a00bc09c4643819e07a21a9c3531cd518ae4d88a1f021e273a106c10f041918a6070875907f915562aa882d10624a543cc844b018a02f40ec4605899616d4295844b251215521efc0e3074a0f7a2d2c0fd1cb5167622d854e8aa706dc02a81b48a9f352c7a745038826389a228c39308a1133e1cc8589025a148436384ff0a022562259c66f1b860f02242c0e708a7015405844518dd609341be844d8d8e14ea218c64b09620b4220ecb3b19ed001600288b7083a189430f8cfa883b22dc68185db116e29d2201c033052e0a7417b878a87cb0e642a943e38caa0a3c1e682d087c319648ef43bf8cb6089454e43a78c9e357c9798cf487171c24702437f964a2b846e0841d19550de633d8e0086e719f406a430b88261782183c431095d0c06194838f02520d6a17fc329071e377a179c3d503690b9e2e8860885bf016c028815a85330ca41c78a2684870f441118d0e848312ac9fd423b820205ea0d9c1b3147e28842a08a2c836706cc59b8a1a8367153c1df416d8d9a4c320b3c65b0cc2139a0a5c4791e9242420a3c64f1306100c322414389f62cf2083c6d1157903be35b86b91b8d03361e98db6819344fc1b6908a818f151425940bf862a1a72053c655051e192a051c48b19d10286117813506b901ce75b8c29004f04045a54013879e1c343678d2a801b1b1435b8378801727544fc83db13b100261b6874a800f0bc45f340059166322c45a8c8e80033df400080091f0a004c0028f8d05b60d9433a8f88800b00247c28f7d01923b4c0028001000e035c006802704aa3e0c01e8629047a3e1c3aa82032562002c12d8e5f1919009e009836100123e140648ed30002031c00380d71f120b7416b8f9b1f0e3e447cc8749060e17dc3038f93128e4bcc9a5401380123e147be80c91da60014000800701ae00340098f8905ae0b6c7c38f8d1f223e641018461270e002c3aa89811efd002e1de8ea71c6a494c2c380a68013000400380cd05bd00060008f911efa001c06484cd099603d47cd80a11f2d00060518000800b03d40034001801600147c2800100263e247be800701ae03247698065254e00dc001803f007a30847c78f8306c203ba000cf7d000e) (q (ReplayFast.packedGroup 6 0x8c1c990a8804701bc1e68a1b07aa49ec00490a50b660fb48558023215214a415082db007a42540a78153200e412c784876d24da32ba011c3cd14360f5493d90a521560b6c1e883831d86008c221866721560f54150803d212a2f5c0a690bb1ae6412c80385a1008e0d947d787d3058a4262023c08701ba0c143e192bc807b070401e4023879a286c1ea927b214a1c7c38c871305423c24070802305aa011c33989131f5d011e16a90a51e120384484909880470f341ea927b214a3c2407082a100460fac16290ab21320b6c4844023a4f60fac8528faf1e1242ac06e803905b62432004c53d028201bc2d985290b720f740048023037a011c7eb806d1faa038c0ed406d879a0ac407b8fd1251e3f7c1d28ce112022142023c06f028216e41ee8009004616cc50d83d507a20a840478f2505720b14160891701d6057403680d5008e47940ac404785aa06f429480f9007a41b403381f4807b038c18291cf03bd008e0448a1b0a520f541e88fbb1e4a0ae4162891721ba433486190d703ee012c1fc815923ca03e48278067160a22ca004c3dd0b7202240a0806f14360f541e8800900ca011c0118fbb201a3c9415c82c50582479448b90dd219a430c86780f921ae07dc01e8e571019008e2d983dd001214a40de80df0046076e7d38ead1165008e2dc806f001201c42d9815700ca050450d852907aa0f44150808f1e4a0ae416282c123ca245c075802301f2035416a81db03eb02248a390fb22d2458483681f7260622ca0edc0df037a077c484879920b2061696588b2808f01c4086815680130f742dc806f0b6614a42a780470012481c4598184808f16cc03785b907ba153c07e8089143614a43cc8795259622cc1ea8efb1f4e3c941628917210e416483e83f9008e1cf412f9060801316cc03785b907ba153c0048185a09e06f40c281d901c63e9c160906c80131ecc07e810d07ba16e4044806f0b66286c1ea83cd00ce07140ab81f50ed23c9416289170726097c1f6800903b64374861874721ad1da60b083cd05423eec22381d901c63f541588fd110ca4a3c7ef41f5838a04340b085b303ea3eec22381d901c63f5415882bd1fa207dc7e141f5821a055c0e285b307aa0f3479282b9058a0b0448b839304be0fb400481f521861f7487d41f583ee07d4889454f943614a43b488b32596481c3cc854f0f02054477082b9058a3ce40fb8f208f03000415c82c5203607dc809454f8a9e1da40e280ff00ce02243d78151201a1e043eec0e303b11ebe1ea8ee11e4a0b1448b8f6f1e421d1c7b04781811205841ea84471e4a0b1448b903920261d1c815454f8a9e054400082c12039153e77082c11e890f762dc814100de16cc29482a107ba153c0c381bd116a2e8c3cc804100724b2c45987699ffe054477d454f8b7214a42d9854e8ea3485c87c454f8a9e22cc827454f812e05843bd875125fe05441338265088e433c3b490c287bb14a41ea83d1079a3b0c0ac815d00da013c078813f005200c408180d507be153c45987810f860b541ea82a1061a0f7486780dd06090f7e37792ab26390f760c38ede828301bc50d83d507a20f341508a75122e47ac3db85b9240a05042d983df02a21e943d7904b212a42e47d790a901b602342949239216a0fb433384c521560d9471e83dd16d91ebe53a85b3240a1edc2dc91eb07be05443d289170fba3f5c91c83ed0cce1ebc7ef4851922a3f2a3eed20502a21e943db85b90b6614a491c83ed0a9e22cc9658799116a435486886670f5f1cc461e454f87da41d4838904f0cce061c53583db14d10f7e48b84fb0a520f7c908923907da153c3a888b31df6413c0c387dc8ea34b2c90387990eb622d45858f128a9f1d4477b8fbb1f4e3fcc7708fdf1fde22cc06f84c5259613d49af8fcb0e923f421efc9170282425485c8faf1e12036c01c8f090a5242d48d4854e80df16cc50d852907aa0f440378927240a29d409b80f902020f7c825877909923c2484a80df10a206fc75643df87aa0f4450d8a6700de13241ef4751838e071483a44c9a3de1eda1efca75122e13ec7a190510dde31bc1d08ecc80df0f3450d83d524f60f4409d8a670a521c7403783ed24ae0fbc90782ef06c207a416a82fd088e3c9432484c907be1ebc0b28185146a4334870863321b9132680690071ffe40748209039011206f407f80e309921d42037ca4100de299a1efc9a3138d01be1e68a1b07aa49ec1e8813b0a521c748f78447011e3c9415c82c50582245c075806f01aa0b541ef82fb0c92229c8039025208240e44ee901a914f1ebc0c290d521ba43344ee90e08f5f425482590b9214a2d9485f43df87be002484a904b2156428c3d7909e801302240c280fd209e435486e90c321ae432403383f9008e00221efd00d200e4094809901b07be4072037c13b00da01bc45386fa94eb13ec70a4a6787aa11ec76f4a4187aa1c7c51fd04503d216f250fca211366043c4e84a1b8fbe27fe2d3853c93b7136c74649d9932648123efc47b1ccd0ebe3ef83ae939f1cd44f649a98e3e1c742f9816f1085268e4d1810f13b50e0612f838085cb452c60942e185ca0b848874995954e31524c9cc990b4e34724c7c1790af914ce279859f0a6526365b386e31759260659d8cec8257046c0958034916b06f445a47d58b061f5236dc0f50cd5180e36d8602900b) (ReplayFast.packedGroup 6 0x1cf63a0873c8faf1d043eb412b8e8204aa037c74100dd047e3a0811e8db71d0436d41298e8204a243bc74110ed1c8e3a0872282e31d040b844cf8e82133a415c74110552f1e3a08f3a86e71d041b94bb78e824b3a5d6c7411c952e763a0902897371d049d64b938e8234525c8c7411b812e263a0908494731d0451c4b778e8248725b6c74118f12da63a08fdc96cb1d0487e4b618e8244321bfc74106fd23e63a088f883c31d040f04b4b8e823cb259bc74118112cce3a08c9e92931d044a44b258e8231c2587c74119451ed63a087b4960b1d04599485f8e82217a572c74127f92b8e3a08e6295971d0469d43178e820c5a561c7411b192afe3a08d6a8cd71d043354abd8e822f2a1a0c741068108863a0822081ab1d0406a4aa78e82475a01ac74100692a763a091d0905f1b444174a9b8b1a0f3c3be838b040d29de74185149397043c4e54a6b882627ea534c32b07322d12083c661020d299e3e8823f07611b8627786e10b824892063cbef018e2fca52dd037200129061058de08adb296c2b64a3594ee1ce45fb47e58ac231da1dac6cd0fca1ae41da47e58e82375424585850c9e135426c87e506e60a4c32443bd8e824554245864f077a192426c866a92470a3c56580a68cbb02dc93780550a4919461e78923080d11fe23f83bd22a911fe329848b014619242e78aa4886737942bb43b58e82194421992b90b9211fc1da865c88670f3c97c43b5814610cc14a83b50b41286e6398ac1190d27ce3a08567209200d224bc741092d277608c89c78e822b0a23fc58508fd268e0968df492ef06540f4496b8e8204bc65c435d92260d72066c133019a1b1c2904947871602a249ec6550c8d24de497835c8ff310442e087f8926b211c3c6492f8d8e22ea48ac55d091d244e3638524921b08ac47f4909a34e44c42fe9198919f06d45d381b08cd319a483b40ad87aa02b433082d2916f02e403a48a7a4da22ca43ec52f2241219632d81068e831d04398893c8e8324dc383874112792146298908c908319a483a47418e6624bc1c1874109b63d2a417c3cb07c1203614a920c901713f43b747e789e625aa3f2c4d91f511f762c885268faf1b343868bdf1b511f4e3678b9b0a36233a3e4d27900ed1f062888c350a8630923d9c0e3116e1e641c3c7d7070d1ebe499893a8f2337cc1f74781879a0f023b6c6ef0a764d0435f86c70e791da60458087011a3f3a3a3c73718a11cf678f89f28ce714bc29691648cd319a4298852d232519a68ca852f233d184632d869c8833143c02484188b431c2c36485678a16159a179c1e30b1a0bca2b3c5090069159639b8c108aaf1cc4511454f919a43e42f944bf897e35d21b6c36d08ea0b6c43e87be8a6f320c7bc44f98caa175c146864689ef0f341478976888f14b4459444398d632542088ca887fb1b3c54d43eb80c6251a034c06700d241921efc52f1e9d0f7690488b2874b00ec1fe438f84221cb21b5c669071d0d9624094011e9d0d161478f0486170e3471c4305882621a418542c58a5614b4839418d8e3a063215ec2b90b822b9215cc6190b824752158c3d5150909de30c823390aa202c235418d862a089c47f818d0d39083e98589e6831b0f5438e82271cb231fc0c6400988f6002473341f59fd223920efc61125a24b920eec0192395076e11383151bb21a7463f88ff031b245c33b40f988f63a32036c029026d010e018801f027d00f63629220804703e46ef400987a20f34150803d08f601b40049239004500269a081db079a0f5450d8009007a11ec902810d09f614342d98529031a2a1461f8939126a31a40b292390a6e2e2c61e923b0b2e4c7c0a08c530aae1f843f284f909ee20bc3e4879106d60644021820e831b01b437c800880db1c4c1e6803d03b64d040ef871f07aa286c23d9205021a29d438e82a1068a1f14711806d031a2a140ee8c3e831b0d143e687910f8a388c9178731150e31040c6816503a2365c2de82750b2e47ac2b385650c961a8c63186331e7a3a3426a8c1483bf0c7418f83211aa62db20eecc6902ca09dc91c8c3c83b70f4423d8dca807b14f401e89f908f61cc44fb403d801200f40ee81db184e31a42a889db1805076e01e81dd1436262c01e81dd03b613c40ea41db807a07740ea81db007a07742cb83d507a23b7c3988e8d02ca288c26d84d50aca3004609883b081a2da20edc03d03ba077a01eca1b079a165c1ea83d103b6474c01e41d382ca13c40a0403d87aa077c76f81d3007a262a0efc2a10e6247ea0c2c1850f3100f627881650aca21043f3931f0079076e5c68a87178a2cc46208c270d1213c40b2856510761f2490983831d86199a0a0d01f22f501be0688c8507bd01b68fd87311789011e5c6803d8e622e2a011cb6d162a0e148fd40098046002476183151d1900260378393079a286c1ea806f24f6002401182c11f5e0af484c80430b660a841f690ab007a42540e08ba301b6111c0a8825b046500f61ea8bd70a79008e0048141079a286c1ea806f24f616cc8528023007a01b402340f9a4fe289a036c2d505b60fbc85540478706412c1b0852907aa0f4415080471e1201b405c80dd01c63ebc84a82c5029a42643e9900680db0c143df87c125961e6c94888b7200e053484a404780e20384484815d02b642645eb88cd0a0e373a01ec3cd14360f54037927b0012)))) (q (q (ReplayFast.packedGroup 6 0x327c0da82071c0a1b6428685110dfa2214427881f09aa031e2868bf923da031a103c50d0db2327c0868125040e136c28886fd110a213c3e39213164e47b458d42078db2327c10e82071109087637e85452545081e3e39213118906d676e858d202a078c36c8c9f111a1f741e981b502c2087457d8937183a144410386fd176636f44428325075d24de1e99047099d08760f1858d07a606ec82384db02ae08742688636843b0f4c42489071a86087449b47dd993e405476e888d0db2381457d8ab70fba14442a58c8d19211f7636c888d1c0a2bec37e8885109e1f1c6d48c8d0fba102c3508dd59ade2c9a57dc1e31c5e38342888afb1ba938360f1858d07aa06ec0558e2f19c64a5c3ee4dd59baa3072702c1e310dd223636c810d024e049458f92130f9e1cdc4468c230dfa136c2884c0da08e16340f18ce3024e06ec3ee8435085e055c54e8c7f0c6d2fe660e8c2d17f2381c6064dd5980a2bbc5f84c0789fa301a6e3ce8b18422f2a5a9c7310de6372c7308b53158d2ade5908ab716a630b258ac31f162911b6224846c97d72fac4f348658e1616044324dc18e622b547fc4dbd976609ec55a4b15864a2c526ddc731182936de53a8e669b53307455a8833163d0bb617682529b2f195c8f84c8f8da2323a5f4c4db1d150dc632d8223062a0f4416986cf0b121eac5a183ed06e201da2d1c0d90b4522fe36588be860f1b1c18349dd86562772533c38d17d126362c98a668daf1b5c4c649d98b022762299c6dd0a6521e606c887892470f34491487f81ea21fa694c0311a5110862e5842094df195c5374cf9873e05622d1c04519f107260e485a2917f413445f48fd807623f26c9c4612315363607193629afb038c82b4d79a1623eaa65ac655256d2ca65948c5a96db32d45b64d6f8e6e3144109899a9ad71cc456a4bbf80ba2efa623c739188d0c3632d87aa85a304e40808e08853f0b4c168830d053d358e2488c829abf10442078a109ab7356c379822b1be23a326add0151d163b746ad84db09aa2f2c64f84370de6075473085511d29356e09684cf0b12006401684d509b610ec2934d4f8d8e140427f8b2506b535366a18e1498fb152c4f44c1b87a6306a3c8c0d10f210cb61968c7d0a8a31d265ec3290dda0e348ee432d8a96154465e4307865a174c1838b3296c30e645998b609a9713fc4e34d438856106c2e98d3f953a22ea69ecc2d0a26307256fc39915bd2d865b0802f138d34ee09692049a570afc71949dd87320f2c4ee8c288bbb151427785dc94c70c7c5314d2591f61ae47888a9c993f1bcc64f8e8c91eb1c3447a4d1d88523762308c3150c21346630b91e89a2f0f5405583be99e3018c2bd4b85a68e11c2594cb85070a2ca24b5ccf1158d04be0978229043225aa097c3d31a4e0d7c0978b3292d70f4c4b58b3306b10fc61f88d1586560f2c3b18d93078133b667681d4993f308464f42df85be08d2689c731171934362d387b683b7196c0ed4c9999320b2a531c10f14c5110e2068442993f2f2c64f861f1d21340e379801699f7320c6fa4c9f993e2f2a1fec66107f9327e64f8e8a87cb08ac1f24cf788460cb42e94ce588ba3d6264fccc11dba195c6f88ce50cfe327a676cdcb041a3b7a672c69d19c309543064bcd8b02263a5c0c3990da22e041e981250d822f3266ac4b7086d33361c28b26998f033c1258ab8998318947304cbf8c6e06ea381c18d0e05108621092c68a0f141c4944cb98b7e3a1a65bc5670aed32ae1158d0e84a309447454ca9845a086c01a4c09953a3022651c0cf09d1094676e84db04a1323e1e98ad295ab2b546b64c09825622ea128cedd18120944647431986320dca128c5c704a2327e47d8ac29123166c7fb8f732112224485d460b88522d1a128c6ed0cfe09443054c9986d20b3a647c731191d325626c80d4991f317430f8c0298db0c543be865b07aa1c24385899d18d92a6e3868a9a991b1624367812703c615c43ee83cf168625ec0dd482f8e1a20ba607d229181d1c0618a87009917106c59b4c858b021c82641c4fd0b0631ee4c781010af931e650c80d498ef137c06a4c738aee1c5c3644bef8e3a1a72285c3e901a91426284850b092205e42bd47b598e21ed22e9c13517dd17462e985d0823f1644361811f0a41174636185d102561482638d14f0a4131ae38d869c9883249c21d8a74987b017c6634c0998721cc46044c399d16308626d8edc9813300c3128c54951313f45444bfd80fa09ba3f5c1e30fd52fde080817e86bb0d744724bef824200d2544c6cf0e162b245444be9848a08641374be784520c025efc3cd1ab514162828bc697b3040409c4bd79796300229fc5a70a7d0e9e37583a697ab12343224bcd83c6355c3be83e10c6e05525e5c7311805041e2c58106853b078c0ac4205840a0a724a3c16509e6251a4e5c31f0e5923d641886cf0b2223d24d3c3cf134d251e7a0920091eb0f3c4a3435d82ca23d2117c3d10a4a0d7428084ff045e087401a4313861a0c4c06a41b9a4a606e24d3c1270b22078c0dd897b0fb923be099830a819b164409980cd0fba22ec02f929686770cec21d47e19db21f82467c6c3220915c62c888ef19c6049c0f187dd0b7a016425c8571119d1f4e4e589a681d303a405a47418e821f4a4b3c74112cd2f263a091388edb1d043b645a18e8216822b3c7410acd) (q (ReplayFast.packedGroup 6 0x147c1838a47136a107c6184a798e0e031c48c4a4799ee36ba4efc6c71a95107e4c4858907da1b447618bd72666002c20f838b13af031c4fb441f800a3d748cb845f23410c1e20f8306936b2bdc641436386c62e2a4d6c9ad0e6a26d24c4c7071ccd25ce8f486191329259667a867b1ab9113635d844c91e7193c4798644828f2d2c4798146928f12344c7445b9eb6116c8c9491994a226cc5168a3713be291c50b8947138501ce039815c8a9315244b289890a8225ca40bc37d173e1adc32647bf852e227a0e9c9b3123228dc4eb8a2103a6277a1c3c8170f7e0e1c8c34a718c9a1cf24c0c68b111d12262448ce88b3316ac2cd8ffb1ef2438c5b890c0883b2cec20e89810b323372531ce97010a013c1af45058a0a04ba449ca75112631024e3c48917410be617c83f289eb457c83684f5222d25b62b08f708fc71a7426c866a86a32a541a8896d0fc5261e966859c822b03ec08a8f22926f00c421e492597223f2248fc23b166903268d080c917d924665168a370b3e29523eecb330fb9240604a848916c11e2e21b843d07fe194c3c580310baa192c17b8297027230a2463c8c70bf617f48bf48c7a23a17e4893488391063ca42fc8f30913f1a2c323488f8c8e192404a8496911b195c669488980ba10f2441c5fb1ed921ee06d928490cb43947e382a7221d0d8e43283631c9e41c21b1c36706c641d2432ce29225520f6665840d196520ae018801f0271205e7fc915b111e45aa404cf7516163fe2157c2af1bed1f8e1a88f3e860f0c1c4e347dd8ba60d623e2cbd104f62b6a3aec41110d247b23a9c27b15b91d3e2088b3f16ad1d1e5df835e8a7f1bbc29f4397872e29d2351c1271c19177627e8c0707fe15f2281ce4910562e4a063c0c71a25081e427881f0bc21a8c28a40c7818e4aca0facedd09aa3a2a063ce8b15ea3a2c0638edd202a081c2ee8b8113fe34ec64f81f50c16140a103ce8b018e3b743a389ff0bba1b6464f86f30ea6081c39881d50cce2cc44c58ad51dbe305418f914909e211e43e587c5102e1d3c250875d1191081e64f90151dba17743a98ecf040d1d4e37987310cce2d4a3a3cedd018e405464f86f309b6005c92087310e8d18ee32d8093011e1d4a2eec6f31d1a327c80a80c71dba177431d86f303b61f3626d80168c771bcc31d8e8d0de61cc43a388650a071cc437981d518aa35b460a898b1e6a104c2788479109a2154281922f1032261c677463b8de61cc43a387370f9a2cb43368c230c762a0c3f188568f9b1bcc398874709b62f2c0ea8b310cce31546b685510822298a3a9cee9059d1d1e0f1858d0b7a075462a8c150b2e169c3a9898a8c77308c6288f351821177676e80c70de629d47468d0d0cb64b342c486cf00121eac2a2cb430a270fb403b446b8e164be210ec3991bd504961cc822b0ec5031e74581251dba405406385450456182c26d8dd9003200b426a8438818f1bcc3988667018d081e32b8ae10d0a0a6c60440c7824a3b740638c9f0a8a1b6437984db0a221bf444288890f8e20242ee846b103e195c31d8207043a381c18f84d51639081e58f8c1f040e144a31dcbf116360c7c10e45dd95b237c4205820b19d9151609286571dba382c80a868515c20a6c604891f1232152c0928685193e031c76e81db09aa02dc6e0446b982e11ac59041259cc21bcc74687311dba049461b8c9f07ca1512092c12512fd151626d8bca824b049476e86d9202a327c2c4812d0a42149c276840b0a8a1774192888d124a133a2eec3830f42240426745459cc204b436c85890a4e1cc42058c9f0de61a8440788890dfa276c54841f59be6231a092cedd193e1bcc09281f5070a33344618b2107ca13bc2a28b1b107a134417241f5824a031c2ee8b2714fe30740fa810f0f9a209469e45dd993e049436c86f30bba14445e586fd110a4a2c0ea45dd9dba049439b86f31b96170c31d85dd09b630ca31dc4db184507d65938a7f22923072092c6f3024a0e146e541259dba1b6464f86f30e8e2f2c0fa8ab70a961bf444287c70c76043444f81251cc118ee37987dc83eb1cdc2c486d910f607d408688bb0a4e13b4205893683eb21ec2c486cf0db2220c538863b185a2c9c628854b168607d45dd463b8b86178431d874e94e31b6442b880f0f9e222453848838db21f144418a71a4261bf42a58b208e8f3b7439b85890db2327c37987471176149c276840b113e24de4468e60913f0c7c6e54747913e04343a388570f9e484c26d8b2c913f136c628488d8b8649f243dc5890d9e0c7c58a8b4316591d1e2e186a108161d1a3eed2131b951d1e08685890a3e13b426d8b2d063e29c4909460b96ca08ac3628fc88a271f1c44f446ba29229e2092c5c3109e21ec35084ed24b5031e80a8edd03c6031c1c1846b024a0562235c1b5018d0f962a58a7c836b1bcc14340c7a02a031c1f28edd202a031c64f81b51a063a2a10ec81f09de486465c887a836b06d436c84db1c0a087408688850f8e207c9098513164106d623581b51a062122235cc0d075f0f3c2b84207841611ac2058dd8836b136c3058848818f3b7436c8c9f036a143410385110dfa2214427881f018e13546488a8d0e8d081e0da8edd202a078c1d7820715bd0ebe80a8edd036a081c28681e30db2327c70285110dfa2214427881f018e38bc1d78c91151a37521d7d0151dba) (ReplayFast.packedGroup 6 0x6426a81fe824b01a41e582d113121c1c5eb83d1049e135421b832507da0cbc1ac8125231a11748c7434b8a862a2a197c06907960fb41688223049e262438383d1064a0f441e58965018e2f5c38e84d5111a10dc8c7919108d223ec7ab80810e4631e2192cbd713be3e8c52389950e62031c2088d1312ca1b645e291e9065e0c942e0922509e227fc4c543078c324c3a176c03306d5093e168824f0e0e360a127c2d1044604b412780690e3e0bb40ee845885db04b429342238e0e0b446c18222849f08ac7e486c506b5088e168830704460d343bc824f086e335c11582ec849f1c1c11180690e3a0b441a6845b03ba1de457e82ed0da21c4c8b8834b175a093c73392050de1116e115868508b511666a7852084471c1c168930905a2365c3838222889b11347ab84612319113623384591eb1110e4fe8a6b1409088e226824f069a0b4403483cb07a20f4c73384d517ae002c1f6822325fa110c26489ee88874bf41f691a12322409c7f08687117a143c04c8a1084472f5c00583ed0445049644681250c3e110a226c24f00d21c7c293424f85a2093c183c7072611093e383806907a6093c38e82d1069a0d5402e845b089a0c1c034871d05a20d341aa824f00ba116c73384d515fa0bb222dcae11d3a0214176444d90562222127c2d11312136c034835505a2093c0278e9d0109093e034835507a6093c33a834d05d9093e034835505a204d44c484db049e2f5c74e808506a10d3603483cb07a20b444b280c706990fc62708e96869b1c144fb427b84f6149410c82290be1088e1a6822308b50d668cb919108ae46821a6d18d1eae117c8c7432f932a47a44b989df0ff2041a127c71d049e3852183c12d16b109ee489835a8447119422b8f58840b2f8413d8af8825f17c4292411d887645c45a585d50b39033624b844d0126223a034c6d100d226242c682d1071603345a183f109b60cac3b18311019e08645c08a63060d03364c482d109aa262416884db131201a42c686d105a20e2c097822b04462e0408e8f5f0e0e0fb40638fa3019a1d6208ec98905a2136c4c482d109aa2624761812f04562f5c034858d0da20b441c580c71f4636141118f5f0452082c1f68b81086e22348a6868b040a0d64086811d065e264c4468ab7107a2154412851509e228da197ce890da223ec28242058452088c2c686c70d760cbc1a6875324a633ca097c06913120b442c686d10716031c1f683570d820f8462186bb106e3e8c0978b8118361df4363820509b61d6621b8bd7149e1f12097c0691312163416883570d82310c35d86d107160f84363875327f6136c1ab86c70d8a306c21b812e8ea7169c29a46e7999633243388cd08c03170430087fd0bc51a2e665875317a518fe2fd85f92251100e20184888c7b033c345444d8d06125c31f863d01a22602097c40911f604ba1b5c5d511e5041e61b8b7d07b62ed2034c069020e24c441782d083cf02040f3815c86cf1b9c733406992621d640344353800e09c20e9ca7f1fcd049630f8625198501a60e98107024a1e8421b89310ec637cc4ee8033185229a4195870d12ea1b44168870706d60d4c2268263029a24bc378849f17ae10dc2d980b7067a1f040348cc1111a435c8bb907d22c244d41b387b280d3471c03490df211646ec89f916b1ff2023426281bf05b221ea497c031268214f483f83ad1c1111360838df303a62774019832b14d20b441b583530e4609c21b5c76306d6183412a824b0d3a193c1f843718e6230021b5c67b0cfe0fc2141c48d0811041e1b8822305060dc45a286c11cce041c1b88223089a3a32002c00506d61a0c8d948afa55a0b2a446c8af125e33121b8c2d10e0e0dc4115888c86e30b444c484d503a625d44c4841f05a2136c5eb8437016e0fb41b880c7156e3e8c541437186e22a367308c5286e32f5c0e98989083e10dc16886d1071616045468975016e0fb41b884c903aa10448c844c98c4a18644578fdb19622c0404c8a9286e32f5c8f484c913be291c1b884111856262a546c2d11312136c0e98989083e0b444b28ab7086e2a345eb4ab7818e314a546c0c71f46074c4ba80b71312107c1f68a83915e3f6c53fcedf158a29f604c8c1294f31ccc6284a479f4615444efcb7b184d107e096841e92eb08a475442ed84e60bb4137493183a64c2c73347c5a31e1f148a8483d915e38944a88d0a8f8b20f445787c5125f10342088cac915f103c2088c9683a7074c3c5c9890eb31c1c4ed4747953a35322f8c6c30c9a2a72264c9951a323e8a226c3150cb624c21afc92106e6223a0e9c1d301e2298a168c7071d19074e38381d3065630a43b1822905a2074c3b1821906562d144c486d10b123a341c583f106220c1e1388cc706a5074e45781d304462dfc26441d38be20d6435d88370be20d641af822916661aec363822b04320c1c22684370f1625d4063853b1f46074a226c5f106b20c1c5eb83ed0016113452787588be30c1c1f6892f1bf208ac1ab87471bb21b1c35d85f102de031c341853b1f460dac52791a2925f0c1c41588890e0e0d445eb475988b6463a2f0c70b19090dc62e085e105721044602430793120c1c111837109930a0c746430793120c1c20fc92f06b10c1e4c485890da204844ef851f060e291c4da841f099216c453c838b0eb113264da84c8883f26242c4812113be))) (q (ReplayFast.packedGroup 6 0x30a43b183cb065200344298e8b083e0584086820b04a2064220fc3cb0dde256c1f48329129202a217fc00d049e0ca414c83cb07321d8c10c8c2910a604046f98229006a3a2c36882ff0cb220bc5d7891f0b0a121c2b385af0aed0bfe1cc824f0532003419483cb0ec630a44298161021a082c12882ff12ba06463798edf1cc21cc49648ad523c624d40c8440987d22522201c6d1248e37843898c0f16490a667458af505310f966a785248737399c37789d914ea136c5aa8893264601da1c3c73115210a66006824f07320a644ae82511d161bcc7338e610e624b2456a84db12d6232460a8ac71806475420788570e561ee4239812f0556320c520437591c2176469c4299849e0bfc80a829906a7092409c42ff801a093c12886f318722f2c7308731059b075496483e5186d095638e82490d1a1e2a0f2d24b02a904e61f782fe825f1bcc398898b259211e460a406f80de04e2039c4f3073500360fa800d0c3e08a410c8e8b0c9e1c241278361073209540fc807312ba17c4532812f1be60f2c61487ab02420e1c45081e5194a2d6411d877e83cb08642e985d5024a0b3428f8c6b10d61022097c61f043208a4039824f07323a2c327870918720a4c09783550f563b72039c399049e09540fc800d04a21bcc0f28c291872293c5ac843700e507e61948a2683cb3a2c30f8219045220dc12a800d0c62093c128868f07321bcc0f281f9149e09c455c8637019e0d4a0fcc2190c621a3c26d8471036618dc26481f886a70a5c0fc41e584c60794166c26308e10956006861f04520864745864f0e12093c12883290d1e0e64368825504b20b344ae85f114ca0d4c6f983cb18521eac3ee812103da17546a986c906ea0e1c2d5859b1ff645b487191a51ef200e416d8628870f160c2d789f286a7187c166824f07320034384825106523a2c37986d106a61bbc61088931ccd04be923871f025d0d4e3ba895d14ca09641148219070e0d4c38f8355025e10ec8b887fc86a7193c38492470f560d4a1c3c5f109b614941a9c95d03da04842b485a117ee1662166c61f04b2093c006822904323a2c327870904a20ca41cc86f30da20cf41a98df3079630a41668a71092e040490687870f150b36166843703c90b361b084db0366137c8c380b310120b343ad406f8da20ca43848a710baa01ba1a9ce8b0c3e0864114883704b211c43d941e5949e01ce54a8443235d00361cc86f3001a107c733400d80e6093c30f8e8b04a20e64379800d105e399a006c22904320d4c0f283550232240420188f30f2200320f2c64f248e1c7c3828403066a07941bb86b712be38d41b9864686a70a0c11482190c9e0d8419e824904aa1dd426a83530232100c0478549070d0d4e923871f0e0a3252039c24f0506187c1148219073201cc09685f10a490a4e21d917116960daa141c2ff05321a1c3c88249006227741f740738c3e08a4745839906a6046403982831be60a4c2bf83728527193c447829301aa15fe39190b285070e6474580730c3e0864141883d0cfa0a5c127897114ca18c4128868f000e14440fc4283849e01cc1a981190c3e08a410c8e8b0c9e0e64264888e80e70d4c30f8355049e08a410c8e8b0732092412c857f023237cc24b89dd12e20ca4368838b0f8a10dc14188a10b2a1384039850b07850a0e2b382828f8b37cc63b457f8c3e09641a9811906aa093c4b8822904323a2c36888370eea15fc3d9c351179515fe26d838b0b2a16842d7857e86a7093c19483990f661f141a98081102e19ac1bb41f9a27e3fe48ad916b01ba07e41528a6c907b020c1a9483788ee10fc3fecb9d06d51f161cc861f0f8309640ad47b3849e0e6430f82291d16193c3c587b3111e191c35b83348f673a2c127861f073230a4327878b043213223d0cb9518291e2e12a869c8eff16ac448461f83ea187a3accb590d811d4e327848f0c911cf638488e3177a23ca326c24907de377a30fc24f0732378430f81350652343c38f8e8b0de61934019824506fa1ae428f93090875193612783991bc2187c09081350ad2125c6878e8b0e3e1d8c2f880351daa23ca30fc64d049e0ca41cc8d270ec63784745864f0cea182c30f804f04de0924360864707de085230fc24f073237841948d270c9a04e401487630cea182c745864f0c3e191c35b92810429193674586f31b061932382c02d1562134c21e4403892e100c01a468797ce1c2419486d105fe0a643c88245092e1cf2326c3990ec61b44745824f065237846938d0f0e3e2f9c08c82910c9e1a1c01982450bae123c32686448d0f0e643b18e8b049e37845f381190d0e24843c882148d83001c13946878c9e182c30f888e8c9b001c135461f9d3a0dca305c77509931dfc1bb429188b2125c26486b918f6123401a824504120a445a8445988b224822d0c035091a05c22cec88f0126125c5ea80348ad31e4410a864c8a4b41a4923406f8036377c03783ee8a0b09247b4826a899f08642b38947164913262d082451876082222dcc891a2911663618a98883f107c267812d0e3a024c04a8c8111750f4639b8bc0873705942b44399871a093a1a6c6f30c4a0d32127c06907320e6c12789f686b329d40ea434d89b62f5a197caf719f50c963d58e66849f01a41cc901484471de413641258836174a034c78b04460b44034871d049e2624092822b0c16) (q (ReplayFast.packedGroup 6 0x343c09c824907de0dec3c28249046e1c7c13d8437000a043405b83610d7231ec23981210d1a042c12e8bee821709ec21b82ff0dce042c62d92c90ce20472085c20710b6316c9648c130c06042a09cc39900d2343c006803d00de0334092827b086e04d4002837707de0bf41778bee826b01bc0948119073201a4121803d17ce04d410c8e8d0c9e167433e8ea111f6168209ac06f025204641cc8069007a2f9c19486d11a1e1c7c1488e8c82530e64034803d00de491c6f0871d1d1a04a412a8b51141e0dda096c4730242110c426880118b60b44964412980d23784923871f17ce116426781290d6e08544608334825301a4923871f08b23784094824904b2035427081e482531c740348b5106ee19f41ce8646824b2f9c38583290da208ac655821d023215fc1ab8d22819b268c01e406f801a0e64034824300de293c066843704f6049491e81d2824b01bc1cc806904860034066827b086e293c6f08a6503a50336037803d0e160e640348329045632ac1ad871d16c617cc35b848680df00f403780cd136904866568a8f15f2336467e8205190e02642248fcc823b341c30c8c928217364464940cd826a048401e839900d208ac4868cab1ac6108c2bf406f807a44441cc83e500d100f61cc806925260e64034810b0dde0494124803d001a090c264806f154e399a01ec39900d2090c085811d007a0a0c33a8e8d26821cf201ec11d001a0e64034810b0dde090c19486d1248e378438982190456299401e84c918a6303c2018bad25760d54094403d873201a46f082290432491c389871d00de042c19486d114e24c24066927b0079049697b806880df042c1cc8ec3073201a4085832900de0d4c513406f801a049408e843704f601bc1cc8069048604b491e882b092a04a2037c11d025a0e64034810b050619d409c822900dd04e61cc80690486042c08e812d1d1a0a0c41586750c161d643a9412d8732042c761839900d2090c6f0810b023a049421b800d1d1a0a4c14181f9141a09641a84125873201a408586ef25ee092409c839900d2042c377811d04560ca41ad8cab0e26121a08ec39900d2042c00684fb023a4a4c49d812514ea16b46e7412580d213ec292812508de299a08ec10b07321e9408e839900d2042c1218329001a1b44264812d07363a32096c4fb1956165438988e2823b0e64034810b0dde0ca43688709121a224c2d68b4d1ccd042e1cc80691afe0474085839900d2090c006812d063608ac14b43559406075214bc10d052d0c6e006812d02160e640348243023a043418d8297852e0c969848e8c85ff45e47b28feb07121f6c585429798a60a5c0ea82ff11ae29da18dc39900d20ca41f4412d801a042c1cc80690486132408e8135025a086418d87471ccd0c6e006810b025a08ac629839900d2090c10582970603110c426880105ff316c964898b182611e4168cf0d161a362a14bcc531826103c600412d873201a4006810b0486132408e8121026a3a34492812d123104761cc80691afe042c1cc806904863784115800d1d1a0474984829394ca10dc13d8e67133a04a213dc88d143504a6964898b182611e453f8fe4823b0e64034810b001a090c26483e482170e6403492931d1a4c241cc806925260e64034800d0486243408e827b1d1a086449d810b06aa0a4c094836b08e60434600888d03aa304c46b8db30a290a4e00680690486086421b832910562954149825906a20dc2149c37d0d6e0a5a13dc39900d2090c0858d0f04f6007400f8301009e182c6bf82930d821d4a13dc39900d235fc1cc80690486243408e810b001a24ec13d82d10232125c17f88f308e630046298c5b1b22304a17fc00d00d224ec1688119092e0ca41228209241e0dda168c069048619d4415860b052e085492b83730ea50a5e24788f284f70e640348d0f0e3a042c12182930232033413d850504de09ac040831a85271c7c17f873a821700341cc80690652378411492931276042c35b849711ee0cd2085c147073201a46f082190e120ca412186d111e6042c24f848e82170e6403483290d720a4c93d810a85270e6403482431bc208640a3800d248e08a494989f70e3a1f044fb8ca1052e223c8a1808106bd051e1cc82d0823b0e6403483290da204740a38121026a15a424b85990dd24c241cc80690da20ca40a38135024215a424b85990dd23a320a3c39900d2378410c8229252617c445d8e66823b0e64034870906521b4408e8121026a15a424b82930c9e4a4c2cc814706aa0c922ccc70906fa1b2412285f0828f0e640348d0f0e3e090c4868293023a04d40908569092e1ae42cc81470a3d166657e851e85270474271812d0b120bfa13dc24504921efa08ec39900d2090c48692471bc21c7438f8219045209ec149811c8b2b08ac2e585cd0ba637822bfc71d135217cc0488b9086af1ae435d86b706ae1c7438f85f318f6335c5a54549888621540ea8825243230d2102c20519fd13264cc88d3122223a44aa890f12f9121e655871d0da224148f844438bca25442e08d0a883f0a34457438d9f661184772400d801a090c127400d801a08ac127838d06521d8c1f4d10b25020dea17fc5b1147d0a667dd8fd51dc23f2c7d388b11fbd00366ad800c83231bb41269004801b3a2c1cc824f001a0a646f983cb05fe1bbc4ad83e9192a0bfc12783990532) (ReplayFast.packedGroup 6 0x79603f8e8b0cb60c54126838304e21a740dcc67f03c901fe76e807f0a7e002437785db0706079c745865b0c760c5434e84d5080a14f462f866b23ea1acc6ef407f9dba3a2c12885db09b6135403f8c8d18da10dc7518399179501fe76e8e8b09aa136c128807f0a220c1203fcedd1d160c5426a8021044a085c32d869d09b6176c1c186cf0b122d0c197807f13c102ae05581b8873310442078c04859b1bcc39882cd17950e3e00c802d087a2ac2182c6f30e620c1460a407f8b121b3c1c585f1056a22ec28f811b259a07740b840618156089403f842b026201821c4cc8b17110e1e32985930e120f3c781837c870b1ad4588437d8916101a1afc35f11f10dee37980050ccd0dd68cb85ff225d06d60da8e8a86d70a3c55d41b58de606d4733435f852a2db20dac4d503690bbe24580a712461b0c1774357851e38043408aba836b00140da4135882204d20dac1b50e6236ac01080c704161bcc6898e8d063e1cb462e835b0cf633821a6c05b155604da13bcafd2259008603980211cc1008e01186c71251097600483d68467167c98940219b763b74398802104ba0d3480a86f924721bcc74684db04ee3b3c2c48251179608cc376824d0ba2183a119cc3718ba08cc15c434da02a1cc4010838304ba094437986f9069a1bb41268357179600140ea821d1d1a1d7480292c8869b001412e82510de60c160ea8c5d0b820874182429788261452010c0211b75079604080d48043001412e802104a21bcc39881e50d9e36ac7468e671ada16245a18ac715aa09dc4a793171e6e043442a8275103222ec6fa8f070d86262c2398b9908f24b2213bc6f3081e0c945e5402184ba0a5c6d5834d04a21bcc3988bc518c60c847798ac71d1a399c32d84db04ee2f2c96292390042103c62e8c3711a22a44236434d84a21cc45e28a87184e318c79a921516450af62e78b92852f1c2412e82970caa079413bc7310de63a3473387ab09b600249628bcb152230dc62e840f04ee0ae20f2c25d04a21cc43798c271d1a399c0f284db0aa22f2a14bc73107ae0a5c1a686f316620c8415e89651d190d36384873907a22ee432787aa852f0974128873116622b1c613821d0826253a12ecedd04ba3a2a143cb21070a2df212ec6f3000a0a1c1a6825d018e1c0439882970cf618341ad88d504b62b547ec42978e62031c3808005052d0af662e838f158d0a5e3798d131b96317414b8ac684bb1cc460a80c704ba0c5426d8bcb057a0d6e3279008857b00146d58ba5178a0c8462e82b9057a215c27687cf11ca043445d868884bb031c3278709000a0f5c3d5835b178a3bf412e435b800a36aa1abc08304dd0d5604180f109cd0d4e2908c710a3e45c409b4301a5720c0219ac5830bb90ca632b8e0a863714a436b430f8baa1222077c0ef24590c2e0028c5686031c241da42ff8e1631ca177c3bd08fd0b4639889d2859f4aa40dd42978422272a12ec39109b60972149c48f014d0a461dd89488507485498b425d8826103c63a42558826179a127c0f109c9090e04880950af508de39b8849243230ca039c0731be23a2a114c6b7066a2e4210acb4b196d01ce37980731ccd08164d3857080e71bcc7468073025f1bcc3e640739d163b7410a80050b1201cc32b81db07ae0812039c073042a376411485890d9a2d0c21188ff0922235437c812f1ad63fca114c8ff222208a2115c1db07ad01ce3798e8d00e6085468e813924720e1a114c435046e2492039c6f31cce1cc4114821511fe327c1158dd911a21bf444288390de6090c097898b1ada30dc0398bc48487108c6b18df484571cc46ec8c1511fe08542c486cd1686327c11488d10dfa2214409840b045604bc6b584a0845723fc10a84350b1244441158924846f160c115c1770bb908a610a9239027108763448b30842b085480a41e58de6372c0ea81e51ad908669a08fc8842b1bcc7338be90de63a346ec8e8b02721b347e486bd0d8a1adc691801900a60e4c3918272841333ec6fa8b4107fe358a0dcc591003604c40dc420791da4bc2102c6cd213a17ba0fcc6570d9a2b4c35e8fc883cb043c34f8e7d0df9074e6808f06828f0f341478430828332d402c83e2827323fc06341358aa20f9a096c5810af104a61ed81650281049636482091539048651b8479142d04766098c6108f230fa08cc0571a55042e04c847914ad033632d80cf061e0bd464c84bb059d01a641a91da800b093c65e824f2526001201ecd831d1900167468d83000900367f68c92800b0e6401e839900d200341958b45000a0f4c06680a908b6102474640cd800a00343868e8d0c9e323c733400d873201a47088e670da20034066839900d2090c194800507a632ac4b888ef06160434687820b04323d7c4ed827b021604641ba8e6682330c0462940cb81960212085c437149e09ec8a9868b040a21a422140cd8732033405b8068819b00141e983990da216341c5806f00d100161cc8069000a02de9498e66800b00141cc8df300d2051c27080d50a163222037ce111d1900161cc8005007b4a4c0344005864a0e6403492930732001403483290c9a07e2002c00d007a0e64034824300de2f9c05b80cd024a09ec0948119026a001410582191ebe04b40858bcd11f6159a085c27b11e215243f64005826a01bc094800d019a0e64034803d024a090c5f38329067a))))) (q (q (q (ReplayFast.packedGroup 6 0x426a1eed12107ba12e421284a51f8e447c90584959e4e4174249c45f0a5e1226249895887bb448488d84dd168213ec13e80272246426c82e852d07ba252a243c5ab2245005682e894b01fe005223fc005027511b611d909a88b714ac89044438316339c5fa4435a24210c623491248827490c84d43ad875a426a138c0f101ee09c2206cda71b4a1c821c3c387015110263e989fc828f2ba40a3422f9ed23262099c591026608ba203c38b21021c82202c02311850b16162884087df14ac1f7428780460a1c61a44038ef2056408bc059011e1de423784b9122e25ec08b8127086e2e4491d43ef88ae252c40187d90ab50fa62b9848e87cf1fd404e43e5a43e3f221abc0051b950bbe00e91cc844b1bcc12883a08117022c5ed4037915600da0dcc55d0b5505be0dc8aa0828f17242ba86cd079a0bbc1478899138e2db45878aa51bba0d5c3b78224828313cc2cf8d1a8147197c2e48ae9051e05bc0a380a302810f8e2e78e4c87a714ac298908a846329e468240cb8032032a10fc231043e00d21e8d12b1eb6464c8cf91a110e2457a04fc09f0cae0f44787409f8cae3c3c4a285c911fe4b342b584fd013e221c2c183d285a30b448b143dba26e14b482f43d384361ed204fc5c907a202541e9809f1ccd0f4e6508ac287a3172404a83c7994231da09ec1bb036e040409e43bd8e3e1c6c70c411f877a031c8828ecf023d0ef633d892d19ea183410183bd12ca345c58243bd8c9e1b3c3798a30877729f476f43b5804631ba1cdc02316510df6130870686d707f40028234868b0f3c385865306fa264435891f4861f0f342e48345051e15d41878b6d161e0bf41b5437784222f8a1b7c127075e078c6ab42c780ae2e9c91582c723e90cfe02b8ba7162e3524235432d865a1bd2199c0e105b2364a197d2b1252a14c42658dd702c50b7e25384a885a319cc837852b20d50b161628668846f006c49b41f99286148a0e9c17b1669047606784e4816f26ec2a189bc80ff44742659122804701fc0118d55119501fe03f8023800a008a056cc01184a304c5428c35158a04740e9406f85a2287a011c02315020c5403780b7044e076c0568072816f0ddc037ca81004602dc1978227031a07e40ed4023867e0e6c05b806f0de6008c1c1836f0a0e08dc3e68e60846f08dc26a802105be4d0432b8332873702dc1b784db016e0dbc03786f3073644243e684d511aa09441cec73118ba2f2c56a8c3708923fc21cdc06f06ef008c73043718b12302454e84230a3d0dbe745806e867f405403741d39c0e10340e94305901608ec45d40e988523852037c0b700de136c197806f0cae2b8418280b72526005c91c84d501d24d042838333a4721b342a78a3d00fa1db2182c32f221201bc05b84db065e01bc19980b72526135461a801703aa23545628c0118263b7c62d8a230609064e6008ac514462a14609840d032503a64f289c30706269409d8a1f01d10cce19780b707063844037865715c21a1414d8c0913ed01be1c1806e857b0ebc15e432f80464a4c62940e98132000497e80e914ca09ca182c4490132103400087511fc5034e32b8ae101a6108401a42cd8b92227a13dc5c914dd079e153914483732b740878a5c80ff01fc45c412b826210ac9114023804601fe374899e8047008c03f89f68047008c03f8d551275008e05b8d5513b6008c05b81b902560b3418a865b079a0cc434e84e10a16359c259412b8372008c19880b71aaa04ac002807f070609ec6ef81e70a1509ee0ea827b060a0dbc59c430583aa09ec1828acf0c322c0213dcdcb04f60c16108830484f72b3c57387f9160106e60118383049a313a011c0b7004635544ed402383720e0c01141b980fe3554600807f025606e41bb8d55000a104462d8dcb186a0c142e0833f0a862e1a0dcc27b07060b3432d83150d3a06e446e427b9aaa00146e5838300fe04ac05b82cd066635542ed837718b62b142e08211060a14fc26a898b04f613c42f28855104a1454086810f253a0562182cc5b186a0cbc182837086ef35540ea43339aaa001422884d51b96176c13d8965184a4b2461a8ac50422254442a882516ae3002197cc9319ba3444182c6190e9d09be1988d6683cb015c4bc412b82560b3426a838302560b3426d8c8d0b121b3c2ed923904de2d0c19781e504920cca0f2c31509b6176c0f2827100fa0c1469f426f870604ac166826f04922b0a199c5b1208a0352137c5db000a0ccc182884b1c2a09dc1374305a47232342c48081029a16f41bb83050b610cce2ed80050b1222ec29384ff04ee2ff421d43058a160cba166cd551d1900360068d1082573554733407f9d9e405400286f900fe04ac76e8251247214fc39886f31d16372c0ea8ac71316135410887a0846f0ccc1228a2683f71b4c485412b83ea00140958edd00fe094437c81fb09b621242b28413046d07ee0958bcb03f60e6439886f31d2207543d18c3683f71bb4128824d03f508de462899b046e3ad498b41fb8de60b348028e8c8257001476e807f0bb60e0c0fd82bd00422fa42c4812a857b16240f18127197e1faa0fdcedd17d201fc76e83af004216242ed8383025709dc70a852709fe04ac0fd884a844b1c2415e407f800a01fa0f2c245042e09aa03fc07f20290096145802480ff0e0c03f824d1d160c5432d869d0cfe07941e390a12209) (q (ReplayFast.packedGroup 6 0xc03c85b309a241742978bf30a7a169c2dc823b218e045c84d4045a0ba01fc88f84c504e2000c2298fc70096446c24d912108ae14bc5d4836510061574903804480ff09c400184531f8e448403c85b320ba14bc07f807f0b72431c2098117830a22d207fc0032242012c88d845700f216cc2978ba91006481c3ec88b30ab6426c0108101082d012e8908003223a245c7e3804b223e125408b911d0096447c2628003122e3f1c89080790b6611bc905905d218e14bc06d80ff17e6061c69c846c822f447402ac4a72241012e88e912100963c9c22f804b1e4e0ffc2529347012a000c48b8fc7223a017489089590eaa1d6c95887d900aa143421f88ff022e040482e909b0a5e22ca08bc221027d015689080790b66462482e404b87fe12949a391eb012a11bc3bc8a2b15ee046c65488fe808b08ec2124015922e3f1a001d121008a446c0018fc70336426c0d680790b1a38ac716911d08ae005425584d1097a447c8fa91230af614f429587e4802b011488d83f7224201ac0018fc70346431c0cd909b037a02240d68055030601e41388e2b1c5a02cc08b8985057e0acc8fa90e5221e448c02581f70029045e15085b31c5638b488a80e303b21e6495a879f1296448c16391f521ca0aec025910f224a07dc556404580063f1c0d190c70336426c0de818300f2011408b8f26808b44742d980df03b21e643cd8be5008a4394696845f224101164bd84b91c5638b480182b7058e4454887807f0fdd000e09c909b008a431c0018f2700f2448404880d9030616cc138911d08be25643ab875b25fe1e6c0ec81c122322b8c55e8145a21e21e488a4139808a431c0018f2700f216cc45a879917ca10d44ac4045808a446c0c18079032a426c82e81c50b72448c89084470ef64a7c8dc855d0ac247ac88f40ff837e1ea429784870f29000e88e8045223641740c180790b6603fc237920b218e1ea43cb92ff0f324b2c0df8779024e09c4890858d1c5a14bc0a288b30006426c04e819d093210dc62184e681ff036c86381e30ef1011604b80790b6609c402280d901ba036c7939115218e078c2dc912104c6448c89290e515ca447447d85df10ca0fbc1898251027226fa022d12120ba0114297911c817b15742d8404580f2060c05e8803008a447205ec18300f216cc903879b11661ea484d8195218d01161fb8457008a16cc715894b089e112c7a791230bee0314266911f0b72449c86387a917461e643cb82a125964bfc00388b3013a445484d8499054a4d4c88740799c5638b4244911b00f211fc0c180ff093212ac7e380452242447482e852f017a02743b292cb1166426c0ce82de817b11fc07f807909563f1c244911b223a448482e852f017a036c97090c7100606549038424829b256406c8cea81ff01e413884e908fe0f7c22a83dd224a03fc86381a7034a44840d7814d223a4174002852f1d7e144424841af84e213a47168e2b050903fe890848922360f7c03c847f035e44741fb806b1f8e036c8928045010e060c22a84710e0e417429781bf094214f43ce909b01fe22cc6978b090ef61e0c94f92ff100e46e404d8e410aba09e489393fb0c82443a250c3dd09520f7a0d7c1af08ff128479383dd08fe020c1ef44a9810606ca250c3df00e212242384417800a23320d7c0551a9206bc7158e2d160501e688f848922360f7c22a9125224201e402a804f00b63f1c79390e50bbe105a03cd05d00f214a429684ba80f3417488f848922360f7c22a8079223a3d3c3ff880325fe481c459909b0942060c0ca819b218e3f1c02280db1dcd12861ef8455223a3d3c40192071166426c244911b0942126424d88971f8d12861ef845506ca157411d4079a0ba447c244911b07be11541ee82711e4e00fc25080790eaa4ac4459909b17b207bc0ae407980f23c9a250c489223600fc1ef84550306168c7e381a30336431c84d88a717f512261ef845508de4484793911d20ba14bc250911f09123d3c7e38803122e481c0cd842489433c9c88e912120ba14bc250912504e24d1c28884e8890f4a54958844b002205121efc48707be448488d846388c64492243ca351d8644841ee848687bf0f741ef912111e2121e985851887bf14a488e912107be3c9c24384a1897212947e384a9223d0f7e02e8271010a0f74890930b0a990f7613883dd09ca128488d84cf223e0fe41ee850d04e211548908505024e114c7e38045093610543fb9295223a0f7c82e45058942133c88f852316821412292ca131449148e22a911b07f214342948d1f035e3f1c022849b082a1fdc94a8f4f2239133e26791208a0b16ac2cd9122899f0f7413884e509d212845a093fb223a133c297905c899f1154288912489430f741389121223a128422a9125099e4d1c27485050a231a3c31888fb223a09c406a837305aa449c46384cd250d1416294852b0975133e250846f1e4e11541ee8271223a448428e805d0a1a447c267912309d2141429485ae8a0b38ac7168f4f0952201c7e3875f174e25bc34d9114899f0fec29586050952431c2428fc689934a242ac44a187ba121e13884e487bb4474890850d07ba431c250911b09ba2d0422b83f709f6181424344bb8b5e448a254c45f09111286252911f07ba431c89084990a1a417425084a788ba4492250c52f07f618141b29123093f15742d644259166) (ReplayFast.packedGroup 6 0x9c403f9127115619ac7e3809109363b8c07e909a80ff000c80b8011223601241388ae3221e0744022911f05c601fc55e8091011e426c0d88b831f8e226c24d933a80ff445488782e3008a447c319911b224a1a4488e885d0bf210b2008c1d10006004403dcf2702b21de2008d1210862037c0019017007609c45718bfb0eae4bfc03d8fc70316026c4328011224901ee3ab91d90eaa1eb45f280df0006405c01d806504e22b8c88783d9008a447c047897b122e19ac06a8abd0542060c893926105aa4454566808b0502391400781bd15d501c64318d8d0f75015e44b877d0c6d012e0b185310f06201c5d44045810e3f1c025804d04e20b0c02b9123224244740258003202e027484d80fd0306011409c404b80ae448c04e909b010e3f1c89082711c5638b4793807101c2037c88a90c70956046488e845f00f6060c0d581a900961a6c934407b8a56000c80b89170042446c28784c91295015e02b808709563f1a02bc003202e027484d80fd010e3f1c8908271018a446c02b80b5016618dc0c1801f1e4e2aa42d2848f0ee602e42ae8b7480af000c80b80c52236012404e909b01fa02240438fc704e20a8403d801f009a015c2488f2721ca18c40328bb705aa0a2488781f704fe1ec43a183f7223901ee062911b0006405c04e909b01fa021c7e3912104e202c40c18aa90ee601ec03f90c7035603649fd855d02d6071482e407f813a01fc84d40d987aa38ac5cb40c5810e3f1c1388e2b1d8212b44768d7501870f545cb409d810e3f1c1388e2b1c5a12ac04e91230186060c44b80b111aa3c9c038801f01c2037c2489115218e195416091f703dd030e061856f000637d47168271010e3f1c2559121202e2edc06280b111aa245c1b4801b003e446c01081790922143c54583cd0caa2bb2062c0c31c5a38ac13880871f8e027489184ab224202540cb8173218e070c062849101b23c9c06f807081b318c416a804d0c6e00d4150828903e613e4887827f15a2045a062c5b50006405c1fa83ff2236447428784570a561552061ce2d1c5609c40438fc7013a448c25591210006405c79284b1091e065c88d911d07ea431c28784570c090276255857307d20904792801f033e02cc32a91f50b59021e8908003202e010404390c701b6062c0619123013a426c2b991eb2236143c82e81130b661e7204ec087218e000c80b818b00fd021e89080950006405c0438f2701b2447422f8959013a426c0c485a5028a03fc88d409d810e3c9c890911d08be25643ad87d9013a448c00190170ae647ac13e911b0a52143c9314087800604e488e912120ba115c892911d07ee000c80b850f00d60104043827101f614bc06e92e111b603144638f23022a2c244b3877b0f060c8c88787bd0fe207dc20c872d0ab1037628792651005030e04e8003202e448406d81c3031616d40ec81050f32446c95a894b2239027679380d900e3448400190171e4e00ec11e875525623d5482e40118006405c0208e2d00be0044793846f04c64454038912705ba1a444308bff05420a945f78c6b221e310c1b5407180223c9c131911501ba23ec0019017008209c4038876101360a9488782f701a901c60088f2704c6445406e877908de23ec043827100e202742f58227018613ac27284a5223e41743f180672232447416d81cb2381030e88a827101aa16cc17b82fd221e44641528a591afa078c863409d88de09c408480c3086e12dc04e40c384e211bc08480030185042625a84e50b1210da04ec46f000638ac7168721013a030e6f18bf3223a116c9a89122813b0014237805f086e1a4c21e8033225a1f441ea817880e301ec0088f2704c6445406e846f0006405c0208e2b213603f403882a1044e085c04d87650ece04443bb87c30d1e254c184850d01860b5c21b8169221e12d41d182b519be2e5c33740718006405c84d929500223c9c131911501ba0014237805f0082025c0388499013a1d943bb884512a6143408881090e7d044634a8bfe8213176c3478c9f0c5d01c600282010ef211bc02f88fb000609c41aa827709ca195c10d83711bca15ac88f92f1223a3d3c294845b224609f40d88a72802323ec0019017008201c40a6895910b212643aa875705424a548ec9315222a004484d80fd12a60444286833d040244cc5cd85eb04e2068415782eb176e1912008d1150006405c0c2819b224e068488e810907ea004426092348343449c7829347223e44741fd8108833709c41788bc8830b44541758340828b000c80b818901fa1d543ab807b25fe05ac0019017031209c40e3911915c62b2c0a2413f837e000c80b80db04e22fd4221877b0b664bfc0d0849909362e3c88d4139820a446a03fc07f2241045e1788079222904161ff805308de227203fc1bd0006405c07e905d00fe3c9c06f88fd0b4a1e2488d816b01ff15748f5407f83a2000c0ac905d202e03f43bc911b15521dcc95891e7223901e607181d68097000c80b80fd099614ac0e4855d23d6446c022c94b1e3a2aa2001c003223900fe01f8bfa8007012c88d9121000601e42d98457008a14342c4851f020a41742979189105a4a54958832f1e9e22cc89183ad223d011682e804500f24484025911b08ae14bc03f84d117e501fe0228271000601fc7e38b490cc201e47158e2d0a7a00248fa407f808a4484025911b08ae))) (q (ReplayFast.packedGroup 6 0x89c1eb407f8cae135402c8f0f003616ec9168385132e1dac90f870708f6136c2dc86cd0ee21a7433787690dd244ec6e18265261628fc80881991ae6002c16283d100fe2fca00dc6571bf6001400d40558e1a0152044cc61187e31a460985c50ce2158a00dc65700b213544b1808903c601cc2dd85b909b60744366809d00361f546988577168613b40c98c24815f3c3c219401b8cae02240f1809d09aa136c182817b003607fa04ec059011213540398df103c6026c2dd85b909aa33c4284812c813713546348c610b72316c2e286710a7a318461f8c350466304a045c6cd0cae178426a85bb080d022626d801709c207a202cc4d500b24ae432b869d09c20dca03fc07f08d2117c8cb408799f2269203fcce51eb901d650b91811365016604f92b90632260a025cea51ec501160228659009601642c2870b070e05d41e7834500fd0166025870b0b0a196402a804500b2122c03a830106d60044564808680ff1c84359885280b30224045804b008a1c2c2c2865900aa01fc0088873011a0162047c50b153d02360fe874c81170224022807f00961c2c2c2865900aa004426a808715120d9c2d740898096011438585850cb2015403f801100c60fac043c65909a6297c0f284c280ff1964022804b04361d342c2822d00fe159c26a818080ff1084025822d0b0a196454c8b0f01a605dc1e487230fc5019e04684c500e1012e025807500cd01ee35983b70e4101e639086b3078101d632c858509161164324867d1929019e26a85850302019c1888c9480cf011432c804b00ce161403a84d503021a7464a82fb04d609b497e84c304460e7c733406782ea019c5d7407580961c2c2c2865900aa018c2b9805980b2025432c86bb07921c8c03a8dc30d3901d632c8c950e462862033c7190d66483202cd22d1b05015636892fa809713645728967267101260358070808b16141e6870b1ba6360a007c1b70aa603ac007404194c200fe00283b480774b5409e4015804619b2008c033003e08d2003c70f05f61e2a001d11d20ba21f4003905d008a447c88e800300aa3d3a001c003202e011488f83fb098a09c43ff880327fe481c2419291116632bc1b0909b223202443358d8124c1001e001901720ba03ec022911f223a131400390c704e238ac24c80112236126c7e3808f002a3c9c933804b224616e455f84e9007614a42d4833f04d100ee0248ba91006201c903875f116e3c8a00ac003202e03ec022911f098a001c863804d112e039c0c1909b2242071422b852f1552121c3b94011a0ba126488e8007218e09c40088fc7002a3c9c237925522460734890852f0006405c022911f1e461e0c40384a71e9d0056022911f09264482008d05d008a447c88e84c5000e431c00190171c5638b448b8197213607140089115002a3c9c01d80e12242117c2978075090e1d5200ac40104d5004648b8059130a2362007c4bd02ce37fa003c015008a447c008911b000e131c0e1808d224200fc793800f008a447c008911b000e000c80b850f07f21154302911c802b0b5413888fb01a900460038003202e41740208bf5240e1d6c00883a51e4d004682e8003202e001c0208bf525961e64008806701761ea42d9801508aa011488f8271027e3f1c25c84e480cf001c82e80410006405c07d8045223e131c0e181d1011a394406d80df1f8e100c79340418a62447200ad1210022001c0e181d10006405c2da807b00762fec6848d708023000c80b818303160052003c045223e001c262911c801f000c80b91210a1e0744022911f20ba056407d92d5010e3f1a003d121000e10c4793845503a2000c007808b2235003e8908463000f003c893801122320704022911f011a000c80b8271000e3c9c01d80df00f2026a003c00f224e004488c82710082019c003807992ce0b82020c0db01c63f1c88a808f1735001e0079127002244640e09121008a447c046827126d2373441f92ff0f861e540038fc7011e01340208183015e0a8406a82f108ea4452020c1c1008a447c046936925fe20fc3ca80071f8e4b743fd8aaf00f216cc88a88a308de449403f911a800f070400190170316329c03c82a1000e4452007c011223207040e88045223e0234001901705d2003c88d80891f8e010406d809d00f6026e032809a813b000c80b80891f8e062c06d801122320ba40e09121008a447c046809d1e4e019496e88fd20b9027622a8003001e446c0e8808b84e2014c0ac80848113003c88d912304e238ac716808b08aa25ec48b84b90111022e008911905d20704022911f011a000c80b808b1e4e019401d80df0137497c5fd408b801e446c89182711c5638b44bd8917097211bc044c3d502ce47d4272400f801e019e033905c810f126c771400fa242118c89080112232003c06d80e31f8e4454892807f0fee4a5442e911c80ff011488f83f90006405c2878049083210542ef849902324392007c045223e02340e082e9007e3c9c1fc8003202e143c02492dd26d235ec3bb87fb25de1e5420a849909363f1c02688970c6e060c15080791552445400782b3159a443a01fc06508ca037c92f803e80234484022911f0006405c1388ae3221e004488d80490a1e0fe403f8f2700ca119406f803f0eae2f943de841509363f1c047866b224e022c0df905c80ff000c80b91210022446c2878045223e) (q (ReplayFast.packedGroup 6 0xf92028c5c92572029c5ce830f2581012e1bc804a8093008c475404389320082016c67b07c500a62c587d080371a6434b84e109b6015c0428e97003a19da003c4db000e195c26a805100864bc40b08581153234e403a86cd0bc21c2c00d8029005a00cc018801f0b960a6c4c781ff0bda0f2c5a183b7076623342058bad0e461a74561867f05f61bc43838cf904ca021c4f389e500b2128c02489b880b3043c4e440498df6128c05b402d800e160432b84d500a2010c9788a9900ea1b342f08005031a1c8c34e8ac305f600b45708089187a00d2021c6571d620122014c0070b02195c26a8051153201d401486cd0bc201640028ae1031a4a4c04e874d11aa1384047817701aa1c8c1248089187a00d414d8043158a288c1dd8000811317d42f685cb195101d603a80892526005a044c08900b2001c26a8d290cae0dfa044c0070b02135432b91111532136c6f240758d9a195c80880070bc20fb402c84d50036136c00b8fa508f60144978819f033a37ec3838c0b04ca055c005826104ae01bc46f8073a336457c7ad919322561314199406fa33a41e47ae8fe1232e124c8d0405189fa3792014c12f0051012626a8059092100a6014805909aa01cc3668657000e17842c085ed0d86172c4218a9919b60014654802d82ee0f5a014c1db000a1b3432b80070bc20f5c01684d500e617a40148059193e1bcc3668657000e006c063833111c20124132826104ae136c34e8a4f2212370c0644049800e1b3432b85e109aa01cc016804100521d2c64f86f300dd00b626a80730bd2017c0148059193e1b3432b80070bc2160400d868f09b6485c21c8de51bfa00b4103817916860ee41d980c714ca008c3b483930e46434c8c1917d22e6457426280488053001c27e8e15000e0ca402c839709aa01cc56484fd2222327c36686570bc21604385833500522d0c1db8177018e1974281839c8053001c26a80590411001e044801b208600a432b808d1f921dac0289293000d014626d802900ea014404d847b09aa01645aa809f0ed602bc0568bf308c2149451485fd1e55027e05780ad09aa016403a8b55081600a404d80510ed6027c2308449149628cc50a814b08f214c477c409f89b600a403a876b09aa02bc056840b0136016404f8a07140227f450489fb0b8a17e498986350a5637a2057c07509aa136c014876b015e302c056805916aa11ec04d8089003616f42c68005016a40ec52d8524816b10243158449139902b626a805900ea2d54014847b0136014426d8089015a46dc04f8525017246ea056c0290ed623ec014865700ea026c02884db0112135400d8059015e302c056921719ae00142de84e1245a1c7c2c684bf0d761024043838d02fe074c25983170d3902be04d8089003600142de858d0b1204ea056c02908f6135402c807516aa026c0449031206a3ff4292852d2065027e5008a0908f227ea046d21f005101d60148657243e17b2014c0890036386c04d802900b21354046865709aa01647878029000a026c0288089003601d4821813b143e3bb203ac05909aa022426d809b000a00a403a8a0d14a2285c51b89b313a22954233846108d2365440a88211052145c2998a210f6e28b203ac65709aa0164787809f0f9a1384014809b03b602d403a8ff4813f016426a809b005202360908a5080531354039822709b6005c32b84d500e601640468051193e19e4002809b018e027c02d813b026e1eac014810107ae1384047409f89b6005c02c8c9f0136135432b801b0112031c04f80ad0b7901be0379020815b1624037903e813f16f42c48de51db50276002822a8137026c04484db003e006c2de858900a2135404e8dd91456055a04ec22d0137195c04d85ed09aa022400d85bd0b12136c2c68051000a1d440ab409b8112006c2de858d09aa162432b84db03fe014402c86b7245a480c0ae822707260272028c4db0112135400d86570d9a01442f78dd90d7a1b1435b80532086348a028c09b04ca006c0ac84db00a2001413287070112006c2de85890f9a089c26a805904b223343a8802926224d04114809d818e02b204dc4db07e21de46ec406f800a01ba044c4db0b62195c570800509aa0164366847b002e076c3a6808b0d3a13842db88fb0cd6101c044850702f6023c12e40898116135432b84e10d3a23ec06a867f00b211ec57085970136316c04e8089124e0dc2044c98b03aa13c4044409d88f6195c045869d09c223ec06a82fb000a2d3a04dc059018d022e47d872280ff13d47a2401b8b72016432b84d51e1e01fc00d808b11f61b6a045c65709aa0164787807f00361a7447d8aca80ff195c36691f701162294060869c8037138402c8657013a006c0f1807f000a2b840c6874d07ae2a7c6448bc880ff195c02c807f018e026c34e893b0e45026e03f8059018e026c49d8a388137016426a871f09b6195c04f807f00b2026a00dc01b044e02bc26d80bb000a0f5a05dc07f002d02be27086570d9a40440f4409d89b6138403f801b00b2195c1a7809d07422b840c680170e9a0f5c3218bc9153d027632b805909aa1c7c26d809d013f1f54057409d813a006c04f8257249102e629b91ab08be02c629691be813f01fc02c83930137031c04d409d829e078c00d834f0e3e136c26a809f0cae1ae435d86b70aee22ec2f68771242e1a740bd8b770792) (ReplayFast.packedGroup 6 0x1b3435586cb0d9e1ac421b84d50a7623c2013cd41013e1b3436780270071011604f86cd0d9e00e621b8874804f027c43a8eab0d9a1b3c11b8499004e2a5c04587170d62399426a84a50972038475c8d77007216b42ae8045131e12040c183e6804f2a5c38b86cd0d561b3c3588169004e027c032853510ea10dc25284d50aee04fa03aca3b1c3901967628027013e05a42348eca804f2a5c35886ab0a6a01940b384db0d96056c2698455004e05a404587170e321ab438a847107263b7403a92cd083a39a47578ecb1d263af407082db1f4613146c9814b00f238ec06f874880eb2a5c35886ab0a6a01940b3847109a6157c36686cf08ee1c5c35786b30af20bfc03a8b8500ba32840a2406582b611540b4806501163b147328e8f1d56038416d81cf099604443aa896e82d7022c5268a9682b72a5c04587150d3a0bf447d8c7681a7150c52140278d561ac429c802680c71b3436586cf0da2034a013c0271d8a009c7408eaf0da21b2c0ad40278d961b440138db900c636fc0adcdc9050d018e6e28027804e14b42988eaa804f05a454b86af0d561acc36586cf0da21ac40b5816d02ce23c40ae815b08aa137c269848502e635a44ac87552562111c6ed80271a6a2f2417f8ca100c505ce36586d1050d05ae0b5816d8d961b441438e7e82d71b3436784db09aa10dc04f86cb0da211941438e7682d335146908d410a5a290a0b3c6cb0d9e06cc26d8a4e82c740544fb41598d9a1b2c3678b5f198905560458e6d1c420a8c72a414d8d9a1b2c368814718a5052e3f9875f12dd02ae30a80aa81f7022c07d8d651ab20a8c6b0414784222cba0a2cb6902ad050e3988086827f1b2c76e841c827b1b2c01f41398d962b12045c6cb01163a32097c4db24b9034626d809e81473e8c1f680411ce639d43be409f825e2f5a028c0d1079a027a00bcc7f002e028c0288944826f0cdc40641338b1a411c332412d8b1613441c74119a38e47242b090bc81bb0b3c0db405780ae001c83140c991060372039c52b10a1019e1628c2f00b30464484405780ae195c1be8dfa80af195c34e800726161dac23d922d0d7201cc969805700b2139459e851880b303bc4f389ed0a8227a202bc6570ed648b435b93110e0e37ec132930b0d3a01cc77b800725a607c49a38dc300ae25ec12b86f30bb61a3c14c8059019204b422a8bab1e8a3c4c7b780671ecd04b623d930b0cae1a743b58073000e4b4c3838dfb04ca48b435b9311268e1ae427284b50aee04e44f140738cae1dac91686b72622015c383869d123637ec116826508f64c2c5708005000e01cc099813710ee0404018812d110e04e209bc1330cae37ec383826508f64c2c00381371bea04e62cd89ed14a6151c4f44137826601cc91686b70cae4c44205870707061a746fd8265041611ec985929315c2001402b80070a3209ec529813709ca37f457f89c913ce166c328820d135904de32b876b245a1adc34e8ca112363252099c073025f4c2c4f1412d80ae1b3421c827b047e04ea039d22d0d6e328432b869d0ed6246c63b405980e6468200bc0bf0e060c5411380591aa20c2c00b40bfa476171c1e686c50966197c05f41218e66317208cc63f06e9045e1e7835e822b184c11c81d50d96045c0038c1d022a307c00284db09aa31b458f8bf1086e0e64985813b17d618648174117800e045c1078c24822f001460e8115183e185c3798ab5163e10141098427110a026a08ac76b03a9044e003824e815b35bc462409b84a2008c0568731013648e461385511b8d026e12880230e621bf436a809b18b902b60fd80ad0df9026e22889f880e3026c0384111813620fa084c15513ed02860508a9c820b1bcc4c54103854a0aa487740fd9de2124207dc0fb054e0aa472140fb9c1e0a9470940e78c0e094a071c5570439037e34785f7193e18b206ecf2f1ed617fc7bd40d3951a1044202409f851e051c04f409b81361cc449f409b915a4c2c49c406d8d86140427e84ff01b20a4c04d803480931bcc00287390091006600c806c81a3024c04a80d1128102ee367800901ba29d490289270176197c0a18423000e034c38485c901be040c6d089ff130d037e95c865f043e107c01a40d38b1202ec0049239028629d41cb8b550f9205b205dc0bb14ea129491c80bb00121f241fe40bb8176034c6db851d15e6399c746923900121b3c2a2830c81bb00242c886cf172e490423d923913ad034e23d80d300121f7c1868e8c81b300cc32a85d701b1036e04980c481b30a3406240d3976248e438687090e161c4468f8b550a250316247864a81831954384923e8177481473340a986862f72012c025015102e65b3831b19b902de1418832816b001c74640af8592354413640ada536152c6e340ab8c42316a04fc5c9127a0b3431e822e813b2cac64f91e2810b24ac0994041800a0e8200dc9b70082196c00d8589010a0f541c2922c810b16242ed84d5067a00b64a183528037196c365801b0efa13541ea85db13c6357c21b8e790dfe4b541328e188037176c19e89e309aa10dc949861109c2006c38f835125aa0efc042401b8bb610dc4f18d5f02761b2c5a1800b07da46448118619089a3a24315802d0035026e1ea80aa811f008c172408d8046199a044c0f524a9021e011837a80eb090c10a40598cae2b841138cdb031a245c14f4057844e)))) (q (q (ReplayFast.packedGroup 6 0x306997810d120e311a036c4fd09fe1b0c03640a981c2010c27e84ff0d8607d406a80c7036a01b632a80db00d901de5a080d8808701dc06980d503ea02a401083d501c2176c02180c702561954060828d06260b2a03bc0e103ea02a4010859101aa0f54128809b110a213c07d81250cb60c54418923727f601dc62f8744824b03844738c4912ae1a82069c0d503ea02a401086f3179e1eba060c5db0712010a054c20b01a6035407080c1041603840da82510136221442785e7081638540da82510136221442785e30d4a1f1c00280a881a7001464f80c70136221442787c701a5038606a80e1018e3b74091c0010369038674586f303aa094404d8885109e03841058255022f07d46dd40e18136221440f8c21013e038408b802681c303540fa802107aa038208bc13512fd03ae2bb802681bb221c01340d59d163c5400280dd01aa008c12882131b5503562ed80d481bb176c442809b01ab308402140d383d60272059c3d9022e2652041c58d00f23a32040c543013d00de01b80231d1a0f542c6818301aa02b409d84d527f61f2201bc33d007e008c6298037079e0ebc202808d1f462b141088bc317160c8436f8e8d09b6027c20880810736259463087e1075102061d784050b82186470f812509e20a1c4b08026806f020401f8c530706020c086812703aa16347468ac5006e02b426d821115824b2404f86a71a65020e0f18d5702be18dc06983b081030cf40118c531f460e0c011803f07da15c40f1858d0b7a020c0328081053a489c3e44083870600fc0f1858d0106169c06e829d01d612f409180b28107101401f8383050e0574041809f0a86104466a918e82770ac4070c65b01c104e60018e66826708441a4412fa1fe0aa47f1412d935613cc4d089ab135e26c418f86e325050496208854312d1047e088930b13d1044694d8c348003000456b410580020cea061c001018503ee0008b9681db000409240e580021782070c00108d5037e0008a9a81ab00043be40d3800208fa068c00107c1032e0008bc6815b00041c5408b80022eba043c001202102060008f3280fb0004569407980022d0a03ac00110bd01960008720809b01344a1924e80c70004402404d89a2399a022c585004d010e73081b5008601148079014808b050c04f8e61022a1544022862503ea15b46dd40458da61b645c64043813e39843128027008604542a88135104a222c3988087171a1b6437e40439cc206d402181272029010e7308edd036a01140028042808b0dbc5a386a312f5010e000809f1cc23b740da80c715ae189476e9205193a1bcc01f8c7d0dfa22143e3884f03ea06d402182b9015a047c748404396f22c744198ab2807723d427140398c3a027a01bc001131900a620780d0804f27ac082930b187d0046208809e800700a4000c16b0d9600444fb80390006009c38b87190e2a027c01b81510002367c206845d1b35000600886cb0d9e309401b8003004e00ec38a808b0e3200041c9825f05960a840a88043013e004436586cf0da2034c7018e651b8a38dc1b68e8f1b0247fc511403b84ca009a000c09f00221b3436586cf000200ec57c8add0822034c0328e9e8077009c000804d01ca02cc008814d013e387403a8e21148613542a18a1c8003009c001803702a2010c04f80110e2e1c6436586cf037600ec00080451bde356470e818b0696290a022c719004e000c01b815100861c5c0dd801102b200ec36586d1028d00060458d871b1e0aa4000403b813e1aac36586cf0da21ac456e816f1b3e150c29d8ae6806f010c0088003004e022c38b87190d961b3c368826525aa00ec50f804504be088c01b40438022000c013808b0e321b2c38a815304ca032c96a82d3138603ec17b8abe806f1c54045871905a61c5c36686cb081a361c6c78d990002177c1548af880231cc404587190e2a000c013801104ca03b44b382cb02a61b4411281551389004636786d10022010c3988063006e274a031c039193e027c763854b1485010e00180270e2e1c6438a80630086054464f840c8087027c013808b0e2e1c6436787150da24b54132803b008601146c780011b0e097c2068d890c4e0b640ef406380c6000c368822500f1018e0018063008a21ba03cc00300c6011438b87190e2a1032031c003004e018c0a8886e80c7004401bc003004e1aac3598037070229ea008c0111db9011601386cf0da2054409d40118e2e16f2001c0030286000c09e80270da21b2c00880810d9e1014022809f00461aac35880630cd614ec14380d50a860bec1b140658d9a1b3c93b40638d9a1c6436787150da204b409981dd117d004602286cb0d9e153476e8003008a004404f86cd0d9e018c93b8e9e8023022c001813d004e011403e809f0d9a1abc35587190d961c546bb801105a609647638a8d0c32183c62d4011811639940088e1d055204e2008c045013e000c36686cf0da2004421e80631d3d011600180390279000e0018045004e020c73f86ab0d961b3c358853b036500e60418026800700e401386af0d561b2c02284d11d0a39fc73d80650006183c2fe8c5b06aa186a032c04511f60bec5534045813e3a1473d845d1cfd00e636686cb0d9e136c26a809f1d0a10dc73b8c9f1119009e54b812f004e00e454b84d50089009e35580270d9e1b2c92888f08073027c69b8027152e) (q (ReplayFast.packedGroup 6 0x7c6798dff1da23afa065c0fb079e0f0c90682f5129101960508065151a00040884065a59211e454680830b1a032c1e7870d16ba20ec42380650cc60334014895081b7014401388ed1c29033e04186531e99032e041809281931c341e780ed00c9020e0418e6680ff001c546407b8102004437040759ef225b4785405f8e5e18cc155403780a61dac01b4041808204f2029ce8d006e014c02f824b11f62b0c733405380ea4c2400280371b06014c375807b00fe1af42e3810480ff4c2403a8d8300a601ec01b86eb000a01fc21d8105129a0be4775407f80a600dc98480751b0601ec37588fb000e108c6f8811d110213941f980f11dd61d040ab80ce80f700dc37584fb11f601ec21185c70fad01ee38684fb006e23ec8b88afd08762d2c06582e70cfe1a5c561807b093e1fa203dc70d01ce01ec01340539cce001c01b93091b062bf48b88b4b125a4b242c48d2500a6102c06488bb021a01fc0bc8c1880ff001c54680790126028476f80d700fe128a064c0372612360c733800715fa45c45a5892d25922a342c48d2500a6102c05580c900f2035e2e18093019a02840858ede819300dc69293091b06399c0038afd22e22d2c0558a8d125a4b242e1800500ea102c05c8dcb00ee044405084f31b2a206435440ab81ce03aa03ac0372612233c055807511f60934306867f192901d612686ed11f64924306890322e219fc98c80748157093402f4053806e014c46780aa80a7032401b805300bf183434c8c3c80a70324029803711f6017c098824b01561ae436186090d3209cc02081e102ad033e02080da819323ec01b80c9048e2a7405540c9806e02ac35c86c30c1d02ae671816280ff0584013403780fe00dc733407f806e01fc39a930b13d901fe98589f8806f00dc21484db00fe02ac118873326162922055c0ab0c2a0482055d30b13e901fe54680ab015100e6099921506ed00de0a0930b006e001c4f7806113e100de4f881410e0e302c91686e9243e00e4030807f02fa00da03fc42f046100de03080391152139c31e8a45006e04bc2fc81351eed00de91d803680b325dc06e403792f600e445480050b66139c06780d701ee18f457f80590bd609b41298203006e270202cc03911f637ec570825710ee032402c8101025642d486c8fef00fe061c0a44141816a04fe06c8061151904f63838162813f111404f413b88be027a09ac461013d04be22e809e825711a404f41258892027a091c623013d045e2ae817e804f15f4013410f8916009a084c48d004d040e0bb802681f705d401340ed8b0e009a073c583004d03962c0802681c31c2c01340d18dba0502007c71d001d02c617d80e6801f1c6c007404f87060af401f4037806e013c7e682a31fa5013e08181e6806300c4133870680634c2c3bc800500ae48b438381f916821ae4132825f009e4b6426e8e1525ae23540188101091e14a42d580b101a227c2058c5290b56009c16880b1136e04bc0709103220e158484b40e18bbe27ba069d1a10a5e41e2068c0d10bfa0f4c847852f239102c68dd90830b5e02c2068d3070a62368a039c07301a6034473840d38bf20f4a039c0731ce214b48de40d187b614b42fd91ba8177103c04f409780022a3203bc321063e01da021c471008500de8778fbf054a43da000ce8d0002025c01b92c912a2215440c80bb004e360c6ca80a0817700dc73384d51cce34e4239809700024b244a88855103212740504037812e399c4ff8036812f399c192809f081610441ac403780020c9404f803703aa025c73388570f72135473380bb01261c2432787ab124e29d419285db014247ac620917103ba0bb40b883cb010e09d46e58f011dbd00de013864f0002399c192809f0bb600146e58037021e3b7c0108087012e215c3e783270181025e71283a701b100de3538ec90013179441386a51de900067338325013e176c01b87091d1a193c0668093001202ec00080e501a2075476f802701a60d5c0668093021e3b2418a835b104603644078306806f3a34964820b1cce0c9404f80cd0126196c00480e5004e0c5416582d304ea025c01b84d50141033610883568007000c73340378b8611e48f9840f0881000e18a865b010e0f3403c80cd00060a446f34021804200da051c0210145036e01081088173008405c40d98042316a006c02100190356010905281a7008444640c780423e8a062c021197503060108bc2815b008462540a980423192050c021182502760108b1881370084589409380422b12042c02118d101de0108b7280db00845b540618c32027a010cedd1d16001c010405ba15e46942b0919c80a313f40134049815a3a3200bc655002e0142021c351013d008673080d50042008c0248123018d008606a86f303ea038402186c30d8e13fc27e80a904a2026c442884f0f8e0184010820b0bce178c20586a500da195403b80c50126028454e805b0686241c5ad406d8152094404d8885109e07d403080210416178c35287c7000a0d0c04e40618152026c442884f04a2038402181f501aa01b403091e30bce102c04280c10139018606a806101a6196c499406184160364054809b110a219c42780e1008613f401386c70d861afc35c811701aa170c57791f3013e09d40308a9d048a03b206cc04301c20354069865b03ea01b447340d381aa010c35f923f01c1) (ReplayFast.packedGroup 6 0x9e35a804680430084000842f02f9008600f80272416146c0a780f5094a00dc43f897700a20082013c01f2416001428d814f00122bcc1a98195004e022401b8051823201d409d805080a70e0c00f4051a36e46fc2b090b680870024290403f95fe07c2015c3ed005500ce5838b308057019c8f4810700e64502012c0bd01f50076019802b003a00fc045802509ae198a017c033003a00ac587802f092e0a5402183c08003015c000401b80360002027c0ef0001012e4a18000809349340004047a45a0002022c6e90001010e38e889e807f2c3c1458780800f001c000403d8ed6000201dd293000100c660b802d88f60002014c0b10d39008e031803a8043011401340098b12319c000922d0dca163c2c8800911aa015c2c4801503da010407381b90dd20014010840b0a3a00dc4e4812d13d2296c011818b13f2167c7fd4023a1b6438c29590de80430004004922d0dca01040218031023d00260008591245a1ae40048706802b4c2c0004009802a00042c4839f072a039c91686b70dca1de448b80ff006e319c18a8611246619bc05383ed0011005628f92d709ba007c00a8043112e0ef200fc707000100561328042801b0004077805709c50026005806e800f015c016400381220122000c095000a00546e58163003e3b7c042800d000200f40608321000e010408f83250e6a02b42c480091176147c0868af30236000c279859f06b9002600f8edf001a00040608085000e010408f800900a214042cf8165022e1f9c8538393018d0056006801f0002005200fc007001a0004733805302c500367338021003e00f40508a8d000e013c0028dcb13b602ec0064021800a00f454680a11cce024c6e58edf01323a3401488d50422002426d8fbf04ee3f8a00ac015018100360608321012608441a187cb101e0ddc01180d88013399c1ab80470642002401f801f0042001c2c88a8d0082014c7468111018620c405192c901c2170c62c80a1005211e406884db00960032029c591024e35e417940478012007c060403f8012007c0608093064a0d5c54682110042002400f80070082047c09280d9004602ec7468d830141008e1908391189a048c9648965015100861ab80090042399a004ca8d000e00240118005002a030400080931b96084401f80511cce22ec0238e15021a0c7c20583470f96203c0299316807f3a3473384d5000e01040048005002a03040008093050e3b7c746805f011d00560038041000a0a1c04680230746031c00a80690b3e3b7c03b87e6802b0e8c733800700a200fc70a88bb0236000c0738c7116960014046801513b62bf200ac73309aa0052004c0091d1a196c00380411196047c733831509b6049406c869d0cfe2b0a025d2c50322082c03240099d1a024c76f803d01422a3400480291ccd002602a806d01320214347803d00d62a3400380411cce0444066805f0e4a1ca426d804b013e0024239892d2592170c03882ac80db026401e8a8d000e01047338111019a017c2c48051009611cc0138161031e1e343c7884708fa17944a882ab0b7e4b2413a8b9880ab0154042405f951a399c01480cd0132035c964806d01b224b467a847304ea36c478340559d1a00f454680070082024c73381111dbe0334050802900aa035c964806d01b224b42398b5d1b3a3c1a02ac0990dba399c0148055009611cc02f92c9125a0364036c4db0249017e4a8884d10ae22543dc805e8097001c73380291e0e2054025835680ab001c02880991cce00a42c485970e4e037400b816108e61e4c7838a5715e2205440886a52592012c71183ab0c9e372c02a80c080d313cc036809d0dee026c2cf81288097039c0288cce80132a3406c813f0011000e0738002802f01440554009824a1802003ce8d0096001408a80851b960024060807f0222399c27786dd000e2a3400b881d245e388c6d685c10b860364964867b125a136c67a847301aa09d45ae8b6f021e1ca43d340179cce01fc08880172431002608a8001010e047c2778093000a372c0258e67000e2a3400f821101c61a9c0048514809707547338007151a136c008401789b60202001c179004d000674680011cce039403c4001814a058402592c91d1a000c00b8a8d079a1c34041891d04ea04e405085c323e6399c000886d061a03140344083814a058400b8a8d00964b247468083012e038c09c807f018a075405082972462476a04bce8d079a1c3404b40a59d1a000c1e683c504ea0f0c18e92e7002e2a3402592c90b861c34733800102720c3405c80c5014211e431c404b9d1a000c0418bdf25b60dcc18b804b09ed025e1868e6680970a3c3c08339079a0f1449180a5235a042458740179d1a020c00180bf009609bc00b40879d1a01fe000807f1ccd010623d809708f6010405a8041019237b423d81630226055c044853c808311ec06580870081032e0658d1f084611ec08d80cf119632a2067c21901f1032e9a080cb08f6162439d40cb8a3a4c42064c4fb01f2032407490931b6a039c24f9202819311ec04b40b5a40a1cea043d293010e025605a8e66810f206c04b4065989a4b2200fc01f1ccd012604a8026803f01942c683cf010e033c024801e817b02f42de4065951a3a3404180df00ca000426d832c80cb08140b1401f8b1a020c1e7806501f6032406d866301961b1c19580270922))) (q (ReplayFast.packedGroup 4 0x1140258521009e0bbc1a680190e4600a4136401d802a282a00bc04b0012147c20d8047008a1484638804d009e000c0058091020200d400b84e9005e46b457f801c802f002402585210202000c00588f52359000e025800b01ce000c01380dd002e040c01c804d08e210ac20d80470f6a03f424b8045078e00be2748ca315fe00ba01cc027002e039c02580390a3e0036252800d15e5009e02085ae8043012c004851f0a42009c010400b8076002a01fc00908de0122005c00b007d0126025851e80170054005403f8082047c1f68009008e1ae428f803701a6465a00dc0010e6a27bc00d89ec804f009c004803980961482013c46f004d00ce02980b6803f22a400f402b82a2007a013c01f029e009c07a887f00b1009e010841b009a245400f80210836013c02e814f0816009c07a803710fe011c4bb8045009200140158053021a002401e81a501862cdc09b83ed00b647a4059803300722a8a015c303003d009e00f8041004e096c00f814f01e625dc01e887f008e351c35d80450056397400292e3079237441778c44804f007c0108027029e03d401b887f12ee011c022805509b607b447a803f0016016a02ac01f029e013402380450d7621fc07a804f0082326c00f814f12ee07a400f803d0d0612140d2807d0cc6382405782570055) (q (ReplayFast.packedGroup 3 0xe00780030061003e0078001001601840038009002200cc00e80150035003e00a802d145d003600181148017007400a89f909b6273a000c001002a27ba004c01500762752003c01513910006000801c800700f4010800b0082000c2c48009000e004c012800e800f00545058003002a0024002858909aa001a004c003002a136c50540038096000c004802b0085002600480030096007c0788779095e1392004c03f0007005c00a8041000a000c025800b001231c429081b9001a008c74d400d8012005c001804b0a3e00dc0068050802f002c00b801d11ea002c02386bb008a382438e83cb002a002c0048079008e) (ReplayFast.packedGroup 0 0x5000200f400a89f08003001c004831f0002002c001807b0019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39948 : (runProg 6 (evenMask 217) (s39948,get4 s39948 0) p39948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h32 h64 h75 h79 h84 h96 h99 h103 h104 h108 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s39948 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R (R Z7051 u75 75) u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z4841 u12 12),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),(R (R Z5596 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z6328,Z2634,Z2634⟩⟩,⟨⟨(R u84 Z184 84),Z3854,(R (R Z7275 u75 75) u99 99),(R u84 Z184 84)⟩,⟨Z1047,(R (R Z4987 u32 32) u96 96),Z1047,Z1047⟩,⟨Z1893,Z5693,Z1893,Z1893⟩,⟨Z2864,Z6558,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4372 u32 32) u96 96),Z7543,(R u65 Z418 65)⟩,⟨Z1182,Z5305,Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z5859 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6764,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4648 u127 127),(R Z7755 u108 108),(R Z651 u79 79)⟩,⟨(R Z1393 u75 75),(R (R Z5436 u32 32) u96 96),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u126 Z2377 126),(R Z6104 u75 75),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,Z6886,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3710,(R Z7135 u116 116),(R u65 Z24 65)⟩,⟨Z899,(R Z4866 u12 12),Z899,Z899⟩,⟨Z1744,(R (R Z5613 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2677,(R Z6394 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z271,(R Z3971 u127 127),(R Z7336 u99 99),Z271⟩,⟨Z1076,Z5206,Z1076,Z1076⟩,⟨(R (R Z1949 u46 46) u54 54),Z5732,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z6620,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z476,(R (R Z4440 u32 32) u96 96),(R Z7593 u108 108),Z476⟩,⟨(R u57 Z1242 57),(R (R Z5343 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2185 u108 108),(R Z5962 u75 75),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6802 u108 108),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z687,(R Z4736 u12 12),(R (R Z7792 u108 108) u116 116),Z687⟩,⟨(R Z1443 u96 96),Z5499,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2415,Z6158,Z2415,Z2415⟩,⟨Z3498,(R Z6905 u75 75),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R Z7169 u108 108),(R u1 Z40 1)⟩,⟨(R Z942 u20 20),(R (R Z4888 u12 12) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1764,(R (R (R Z5631 u32 32) u96 96) u127 127),Z1764,Z1764⟩,⟨Z2761,Z6448,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z311 7),(R Z4044 u12 12),(R Z7395 u116 116),(R u7 Z311 7)⟩,⟨Z1116,(R (R Z5243 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1969,Z5772,Z1969,Z1969⟩,⟨(R u121 Z2960 121),(R Z6668 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z492,(R (R (R Z4468 u32 32) u96 96) u127 127),(R Z7630 u116 116),Z492⟩,⟨Z1302,Z5367,Z1302,Z1302⟩,⟨Z2243,(R Z6014 u108 108),Z2243,Z2243⟩,⟨Z3319,(R Z6832 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z713 7),(R Z4781 u12 12),(R Z7831 u99 99),(R u7 Z713 7)⟩,⟨Z1495,(R (R Z5518 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u57 Z2509 57),(R (R Z6208 u75 75) u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3548,Z6953,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z87,Z3799,(R (R Z7223 u75 75) u108 108),Z87⟩,⟨(R u84 Z1007 84),Z4942,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1828,(R (R Z5648 u32 32) u96 96),Z1828,Z1828⟩,⟨(R u126 Z2818 126),(R Z6508 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4218,(R Z7485 u108 108),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z5279,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2076 104),Z5828,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z3032 57),(R Z6727 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z599,Z4566,(R Z7708 u108 108),Z599⟩,⟨Z1341,(R Z5407 u127 127),Z1341,Z1341⟩,⟨Z2310,Z6054,Z2310,Z2310⟩,⟨Z3372,(R Z6859 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z795,(R (R Z4825 u12 12) u127 127),Z795,Z795⟩,⟨(R Z1574 u32 32),Z5575,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6264,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3593,(R Z7007 u116 116),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3656,Z7072,(R u1 Z12 1)⟩,⟨Z859,(R Z4845 u12 12),Z859,Z859⟩,⟨(R Z1706 u99 99),(R (R Z5600 u32 32) u96 96),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6344 u116 116),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3862,(R (R Z7287 u75 75) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,Z4994,Z1053,Z1053⟩,⟨Z1903,(R Z5697 u127 127),Z1903,Z1903⟩,⟨(R (R Z2875 u103 103) u127 127),Z6572,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4392,(R (R Z7550 u99 99) u116 116),(R u65 Z431 65)⟩,⟨(R Z1205 u20 20),(R Z5309 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2126 121),Z5863,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6775 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z657,Z4668,(R Z7765 u108 108),Z657⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R Z5440 u32 32) u96 96),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u126 Z2386 126),Z6118,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,Z6890,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R Z7145 u99 99),(R u65 Z28 65)⟩,⟨(R u84 Z904 84),(R Z4871 u12 12),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1752,(R (R Z5617 u32 32) u96 96),Z1752,Z1752⟩,⟨(R Z2689 u20 20),Z6408,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z288,(R Z3990 u12 12),(R Z7358 u108 108),Z288⟩,⟨Z1088,Z5226,Z1088,Z1088⟩,⟨(R u104 Z1953 104),Z5738,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6632 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z480,(R (R Z4452 u32 32) u96 96),(R Z7598 u99 99),Z480⟩,⟨(R u121 Z1265 121),(R (R Z5347 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,Z5978,Z2189,Z2189⟩,⟨(R u64 Z3220 64),(R Z6811 u99 99),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z692,(R Z4741 u12 12),(R (R Z7799 u99 99) u108 108),Z692⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5505 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6166,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3505,Z6920,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,(R (R Z7181 u75 75) u99 99),(R u1 Z44 1)⟩,⟨(R u84 Z948 84),(R (R Z4893 u12 12) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1773,(R (R Z5635 u32 32) u96 96),Z1773,Z1773⟩,⟨Z2769,Z6460,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z317 7),Z4082,(R Z7419 u108 108),(R u7 Z317 7)⟩,⟨Z1123,Z5247,Z1123,Z1123⟩,⟨(R u7 Z1993 7),Z5781,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),(R Z6700 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4490,(R Z7648 u108 108),(R Z518 u12 12)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5375,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2248,(R Z6024 u116 116),Z2248,Z2248⟩,⟨Z3324,Z6839,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4786 u12 12) u32 32) u96 96),(R (R Z7849 u108 108) u116 116),(R u7 Z720 7)⟩,⟨Z1499,Z5525,Z1499,Z1499⟩,⟨(R u121 Z2538 121),(R Z6222 u75 75),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3566,(R Z6964 u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R Z7232 u75 75),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1017 84),(R (R Z4953 u32 32) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1838,(R (R (R Z5652 u32 32) u96 96) u127 127),Z1838,Z1838⟩,⟨Z2827,Z6522,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z363 71),Z4248,Z7495,(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),(R Z5284 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z5834 u127 127),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u121 Z3048 121),Z6740,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z620,Z4594,(R Z7719 u108 108),Z620⟩,⟨Z1351,(R Z5416 u127 127),Z1351,Z1351⟩,⟨(R (R Z2320 u46 46) u61 61),Z6062,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3382,(R Z6866 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R (R Z4829 u12 12) u32 32) u96 96),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1590,(R Z5583 u127 127),Z1590,Z1590⟩,⟨Z2596,Z6284,Z2596,Z2596⟩,⟨Z3606,Z7013,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3671,(R Z7088 u99 99),(R u1 Z16 1)⟩,⟨Z882,(R Z4849 u12 12),Z882,Z882⟩,⟨Z1726,(R (R Z5605 u32 32) u96 96),Z1726,Z1726⟩,⟨(R (R Z2664 u99 99) u116 116),Z6356,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3868,Z7297,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1062,(R Z5046 u127 127),Z1062,Z1062⟩,⟨(R Z1920 u103 103),(R Z5706 u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2885,(R Z6588 u108 108),Z2885,Z2885⟩⟩,⟨⟨(R Z461 u12 12),Z4416,Z7572,(R Z461 u12 12)⟩,⟨(R u84 Z1215 84),Z5320,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5868 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),(R Z6786 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4698,(R Z7774 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨Z1424,Z5447,Z1424,Z1424⟩,⟨(R u126 Z2393 126),Z6128,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3456,(R Z6894 u99 99),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,(R Z7152 u99 99),(R u65 Z32 65)⟩,⟨Z909,(R Z4876 u12 12),Z909,Z909⟩,⟨Z1756,(R (R Z5621 u32 32) u96 96),Z1756,Z1756⟩,⟨Z2719,Z6420,Z2719,Z2719⟩⟩,⟨⟨Z295,(R Z4002 u12 12),(R Z7370 u99 99),Z295⟩,⟨Z1104,(R (R Z5235 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1957,Z5745,Z1957,Z1957⟩,⟨(R u121 Z2952 121),(R Z6644 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z484,(R (R Z4459 u32 32) u96 96),Z7604,Z484⟩,⟨(R u121 Z1274 121),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,Z5992,Z2207,Z2207⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6817,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z699,(R Z4746 u12 12),(R Z7814 u108 108),Z699⟩,⟨Z1475,(R (R Z5510 u32 32) u96 96),Z1475,Z1475⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R Z6180 u75 75),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3521,Z6934,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R Z7199 u75 75),(R u65 Z64 65)⟩,⟨Z961,(R Z4899 u12 12),Z961,Z961⟩,⟨Z1790,(R (R Z5640 u32 32) u96 96),Z1790,Z1790⟩,⟨(R u126 Z2803 126),(R Z6480 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4114,(R Z7449 u108 108),(R u71 Z325 71)⟩,⟨Z1127,Z5261,Z1127,Z1127⟩,⟨(R u104 Z2067 104),(R Z5788 u127 127),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6712 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z586,Z4530,(R Z7656 u108 108),Z586⟩,⟨Z1326,Z5395,Z1326,Z1326⟩,⟨Z2256,(R Z6034 u75 75),Z2256,Z2256⟩,⟨Z3333,(R Z6844 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z758,(R Z4797 u12 12),Z758,Z758⟩,⟨(R u126 Z1544 126),Z5545,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2547 121),Z6236,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,(R Z6978 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3818,(R (R Z7253 u75 75) u108 108),Z141⟩,⟨(R (R u84 Z1021 84) u116 116),Z4975,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z5665,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨Z2836,Z6532,Z2836,Z2836⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4306,Z7506,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1165 71),(R Z5291 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z5839,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3069 u127 127),(R Z6746 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z631,Z4614,Z7738,Z631⟩,⟨Z1372,Z5427,Z1372,Z1372⟩,⟨Z2334,(R Z6074 u99 99),Z2334,Z2334⟩,⟨Z3388,(R Z6872 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R Z4833 u12 12) u32 32) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z5588 u32 32) u96 96),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R Z2610 u116 116),Z6296,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3611,(R (R Z7020 u99 99) u116 116),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R Z7103 u108 108),(R u65 Z20 65)⟩,⟨(R u84 Z892 84),(R Z4859 u12 12),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1736,(R (R Z5609 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2669,Z6368,Z2669,Z2669⟩⟩,⟨⟨Z267,(R Z3895 u12 12),(R Z7316 u108 108),Z267⟩,⟨Z1072,(R Z5056 u127 127),Z1072,Z1072⟩,⟨Z1924,(R Z5716 u127 127),Z1924,Z1924⟩,⟨(R u104 Z2914 104),Z6600,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z469,(R (R Z4424 u32 32) u96 96),Z7588,Z469⟩,⟨(R u84 Z1227 84),Z5338,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2169,(R Z5872 u127 127),Z2169,Z2169⟩,⟨(R u126 Z3206 126),Z6794,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z681,Z4716,(R Z7781 u99 99),Z681⟩,⟨(R u84 Z1434 84),Z5474,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2402,Z6138,Z2402,Z2402⟩,⟨Z3471,(R Z6899 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R Z7159 u108 108),(R u1 Z36 1)⟩,⟨Z928,(R (R Z4882 u12 12) u127 127),Z928,Z928⟩,⟨Z1760,(R (R Z5625 u32 32) u96 96),Z1760,Z1760⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6436 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4022 u12 12),(R Z7384 u108 108),(R u7 Z304 7)⟩,⟨Z1110,(R (R Z5239 u32 32) u96 96),Z1110,Z1110⟩,⟨(R u104 Z1963 104),Z5754,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2956 121),(R Z6658 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z488,(R (R Z4463 u32 32) u96 96),(R Z7615 u99 99),Z488⟩,⟨(R u121 Z1280 121),Z5361,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2238 u75 75) u108 108),Z6000,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6825 u108 108),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z703,(R Z4772 u12 12),(R (R Z7827 u99 99) u108 108),Z703⟩,⟨Z1481,(R (R Z5514 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u104 Z2489 104),(R Z6194 u75 75),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3534,Z6940,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R (R Z7211 u75 75) u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z999 84),Z4925,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1821,(R (R Z5644 u32 32) u96 96),Z1821,Z1821⟩,⟨(R u126 Z2812 126),Z6492,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4200,(R (R Z7470 u99 99) u108 108),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z5267 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2072 104),Z5805,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z3022 57),Z6720,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z4556,(R (R Z7671 u99 99) u116 116),(R (R Z595 u75 75) u108 108)⟩,⟨Z1337,Z5401,Z1337,Z1337⟩,⟨(R Z2266 u12 12),Z6046,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3353,(R Z6849 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4813 u12 12) u32 32) u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1553,Z5562,Z1553,Z1553⟩,⟨Z2556,Z6252,Z2556,Z2556⟩,⟨Z3585,(R Z6999 u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3833,(R (R Z7263 u75 75) u116 116),(R (R Z165 u12 12) u20 20)⟩,⟨Z1028,(R (R Z4982 u32 32) u96 96),Z1028,Z1028⟩,⟨Z1879,Z5673,Z1879,Z1879⟩,⟨Z2850,Z6540,Z2850,Z2850⟩⟩,⟨⟨Z387,(R (R Z4319 u32 32) u96 96),Z7516,Z387⟩,⟨(R u71 Z1172 71),Z5301,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),Z5853,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 Z3090 64),(R Z6758 u75 75),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R Z646 u79 79),Z4632,Z7747,(R Z646 u79 79)⟩,⟨Z1389,(R (R Z5432 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2344,(R Z6088 u108 108),Z2344,Z2344⟩,⟨Z3422,(R Z6881 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z4837 u12 12) u32 32) u96 96) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),(R (R Z5592 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z6312,Z2619,Z2619⟩,⟨Z3633,(R (R Z7032 u108 108) u116 116),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z7058,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z4842 u12 12),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),(R (R (R Z5597 u32 32) u96 96) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2635,(R Z6334 u108 108),Z2635,Z2635⟩⟩,⟨⟨(R u84 Z187 84),Z3858,(R (R (R Z7276 u75 75) u99 99) u116 116),(R u84 Z187 84)⟩,⟨Z1048,(R (R Z4988 u32 32) u96 96),Z1048,Z1048⟩,⟨Z1894,Z5694,Z1894,Z1894⟩,⟨(R (R Z2872 u103 103) u127 127),Z6560,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4382,(R Z7546 u99 99),(R u65 Z421 65)⟩,⟨Z1198,(R Z5306 u127 127),Z1198,Z1198⟩,⟨(R u121 Z2121 121),Z5860,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6768,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z652,Z4651,(R Z7757 u116 116),Z652⟩,⟨Z1394,(R (R Z5437 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u126 Z2380 126),Z6108,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,Z6887,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3712,Z7137,(R u65 Z25 65)⟩,⟨(R u84 Z901 84),(R (R Z4867 u12 12) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1746,(R (R Z5614 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2678,(R Z6396 u116 116),Z2678,Z2678⟩⟩,⟨⟨Z272,(R Z3974 u12 12),(R Z7339 u108 108),Z272⟩,⟨Z1077,(R (R Z5209 u32 32) u96 96),Z1077,Z1077⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5734,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z6622 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z477,(R (R Z4442 u32 32) u96 96),Z7594,Z477⟩,⟨(R u57 Z1244 57),(R (R Z5344 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2186 u108 108),(R Z5964 u75 75),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u64 Z3217 64),(R Z6804 u116 116),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z689,(R Z4737 u12 12),(R Z7793 u108 108),Z689⟩,⟨Z1447,Z5500,Z1447,Z1447⟩,⟨Z2423,Z6160,Z2423,Z2423⟩,⟨Z3500,(R Z6906 u75 75),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,(R Z7170 u116 116),(R u1 Z41 1)⟩,⟨Z943,(R Z4889 u12 12),Z943,Z943⟩,⟨Z1767,(R (R Z5632 u32 32) u96 96),Z1767,Z1767⟩,⟨Z2764,Z6450,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4046 u12 12) u127 127),(R Z7407 u108 108),(R u7 Z314 7)⟩,⟨Z1118,(R (R Z5244 u32 32) u96 96),Z1118,Z1118⟩,⟨Z1975,Z5774,Z1975,Z1975⟩,⟨(R u121 Z2961 121),Z6672,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4470,Z7631,(R Z514 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5368,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2244,(R Z6016 u108 108),Z2244,Z2244⟩,⟨Z3321,Z6833,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z714 7),(R Z4782 u12 12),(R (R Z7832 u99 99) u116 116),(R u7 Z714 7)⟩,⟨Z1496,(R (R Z5519 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u57 Z2512 57),(R Z6212 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,(R Z6955 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3800,(R Z7224 u75 75),Z88⟩,⟨(R u84 Z1008 84),Z4946,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1832,(R (R (R Z5649 u32 32) u96 96) u127 127),Z1832,Z1832⟩,⟨Z2821,Z6512,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z342 7),Z4234,(R Z7486 u116 116),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),Z5280,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R Z2077 u103 103) 104),Z5829,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u57 Z3034 57),(R Z6729 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z606,Z4582,(R (R Z7714 u99 99) u108 108),Z606⟩,⟨Z1346,Z5410,Z1346,Z1346⟩,⟨(R (R Z2316 u46 46) u61 61),Z6056,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3373,(R Z6861 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z797,(R (R (R Z4826 u12 12) u32 32) u96 96),Z797,Z797⟩,⟨(R Z1577 u32 32),Z5577,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6268 u99 99),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3594,(R Z7009 u99 99),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3658,(R Z7075 u99 99),(R u1 Z13 1)⟩,⟨Z864,(R Z4846 u12 12),Z864,Z864⟩,⟨Z1712,(R (R Z5601 u32 32) u96 96),Z1712,Z1712⟩,⟨(R Z2661 u116 116),Z6348,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3863,(R (R (R Z7288 u75 75) u108 108) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,Z5019,Z1054,Z1054⟩,⟨Z1905,Z5699,Z1905,Z1905⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6576 u99 99),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R Z436 u75 75),Z4395,(R Z7553 u108 108),(R Z436 u75 75)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5311 u127 127),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u121 Z2128 121),Z5864,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6777 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z663,(R Z4670 u127 127),(R Z7768 u116 116),Z663⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R Z5441 u32 32) u96 96),(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨(R u126 Z2388 126),Z6120,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3446,Z6891,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R Z7148 u108 108),(R u65 Z29 65)⟩,⟨(R u84 Z905 84),(R Z4872 u12 12),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1753,(R (R Z5618 u32 32) u96 96),Z1753,Z1753⟩,⟨(R Z2690 u20 20),Z6410,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z290,(R Z3994 u12 12),(R Z7366 u108 108),Z290⟩,⟨(R (R Z1101 u30 30) u54 54),Z5227,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z1954 104),Z5739,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2949 121),(R (R Z6638 u99 99) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z481,(R (R Z4456 u32 32) u96 96),(R Z7601 u108 108),Z481⟩,⟨(R u121 Z1268 121),(R (R Z5348 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,Z5984,Z2194,Z2194⟩,⟨(R u64 Z3221 64),Z6812,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z693,(R Z4742 u12 12),(R (R Z7801 u99 99) u116 116),Z693⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5507 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6168,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3506,Z6922,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R (R Z7184 u75 75) u108 108),(R u1 Z45 1)⟩,⟨(R u84 Z950 84),(R Z4894 u12 12),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1787,(R (R Z5636 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2770,Z6464,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z318 71),Z4086,Z7423,(R u71 Z318 71)⟩,⟨Z1124,Z5252,Z1124,Z1124⟩,⟨(R u7 Z1995 7),Z5784,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6702 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z519,Z4494,(R Z7650 u116 116),Z519⟩,⟨Z1319,Z5376,Z1319,Z1319⟩,⟨Z2250,Z6028,Z2250,Z2250⟩,⟨Z3325,Z6840,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z722 7),(R Z4787 u12 12),(R (R Z7851 u108 108) u116 116),(R u7 Z722 7)⟩,⟨(R u126 Z1533 126),(R Z5531 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2541 121),(R Z6224 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,(R Z6967 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R (R Z7241 u75 75) u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4966 u32 32) u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1839 u40 40),Z5658,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2828,Z6524,Z2828,Z2828⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4262 u32 32) u96 96),(R Z7497 u108 108),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1158 71),Z5286,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 (R Z2081 u103 103) 104),(R Z5836 u127 127),(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R u121 Z3058 121),(R Z6741 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z621,Z4596,(R (R Z7728 u108 108) u116 116),Z621⟩,⟨Z1355,(R Z5417 u127 127),Z1355,Z1355⟩,⟨Z2323,Z6064,Z2323,Z2323⟩,⟨Z3384,(R (R Z6867 u99 99) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z806 u79 79),(R (R (R Z4830 u12 12) u32 32) u96 96),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5585 u127 127),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2605,(R Z6288 u116 116),Z2605,Z2605⟩,⟨Z3608,Z7015,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3672,(R Z7091 u108 108),(R u1 Z17 1)⟩,⟨(R Z885 u20 20),(R Z4850 u12 12),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1729,(R (R Z5606 u32 32) u96 96),Z1729,Z1729⟩,⟨(R Z2665 u99 99),Z6358,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3875,(R Z7300 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1064,Z5049,Z1064,Z1064⟩,⟨(R Z1921 u103 103),(R Z5707 u127 127),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u64 Z2887 64),Z6590,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4418 u127 127),(R Z7574 u108 108),(R Z462 u12 12)⟩,⟨(R u84 Z1220 84),Z5325,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5869,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3199 126),(R Z6789 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4702,(R (R Z7778 u99 99) u108 108),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1428 84),Z5452,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2394 126),Z6132,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3458,Z6895,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,(R (R Z7154 u99 99) u108 108),(R u65 Z33 65)⟩,⟨Z910,(R Z4878 u12 12),Z910,Z910⟩,⟨Z1757,(R (R Z5622 u32 32) u96 96),Z1757,Z1757⟩,⟨Z2735,(R Z6424 u99 99),Z2735,Z2735⟩⟩,⟨⟨Z296,(R Z4006 u12 12),(R Z7377 u99 99),Z296⟩,⟨Z1105,(R (R Z5236 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1959,Z5748,Z1959,Z1959⟩,⟨(R u121 Z2953 121),(R (R Z6646 u99 99) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z485,(R (R Z4460 u32 32) u96 96),(R Z7605 u99 99),Z485⟩,⟨(R u121 Z1276 121),Z5352,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,Z5994,Z2210,Z2210⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6818,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z700,(R Z4749 u12 12),(R Z7817 u116 116),Z700⟩,⟨Z1476,(R (R Z5511 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2454,(R Z6184 u75 75),Z2454,Z2454⟩,⟨Z3522,Z6936,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R Z7202 u75 75),(R u65 Z65 65)⟩,⟨Z969,(R (R Z4900 u12 12) u127 127),Z969,Z969⟩,⟨Z1791,(R (R Z5641 u32 32) u96 96),Z1791,Z1791⟩,⟨(R u126 Z2806 126),Z6484,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4116,(R Z7451 u116 116),(R u71 Z328 71)⟩,⟨Z1128,Z5262,Z1128,Z1128⟩,⟨(R u104 Z2068 104),Z5794,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z3019 57),Z6713,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z589,Z4534,(R Z7663 u108 108),Z589⟩,⟨Z1328,(R Z5396 u127 127),Z1328,Z1328⟩,⟨Z2259,(R Z6036 u75 75),Z2259,Z2259⟩,⟨Z3341,Z6845,Z3341,Z3341⟩⟩,⟨⟨Z762,(R (R Z4798 u12 12) u127 127),Z762,Z762⟩,⟨(R u126 Z1545 126),Z5549,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2548 121),Z6240,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,(R Z6985 u99 99),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3823,(R (R Z7258 u75 75) u99 99),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4979 u32 32) u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1871,Z5670,Z1871,Z1871⟩,⟨Z2839,Z6534,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z368 71),Z4308,(R Z7508 u108 108),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),Z5292,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z5841,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,(R Z6753 u75 75),Z3071,Z3071⟩⟩,⟨⟨Z632,Z4616,(R Z7739 u116 116),Z632⟩,⟨Z1378,Z5429,Z1378,Z1378⟩,⟨Z2336,(R Z6076 u99 99),Z2336,Z2336⟩,⟨Z3412,(R Z6878 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z811,(R (R (R Z4834 u12 12) u32 32) u96 96),Z811,Z811⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5589 u32 32) u96 96),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2611,Z6300,Z2611,Z2611⟩,⟨Z3613,(R Z7023 u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3679,(R Z7114 u108 108),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),(R Z4861 u12 12),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1740,(R (R Z5610 u32 32) u96 96),Z1740,Z1740⟩,⟨Z2671,Z6380,Z2671,Z2671⟩⟩,⟨⟨Z268,Z3898,Z7322,Z268⟩,⟨Z1073,Z5193,Z1073,Z1073⟩,⟨Z1931,Z5718,Z1931,Z1931⟩,⟨(R u104 Z2920 104),(R Z6602 u99 99),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z470,(R (R Z4428 u32 32) u96 96),Z7589,Z470⟩,⟨(R Z1232 u96 96),(R (R Z5340 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2171,Z5956,Z2171,Z2171⟩,⟨(R u126 Z3207 126),Z6795,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z683,Z4722,(R Z7783 u108 108),Z683⟩,⟨(R u84 Z1435 84),Z5479,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2404,(R Z6142 u99 99),Z2404,Z2404⟩,⟨Z3472,Z6900,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R Z7161 u116 116),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R Z4883 u12 12),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1761,(R (R Z5628 u32 32) u96 96),Z1761,Z1761⟩,⟨(R Z2745 u61 61),Z6438,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4030 u12 12),(R Z7392 u108 108),(R u7 Z305 7)⟩,⟨Z1112,(R (R Z5240 u32 32) u96 96),Z1112,Z1112⟩,⟨(R u104 Z1965 104),Z5759,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2957 121),(R Z6660 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z489,(R (R Z4464 u32 32) u96 96),(R (R Z7616 u99 99) u116 116),Z489⟩,⟨Z1282,(R Z5362 u127 127),Z1282,Z1282⟩,⟨(R (R (R Z2239 u75 75) u99 99) u108 108),(R Z6002 u99 99),(R (R (R Z2239 u75 75) u99 99) u108 108),(R (R (R Z2239 u75 75) u99 99) u108 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6827 u116 116),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z704,(R Z4774 u12 12),(R (R (R Z7828 u99 99) u108 108) u116 116),Z704⟩,⟨Z1484,(R (R Z5515 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u104 Z2495 104),(R Z6196 u75 75),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3545,(R Z6942 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R Z7215 u75 75),(R u65 Z69 65)⟩,⟨(R u84 Z1001 84),Z4931,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1822,(R (R Z5645 u32 32) u96 96),Z1822,Z1822⟩,⟨(R u126 Z2813 126),Z6496,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4201 u32 32) u96 96),(R (R Z7472 u99 99) u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z5271,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2073 104),(R Z5810 u127 127),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z3029 57),Z6721,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4558,(R (R Z7683 u108 108) u116 116),(R (R Z596 u75 75) u108 108)⟩,⟨Z1338,(R Z5402 u127 127),Z1338,Z1338⟩,⟨(R Z2267 u12 12),Z6048,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3355,(R Z6852 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R Z4816 u12 12),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1566,(R Z5565 u127 127),Z1566,Z1566⟩,⟨Z2560,Z6254,Z2560,Z2560⟩,⟨Z3586,Z7001,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3835,(R (R Z7265 u75 75) u99 99),(R (R Z166 u12 12) u20 20)⟩,⟨Z1032,(R (R Z4983 u32 32) u96 96),Z1032,Z1032⟩,⟨Z1883,Z5678,Z1883,Z1883⟩,⟨Z2852,(R Z6542 u99 99),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4320 u32 32) u96 96),(R Z7518 u108 108),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R Z5302 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),Z5854,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3091,(R (R Z6760 u75 75) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R Z647 u79 79),Z4636,(R (R Z7750 u99 99) u108 108),(R Z647 u79 79)⟩,⟨(R Z1390 u75 75),(R (R Z5433 u32 32) u96 96),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2345,Z6092,Z2345,Z2345⟩,⟨Z3424,(R Z6883 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z840 65),(R Z4838 u12 12),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R (R Z5593 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,Z6316,Z2620,Z2620⟩,⟨Z3635,(R Z7034 u116 116),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R Z7061 u99 99),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z4843 u12 12),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R (R Z5598 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,(R Z6336 u108 108),Z2652,Z2652⟩⟩,⟨⟨Z189,Z3859,(R (R Z7277 u75 75) u99 99),Z189⟩,⟨Z1049,(R (R Z4989 u32 32) u96 96),Z1049,Z1049⟩,⟨Z1897,Z5695,Z1897,Z1897⟩,⟨(R Z2873 u127 127),(R Z6562 u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4386,(R (R Z7548 u99 99) u108 108),(R u65 Z422 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5307,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2123 121),(R Z5861 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6769,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z653,Z4659,(R Z7763 u108 108),Z653⟩,⟨Z1398,(R (R Z5438 u32 32) u96 96),Z1398,Z1398⟩,⟨(R u126 Z2382 126),Z6112,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3441,Z6888,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3713,(R Z7141 u108 108),(R u65 Z26 65)⟩,⟨(R u84 Z902 84),(R Z4868 u12 12),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1749,(R (R Z5615 u32 32) u96 96),Z1749,Z1749⟩,⟨Z2680,Z6400,Z2680,Z2680⟩⟩,⟨⟨Z285,(R Z3982 u12 12),(R Z7349 u108 108),Z285⟩,⟨Z1079,(R Z5221 u127 127),Z1079,Z1079⟩,⟨(R u104 Z1951 104),Z5736,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2946 57),(R Z6624 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z478,(R (R Z4448 u32 32) u96 96),(R Z7595 u116 116),Z478⟩,⟨(R u57 Z1248 57),(R (R Z5345 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,Z5968,Z2187,Z2187⟩,⟨(R u64 Z3218 64),Z6807,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z690,(R (R (R Z4738 u12 12) u32 32) u96 96),(R Z7794 u116 116),Z690⟩,⟨Z1461,(R Z5502 u127 127),Z1461,Z1461⟩,⟨Z2427,(R Z6162 u116 116),Z2427,Z2427⟩,⟨Z3501,(R (R Z6910 u75 75) u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,(R Z7172 u116 116),(R u1 Z42 1)⟩,⟨(R u84 Z945 84),(R Z4891 u12 12),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1770,(R (R Z5633 u32 32) u96 96),Z1770,Z1770⟩,⟨Z2766,Z6452,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z315 7),Z4062,Z7411,(R u7 Z315 7)⟩,⟨Z1119,(R (R Z5245 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u7 Z1990 7),Z5777,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z6690 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4478,(R Z7636 u99 99),(R Z515 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5371,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2245,Z6018,Z2245,Z2245⟩,⟨Z3322,(R Z6835 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4783 u12 12) u127 127),(R Z7837 u108 108),(R u7 Z716 7)⟩,⟨Z1497,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1497,Z1497⟩,⟨(R u57 Z2518 57),(R (R Z6218 u75 75) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,Z6956,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R (R Z7225 u75 75) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1010 84),Z4950,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1833,(R (R Z5650 u32 32) u96 96),Z1833,Z1833⟩,⟨Z2825,(R Z6518 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),Z4240,Z7491,(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),Z5281,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R Z2078 u103 103) 104),(R Z5831 u127 127),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u121 Z3046 121),Z6732,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z609,Z4584,(R Z7715 u99 99),Z609⟩,⟨Z1347,(R Z5411 u127 127),Z1347,Z1347⟩,⟨(R (R Z2318 u46 46) u61 61),Z6058,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3375,Z6862,Z3375,Z3375⟩⟩,⟨⟨Z799,(R (R (R Z4827 u12 12) u32 32) u96 96),Z799,Z799⟩,⟨(R Z1578 u32 32),Z5578,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6272,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3595,Z7010,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,(R Z7078 u108 108),(R u1 Z14 1)⟩,⟨Z869,(R Z4847 u12 12),Z869,Z869⟩,⟨Z1723,(R (R Z5602 u32 32) u96 96),Z1723,Z1723⟩,⟨(R (R Z2662 u99 99) u116 116),Z6352,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3864,(R (R Z7289 u75 75) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,(R Z5028 u127 127),Z1056,Z1056⟩,⟨Z1914,Z5700,Z1914,Z1914⟩,⟨(R (R Z2877 u103 103) u127 127),Z6580,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨Z440,Z4406,(R (R Z7562 u108 108) u116 116),Z440⟩,⟨(R u84 Z1209 84),(R Z5312 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2136,Z5866,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6782,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4686,(R Z7769 u99 99),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1422 84),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2390 126),Z6124,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3454,Z6892,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,Z7149,(R u65 Z30 65)⟩,⟨(R u84 Z906 84),(R Z4874 u12 12),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1754,(R (R Z5619 u32 32) u96 96),Z1754,Z1754⟩,⟨(R Z2691 u20 20),Z6412,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z293,(R (R (R Z3999 u12 12) u32 32) u96 96),Z7367,Z293⟩,⟨(R (R Z1102 u30 30) u54 54),Z5231,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1955,Z5741,Z1955,Z1955⟩,⟨(R u121 Z2950 121),(R (R Z6640 u99 99) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z482,(R (R Z4457 u32 32) u96 96),Z7602,Z482⟩,⟨(R u121 Z1270 121),(R (R Z5349 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,Z5988,Z2196,Z2196⟩,⟨Z3231,(R Z6814 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z695,(R Z4744 u12 12),(R Z7812 u108 108),Z695⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5508 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6172 u75 75),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3517,(R Z6925 u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,(R Z7185 u75 75),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R Z4895 u12 12),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1788,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1788,Z1788⟩,⟨Z2771,(R Z6468 u99 99),Z2771,Z2771⟩⟩,⟨⟨(R u71 Z319 71),Z4098,(R Z7430 u108 108),(R u71 Z319 71)⟩,⟨Z1125,Z5253,Z1125,Z1125⟩,⟨(R u7 Z1996 7),Z5786,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6704 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z583,Z4506,Z7652,Z583⟩,⟨Z1322,Z5378,Z1322,Z1322⟩,⟨Z2253,Z6030,Z2253,Z2253⟩,⟨Z3326,(R Z6841 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),(R Z4790 u12 12),(R Z7852 u116 116),(R u7 Z723 7)⟩,⟨(R u126 Z1535 126),Z5534,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2542 121),(R (R Z6228 u75 75) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3569,(R Z6975 u99 99),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3808,(R (R Z7244 u75 75) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4968,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1842,Z5661,Z1842,Z1842⟩,⟨Z2830,(R Z6526 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4263 u32 32) u96 96),Z7504,(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),Z5287,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z5837 u127 127),Z2083,Z2083⟩,⟨(R u121 Z3059 121),Z6742,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z623,Z4602,(R Z7730 u116 116),Z623⟩,⟨Z1358,(R (R Z5418 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2326,Z6066,Z2326,Z2326⟩,⟨Z3385,(R Z6868 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R (R (R Z4831 u12 12) u32 32) u96 96),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z5586 u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R Z2607 u116 116),Z6292,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3609,(R Z7016 u99 99),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3674,Z7092,(R u1 Z18 1)⟩,⟨(R Z887 u20 20),(R Z4854 u12 12),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1734,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1734,Z1734⟩,⟨Z2667,Z6360,Z2667,Z2667⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3880,(R Z7303 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1067,Z5054,Z1067,Z1067⟩,⟨Z1922,Z5712,Z1922,Z1922⟩,⟨(R u64 Z2896 64),Z6592,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4420 u127 127),Z7578,(R Z464 u12 12)⟩,⟨(R u84 Z1221 84),(R (R Z5327 u32 32) u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5870 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),(R Z6791 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z679,(R Z4706 u127 127),(R Z7779 u99 99),Z679⟩,⟨(R u84 Z1429 84),Z5457,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2396,Z6134,Z2396,Z2396⟩,⟨Z3469,(R Z6897 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R Z7155 u99 99),(R u65 Z34 65)⟩,⟨Z915,(R Z4879 u12 12),Z915,Z915⟩,⟨Z1758,(R (R Z5623 u32 32) u96 96),Z1758,Z1758⟩,⟨(R (R Z2740 u54 54) u61 61),Z6428,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z297,(R Z4010 u12 12),(R (R Z7379 u99 99) u108 108),Z297⟩,⟨Z1107,(R (R Z5237 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u104 Z1961 104),(R Z5749 u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2954 121),(R (R Z6648 u99 99) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z486,(R (R Z4461 u32 32) u96 96),(R Z7608 u108 108),Z486⟩,⟨(R u121 Z1277 121),Z5353,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5996,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6819,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z701,(R (R Z4750 u12 12) u127 127),(R (R Z7819 u99 99) u108 108),Z701⟩,⟨Z1478,(R (R Z5512 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2461,(R Z6188 u75 75),Z2461,Z2461⟩,⟨Z3524,Z6938,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R Z7203 u75 75),(R u65 Z66 65)⟩,⟨(R u84 Z997 84),(R (R Z4903 u12 12) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1818,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1818,Z1818⟩,⟨(R u126 Z2807 126),(R Z6486 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z4194,(R Z7457 u108 108),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1129,Z5263,Z1129,Z1129⟩,⟨(R u104 Z2070 104),(R Z5795 u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3020 57),Z6715,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z593 u75 75),Z4548,(R Z7667 u99 99),(R Z593 u75 75)⟩,⟨Z1331,Z5397,Z1331,Z1331⟩,⟨(R Z2264 u12 12),Z6040,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3351,(R Z6846 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z773,(R (R (R Z4800 u12 12) u32 32) u96 96),Z773,Z773⟩,⟨(R u126 Z1546 126),(R Z5558 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2550 121),Z6244,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3581,(R Z6988 u108 108),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3824,(R (R Z7261 u75 75) u108 108),(R Z163 u12 12)⟩,⟨Z1023,(R (R Z4980 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1874,(R Z5671 u127 127),Z1874,Z1874⟩,⟨Z2847,Z6536,Z2847,Z2847⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4310 u127 127),Z7514,(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1169 71),Z5296,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),(R Z5842 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 Z3078 64),(R Z6754 u75 75),(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z635,(R Z4619 u127 127),(R Z7741 u99 99),Z635⟩,⟨Z1385,(R Z5430 u127 127),Z1385,Z1385⟩,⟨Z2339,Z6080,Z2339,Z2339⟩,⟨Z3413,(R (R Z6879 u108 108) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4835 u12 12) u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R (R Z5590 u32 32) u96 96),Z1659,Z1659⟩,⟨(R Z2612 u116 116),Z6304,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3620,(R Z7025 u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R Z7124 u108 108),(R u65 Z22 65)⟩,⟨Z895,(R Z4862 u12 12),Z895,Z895⟩,⟨Z1741,(R (R Z5611 u32 32) u96 96),Z1741,Z1741⟩,⟨Z2672,(R Z6386 u108 108),Z2672,Z2672⟩⟩,⟨⟨Z269,Z3939,(R Z7325 u99 99),Z269⟩,⟨Z1074,(R (R Z5195 u32 32) u96 96),Z1074,Z1074⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5724 u127 127),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6604 u99 99),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z472,(R (R Z4434 u32 32) u96 96),(R Z7590 u99 99),Z472⟩,⟨Z1235,(R (R Z5341 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2180,Z5958,Z2180,Z2180⟩,⟨(R u126 Z3208 126),Z6796,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z684,(R Z4726 u127 127),(R Z7785 u116 116),Z684⟩,⟨Z1436,Z5486,Z1436,Z1436⟩,⟨Z2407,Z6148,Z2407,Z2407⟩,⟨Z3489,(R Z6903 u75 75),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R Z7167 u108 108),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R Z4884 u12 12),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1762,(R (R Z5629 u32 32) u96 96),Z1762,Z1762⟩,⟨Z2746,Z6440,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z306 7),(R Z4038 u12 12),(R (R Z7393 u108 108) u116 116),(R u7 Z306 7)⟩,⟨Z1113,(R (R Z5241 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u104 Z1966 104),(R Z5760 u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2958 121),Z6662,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z490,(R (R (R Z4466 u32 32) u96 96) u127 127),(R Z7627 u108 108),Z490⟩,⟨Z1288,Z5363,Z1288,Z1288⟩,⟨(R (R (R Z2240 u75 75) u99 99) u108 108),(R Z6004 u99 99),(R (R (R Z2240 u75 75) u99 99) u108 108),(R (R (R Z2240 u75 75) u99 99) u108 108)⟩,⟨Z3317,Z6829,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z707 7),(R Z4775 u12 12),(R (R Z7829 u99 99) u108 108),(R u7 Z707 7)⟩,⟨Z1487,(R (R Z5516 u32 32) u96 96),Z1487,Z1487⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6200 u75 75),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3546,Z6950,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R Z7217 u75 75),(R u65 Z70 65)⟩,⟨(R u84 Z1002 84),Z4935,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1826,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1826,Z1826⟩,⟨(R u126 Z2815 126),Z6500,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4204 u32 32) u96 96),(R Z7475 u108 108),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5275,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2074 104),(R Z5816 u127 127),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3030 57),Z6723,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),Z4562,(R Z7695 u116 116),(R (R Z597 u75 75) u108 108)⟩,⟨Z1339,Z5403,Z1339,Z1339⟩,⟨Z2295,Z6050,Z2295,Z2295⟩,⟨Z3357,(R Z6854 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z782 u32 32),(R Z4822 u12 12),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1568,Z5570,Z1568,Z1568⟩,⟨Z2563,Z6256,Z2563,Z2563⟩,⟨Z3589,(R Z7002 u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3837,(R (R Z7268 u75 75) u108 108),(R u84 Z181 84)⟩,⟨Z1044,(R (R Z4984 u32 32) u96 96),Z1044,Z1044⟩,⟨Z1885,(R Z5679 u127 127),Z1885,Z1885⟩,⟨Z2855,Z6548,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z392 1),Z4350,(R Z7527 u108 108),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),Z5303,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),Z5855,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3095 u58 58),(R Z6761 u75 75),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R Z649 u79 79),Z4644,(R (R Z7752 u99 99) u116 116),(R Z649 u79 79)⟩,⟨(R Z1391 u75 75),(R (R Z5434 u32 32) u96 96),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2346,(R Z6096 u116 116),Z2346,Z2346⟩,⟨Z3425,(R Z6884 u75 75),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z843 65),(R Z4839 u12 12),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1678 1),(R (R Z5594 u32 32) u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2623,Z6320,Z2623,Z2623⟩,⟨Z3642,(R (R Z7046 u75 75) u99 99),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R Z7064 u108 108),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z4844 u12 12),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),(R (R Z5599 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2657,Z6340,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,(R (R Z7279 u75 75) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,(R (R (R Z4990 u32 32) u96 96) u127 127),Z1051,Z1051⟩,⟨Z1902,Z5696,Z1902,Z1902⟩,⟨(R Z2874 u103 103),Z6568,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u65 Z430 65),Z4390,(R Z7549 u99 99),(R u65 Z430 65)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5308,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u121 Z2125 121),(R Z5862 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z6772 u99 99),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z654,Z4666,(R (R Z7764 u108 108) u116 116),Z654⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R Z5439 u32 32) u96 96),(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨(R u126 Z2384 126),Z6114,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3443,Z6889,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3715,(R Z7143 u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z903 84),(R Z4869 u12 12),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1750,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1750,Z1750⟩,⟨Z2683,Z6404,Z2683,Z2683⟩⟩,⟨⟨Z287,(R Z3986 u12 12),(R Z7355 u99 99),Z287⟩,⟨Z1082,(R (R Z5222 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u104 Z1952 104),(R Z5737 u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2947 57),Z6628,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z479,(R (R Z4451 u32 32) u96 96),Z7596,Z479⟩,⟨(R u57 Z1254 57),(R (R Z5346 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2188 u108 108),Z5972,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u64 Z3219 64),Z6808,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z691,(R Z4739 u12 12),(R Z7796 u116 116),Z691⟩,⟨Z1464,Z5503,Z1464,Z1464⟩,⟨Z2428,(R Z6164 u116 116),Z2428,Z2428⟩,⟨Z3503,(R (R Z6913 u75 75) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R Z7179 u75 75),(R u1 Z43 1)⟩,⟨(R u84 Z947 84),(R Z4892 u12 12),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1771,(R (R Z5634 u32 32) u96 96),Z1771,Z1771⟩,⟨Z2767,Z6456,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4072 u32 32) u96 96),Z7413,(R u7 Z316 7)⟩,⟨Z1121,(R (R (R Z5246 u32 32) u96 96) u127 127),Z1121,Z1121⟩,⟨(R u7 Z1992 7),(R Z5778 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R (R Z6694 u108 108) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4486,(R Z7639 u108 108),(R Z517 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5372 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2247,Z6020,Z2247,Z2247⟩,⟨Z3323,(R Z6837 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z719 7),(R Z4785 u12 12),(R (R Z7838 u108 108) u116 116),(R u7 Z719 7)⟩,⟨Z1498,Z5524,Z1498,Z1498⟩,⟨(R u121 Z2535 121),(R (R Z6220 u75 75) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,Z6961,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R Z7227 u75 75),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1013 84),(R Z4951 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1834,(R (R (R Z5651 u32 32) u96 96) u127 127),Z1834,Z1834⟩,⟨Z2826,(R Z6520 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z362 71),Z4246,Z7493,(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z5283,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R Z2079 u103 103) 104),Z5832,(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨(R u121 Z3047 121),Z6733,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z615,Z4590,(R (R Z7716 u99 99) u116 116),Z615⟩,⟨Z1349,Z5413,Z1349,Z1349⟩,⟨(R (R Z2319 u46 46) u61 61),Z6060,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3378,(R (R Z6865 u99 99) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z802,(R (R (R Z4828 u12 12) u32 32) u96 96),Z802,Z802⟩,⟨Z1579,(R Z5580 u127 127),Z1579,Z1579⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6280 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3596,(R Z7012 u108 108),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,Z7086,(R u1 Z15 1)⟩,⟨Z873,(R (R Z4848 u12 12) u127 127),Z873,Z873⟩,⟨Z1724,(R (R Z5604 u32 32) u96 96),Z1724,Z1724⟩,⟨(R (R Z2663 u99 99) u116 116),Z6354,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3866,(R (R Z7290 u75 75) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1058,Z5045,Z1058,Z1058⟩,⟨(R Z1919 u103 103),Z5705,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2878,(R Z6586 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z459,Z4408,Z7568,Z459⟩,⟨Z1212,(R (R Z5314 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2151,(R Z5867 u127 127),Z2151,Z2151⟩,⟨(R u126 Z3197 126),Z6783,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4688,(R Z7772 u108 108),(R (R Z676 u30 30) u46 46)⟩,⟨Z1423,Z5445,Z1423,Z1423⟩,⟨(R u126 Z2391 126),Z6126,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3455,Z6893,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R Z7150 u116 116),(R u65 Z31 65)⟩,⟨Z907,(R (R Z4875 u12 12) u127 127),Z907,Z907⟩,⟨Z1755,(R (R Z5620 u32 32) u96 96),Z1755,Z1755⟩,⟨(R Z2692 u20 20),Z6416,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z294,(R (R (R Z4000 u12 12) u32 32) u96 96),(R Z7368 u116 116),Z294⟩,⟨Z1103,(R Z5234 u127 127),Z1103,Z1103⟩,⟨Z1956,(R Z5742 u127 127),Z1956,Z1956⟩,⟨(R u121 Z2951 121),(R Z6642 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z483,(R (R Z4458 u32 32) u96 96),(R Z7603 u116 116),Z483⟩,⟨(R u121 Z1271 121),(R (R Z5350 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,Z5990,Z2198,Z2198⟩,⟨(R Z3237 u61 61),(R Z6816 u116 116),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z696,(R Z4745 u12 12),(R (R Z7813 u108 108) u116 116),Z696⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5509 u32 32) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z6176 u75 75),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3519,(R Z6928 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R (R Z7198 u75 75) u108 108),(R u65 Z63 65)⟩,⟨Z958,(R (R Z4897 u12 12) u127 127),Z958,Z958⟩,⟨Z1789,(R (R Z5639 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u126 Z2800 126),Z6472,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4102,(R Z7440 u108 108),(R u71 Z321 71)⟩,⟨Z1126,Z5256,Z1126,Z1126⟩,⟨(R u7 Z1997 7),(R Z5787 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6708,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z584,Z4514,Z7654,Z584⟩,⟨Z1325,(R Z5381 u127 127),Z1325,Z1325⟩,⟨Z2254,Z6032,Z2254,Z2254⟩,⟨Z3327,Z6842,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z725 7),(R Z4794 u12 12),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1536 126),Z5543,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2544 121),(R Z6232 u75 75),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3570,Z6976,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3809,(R Z7245 u75 75),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4971,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z1857 104),Z5663,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2833,(R Z6528 u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z366 71),Z4294,(R Z7505 u99 99),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),Z5290,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z5838,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3060 121),(R Z6744 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z625,Z4603,(R Z7737 u108 108),Z625⟩,⟨Z1363,Z5426,Z1363,Z1363⟩,⟨Z2330,Z6068,Z2330,Z2330⟩,⟨Z3386,(R Z6870 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R (R Z4832 u12 12) u32 32) u96 96),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z5587 u32 32) u96 96),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R Z2608 u116 116),Z6294,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3610,(R (R Z7018 u99 99) u108 108),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,Z7097,(R u65 Z19 65)⟩,⟨(R u84 Z891 84),(R Z4857 u12 12),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1735,(R (R Z5608 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2668,Z6364,Z2668,Z2668⟩⟩,⟨⟨Z247,Z3881,(R Z7313 u99 99),Z247⟩,⟨Z1070,(R Z5055 u127 127),Z1070,Z1070⟩,⟨(R Z1923 u103 103),Z5715,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u104 Z2907 104),(R Z6596 u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z467,(R (R Z4422 u32 32) u96 96),(R Z7584 u108 108),Z467⟩,⟨Z1224,Z5333,Z1224,Z1224⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5871 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6793,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z680,(R Z4707 u127 127),(R (R Z7780 u99 99) u116 116),Z680⟩,⟨Z1430,(R Z5463 u127 127),Z1430,Z1430⟩,⟨Z2401,Z6136,Z2401,Z2401⟩,⟨Z3470,Z6898,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R (R Z7156 u99 99) u116 116),Z35⟩,⟨Z917,(R Z4881 u12 12),Z917,Z917⟩,⟨Z1759,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1759,Z1759⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6434 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z298,(R Z4014 u12 12),(R (R Z7381 u99 99) u116 116),Z298⟩,⟨Z1108,(R (R Z5238 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u104 Z1962 104),(R Z5752 u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2955 121),(R Z6652 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z487,(R (R Z4462 u32 32) u96 96),(R (R Z7614 u99 99) u108 108),Z487⟩,⟨(R u121 Z1279 121),Z5357,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2237 u75 75) u99 99) u108 108),Z5998,(R (R (R Z2237 u75 75) u99 99) u108 108),(R (R (R Z2237 u75 75) u99 99) u108 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6822 u99 99),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z702,(R (R (R Z4771 u12 12) u32 32) u96 96),(R (R Z7821 u99 99) u116 116),Z702⟩,⟨Z1479,(R (R Z5513 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u104 Z2482 104),(R Z6192 u75 75),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3531,(R Z6939 u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R Z7204 u75 75),(R u65 Z67 65)⟩,⟨(R u84 Z998 84),(R (R Z4924 u32 32) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1820,(R (R Z5643 u32 32) u96 96),Z1820,Z1820⟩,⟨(R u126 Z2809 126),(R Z6488 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z334,Z4197,(R Z7464 u108 108),Z334⟩,⟨(R u7 Z1132 7),Z5266,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2071 104),Z5800,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3021 57),Z6716,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),Z4554,(R (R Z7669 u99 99) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨Z1336,Z5399,Z1336,Z1336⟩,⟨(R Z2265 u12 12),Z6044,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3352,Z6848,Z3352,Z3352⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z4811 u12 12),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R Z1547 u96 96),Z5561,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u121 Z2551 121),Z6248,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3583,(R Z6997 u108 108),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3830,(R Z7262 u75 75),(R Z164 u20 20)⟩,⟨Z1025,(R (R Z4981 u32 32) u96 96),Z1025,Z1025⟩,⟨Z1876,Z5672,Z1876,Z1876⟩,⟨Z2848,Z6538,Z2848,Z2848⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4318 u32 32) u96 96),(R Z7515 u99 99),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1171 71),Z5298,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),(R Z5852 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 Z3088 64),(R (R Z6757 u75 75) u99 99),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z644,Z4630,(R Z7744 u108 108),Z644⟩,⟨(R Z1388 u75 75),(R (R Z5431 u32 32) u96 96),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2342,(R Z6086 u108 108),Z2342,Z2342⟩,⟨Z3415,(R Z6880 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4836 u12 12) u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),(R (R Z5591 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6308,Z2613,Z2613⟩,⟨Z3632,(R Z7031 u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R Z7133 u108 108),(R u65 Z23 65)⟩,⟨Z897,(R Z4863 u12 12),Z897,Z897⟩,⟨Z1743,(R (R Z5612 u32 32) u96 96),Z1743,Z1743⟩,⟨Z2674,Z6392,Z2674,Z2674⟩⟩,⟨⟨Z270,Z3947,(R Z7328 u108 108),Z270⟩,⟨Z1075,Z5198,Z1075,Z1075⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5731 u127 127),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z6614 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z473,(R (R Z4436 u32 32) u96 96),Z7591,Z473⟩,⟨(R u57 Z1239 57),(R (R Z5342 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u108 108),Z5960,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3209 126),(R Z6799 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z686,(R Z4730 u127 127),(R Z7791 u108 108),Z686⟩,⟨(R u84 Z1440 84),Z5488,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2413,(R Z6154 u108 108),Z2413,Z2413⟩,⟨Z3491,(R Z6904 u75 75),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R (R Z7168 u108 108) u116 116),(R u1 Z39 1)⟩,⟨(R Z941 u20 20),(R Z4887 u12 12),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1763,(R (R Z5630 u32 32) u96 96),Z1763,Z1763⟩,⟨Z2758,(R Z6444 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z308 7),(R Z4042 u12 12),(R Z7394 u108 108),(R u7 Z308 7)⟩,⟨Z1114,(R (R Z5242 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1968,(R Z5767 u127 127),Z1968,Z1968⟩,⟨(R u121 Z2959 121),Z6664,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z491,(R (R (R Z4467 u32 32) u96 96) u127 127),(R (R Z7628 u108 108) u116 116),Z491⟩,⟨Z1290,Z5366,Z1290,Z1290⟩,⟨(R (R Z2241 u75 75) u99 99),Z6008,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3318,Z6830,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z710 7),(R Z4778 u12 12),(R (R Z7830 u99 99) u116 116),(R u7 Z710 7)⟩,⟨Z1490,(R (R Z5517 u32 32) u96 96),Z1490,Z1490⟩,⟨Z2507,(R (R Z6206 u75 75) u99 99),Z2507,Z2507⟩,⟨Z3547,(R Z6952 u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R (R Z7220 u75 75) u99 99),(R u65 Z71 65)⟩,⟨(R u84 Z1004 84),(R (R Z4939 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1827,(R (R Z5647 u32 32) u96 96),Z1827,Z1827⟩,⟨(R u126 Z2816 126),Z6504,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4206,(R (R Z7484 u108 108) u116 116),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5276 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2075 104),Z5821,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u57 Z3031 57),(R Z6724 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z598 u108 108),Z4564,(R Z7701 u108 108),(R Z598 u108 108)⟩,⟨Z1340,Z5406,Z1340,Z1340⟩,⟨Z2308,Z6052,Z2308,Z2308⟩,⟨Z3359,(R Z6856 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z4824 u12 12),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1569,(R Z5571 u127 127),Z1569,Z1569⟩,⟨Z2576,Z6260,Z2576,Z2576⟩,⟨Z3591,(R Z7005 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3840,(R (R (R Z7274 u75 75) u99 99) u108 108),(R u84 Z183 84)⟩,⟨Z1046,(R (R Z4985 u32 32) u96 96),Z1046,Z1046⟩,⟨Z1888,Z5691,Z1888,Z1888⟩,⟨Z2858,(R Z6554 u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4369 u32 32) u96 96),(R Z7539 u99 99),(R u1 Z398 1)⟩,⟨Z1177,Z5304,Z1177,Z1177⟩,⟨(R u121 Z2117 121),Z5858,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R Z6762 u75 75) u116 116),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z650,(R Z4646 u127 127),(R Z7753 u99 99),Z650⟩,⟨(R Z1392 u75 75),(R (R Z5435 u32 32) u96 96),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2347,Z6100,Z2347,Z2347⟩,⟨Z3427,Z6885,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z845 65),(R Z4840 u12 12),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R (R Z5595 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,(R Z6324 u99 99),Z2632,Z2632⟩,⟨Z3644,(R (R Z7049 u75 75) u108 108),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39948 ok39948)
