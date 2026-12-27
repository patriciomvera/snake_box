import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s26004 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 128649974693916) (lf 90117) (lf 90117)) (node (lf 3288703019) (lf 1130514567479771162) (lf 3288703019) (lf 3288703019)) (lf 52232641372183) (lf 3514795)) (node (node (lf 1663115) (lf 1144014369366425654) (lf 1663115) (lf 1663115)) (node (lf 1482805) (lf 138002265931850) (lf 1482805) (lf 1482805)) (lf 6913040483) (lf 3195211)) (node (node (lf 117110136283269) (lf 119860458373196) (lf 117110136283269) (lf 117110136283269)) (node (lf 140200686117047) (lf 101164465651724) (lf 140200686117047) (lf 140200686117047)) (lf 9224444022773874507946) (lf 3219847)) (node (node (lf 15033958552) (lf 9371999957110039068772) (lf 15033958552) (lf 15033958552)) (lf 8634004080183119200394) (lf 1728691) (lf 125354526933016))) (node (node (node (lf 1138823) (lf 954857684640153644) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 1130500274633703462) (lf 1433647) (lf 1433647)) (lf 123159866671256) (lf 3260687)) (node (node (lf 385055) (lf 9371927874227233570870) (lf 385055) (lf 385055)) (node (lf 9076653869361651925142) (lf 7969669054559328321544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1892455) (lf 3359063)) (node (node (lf 13745439023113) (lf 14630469718) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033730115) (lf 828759098526138390) (lf 5033730115) (lf 5033730115)) (lf 61030076833871) (lf 1035922481624170540)) (node (node (lf 12148121765) (lf 137997836746760) (lf 12148121765) (lf 12148121765)) (lf 1062970472097464460) (lf 7986667575) (lf 1080958476085461020))) (node (node (node (lf 2483134469) (lf 126455380754476) (lf 2483134469) (lf 2483134469)) (node (lf 12819226795) (lf 1130525563669954602) (lf 12819226795) (lf 12819226795)) (lf 9224371956382669815962) (lf 3277083)) (node (node (lf 3288473609) (lf 16643981370) (lf 3288473609) (lf 3288473609)) (node (lf 12953526425) (lf 855785093397463048) (lf 12953526425) (lf 12953526425)) (lf 127008828350631) (lf 3391845)) (node (node (lf 12416393353) (lf 128657893703776) (lf 12416393353) (lf 12416393353)) (node (lf 125908377182403) (lf 8191327237512327004198) (lf 125908377182403) (lf 125908377182403)) (lf 9372026984762366017742) (lf 128651921014842)) (node (node (lf 1368229) (lf 137998105182220) (lf 1368229) (lf 1368229)) (lf 16040714443) (lf 2056427) (lf 954863182198259740))) (node (node (node (lf 1237127) (lf 12080070708) (lf 1237127) (lf 1237127)) (node (lf 132504104607919) (lf 138003608961118) (lf 132504104607919) (lf 132504104607919)) (lf 123710025195727) (lf 3309873)) (node (node (lf 10403094675) (lf 1080992560946430010) (lf 10403094675) (lf 10403094675)) (node (lf 532509) (lf 828743704692031500) (lf 532509) (lf 532509)) (lf 1925227) (lf 3457393)) (node (node (lf 119857170497674) (lf 139654620758136) (lf 119857170497674) (lf 119857170497674)) (node (lf 126457663250566) (lf 909834889216999492) (lf 126457663250566) (lf 126457663250566)) (lf 811091) (lf 1053968763756265479)) (node (node (lf 1515657) (lf 1130500273559961622) (lf 1515657) (lf 1515657)) (lf 14295916739) (lf 1148555360443678942) (lf 14227767324)))) (node (node (node (node (lf 286727) (lf 1053968763756265500) (lf 286727) (lf 286727)) (node (lf 3288703013) (lf 1130534358689366042) (lf 3288703013) (lf 3288703013)) (lf 66526426882133) (lf 3227913)) (node (node (lf 81000833945388945089052676) (lf 8855301946572114755638) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1098977826827436180) (lf 138004682096720) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15369789635) (lf 3375437)) (node (node (lf 30238650343447) (lf 131955086458956) (lf 30238650343447) (lf 30238650343447)) (node (lf 139650863194286) (lf 828744804740546580) (lf 139650863194286) (lf 139650863194286)) (lf 15906726061) (lf 3408255)) (node (node (lf 2617548835) (lf 9372026982006338224234) (lf 2617548835) (lf 2617548835)) (lf 1679437) (lf 2007253) (lf 136349643374616))) (node (node (node (lf 1204363) (lf 1053936877918699564) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 1130514568285077542) (lf 7449485359) (lf 7449485359)) (lf 52232909840411) (lf 3227925)) (node (node (lf 1433745) (lf 981890277923356730) (lf 1433745) (lf 1433745)) (node (lf 12416639157) (lf 828753600028393480) (lf 12416639157) (lf 12416639157)) (lf 61029808136231) (lf 3391835)) (node (node (lf 1261056275853262868) (lf 15704342614) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 13624713411) (lf 1071957876451164182) (lf 13624713411) (lf 13624713411)) (lf 110621361578709332299202606) (lf 918834388870463542)) (node (node (lf 125906229502117) (lf 1103463281961631756) (lf 125906229502117) (lf 125906229502117)) (lf 5436465227) (lf 17114783975) (lf 12080021532))) (node (node (node (lf 11074084997) (lf 8043699245025388494892) (lf 11074084997) (lf 11074084997)) (node (lf 16040583343) (lf 1130512369932877872) (lf 16040583343) (lf 16040583343)) (lf 15101305045) (lf 3211559)) (node (node (lf 1187981) (lf 1053954470104891450) (lf 1187981) (lf 1187981)) (node (lf 4228341811) (lf 972878683709308936) (lf 4228341811) (lf 4228341811)) (lf 135805189808295) (lf 3408231)) (node (node (lf 1269787) (lf 126459138850916) (lf 1269787) (lf 1269787)) (node (lf 1026932878448541828) (lf 1071957877793341482) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 9372026984762097385646) (lf 1053947873035026443)) (node (node (lf 12416508041) (lf 1130496974890811412) (lf 12416508041) (lf 12416508041)) (lf 1071978770998051014) (lf 2007277) (lf 1144014369366392860))) (node (node (node (lf 9739988966106397196292) (lf 116560312827956) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 106114751766673) (lf 1130514569895690302) (lf 106114751766673) (lf 106114751766673)) (lf 139653010940122) (lf 3277119)) (node (node (lf 12013723795) (lf 116561118134336) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 7453151215494289850380) (lf 1564735) (lf 1564735)) (lf 1630363545429098538) (lf 3424627)) (node (node (lf 2080595991) (lf 1144034160575987798) (lf 2080595991) (lf 2080595991)) (node (lf 58829979623499) (lf 108863999836230) (lf 58829979623499) (lf 58829979623499)) (lf 2007267) (lf 1144042956669141003)) (node (node (lf 58827831894059) (lf 1130514567211335702) (lf 58827831894059) (lf 58827831894059)) (lf 1531272257522515988) (lf 3162371) (lf 15301640220)))) (node (node (node (node (lf 286739) (lf 1144046255204073500) (lf 286739) (lf 286739)) (node (lf 95119232770189) (lf 138001058660388) (lf 95119232770189) (lf 95119232770189)) (lf 66526426882073) (lf 3195149)) (node (node (lf 774698310208405636) (lf 125356540198966) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437512784544503578662) (lf 6124949611188743929864) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15772442787) (lf 3293521)) (node (node (lf 84023517438318590189256710) (lf 119860995244116) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362592305) (lf 972878684514615316) (lf 4362592305) (lf 4362592305)) (lf 15906676909) (lf 94567328481308)) (node (node (lf 11476983971) (lf 1130493675550572552) (lf 11476983971) (lf 11476983971)) (lf 44535388872717) (lf 8121147495) (lf 94561892663324))) (node (node (node (lf 1597603) (lf 105564659515436) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 1130534359494672422) (lf 4228243495) (lf 4228243495)) (lf 1558295504352788506) (lf 3277079)) (node (node (lf 1433735) (lf 14227767354) (lf 1433735) (lf 1433735)) (node (lf 12416639129) (lf 8191102041038283653128) (lf 12416639129) (lf 12416639129)) (lf 15504007335) (lf 3277151)) (node (node (lf 10268893321) (lf 123159932829786) (lf 10268893321) (lf 10268893321)) (node (lf 15235342531) (lf 8191210137324945391642) (lf 15235342531) (lf 15235342531)) (lf 132507192090799) (lf 1105978)) (node (node (lf 10847144912193109417990) (lf 1130493675819008012) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 5302214727) (lf 206716307161176) (lf 981883680853491740))) (node (node (node (lf 11074183301) (lf 8634112148975479734316) (lf 11074183301) (lf 11074183301)) (node (lf 11215908654132681342992) (lf 1130525564072607792) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1826911) (lf 3326247)) (node (node (lf 1450129) (lf 1008926169741606970) (lf 1450129) (lf 1450129)) (node (lf 34638576050203) (lf 972852292208951304) (lf 34638576050203) (lf 34638576050203)) (lf 16712081639) (lf 3457387)) (node (node (lf 50031738740763) (lf 128658296356966) (lf 50031738740763) (lf 50031738740763)) (node (lf 56630687883331) (lf 972878686393663536) (lf 56630687883331) (lf 56630687883331)) (lf 202317723713616) (lf 1138774)) (node (node (lf 11879620745) (lf 1130514567077117972) (lf 11879620745) (lf 11879620745)) (lf 12396716465226540220432) (lf 69826438225983) (lf 5771837468))) (node (node (node (lf 684626317392527492) (lf 125356405981236) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16174817457) (lf 1130512371275055172) (lf 16174817457) (lf 16174817457)) (lf 1843297) (lf 3195205)) (node (node (lf 1220629) (lf 126456722931776) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 8781316788803793485836) (lf 69823350956087) (lf 69823350956087)) (lf 130307900334283) (lf 3375481)) (node (node (lf 6375596055) (lf 8634103167064992415834) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385788735498) (lf 999910180299456586) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023651) (lf 8043555118842196099096)) (node (node (lf 90068884532267569981440010) (lf 1130493676758532122) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 121510599237781) (lf 3227907) (lf 16643981340)))) (node (node (node (node (lf 1138821) (lf 8633895976193365557292) (lf 1138821) (lf 1138821)) (node (lf 1062946280693907620) (lf 137999715794980) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 66526963769369) (lf 3326221)) (node (node (lf 918828891447050372) (lf 918834385313693750) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107859607) (lf 828743704423596040) (lf 101717107859607) (lf 101717107859607)) (lf 195719848542244) (lf 3424597)) (node (node (lf 819738705199775878) (lf 128657088397396) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953526449) (lf 8191048005539336503318) (lf 12953526449) (lf 12953526449)) (lf 62129856929895) (lf 9060401180)) (node (node (lf 10773132750418740527108) (lf 138001058430984) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 112713566560397) (lf 8523800663) (lf 94563771711516))) (node (node (node (lf 1409359877) (lf 11543429164) (lf 1409359877) (lf 1409359877)) (node (lf 11879702695) (lf 1130511270018580522) (lf 11879702695) (lf 11879702695)) (lf 9224371956933029675210) (lf 3522841)) (node (node (lf 1187857) (lf 15301640250) (lf 1187857) (lf 1187857)) (node (lf 136902151184565) (lf 7305703361494888349704) (lf 136902151184565) (lf 136902151184565)) (lf 16577781959) (lf 3440993)) (node (node (lf 119309428007063) (lf 136354072559706) (lf 119309428007063) (lf 119309428007063)) (node (lf 1613893) (lf 828759099599880230) (lf 1613893) (lf 1613893)) (lf 131407411994799) (lf 119856096297018)) (node (node (lf 15503646887) (lf 138001058463756) (lf 15503646887) (lf 15503646887)) (lf 7449731143) (lf 16712130777) (lf 1053941275965161500))) (node (node (node (lf 188423) (lf 9371999926323713490988) (lf 188423) (lf 188423)) (node (lf 11216124835161333678096) (lf 138002266783818) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 53332690001951) (lf 3309867)) (node (node (lf 1812127763) (lf 1144034160575987770) (lf 1812127763) (lf 1812127763)) (node (lf 483373) (lf 6051198665889813790732) (lf 483373) (lf 483373)) (lf 1974501) (lf 3309935)) (node (node (lf 85232590957989897477251082) (lf 131957099724906) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 98531217821735768159698950) (lf 891817192172601406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175177905) (lf 1080983766665396314)) (node (node (lf 1351817) (lf 1130488178931875862) (lf 1351817) (lf 1351817)) (lf 5839167571) (lf 140204310388959) (lf 139646432919580))) (node (node (node (lf 614411) (lf 100061329965110) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 1130514570432561222) (lf 3959873587) (lf 3959873587)) (lf 15101321433) (lf 3260743)) (node (node (lf 99516071190675) (lf 9371999937318829768768) (lf 99516071190675) (lf 99516071190675)) (node (lf 96111964126363120197550110) (lf 792710505600253964) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 129207851638955) (lf 3473785)) (node (node (lf 15101075609) (lf 8855491117547673960538) (lf 15101075609) (lf 15101075609)) (node (lf 120410416439491) (lf 1071975470918910040) (lf 120410416439491) (lf 120410416439491)) (lf 2056403) (lf 112160387203096)) (node (node (lf 1053936882281627786) (lf 138001058578458) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 9003002018649834406036) (lf 3318163) (lf 1026937269984591900))))) (node (node (node (node (node (lf 155653) (lf 139646433148956) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 137999044706330) (lf 26941055131661) (lf 26941055131661)) (lf 103367511432038939215151126) (lf 3547567)) (node (node (lf 1155085) (lf 105565330604086) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 1130525565817438282) (lf 99517816152213) (lf 99517816152213)) (lf 7181475939) (lf 3244363)) (node (node (lf 810731505810817156) (lf 125358016593996) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 140200686117039) (lf 972878683977744396) (lf 140200686117039) (lf 140200686117039)) (lf 16175177963) (lf 3416479)) (node (node (lf 15033958544) (lf 8855491124144743727206) (lf 15033958544) (lf 15033958544)) (lf 8634058124478226456714) (lf 9224480056518695862450) (lf 126454038577176))) (node (node (node (lf 1204359) (lf 94563771826220) (lf 1204359) (lf 1204359)) (node (lf 3288719403) (lf 138001058676774) (lf 3288719403) (lf 3288719403)) (lf 136354006204568) (lf 3293455)) (node (node (lf 81605370723245044590002182) (lf 9371981917422762115126) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076626847213796245654) (lf 7969687068957837836296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 61029808365639) (lf 3408215)) (node (node (lf 48929945346069) (lf 15033172054) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033746499) (lf 891813891356016662) (lf 5033746499) (lf 5033746499)) (lf 69826438291535) (lf 1053936880133685292)) (node (node (lf 15369347237) (lf 1130522262853320712) (lf 15369347237) (lf 15369347237)) (lf 8707854107422429315212) (lf 17114800375) (lf 1144008871808172060))) (node (node (node (lf 4630618117) (lf 128654404042796) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 1130534359763107882) (lf 16040452267) (lf 16040452267)) (lf 15101305051) (lf 3293467)) (node (node (lf 5435957257) (lf 17046683706) (lf 5435957257) (lf 5435957257)) (node (lf 16711688377) (lf 882806691161735176) (lf 16711688377) (lf 16711688377)) (lf 135805726941383) (lf 3424613)) (node (node (lf 14563877001) (lf 131956428636256) (lf 14563877001) (lf 14563877001)) (node (lf 125908377247941) (lf 101166478917674) (lf 125908377247941) (lf 125908377247941)) (lf 9372026984762366017710) (lf 128649974464523)) (node (node (lf 12416589991) (lf 1130525561656688652) (lf 12416589991) (lf 12416589991)) (lf 14966972615) (lf 2056411) (lf 100061329932316))) (node (node (node (lf 1368199) (lf 1053941275965210676) (lf 1368199) (lf 1368199)) (node (lf 12953460909) (lf 138004682702958) (lf 12953460909) (lf 12953460909)) (lf 140202833862875) (lf 3359031)) (node (node (lf 12013707411) (lf 1144042956669141050) (lf 12013707411) (lf 12013707411)) (node (lf 434221) (lf 7010429357724455305228) (lf 434221) (lf 434221)) (lf 61030076604459) (lf 3482023)) (node (node (lf 119857170497674) (lf 981896874993303628) (lf 119857170497674) (lf 119857170497674)) (node (lf 1035941177349128326) (lf 107764488208452) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 679987) (lf 1144040757645852683)) (node (node (lf 828759099600830600) (lf 138001058545686) (lf 828759099600830600) (lf 828759099600830600)) (lf 14295916691) (lf 1148555360443678910) (lf 704540)))) (node (node (node (node (lf 155659) (lf 1080990361923141660) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 1130494776941264932) (lf 26941055082509) (lf 26941055082509)) (lf 48934106603545) (lf 3293449)) (node (node (lf 81000834017446539126980612) (lf 112162400469046) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1098979476296204436) (lf 1130525566756962392) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15369789603) (lf 3178833)) (node (node (lf 47830836387863) (lf 136353133035596) (lf 47830836387863) (lf 47830836387863)) (node (lf 1144019871287656622) (lf 828759098391920660) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 16175177933) (lf 3441023)) (node (node (lf 2885984291) (lf 1130480481410842632) (lf 2885984291) (lf 2885984291)) (lf 44535388921925) (lf 2007221) (lf 139648178307096))) (node (node (node (lf 1597579) (lf 1080958476085575724) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 137999850012710) (lf 3154468903) (lf 3154468903)) (lf 50033349713947) (lf 3277077)) (node (node (lf 1695889) (lf 1053947873035026490) (lf 1695889) (lf 1695889)) (node (lf 136901614297269) (lf 7231871349203642138632) (lf 136901614297269) (lf 136901614297269)) (lf 13208400242012121219142) (lf 3440987)) (node (node (lf 10268893333) (lf 16107044950) (lf 10268893333) (lf 10268893333)) (node (lf 15235326147) (lf 8191210135125922136086) (lf 15235326147) (lf 15235326147)) (lf 110621361574202983892762670) (lf 981884783653765174)) (node (node (lf 1368103) (lf 1130484879725854732) (lf 1368103) (lf 1368103)) (lf 5436465223) (lf 17114783927) (lf 918833285130780700))) (node (node (node (lf 10000375941) (lf 8634058105779951190060) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959783715651750) (lf 1130514568956166192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15101305037) (lf 3227943)) (node (node (lf 11879456909) (lf 1144026463994478650) (lf 11879456909) (lf 11879456909)) (node (lf 4228341803) (lf 999900281473581064) (lf 4228341803) (lf 4228341803)) (lf 9076870067985174806694) (lf 3359083)) (node (node (lf 50029725442067) (lf 128658162139236) (lf 50029725442067) (lf 50029725442067)) (node (lf 1026937276495052932) (lf 8781505956480817807402) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9372022478413690945710) (lf 1053947875249963072)) (node (node (lf 1515687) (lf 1130500273425743892) (lf 1515687) (lf 1515687)) (lf 62128917192781) (lf 1941725) (lf 105557411708956))) (node (node (node (lf 9739988966106397196292) (lf 12080300084) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 132504104607917) (lf 138001460625470) (lf 132504104607917) (lf 132504104607917)) (lf 1144037465621479630) (lf 3309887)) (node (node (lf 14161207443) (lf 12885606464) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244535) (lf 666609716033650700) (lf 35738356244535) (lf 35738356244535)) (lf 1630361895557480490) (lf 3473779)) (node (node (lf 4228112411) (lf 1144040757645852758) (lf 4228112411) (lf 4228112411)) (node (lf 58829979607107) (lf 972886383511928902) (lf 58829979607107) (lf 58829979607107)) (lf 2007251) (lf 1144042957541720170)) (node (node (lf 90067113590792198824411146) (lf 137998776270870) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1531272257522401300) (lf 3187075) (lf 15435874332)))) (node (node (node (node (lf 548883) (lf 98967589650476) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 1130507971080994852) (lf 97318390243469) (lf 97318390243469)) (lf 66526963769429) (lf 3244301)) (node (node (lf 918813498284261508) (lf 126456051843126) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11437512784544503578646) (lf 6493884492663606050824) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 8634112179769926238370) (lf 3342673)) (node (node (lf 84023517546408279781031942) (lf 123159530176596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691389105) (lf 1071957876316946452) (lf 106115691389105) (lf 106115691389105)) (lf 15906480301) (lf 9328607260)) (node (node (lf 12013887651) (lf 1130494775062216712) (lf 12013887651) (lf 12013887651)) (lf 1495237412451287052) (lf 8121147479) (lf 864785690750451740))) (node (node (node (lf 7158066364012550996100) (lf 8633941012189639344172) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468967) (lf 1130500274902138922) (lf 7449468967) (lf 7449468967)) (lf 122610379350171) (lf 3293463)) (node (node (lf 1695879) (lf 704570) (lf 1695879) (lf 1695879)) (node (lf 16711622839) (lf 828755799051681800) (lf 16711622839) (lf 16711622839)) (lf 16577847527) (lf 3318163)) (node (node (lf 12416393367) (lf 125358956118106) (lf 12416393367) (lf 12416393367)) (node (lf 14161633475) (lf 828753601907441700) (lf 14161633475) (lf 14161633475)) (lf 140203907735783) (lf 1138746)) (node (node (lf 88859811120685952352403462) (lf 1130494775330652172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6375989323) (lf 25233924214) (lf 1008905279020367900))) (node (node (node (lf 13221666949) (lf 8855473077860397006892) (lf 13221666949) (lf 13221666949)) (node (lf 11216124835161333678124) (lf 1130534360165761072) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 53332690034775) (lf 3162411)) (node (node (lf 1204243) (lf 1035947767908483130) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 8191327221019652587528) (lf 32439015923739) (lf 32439015923739)) (lf 1974503) (lf 3162479)) (node (node (lf 50031738707987) (lf 131956831289446) (lf 50031738707987) (lf 50031738707987)) (node (lf 12027664488512300269574) (lf 1071957878195994672) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 202317723713584) (lf 981896878281670732)) (node (node (lf 1450149) (lf 137998642053140) (lf 1450149) (lf 1450149)) (lf 101553901350691461298487312) (lf 1720444884563640414) (lf 123151745237020))) (node (node (node (lf 106507) (lf 9371999930721760002100) (lf 106507) (lf 106507)) (node (lf 132504104607889) (lf 138001863278660) (lf 132504104607889) (lf 132504104607889)) (lf 53332690018385) (lf 3162439)) (node (node (lf 29139004497941) (lf 136352327729216) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823216705591) (lf 828744804203675660) (lf 69823216705591) (lf 69823216705591)) (lf 131407411962059) (lf 3408249)) (node (node (lf 6375858207) (lf 8634112174264247173210) (lf 6375858207) (lf 6375858207)) (node (lf 113813212455107) (lf 118759604551760) (lf 113813212455107) (lf 113813212455107)) (lf 2023635) (lf 9371720692151699734552)) (node (node (lf 783720904639398026) (lf 1130494776270176282) (lf 783720904639398026) (lf 783720904639398026)) (lf 119311307415701) (lf 3252619) (lf 17046683676)))) (node (node (node (node (lf 1204357) (lf 864785690750566444) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907596) (lf 1130525563267301412) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 136904298930389) (lf 3162383)) (node (node (lf 253969) (lf 8043699250522946633782) (lf 253969) (lf 253969)) (node (lf 105015642742935) (lf 6124994647185017716744) (lf 105015642742935) (lf 105015642742935)) (lf 195719848296484) (lf 3473749)) (node (node (lf 100065759912070) (lf 131955623329876) (lf 100065759912070) (lf 100065759912070)) (node (lf 106115624272048) (lf 828752501456273430) (lf 106115624272048) (lf 106115624272048)) (lf 69826572574827) (lf 9328836636)) (node (node (lf 12148056227) (lf 1130507969201946632) (lf 12148056227) (lf 12148056227)) (lf 1062970472097464516) (lf 8523800631) (lf 1008900880973791260))) (node (node (node (lf 2483101701) (lf 119858310889516) (lf 2483101701) (lf 2483101701)) (node (lf 12819243183) (lf 1130512369530224682) (lf 12819243183) (lf 12819243183)) (lf 9224371956933029675162) (lf 3162395)) (node (node (lf 1140957193) (lf 15435874362) (lf 1140957193) (lf 1140957193)) (node (lf 12416622745) (lf 792708306576998408) (lf 12416622745) (lf 12416622745)) (lf 15503777959) (lf 3490145)) (node (node (lf 10268876937) (lf 139652607492186) (lf 10268876937) (lf 10268876937)) (node (lf 55531042086981) (lf 101166210482214) (lf 55531042086981) (lf 55531042086981)) (lf 140203773485263) (lf 126452897726522)) (node (node (lf 8486322024707295297670) (lf 1130507969470382092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7449862223) (lf 16711884985) (lf 1080962874132037660))) (node (node (node (lf 319495) (lf 9372026947921477763116) (lf 319495) (lf 319495)) (node (lf 11216124835161333661712) (lf 16443179088) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 69825364451415) (lf 3178801)) (node (node (lf 3422773267) (lf 1053968763756265530) (lf 3422773267) (lf 3422773267)) (node (lf 483357) (lf 6124985642184786214924) (lf 483357) (lf 483357)) (lf 2040037) (lf 3342703)) (node (node (lf 85232590957989897410068490) (lf 136355146301546) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 113263053914246) (lf 104465953325118) (lf 113263053914246) (lf 113263053914246)) (lf 132507124990128) (lf 1144034160575987719)) (node (node (lf 12416589961) (lf 1130493676490096662) (lf 12416589961) (lf 12416589961)) (lf 6107603027) (lf 140204310388927) (lf 12885426204))) (node (node (node (lf 1155211) (lf 981884780365168694) (lf 1155211) (lf 1155211)) (node (lf 12282405043) (lf 138001997496390) (lf 12282405043) (lf 12282405043)) (lf 15101305049) (lf 3293511)) (node (node (lf 117110136283283) (lf 9372026958916594040896) (lf 117110136283283) (lf 117110136283283)) (node (lf 96114251527134608856825886) (lf 855785093665898508) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 9224444023324234498250) (lf 3506553)) (node (node (lf 15101075601) (lf 9150639022727563657306) (lf 15101075601) (lf 15101075601)) (node (lf 129206509461699) (lf 1071978769453793374) (lf 129206509461699) (lf 129206509461699)) (lf 2056371) (lf 116558433779736)) (node (node (lf 1053937981793255562) (lf 1130507970409906202) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 9003002017000365523092) (lf 3350935) (lf 1144030862041055260))))) (node (node (node (node (node (lf 286725) (lf 1026943867054456860) (lf 286725) (lf 286725)) (node (lf 3020251173) (lf 1130522264061280282) (lf 3020251173) (lf 3020251173)) (lf 1777753) (lf 3383707)) (node (node (lf 42334217805837) (lf 8043645207327418089526) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098979476296319140) (lf 1130534361910591562) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 7181492323) (lf 3293515)) (node (node (lf 954846693886673028) (lf 126457528238156) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565935550638) (lf 999900281742016524) (lf 105565935550638) (lf 105565935550638)) (lf 15906726117) (lf 3359103)) (node (node (lf 123158188458128) (lf 9372026979807314968678) (lf 123158188458128) (lf 123158188458128)) (lf 8634058123378647646346) (lf 2040053) (lf 128653061865496))) (node (node (node (lf 1335431) (lf 981879282807029804) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 1130507971215212582) (lf 3288719399) (lf 3288719399)) (lf 136354476007576) (lf 3326223)) (node (node (lf 1187979) (lf 9371999931821271629878) (lf 1187979) (lf 1187979)) (node (lf 9076653868811560468630) (lf 6272640657369000624136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 61029808365607) (lf 3424599)) (node (node (lf 48929945346057) (lf 15301640278) (lf 48929945346057) (lf 48929945346057)) (node (lf 6644359235) (lf 101165136740374) (lf 6644359235) (lf 6644359235)) (lf 110620845065368920025317422) (lf 1144008872681259052)) (node (node (lf 12148056197) (lf 1130525561388253192) (lf 12148056197) (lf 12148056197)) (lf 1062970472097415308) (lf 16712130791) (lf 819754091852234780))) (node (node (node (lf 9463472261) (lf 136350985551916) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 138001058758704) (lf 12819226791) (lf 12819226791)) (lf 14832853205) (lf 3178789)) (node (node (lf 5436219409) (lf 981896874993221690) (lf 5436219409) (lf 5436219409)) (node (lf 136902151184537) (lf 891813890416492552) (lf 136902151184537) (lf 136902151184537)) (lf 135805726941351) (lf 3457381)) (node (node (lf 14564139161) (lf 136354475212896) (lf 14564139161) (lf 14564139161)) (node (lf 117111747289221) (lf 972878685991010346) (lf 117111747289221) (lf 117111747289221)) (lf 8855513644349823500462) (lf 128652189450298)) (node (node (lf 11879637129) (lf 1130534357749841932) (lf 11879637129) (lf 11879637129)) (lf 16040714439) (lf 2056429) (lf 1008906378532012060))) (node (node (node (lf 1630343) (lf 105565196386356) (lf 1630343) (lf 1630343)) (node (lf 11879686289) (lf 1130511271360757822) (lf 11879686289) (lf 11879686289)) (lf 140202833862863) (lf 3424567)) (node (node (lf 14161191059) (lf 1144046255204073530) (lf 14161191059) (lf 14161191059)) (node (lf 434205) (lf 7231790286609372577804) (lf 434205) (lf 434205)) (lf 58830516477995) (lf 3359091)) (node (node (lf 15944730714125) (lf 9371927886321861476428) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663051) (lf 972885284000301124) (lf 1663051) (lf 1663051)) (lf 1666396739890462770) (lf 1080992560946429959)) (node (node (lf 1400875) (lf 1130507970141470742) (lf 1400875) (lf 1400875)) (lf 14698569875) (lf 1148555360443547838) (lf 14630469660)))) (node (node (node (node (lf 286731) (lf 1144040757645852700) (lf 286731) (lf 286731)) (node (lf 97318390292645) (lf 1130496975964553252) (lf 97318390292645) (lf 97318390292645)) (lf 66526963769431) (lf 3326217)) (node (node (lf 81000834017453136398098442) (lf 116560447045686) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1499191) (lf 1130534363252768862) (lf 1499191) (lf 1499191)) (lf 15772475619) (lf 3211601)) (node (node (lf 47832447000599) (lf 139651667968076) (lf 47832447000599) (lf 47832447000599)) (node (lf 139650796011694) (lf 891813891221798932) (lf 139650796011694) (lf 139650796011694)) (lf 16175177901) (lf 3506559)) (node (node (lf 2886000675) (lf 1130485978969063432) (lf 2886000675) (lf 2886000675)) (lf 44535388921869) (lf 2023543) (lf 810742494416699420))) (node (node (node (lf 1335443) (lf 1116987273641410604) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 1130522264866586662) (lf 4228243499) (lf 4228243499)) (lf 1558297154224275530) (lf 3162391)) (node (node (lf 1433739) (lf 1080969471201902650) (lf 1433739) (lf 1433739)) (node (lf 12953526455) (lf 7305658325498614562824) (lf 12953526455) (lf 12953526455)) (lf 16040911075) (lf 3473755)) (node (node (lf 101715094462613) (lf 16643981398) (lf 101715094462613) (lf 101715094462613)) (node (lf 13624729795) (lf 101165405175834) (lf 13624729795) (lf 13624729795)) (lf 140203907735787) (lf 1053942375476805643)) (node (node (lf 10846928735012479320070) (lf 1130485979237498892) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 6376005711) (lf 16577781943) (lf 954862082686615580))) (node (node (node (lf 11074117765) (lf 9150566939844758159404) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 138000521101360) (lf 1450033) (lf 1450033)) (lf 14832804045) (lf 3260711)) (node (node (lf 1187977) (lf 119852807929914) (lf 1187977) (lf 1187977)) (node (lf 4228341787) (lf 1071957875511640072) (lf 4228341787) (lf 4228341787)) (lf 16711999717) (lf 3391851)) (node (node (lf 50031738724379) (lf 136354743648356) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026937276964839556) (lf 8191327239711350259754) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1974385) (lf 13691347020)) (node (node (lf 1368201) (lf 1130507970007253012) (lf 1368201) (lf 1368201)) (lf 62128917192721) (lf 137455329968348) (lf 475164))) (node (node (node (lf 1188959098322862084) (lf 119858847760436) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 132503030833297) (lf 1130525565012131902) (lf 132503030833297) (lf 132503030833297)) (lf 139653010940110) (lf 3350935)) (node (node (lf 12013756563) (lf 119859653066816) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244511) (lf 7969660049559096819724) (lf 35738356244511) (lf 35738356244511)) (lf 131407546245323) (lf 3506547)) (node (node (lf 6375596059) (lf 1080992560946430038) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 1071965575314260038) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007219) (lf 10200776728)) (node (node (lf 90068884478223274941366282) (lf 1130525562327777302) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 117112149942421) (lf 3195139) (lf 15704342556)))) (node (node (node (node (lf 548899) (lf 9371756731943835041836) (lf 548899) (lf 548899)) (node (lf 130304007577741) (lf 1130512369127571492) (lf 130304007577741) (lf 130304007577741)) (lf 53332287332377) (lf 3260685)) (node (node (lf 7527046280383705464964) (lf 131953610063926) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015777091751) (lf 828739306377019400) (lf 105015777091751) (lf 105015777091751)) (lf 1876069) (lf 3375445)) (node (node (lf 819738705199775878) (lf 125358553464916) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953575609) (lf 909808493958610964) (lf 12953575609) (lf 12953575609)) (lf 8855504637150434525356) (lf 1105948)) (node (node (lf 15235113123) (lf 1130496974085505032) (lf 15235113123) (lf 15235113123)) (lf 121509793849541) (lf 8121147447) (lf 11543085084))) (node (node (node (lf 1089541) (lf 112161729380396) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 138001058709546) (lf 7449600047) (lf 7449600047)) (lf 122610245066955) (lf 3326231)) (node (node (lf 1695919) (lf 14630469690) (lf 1695919) (lf 1695919)) (node (lf 12953526453) (lf 7969759126551875895304) (lf 12953526453) (lf 12953526453)) (lf 16040911047) (lf 3375457)) (node (node (lf 14563877015) (lf 126458467762266) (lf 14563877015) (lf 14563877015)) (node (lf 15235375299) (lf 999900283352629284) (lf 15235375299) (lf 15235375299)) (lf 140203773485287) (lf 112159514787898)) (node (node (lf 12282355879) (lf 1130496974353940492) (lf 12282355879) (lf 12282355879)) (lf 7449731147) (lf 206716307161176) (lf 1026919677798285340))) (node (node (node (lf 13221798021) (lf 9371981911925203976236) (lf 13221798021) (lf 13221798021)) (node (lf 11216124826914795126800) (lf 138001461477438) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 69825498701915) (lf 3195179)) (node (node (lf 1543675923) (lf 1053962166686400570) (lf 1543675923) (lf 1543675923)) (node (lf 532539) (lf 5534689831825006821388) (lf 532539) (lf 532539)) (lf 2040039) (lf 3244399)) (node (node (lf 85231410240267290920763402) (lf 136354877866086) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736546106338197510) (lf 8191327243009885143088) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175194349) (lf 1035947770123173978)) (node (node (lf 12416491657) (lf 1130525562193559572) (lf 12416491657) (lf 12416491657)) (lf 12396716473473078771728) (lf 1720444884563640382) (lf 128649974464540))) (node (node (node (lf 221195) (lf 12214288438) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 1130525565414785092) (lf 1466419) (lf 1466419)) (lf 1585320401457315920) (lf 3211591)) (node (node (lf 46731190542357) (lf 8486484164185122619456) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823216705583) (lf 6272586616372495335436) (lf 69823216705583) (lf 69823216705583)) (lf 131407411962027) (lf 3424633)) (node (node (lf 12953264273) (lf 8855473103149164445786) (lf 12953264273) (lf 12953264273)) (node (lf 129206375243971) (lf 130854232637520) (lf 129206375243971) (lf 129206375243971)) (lf 2023603) (lf 10201022488)) (node (node (lf 8633859947400709554314) (lf 1130496975293464602) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 121510330671253) (lf 3260675) (lf 116554004594716)))) (node (node (node (node (lf 1335429) (lf 11543199788) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 1130534359360454692) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 136903762026649) (lf 3211535)) (node (node (lf 647185) (lf 8486457137089800208438) (lf 647185) (lf 647185)) (node (lf 135802505322663) (lf 828744803935240200) (lf 135802505322663) (lf 135802505322663)) (lf 15369543845) (lf 3490133)) (node (node (lf 100065692762246) (lf 136353669906516) (lf 100065692762246) (lf 100065692762246)) (node (lf 1597507) (lf 828753600967917590) (lf 1597507) (lf 1597507)) (lf 69826572574823) (lf 126450682527755)) (node (node (lf 99517413499043) (lf 1130512367248523272) (lf 99517413499043) (lf 99517413499043)) (lf 990904631520952460) (lf 7986798679) (lf 1035922479140667420))) (node (node (node (lf 4630585349) (lf 123156845821996) (lf 4630585349) (lf 4630585349)) (node (lf 16040468655) (lf 1130514568553513002) (lf 16040468655) (lf 16040468655)) (lf 9224371956933029609626) (lf 3195163)) (node (node (lf 3288473613) (lf 15704342586) (lf 3288473613) (lf 3288473613)) (node (lf 16711622837) (lf 7969786148149640167432) (lf 16711622837) (lf 16711622837)) (lf 131407143526599) (lf 3514795)) (node (node (lf 12416393365) (lf 125359358771296) (lf 12416393365) (lf 12416393365)) (node (lf 11953868503918561476612) (lf 972878685722574886) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 140203773485231) (lf 126450682773515)) (node (node (lf 11879637157) (lf 1130512367516958732) (lf 11879637157) (lf 11879637157)) (lf 13893198023) (lf 1121531563521802424) (lf 1144013269854748700))) (node (node (node (lf 581639) (lf 9372062976718496792620) (lf 581639) (lf 581639)) (node (lf 12953460911) (lf 16845832272) (lf 12953460911) (lf 12953460911)) (lf 105785658228184424664121374) (lf 3211569)) (node (node (lf 5570256915) (lf 1080990361923141690) (lf 5570256915) (lf 5570256915)) (node (lf 532533) (lf 6272559594774731063308) (lf 532533) (lf 532533)) (lf 2040049) (lf 3375473)) (node (node (lf 10403070090) (lf 139653681234026) (lf 10403070090) (lf 10403070090)) (node (lf 1035941177349128326) (lf 999903583229689918) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974947) (lf 1144034161180262490)) (node (node (lf 1515697) (lf 1130494776001740822) (lf 1515697) (lf 1515697)) (lf 6107619411) (lf 140204310257855) (lf 954868679756480540))) (node (node (node (lf 1269899) (lf 1035927976698921014) (lf 1269899) (lf 1269899)) (node (lf 12148170915) (lf 1130525565549002822) (lf 12148170915) (lf 12148170915)) (lf 123709958095064) (lf 3342663)) (node (node (lf 99516071190661) (lf 116561923440716) (lf 99516071190661) (lf 99516071190661)) (node (lf 96114251522628260181950494) (lf 882806691430170636) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 9224444023324234498218) (lf 3539321)) (node (node (lf 12886147216) (lf 9371999951612480929882) (lf 12886147216) (lf 12886147216)) (node (lf 129207314768067) (lf 972885277557784644) (lf 129207314768067) (lf 129207314768067)) (lf 1859795) (lf 10201251864)) (node (node (lf 1417261) (lf 1130511268944838682) (lf 1417261) (lf 1417261)) (lf 52232775721031) (lf 3449251) (lf 119852807929884))))) (node (node (node (node (node (lf 548869) (lf 1144039658134208540) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 1130525562596212762) (lf 24741897609229) (lf 24741897609229)) (lf 53332287348821) (lf 3178761)) (node (node (lf 80999653353768227677749252) (lf 8633941017687197483062) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1098979476296319124) (lf 138003608223824) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 15772459235) (lf 3342667)) (node (node (lf 954862087250813060) (lf 128656551526476) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 139650863194294) (lf 1071957875780075532) (lf 139650863194294) (lf 139650863194294)) (lf 15906726093) (lf 3383707)) (node (node (lf 1335331) (lf 9372063008604333998182) (lf 1335331) (lf 1335331)) (lf 8634058124478159274122) (lf 2007269) (lf 131951596797976))) (node (node (node (lf 1597575) (lf 1008900880973905964) (lf 1597575) (lf 1597575)) (node (lf 4228259887) (lf 1130512369261789222) (lf 4228259887) (lf 4228259887)) (lf 1794139) (lf 3178773)) (node (node (lf 1187975) (lf 12885426234) (lf 1187975) (lf 1187975)) (node (lf 106115288719541) (lf 6494001586253917896712) (lf 106115288719541) (lf 106115288719541)) (lf 65428391780391) (lf 3359067)) (node (node (lf 48929945329673) (lf 15435874390) (lf 48929945329673) (lf 48929945329673)) (node (lf 13356277955) (lf 972878684648833046) (lf 13356277955) (lf 13356277955)) (lf 110621361578709332567638062) (lf 100064886734902)) (node (node (lf 15369412773) (lf 1130534357481406472) (lf 15369412773) (lf 15369412773)) (lf 1695823) (lf 16712130743) (lf 864790088797028380))) (node (node (node (lf 10000343173) (lf 139649520484396) (lf 10000343173) (lf 10000343173)) (node (lf 16040452263) (lf 1130507971886301232) (lf 16040452263) (lf 16040452263)) (lf 14832853197) (lf 3162407)) (node (node (lf 9731940489) (lf 1035940071326974010) (lf 9731940489) (lf 9731940489)) (node (lf 9150449853405433594008) (lf 101164197216264) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 131407143297191) (lf 3506533)) (node (node (lf 7969822186296669536392) (lf 139653010145376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1026937276964839618) (lf 999900283755282474) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 9372026984762365821102) (lf 139647305891898)) (node (node (lf 1450151) (lf 1130494775867523092) (lf 1450151) (lf 1450151)) (lf 16040845519) (lf 2056413) (lf 1026920777309929500))) (node (node (node (lf 1122313) (lf 112162266251316) (lf 1122313) (lf 1122313)) (node (lf 16174686381) (lf 1130512370872401982) (lf 16174686381) (lf 16174686381)) (lf 123160269373646) (lf 3522871)) (node (node (lf 10403111059) (lf 112163071557696) (lf 10403111059) (lf 10403111059)) (node (lf 368669) (lf 7305577262904345001996) (lf 368669) (lf 368669)) (lf 1630363545429098570) (lf 3391859)) (node (node (lf 1946378261) (lf 1053962166686400598) (lf 1946378261) (lf 1946378261)) (node (lf 50032947060803) (lf 1071964475802632260) (lf 50032947060803) (lf 50032947060803)) (lf 2023669) (lf 1144042957273284714)) (node (node (lf 58827831877675) (lf 1130512368188047382) (lf 58827831877675) (lf 58827831877675)) (lf 1531272257522516036) (lf 9408965512754617893054) (lf 15033171996)))) (node (node (node (node (lf 548875) (lf 1144042956669141020) (lf 548875) (lf 548875)) (node (lf 97318390292621) (lf 1130500274499485732) (lf 97318390292621) (lf 97318390292621)) (lf 53332287348761) (lf 3178765)) (node (node (lf 112711552835717) (lf 12214517814) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307581975) (lf 5460866824533992112136) (lf 34638307581975) (lf 34638307581975)) (lf 15772442819) (lf 3244369)) (node (node (lf 84022336846697872777953286) (lf 14227783764) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1581121) (lf 101165002522644) (lf 1581121) (lf 1581121)) (lf 15906676941) (lf 1105931)) (node (node (lf 11476967587) (lf 1130488177992351752) (lf 11476967587) (lf 11476967587)) (lf 42336231399437) (lf 8523817079) (lf 819749693805658140))) (node (node (node (lf 1597587) (lf 1144008871808286764) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 1130525563401519142) (lf 7449468971) (lf 7449468971)) (lf 1558297154224275482) (lf 3227927)) (node (node (lf 1695883) (lf 13690830906) (lf 1695883) (lf 1695883)) (node (lf 136902151184567) (lf 747672310303211528) (lf 136902151184567) (lf 136902151184567)) (lf 15504007367) (lf 3490139)) (node (node (lf 119307280507029) (lf 17046683734) (lf 119307280507029) (lf 119307280507029)) (node (lf 14161600707) (lf 1071957876719599642) (lf 14161600707) (lf 14161600707)) (lf 132507192090831) (lf 1053942377691824182)) (node (node (lf 10847144907794593103878) (lf 1130488178260787212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 7449747535) (lf 2039929) (lf 98961818288156))) (node (node (node (lf 13221601413) (lf 9371927868729675431980) (lf 13221601413) (lf 13221601413)) (node (lf 62125695672337) (lf 1130522265537675312) (lf 62125695672337) (lf 62125695672337)) (lf 1008927827197329612) (lf 3309863)) (node (node (lf 11879456905) (lf 139646433148986) (lf 11879456905) (lf 11879456905)) (node (lf 3959775259) (lf 7969876220142187741192) (lf 3959775259) (lf 3959775259)) (lf 1892581) (lf 3441003)) (node (node (lf 50029859659795) (lf 139653278580836) (lf 50029859659795) (lf 50029859659795)) (node (lf 1630279) (lf 101166881570864) (lf 1630279) (lf 1630279)) (lf 62129856716849) (lf 14228217940)) (node (node (lf 12416589989) (lf 1130512368053829652) (lf 12416589989) (lf 12416589989)) (lf 12396644407632502292496) (lf 2089087) (lf 116553870163996))) (node (node (node (lf 1188963496839159814) (lf 123157382692916) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12953460881) (lf 1130534361105285182) (lf 12953460881) (lf 12953460881)) (lf 139652943790286) (lf 3547567)) (node (node (lf 14161240211) (lf 125357211287616) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956091) (lf 8191020978444014092300) (lf 69823350956091) (lf 69823350956091)) (lf 131407546245291) (lf 3252619)) (node (node (lf 4228112407) (lf 1144046255204073558) (lf 4228112407) (lf 4228112407)) (node (lf 99740291179273090748661770) (lf 111063023091786) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2056439) (lf 94568200896536)) (node (node (lf 90068884532267570048622602) (lf 1130534358420930582) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 121510599237829) (lf 3219847) (lf 16107044892)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100067101294636) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 792728653582860428) (lf 1130514568150859812) (lf 792728653582860428) (lf 792728653582860428)) (lf 66526426865689) (lf 3293453)) (node (node (lf 918828891648401546) (lf 136351656640566) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015777091735) (lf 7969624018563054534664) (lf 105015777091735) (lf 105015777091735)) (lf 195719848542276) (lf 3391829)) (node (node (lf 83573018345606) (lf 126458065109076) (lf 83573018345606) (lf 83573018345606)) (node (lf 12953575601) (lf 7010456384819777716246) (lf 12953575601) (lf 12953575601)) (lf 1957999) (lf 1138716)) (node (node (lf 1351717) (lf 1130500272620437512) (lf 1351717) (lf 1351717)) (lf 130305886871749) (lf 8523800679) (lf 954857684640038940))) (node (node (node (lf 872488965) (lf 116559775957036) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 1130507971483648042) (lf 11879702699) (lf 11879702699)) (lf 122610245001371) (lf 3490073)) (node (node (lf 927837190414745734) (lf 15033172026) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 106115288703129) (lf 7231916385199915925512) (lf 106115288703129) (lf 106115288703129)) (lf 16040911015) (lf 3408225)) (node (node (lf 101715094462601) (lf 128657491050586) (lf 101715094462601) (lf 101715094462601)) (node (lf 8338874188302428700867) (lf 828755801064947750) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407411994831) (lf 119855827861562)) (node (node (lf 15503581351) (lf 1130500272888872972) (lf 15503581351) (lf 15503581351)) (lf 6375989319) (lf 25233924184) (lf 1035926877187244060))) (node (node (node (lf 73735) (lf 8855491092258906521644) (lf 73735) (lf 73735)) (node (lf 91882494649641645491191824) (lf 138001998348358) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 69825498701911) (lf 3244331)) (node (node (lf 1812111379) (lf 1080983764853276730) (lf 1812111379) (lf 1812111379)) (node (lf 483381) (lf 5682263784414951669772) (lf 483381) (lf 483381)) (lf 16712081637) (lf 3285391)) (node (node (lf 85232590831888008332066826) (lf 139653412798566) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736550504854511622) (lf 882809992917844030) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16175194289) (lf 1053962166686400519)) (node (node (lf 1515685) (lf 1130534358286712852) (lf 1515685) (lf 1515685)) (lf 1728595) (lf 1720444884563509310) (lf 131948912001052))) (node (node (node (lf 352267) (lf 918834384642457654) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 1130534361507938372) (lf 3959857203) (lf 3959857203)) (lf 193520556818520) (lf 3227975)) (node (node (lf 83417800140907063963435012) (lf 9371927879724791709760) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823216705567) (lf 828753600296828940) (lf 69823216705567) (lf 69823216705567)) (lf 131407411765419) (lf 3449251)) (node (node (lf 15100747921) (lf 9371981937213971415130) (lf 15100747921) (lf 15100747921)) (node (lf 129207314784459) (lf 999917876880851032) (lf 129207314784459) (lf 129207314784459)) (lf 2056419) (lf 981868287690752024)) (node (node (lf 1053937981860438154) (lf 1130500273828397082) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 9003002018649834406084) (lf 3285391) (lf 1008922871206674460)))) (node (node (node (node (lf 1597573) (lf 918828887084318764) (lf 1597573) (lf 1597573)) (node (lf 1062946280693858444) (lf 1130496976098770982) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 136354476007636) (lf 3244303)) (node (node (lf 253959) (lf 981884780365398070) (lf 253959) (lf 253959)) (node (lf 9076653869361651925158) (lf 7305586267904576503816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9003074083391570215076) (lf 3539285)) (node (node (lf 1253401) (lf 139652204838996) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 828755799991205910) (lf 4765294659) (lf 4765294659)) (lf 69826438324327) (lf 94567328596012)) (node (node (lf 125906229436579) (lf 1130514566271811592) (lf 125906229436579) (lf 125906229436579)) (lf 1062962225558880396) (lf 7986798647) (lf 1053936877918584860))) (node (node (node (lf 1409392645) (lf 125355869110316) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 138000118448170) (lf 11745452199) (lf 11745452199)) (lf 9224362949183415074970) (lf 3244315)) (node (node (lf 5435957261) (lf 16107044922) (lf 5435957261) (lf 5435957261)) (node (lf 136901614280857) (lf 8781442887394336833544) (lf 136901614280857) (lf 136901614280857)) (lf 131407143526567) (lf 3375461)) (node (node (lf 14563877013) (lf 126458870415456) (lf 14563877013) (lf 14563877013)) (node (lf 117111747289283) (lf 1071957877524906022) (lf 117111747289283) (lf 117111747289283)) (lf 140203773452495) (lf 128649974464519)) (node (node (lf 12416508069) (lf 1130514566540247052) (lf 12416508069) (lf 12416508069)) (lf 14966972619) (lf 2089211) (lf 12214255644))) (node (node (node (lf 1122439) (lf 100067638165556) (lf 1122439) (lf 1122439)) (node (lf 16174686383) (lf 138003206307928) (lf 16174686383) (lf 16174686383)) (lf 105785658223678075989245982) (lf 3244337)) (node (node (lf 10134659219) (lf 1144040757645852730) (lf 10134659219) (lf 10134659219)) (node (lf 532525) (lf 6493920523659648335884) (lf 532525) (lf 532525)) (lf 136355549855972) (lf 3408241)) (node (node (lf 14631002250) (lf 139654083887216) (lf 14631002250) (lf 14631002250)) (node (lf 126457193447558) (lf 1071961177267748926) (lf 126457193447558) (lf 126457193447558)) (lf 974931) (lf 1144034161448697946)) (node (node (lf 1450121) (lf 1130496975025029142) (lf 1450121) (lf 1450121)) (lf 14698586323) (lf 140203773386943) (lf 13690830876))) (node (node (node (lf 1400971) (lf 1053942375476838454) (lf 1400971) (lf 1400971)) (node (lf 12148170899) (lf 1130534361642156102) (lf 12148170899) (lf 12148170899)) (lf 1859683) (lf 3162443)) (node (node (lf 117110136316053) (lf 13690912844) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115691372719) (lf 909828289194442764) (lf 106115691372719) (lf 106115691372719)) (lf 9224435015574619766954) (lf 3187075)) (node (node (lf 15033630864) (lf 9372026973210245202010) (lf 15033630864) (lf 15033630864)) (lf 8043708269824413548682) (lf 1859763) (lf 123155503644696)) (node (node (lf 26941055131685) (lf 1130512368456482842) (lf 26941055131685) (lf 26941055131685)) (lf 48934106488855) (lf 3482023) (lf 125351037157404))))))
set_option maxRecDepth 524288 in
private def p26004 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f1453e4c73942230fc6118c4c98e3034c06c8bfb13e931be4ff8bc5140131b60348003021d318606283af18c1095e12b80a298d71c0432e4c6598ca028a634c62f18cf1bbc30f4c658c42318e25c810e942307045084c618146153c12bc62304ae317e2fc866098bb316c503817113b1316e0b4816d13d931660038354801308a42e185c104a2304c32d800900b201742f589df13ce194c5e281ed18af138c4f44c5580ea01dc4fa4c53818a03044d04a11848a01ec624806304d216fc184830d061e0a5414d80c9016e306c5088a3513c629144fc822f02d201d41d380591826031452e4c5193ee05a44f04a11948a31445084c0980f63022628c1ff146918b637f862c981b01a40518c0d0c0d313e2008112989b072c51a46418dae1902624c5c1032207ea621c5bf06260a541834771851a0c3c623426984d2302c529426984d21dc42e2824d043209045c38a6297ff089402d85bf0146304c30f830f0be60c1c325828d0359205660b830f051a0c1a3b9c7730c8d09a6134811f1886306c5048c4d051a31244d380570ee2084c52982111486088c40a85eb0c5a191c60b8a31053627bc5ff8c4b82d2043a40ac269023e313462187710426294c62489a70182015c1088a43044607f42df857b0ade181c32d80691896094401c830f13ae0c2409e8245054509a6134881502f931362df8815060d312e02b811f025601a401c89d6989307545314c4784a22f040d64c458dfe191a621c771181630fa620c7010c7930fe2e285c10436087c03f8241187509a63b885c50b8216fc05280a9061209a4064821b187b087c61dc18f03f530e61c485c30b8216fc5e2839914fe29dc544831f185a2a3461bc3bf08dd30d637f8672985b0eac02e816d0146186c30f85eb0be61a2c33b83cf08a60d4a615c63d183f1c0430e4c0b8b7e300e11d8bf5862e0c223b8c77114c52e3e6158622971715ec2b7806100c60a8c60147718ee22e1e2df885d862a0c223b8c0a9015a308c52187710476294c0ff8a1d04062714427c04d0121213631886d70c99211608780690c5a1dce37f86068ee316fc40a830717ea16fc2e18773109e20541848245060e307c6118a430af615bc17489ef054630b415982b10b3221343b885d517162e1a3b9c773102b0c5453147738b7e0c1c5fa8c231486302c2df8309048a0c1c2e08859105e307c422883f0af615bc4f782a3185a0acc15482b107ba217440a87730b262e1c13b8b8f0de2309638386e498471704610c07f1841302e612830f1846307c03b8c0b061e16fc186828d053628c402d818d045606b432385eb0cb60c5c52982510172018452980bd018227144d38c33808a30be098807098170884122823b1462294c02d8c0a984b3094611c5c30b7e308c5468c2f061230c605a846e985b30b45ffc0d301b22ffa617c9ef00b2307c1878c2f044208ec1208a53148601dc605cc0b151130be2df8c2e976b02045da4c23984610a460d8a08985f0c341568a62985b01642df830706120a341108245022628c4319818d185706b4614c5f90c9d308e22d85c3150a02046118a4310460b3c0af8a088d9b1c0c3664c278c9e028c2fc8622984b16fc5fa8306982b170c60a4c238b82308612081f6983f306c504816913de298c60ec5bf052e0c541834c1b8b86306603e815e813f028404f8c17831a06b260ac0e702c5304e1288c118146303e32d8c0d8dfe186a605c5c30b820314128865b0bd6186c05183a907563012604c04b0121301e2e185c1076e0ecc602ca7f178a2a12601c5bf01620c32600c5bf0dc302a418645ff8bfe1b82423c0c700e118162c786050ba9211626d884710892ffe5fd8a0897fb069c5e14bfb8b862fe603e8162908f0ba44234bf7878611ba423c5bf108e2e362c78b8c97eb0a5c5314bf38b1e16ca333c5bf04920c22301c6030ccd2fc60d5829097df0fa4300c69d0b6a180437d4be197c21816302870497db16442d84beb8b1e175a5f4c58b17d1181630286f10b692fa613d828697cf169c2c282af0b792f7e5ef847697cb163c2da4be388ee0f6435c869907d12f862cd85d68cc71c1c3314bdf8d2e1c0c35b4bdd821a0a4a5edc585058616f2374c6e90ac91a6637b869897b316fc2d185e28c6f180431b4bd78d2a1a9e38386a68bfb17f4332829297ab1a54350c7070d4109ce249858284c309cc13080b6892700b4017849297a716842078bd1821a100a5e7c24103e50dde283844706ee0e6a36ec5d30aa21c1438386dc979b1bd437b86b897970f641f34bc980fe063c12081f4978f112c0bf4b9b865a2e6a5e2c081077a0cb41c34bc38b160ad41424bc18c8e2efe37f865a977b16fc2e64bbb815605fa1adc06506b52ee602f80cd027601c225cc6d70c6112be1ae84af0972160a5dbc065077a0d6a5dac3bf070d2ece2d1846897630334098817c975f0f1c05b4bad88960e825d5c0cd00be050c0384ba981be04125d3c44b07492e9628985cc974716142d185bc974316fc2e088e2973f19cc37f868a833b03e40ce8032973b168c2d484de973702041de837e9733267c21489a4972f0194193835c972b06440f94b938de61b0638186c097230da42184b8f890615925c6c5b30baa2e2e3788b898e0e1c125c3c593082216d25c2c5950b692e0e1f083e300652e060c8823f03752dfe22983dd0859) (q (ReplayFast.packedGroup 6 0x305c1468307061e094c28e885912fa2e8410c81a308560b4c0cb8981185f1264612c565184a1afa600c2cf11a91c8642d8c55049e09a42fb82290012170c2e085bf143e27d402d84a914762f1442a8c01147a29041da816d0852028c30d861d0c3e17ac2f785f30cb61a043258721035a0a34183830f04b21d5e28e851912f91c862e085c3095228ec5e28a3d076a17142df801506e2146428f855b12fd093e42d82690bee08a400485c30b821c845e28855049e084450f8a4113ea28f41dd80791802016c42a8a410b7e05b43ab80a31826187c18785f3060e192c14681b09803018405c80c1017a265461989b48eaf2154520842902da01e402d81fd0eae028c05c80c1017a265464d89b48eaf07f403c805b0b7e187430f85ef0be618f4340864b036206bc1468011002a3004186815706da02b41c48085012e26d2108c5c100fe09040fb8211187e01840228c2e849f1c8442a885b04d217dc1148009049e1d842718c9513e61d5c5174c9580ee016c0c68725191707b432489838e0219523abc269001217dc390824f0ec2138c1da81e500ee08a42e285c30b8205b42148757109608640eb81d91306028c30f85f31446192c3924983818226623b0c07710aa17042e18bc510b601845008a29150605b40c683bb17fe02e406080bd133e30cc4df424f80ee21542e085c3178a216c11487610a9e093c4c18a0114522a0c0b6805b0e4a0eec6134c6798ce192a4c1c5c30b82138c543898300b6322c3ab4983876a2a1c03b89830be6192c3928a2a9307187c051816d14051d8642a885b0452260c1da84e30a4a1b542f9864b0ec228bc3b2c05b0e491d862e185c10eca134c3b08c9512e51d962e185c10eca25e464ac725191710a44f9498380ee21542e085c3178a216c1148a0114522a0c02d8725077605b432585f30c3e028c0628a8090ab0f0c42947218bee322c1008c8b001231f42b785770996216c13485f70452171439089f30e4a191c2f5865b0ab6280c062854f13051c862e28c8b03ca1c8410c8077001231f42b78577099609a42fb82290b8616fc2ad880b0a9e325c5158a7b031a1c941dc81d90c92314c2f78bff0caa05440f688518a3625da390c0090ade15dc26582690b8a156c2e085bf10a2215428d87209917002463e82690bee08a464a8211143e28ec4ca83b90182322c64989b4993f186c37f860e991732546454c9d809e0252108c5c100fe09040fb8211187d325603085c1192a01fc12081f703f630fc00e8c2f818e30ba64dc07b008a024264cc51b1019325e2e085bf11be146c46d480b8b8625d446e814d1015325613480090ade15dc26585f70b8a156c51f854f12a5324e01b8c5900da06bc30380150bd619cc1aa4c91876a0ee453c45fb8cfa028c2fd862498b3191c32785eb0bf2181c33d8c58991700241088c7d0ade15dc265885b04d2322c2fb4c8f8be6323630f80a2991717142ad8c88842301ec2e085bf048207dc1868211052e078a644cc530452170c62a89f5147628fc4ca83b90a9e25d446e8151190f028c30d861f0bd617cc303867718b331640364c8581460d5430f8c838dde19da640c21103ed31fe32786b30cf5260e2e0898311ba079c12a4c7d80b601745134c7980ee08a42e185c118f20ebc2a7898312ea23740f382550cb617ac30d864701461c940a889f298f3170c2df8a2b14f61c941dc864f0bf219ec1aa8323186e2a02639c1af183b061c0fd4857983a2982392c18d035d17de42b8725017217dc0308c33132e31460618a4c8bef1c9405c809b10ae09a40048a210466016c4f08c7f1466063460d8c5113ee06b406c864d0bee18c4087811f148a0c540be4c15864610041ac472590ae01ec0048a2104d231f463f8a33190202c405a8c150e4a31e260ac18d182a08cc02d85c30b82216c4fb8c83035e12842548a49178a31cc52580a309c618742f7868110a629442148371063a0d72641c85b13ee3054119805b0c9617cc30f80a302da214c5284c8180122884134885718fe28cc0c6807b18fa3054119805b0b8617042df857b0aee15bc184830d055a0a345c580c9054606b405b885b0c9627dc2f9861f014605b452883c3077e132c5248a4b0952138c46d815112e531fe03d85c10b7e15ec2b7824103ee0844184830d03f60ab400e802501920a8c61781e298fb170403a807713ee28cc5fd824118f700b40fd4c79982a08cc02d80a30c3e17cc3258c5118ef016c2e081ad182e061c519824103f531462df828d18a131ce2e185bf10b627dc0b6846f14a1215e42b85bf18a30c1c18a8a4490af00241348857149930562e185c1076a0ee45dcca4b178a2922508c0b70052045a4dcc0471771215e5108c3f184628cc0c6823300b60a340d6864b0be6187c4db8073017e0ebc051872510b627dc0b6885714a1216e03e8c1490af01cc1d786490bde1a0442983bf0786292c52484e3071a0c8c1b748538b8616fc237472598363142004c2690b7e09145088c3f18e60024184830d055a0a6c0dc8a451372080c2e2855b0e42153c4f581691836280a390c5c10b7e214c42d8856801309a46398a11187e308c12280630b7e2e1c184830d053606e452289b9061e170c2df820300120e9c1d783bb0e4202dc0bd846b150d1c862e085bf0e4a1c8c28f872090b7147c42d400980ee080c05e800898eb) (ReplayFast.packedGroup 6 0x15bc2e08ba11052098c4558c0b1962216c0ee82a10e7d197632e82d9194e32c60ee89f8995f0bc443f4cab837a0a7a653c5c10e8a057e2e1815e8cbb306c32e473f90fe0bc452a465d93f227dc16c85c10e8a07f465780a90cba27c40ff820b13ea26bc0fc801d0121197616c8cab13ee32bc2e0874503fa06fc0ea898f0182329c4f980b513f627dc11385c10e861cfc5d085bf13ea092c0c681f10cae195437787010c96197460b872505e2128412c854d0a8132be2e082d90e8a07f40fb89f503fe075c4f84cad8a9a150a655cc7118362e1c4fc4ca98b32115c2eb4ca7831e07e2652c5bf18e20c32651c18703f1058603e85c300722734070816098e3092460fc23b03452fae0648c088e0b1c1c3828bea973327d42718a008d0b2e644c7409d849a16fc0d18249061a308c60f8253049a068c124857b0ade16fc2e0828d05460c24187809d078a198625a854a813b216c62a869118fa198405c809d017a031451f8a0d015e0f041e38c53145627045018a87150229ec60b8045012a0c8c214864f07121acc342836c941b16fc2e08c628d23088c1128a1e8cc331f442d82510cbe1bbc32586610d22305c511469198fa287c0d6818903b22832330c2510cbe1bbc325860918fa31543308c17035a2654333c00500d9198612886610d661a4463e85bf0b8227cc51386670a9a151c1d383c7182605b451746679456170c2df83ab0ec20f540b68471145e0f1c2354253849a068c12485bf0b82199c187830d051a06e414d85430a9615341e283c703820734629825304b6197c37785f10c5e313c1118ca2989f01645208a3b18e205c46274ca380b209242df85c10a960f1c1e283c100ee30cc62e817117f629f44d28a1b1506034c0c5803b13b70c8c00b425398a6277c111825313ce197c4ed898d00ba1bbc01d860900d932862df82970619031e0638c9a983f307c64ac249170d318e2a584d30a8d30ce2df85c10a86152c2a683a704ad307e12681a28c9b03340be452398c6016c310864d0146148c0d947218146307c32a45eb8bd61c844da4c118b86170451e8bc514752ffe03f82410b8207dc0fd81fd030e2ffa4c4c30f04b125c6051896d98ce305a42ec6ef0c9517e64ef89c9132a17de090810e8be7030405e898a8bd7082c1018a0c8a431bbc30444a589c628a2183c059014631a408941a3801209a42e185c10b7e17dc11481a3094a17e451489dd12da02045e28059144e0ee4290885d143e01dc2f58307051a2e1c05a8387005e2fec4f9816901b2028c30f85f30c5e044c200846f145d17ae2fc8009094a28a413485f703460c54290c5c10b862f1451383b913ba01644b682290b7e15ec2b782a3060e084418782410a42287c03b80a30c3628ac2f5854f0cb609622fcc1a304d217dc11480090b86170402d8971042202b405a824113122f141c3802f063a2fec60889e713be0ee425487250c9e17e433d8354982331542e085c3178a016c1148a3514ae27e40c683b9095205a40d7864b0be6187c52e80c5014526264b884a514b121762df824110b926062e185c1102b2f1453d45ef831a016c2df81ed0ca619542f585ef0cb6192440a8250894b12944b8c5bf170e0c540548307056205f2253c1d70431129660d89f904d200240d18211048228d427184a7076a01e42fb82290b8a156c52e80c50a9e1292390c1ff1361129e00484a7144514860b48c1b13e5129e13480090bee068c2538a1f09c617142e0831503ae086450581ff10520b5441944a7848208462df857b0ade2e1c151830c8347002410881a2849f28a42548a788347093c42d82690bee08a400485c50b86170462a87210346128c2908a29178a31f451383b912da129c28c851f0ab625c24bdc7010c2125c62e185bf12fe23940f381510ec3304412a44a7801217dc4b682690ec2129a4b6c0c51455129e13480090b82170c5e28a27077231f42fb82290b8a25b412a865b0bd6129c4b8496d83fe282c0eb8a228ec3153c515452184d2002442d824f0346128c3908c550bee170c2e08521178a1d84431c1ff142e075c52c452184d212a40c6805b0bee08a42df88630a4207b432986550bd617bc32d8649182e0a34183830f04a6153c53d452184d212a429085190a3e17dc2e285c30b7e156c53d897f11ca03140a88bfe90c709a425485f7045217142df81ff142a07642ad8a7b18a60ebc2a784a50a3e079c47244a5831a016c2e185c10b7e25e447084a502a217ac051865b0c3e09642f9830f0c960c1c425c28d182d128e2e185c113e628042548bc513fd068e390885b049e17dc00482690b8a170c2e085bf09c6068c4f984a913fe2154503842b0ab625e44c4845b12d910ae2a78a02834709a4390824f0bee002417481a310b63154271897b145e215451384a318fa138c1da82290b8a17042df842b04020b3c253882911c617ac10c81a10a3a196c43182dd04a510ae2e285c30b8210ac0cb81ff0432212a4bdc5c50b8617042df842912fa14744b8c55b12f1129e30d865303da07bc0c581511416028c0ec80c11325068e134872110b6315412785f70402068a252c61b0ca6028c0a881f08857170c2e085bf12fa14744bc84dd09b225ec4b8849917d62e2435f42d394f6215454341a3894a129c0c6805b09c608a42e285c30b8216fc0f686530caa17ac2f7865b0c92))) (q (ReplayFast.packedGroup 6 0x1fc37a824303f6061c6838d0980fe170412181fb0062170c1e083869a0f015c2df85c114f22a0451483c501860eb4118854b1a0b12846134d0385a2054467fc3b7085201d42e385c30b8a170467e808107820e0c1c3838900620c7419483a519fe032468080b7048628fa67ec0570b8228f4540807f0dea090c0618cfc9a0301d4616c0c3185933fe2e08221044e02dc0fd80cb146533f60fd8a29031e08c450b8ceb814600ec6754cfb898e29ea67cca8d080227ba67bc9ef14de0364168815a99eb310c51a4c1d8ba23072312c6250145338616884e319c133ce4f6842913d117c637785f099af301c66b4c058b8617046024cf18b8617045338a6d178a10a45344cef982210a45204cd7946e08bc53746a9870e335c1948a6488bf31542e185bf08be23640ad80d90d51117e45282d113be29042e8840108bd33b60518ceb8c361bfc303806c99d30e241c14ce787120f3a672c1210221338e02b803500d9338617381ee99bf10044f44cdd82be2e645044cdb89c60dc2603c22d180d33660518cd78c361bfc303805719ab00f40364cd3870e28f2668cc6d07a9333e6218a60999b138c0f881ef00220b9c0aa44c78b7e17042634ccb845a0b44009801502b60dac0f84c8780ae321a664cbc51505331e20083069923324453f83b11509331630d80a2998730ac1138a36998306346134c6f8b8617041d983b718dd303e6078258997f12d45244cbd84ce07da65dccbb046608d45124cbb946208c45374c7598ea2a0a65cc2cd11b132de2548724996b12a41aa4cb389c62352613cc27035d30062718c0090b316fc2e08858995f32bc0d8484f83fe26ec4278a12995f2f0412c4ca78e061b9e3738564994b07745304b8b831a0b440fe81ea91ef170c2df8b8b05d60bc446c48858b8616fc44288f705e622a2633c05718cd3256290865e9917015c0374c6d88e211a2633c03b00d13186250854a9893290c39f8a1c9877015c6064c2b845a088c52344c7898e152a60ec4e31505301e11a8a42908b12dc2a5463380ae18cc359864f035a004400288448c67015c305863318d92efe1dd8c069743319c0d84b8b8b8616fc45082ef10f519663598658941f17045078a3300fe30ea47cc0df115522964528a088e7f063c39f48ab80c2045a452c2d11485221e336867c841f01ec2e0820f03ed21ce11e88598aae151a419c6b30c851dae64f80a28ed31874051474985a2028c61581548e8728cc1688a468e8301fc37a473f8b8201fc10681f88e5b0b440f5472380ee07aa10ec5c50b82087c10e823703f51bd62e086f48c3319b430c46178cb21acc30b421380f6032c109884e8deb064411f81fa8d5327b42e889ee827b04f418d4697979a11da32ec7030d51194e37b86f48bdf188c05144a793f6216c4f242ed90b627e20dac7030d2d057e32e873f02be06d2129ca5503c2266a0afc5ef02bd06d612985c113f606d4176830f110e32bc5d042ed8cba094c4fd81b5094e1cfc4fb82270b8a1c8c18d82ed13ea31543a1821913e607540c6898f03da03043298bbf04a10bb639f825313f606d4391831b056a0bb44fb865d0b7e170411f824313e6282402d87690e5a0b5c439472d844e170417982f70e5a318450147238b821c8a0dac2ed0e7e27dc12989fb044e19742bd856f051a06d44f9829f00b60ab43a08243141227dc11385bf0b821da418888f905ee280c3a48c608ed328244fb85c50b82280c2ad87678a9e23823a0c05b13ea31540c68c8b182d0bb6129873f0cba1d0417689f28e8327ec2f785bf0b8231243a18741105221641778833055a0c6a3a0c5c50e811d0e4fd85c5094e1d0610c81bf13f11c8e44388aa894f16fc2e088a510510bb632e873f0bde094c0d582ed061e0c6c15682c1094d17be2e285c100fe01ec10d8722894f1cfc4fb825313f6089c32e84a70bde191c37f865b04a2031450144a78e821cfc12989fb0cba16fc2e285c105e60a3c42c8767094d1d0639f825313f619742e285c110521d0443f828f094f276408a802d03f6129a176c9f30e7e27dc12989fb044e19742e285c105da2e8441487450e8622ac178887f0bde27e432582b10dde195c0f789f503f6063c10f874b819205f2176c25313e61cfc4fb89fb0cba15ec2b78887053e0ac417680b902f90bb6443828d00b6089c2df85c10e960bbc176876b0bde193c32386b30dfe188c32d82550a9a2e2c3b480a2971716fc2e083a70a8e28241d78a028bdf016c2e085ee8e97016c2e0874b04a2197c377864b0bdf305c0d68c1d13e9094e2df8c7106121cfc32e8ca513ee094c4f9822500b6027461f807b034631c42df85c1061e32545c580c9061a02dc14683c11402280c03c80c50bde09444fa865f03f61bbc0c3864b0359094e04e8c3f00f631c46248252994b31c42bd856f0b8201f442d8ca517f62e1c01682a303f6094c5224819862627e239fc65d18161cfc2bd856f194e27ec40c8263110e07746594819994e27ec39f857b0ade16fc2e0885905de0bcc4198819055a32ce0e3829e914b21641798818910f16fc2e0888705d60bcc47c48878b7e170445282ef110d329e0ee885b0e7e15ec2b785bf0b820a84653826310b232cc40c4ca78af615bc150873f0b7e1704653888711f232ce1798a54994f15ec2b782a10e7e16fc2e08a5505de0bac452473f8af6) (q (ReplayFast.packedGroup 6 0x2036408880f0a32203261cc9b3137a1d1e2548c868cd31744010856f0b82170c0a98bc50aee132c2df8cef143e12a416688de8737020403a85c30b82290c0fb81fb03fa00c40c78385143a0e2461c803b0116271217ec13302f90bee18c8a5882a700842148bbf02da01d402b8a810186054c11080a30c421b5c33482fb147a0bf46388a6885fb02c42148a81150a16fc2e282d10ba20bf411c8d1285fb10a417e8a8485f72a0454285bf0b8a090411b8a690ab6292c2e8854f059a23920a9c4291502030c0108a85177e05b403a805702a60e6c51e822f0146187430f86210e021bbc36b86550c9619a417d80630e8e29a468acc0b00111d1e5408a850b7e171416885d10e8e02dc0688d138ab6292c5cfc54f11c90bee11785bf14520bec534830d051a29d217dca29031a08bc0b6807505a217440f582df05f50e6e02b85c100fe1bd40fd8a29004a00c40c38233184e12841ae824e82a710a454080c300422a145df816d00ea015c2df80b307920d3c0a98a3d045e028c30f86210dde1b5c3258669073633c4186828d14ea28a414a8a5894eb015c60b439b88522a1454085c505a2174417e839b038e156a1cdc5bf11ca153c0e38a4a85fb0b440b6822f0ba20bf4146842914520a3c6798a590266046a0a9c0b3015e00842148a85177e05b403a80570b7e170437a81fb145200b40c3818f0466285c051803b0c36187c37f86ef0c0e192c03481ad023e0a3408a830d19e60a3c53440218b8617040a9802101022f141e08383070e29f41c4831d065229d401e8a8700ea015c06183ab073608841248a6d02d633b21cdc3ab018616fc2e085470a96153425083d1173e053a010c153150601d402b85bf0b822a1c06183a9004202d4110823d048e09241218a51145e29b4520818d02d60e6a687c5410a9a08043b0402180422832686c2591782305a66cc3a900ae0c8c1aa414f80ae0d52010c15315062a1c05780ab078a29f41918cd914da053c52080211a1a316a64ecc170c8e3164616c6ff0942196c6168542804316fc184815315060c8c1d480c3004201d402b85c11a1e0d5425085430a9a32741118a511a230c4c5304c9d8752028c30d861d0dfe1c0434586551939343e54183a9018601d402b86770dde187c051822312e3302c528414f8b7e0c341468309150e030c03a80570b821bd40fd8a2f030e063c50d803b00da181c37f85e9002e053c4b84cd982a60f1453e8323015602bc1d480c3004201d402b85bf0b8205ac4ed8a41045a028c30d861d0c3e1bfc38086ef0d16195433b83550942150c2a68c9d87a20e241b4838b071a07bc53a89c3170f07f464e49db80ae170437a81fb145e063c1188ceb1435098610081ea82a7054c1248221016a02b421485c30b8209846788a6914d60e0c1c38389063a3402130c153048e08f411080b5015a10a40b6807500ae170c2df85c104c2276c5e28383070e0e2418e8329170e12842a0854d1a1e293453d8a7301820edc66c4d0f82da01d402b80c3075a341e051861b0dfe340e34583d0970f05b403a8b87149a29ec06083b7190d2e1e0b6807500ae030c1d68d011982289a4edc0570b7e17045408a4b1452030c1d6818d0737028c613861b09421bfc2a0865b0a9a080412a426182a6090c058842902da276a0a9ca0d02a60984214816d00ea16fc1d383c5078229e45348d0715020c3467980c3051a036420083070446302c5254261885205b403a85c30b7e17041cd85470a962e1c04083831a120e1c1c48a3f146e3044013831d061209846808a33096e1a425c3c5bf0b8229a45408a3d0612030c1d6807f0dea07dc514826b17fe292a1cdc0750b7e170405783a7078229a45408a3d0612030c37a81f714522ffc1318a4a82a7340c0a9822d1a1e10a40b6802100ea015c2df85c119e62a0406c80c3075a028c30d861d0c3e1bfc38086ef0c0e1a2c31e86550cee192c0aa839b0a8e152c2a684a11a2229e42638a29051e06340d9439b9502030c05780ab0cce0e6c0f54153885205b403a85c30b82054c5c380810782009c1c34d0f80c200845c3822d1a0610a40b6807500ae16fc2e08a8101860eb4051861b0c3e1bfc377868b0cee192c68785470a9615342508d1114f2131c3928a289a230eb4061805707aa114c1ab4d0f80ea10a454080c302da015c1d680a30c3a1c0432a863d0c361bfc345860700c202bc055866703d60e6c0aa80d3000633fe0358cd3823e045a333c0570ccd0e6e2e385c503fa334c0488097009e0e6a669ca81075a171c2df85c5074226fc04288cb08aa0f3a5c3c42902da01d40a98d0913b733fc608415395020eb467e402182a2054c0108b870492276c5364b8793b629b45c38a60985b153412c4021804201d42e185c119a602041e08383070e0e2418e8d0f044209245358c2d19e1343e6698d0387822832669c021085229a41248b8714b1008621485c30b820b4468180250042009c05880b303f6334a686cca114c125c6543807507523434520822b12e1343654383a900ea170403f81f717fe098c52849db80ea17041688a4100fe1bd41218d0903f628bc5418187031e08c450d803b150e015c2df85c101860ea461380a3094218742a58701078a17b44ed8a7c9a0f29a41248d06971f2e3c0514d0b819202da683cca114b1340e214815100ea17041688d0319de) (ReplayFast.packedGroup 6 0x15c2e08a27147601fc1218c728497170c2df83c708dd023606c828f060d00862e185c1004202341258bc514fa097c46f839b14da19a442b8c5a8cd32a34334822f077201d402b818d11cb12a4613439b91be01d40b582d1151a08bc2e085c3178a29f41dc839b14a2321c543873b8b7e17142e0854f0ab6239428f88e0873717042e18bc5151a29f41dc822f00ae028c30d86ff0c0e187c37786770c96071c546822f14fa0ee402b85770ade28bc265818d095206cc39d8355051a0a3c00389ed00d6047c08d425f8042023454685c10b86092c5e28a7d0772020403a8a410dea28bc11984a90736097c536816b12e10e6e0468a4101820e6c11b8a5092e317042e18bc5190e29f2125c08d0496237e0608ca514a1233e26583678952236a107c237041d092e0468a8304960d9c5364669945e333c0044367804202340d185bf04763444184425f80ae16fc2e0807f0dea09046118a2f03f60c3418481fd0466061c146830f035a191c37f865b04a225c2125c021011a2a341da807500ae05ac11a80a30c3a1c0431e865504961d0452084e305a233840f8801102a9092e010808d151a0ed403a816b00ae08d4051861d0e021954517824b1482138c168818d03e1092e0468021151a0ed403a816b00ae08d4051824b14a2097c2a78a8684bf08d4051861b0dfe196c1888258849701fc30e87010bda186c37f860f011a01d402b85c1046e083c0fb81fb138607f40c3803702a7203c04383670297052c00b408d8042054c046824b04be19a40618d1514d519a6046802102a6092c12f8a39045e2efc0b6807500ae028c30d861f0c461bfc37786b30d1619dc36c88df0012291c6788a6b0a4f19a42a788cf0a4d237e0108bbf00ea05b404681530496097c51c822f00ae028c30f86ef0cee186c37f868b04720b3c46f85c10b862f142df8c8f11c63404467c08100ae170c2e0880d0a32233a406c08100ae170c2e0880c91bf29ac6218a5c919f0f541e8845307120d4c18e838484bf05b403a82d104be030406181c71499097e1168bbf00ae028c30d861f0dfe1bbc3458677038e097c2e888cf03962972467c5bf0b82238c2e18bc501022efc02b85c50ab6239428c854f149220360a78357063a114c404cce70709097e0e58a62849702340a98021101a092c12f80c1018629ac11d8a4c84bf00840a9808d101a092c04085c30b8202d41c3831d04422efc0b6807500ae028c30f86ef0cee307c0108a3900ae33c465a8a248497170c2e08bc503ca0ba4168824b0ade15dc26585bf0b8220242e888df11c6146412f88e4901b20344678cb78182030c5358c0b1499233e0468021101a17042e18153178a233c66a8bbf00ea05b451c822f00ae028c30f86ef0c9632dc0d18a2499ab068c53348cf80422efc03a816d011a203451c822f00ae028c30f86ef0c9619dc30d86ff0d1615bc2e085c302a62f142bb84cb0b7e233c64782cf11be3354680cc0b14cd33562548c0b1449323e2e085c3178a16fc3348c5194ce0c241898a56919f233c53d4c398b7e202e512880b061129be146830c919f08bc02b85bf145629ac0c684a9061a0a340d9480d804215bc2e085c302a62f142bb84cb011a05b403a85bf05a208b440685d111be233c0618a6e919f17442df85c111c615bc2e18bc50aee132c46f851911ca17142ad8bbf00ae028c30d86ff0d16233a1d2c32901960e92467c5d10b7e17042b785c3178a15dc26588df177e30e425488cf145530e60ee8a56919f16fc2e088e30a32233c1ea480d901a030c544480d9462063411685c10b8602045df80570146186c30e86ff0e02181c32a81eb1012294c5cf8203065227141cc83848cd3015c334480983ba298a334c0810b86170422d845506a60f3c18e838907090236010808d0cd21d0468a8a368cd300840468a39177e05b403a866910120884120823719e2289452384a90182321a404c6690042023451c81530b7e0e6c4048cbb045208cc1848a2110170c4c51148098b86170404081fb00620e141c481f703fa15bc5e2857709962efc0b6807500ae1714051861b0dfe183c345880f1872083c2ad880d08aa202440583d314df28ac2548a7a9013170428d851d192e05344044a3984d229ba334c08d0b82170c0a98bc500422efc0b6807500ae290c50f8a37046628e41cd8c8f0cd128e60108a43143e08cc67781530102170c2e080b507060e1c1c4831d1a0228fa334c62f0b7e0c341468c4f13be328451a408d82a602040108bbf02da01d402b85c30b82023405a8221070e0ca43348741047228e4519803d018233b2334c08d016a0884334823719aa03046284cd5804215bc2e085c302a62f142bb84cb01020e1c1948bbf02da01d402b80a30c361bfc3038b9f0ba22032467c453119d20362df85c50b82156c406814d11c6237c28c88e4901b16fc2e0880c973f015c66a8a768cd300843348a42811b00841cd808d10231d0451f8a430ba216fc2e282cd038e156c5cf8a328737030405d80c3147e293410789c0811b00841748cbb0ade17042e18153178a15dc2658081177e05b403a80570b7e1714051861b0dfe183c1cd85d10cd207dc0fd81fd00620e141c4808d029a238c46f851911ca156c1078c39101f00dc045408d871207f402b80a30c361bfc307856f0aee132c2df85c50b82023461c820f0ab6)))) (q (q (ReplayFast.packedGroup 6 0x18f433b81ef029e155e25085570a8507be0b5802100ea004c191815b05a233f2010c1ef196e0082088c0a318d20442041c0570b7e17041248309061a151c2a5830f051a153425084b5197e32bc51340218042170c2df808308dd2376051861b0c3e1bfc37786070cee31b41a948cb85360c32464cc0b14d5231e2e185c10e7702041c3408383de00841e183c70106299c0d185bf016a07bc01083c318a2020e0f78021078e020c53581a30b7e02d40f7808314d60c241898a5c810707bc01083c714720efc2e285c101061cec2ad88c7001229a452384e30a9e0b3c47048c780420f1c2e2873b0ab607bc51c8083045e0efc1e183a700ea052402b85770ade16fc2e084cb118e138c40580a302a2218c471851d11c1231e02b8a4b049e31e2405c61f0dde19dc30d86ff0d16170c2df8cd9095226c4510473b83de00841df873b101629a46218a589017202c0f78021078e28e404184e30b8222f2405c2cf01051cee0f7802101060efc05a85bf0e76202c534830906262962405c021078e15bc1e18577099607bc51c80b50b7e170427188db0952202a39dc1ef00420f1c51c8083045e0efc1d380b500ea015c2df81510146187c37786770c9630e40c684a919b206cc5378a68810700841e381ef01061cec3a08009146d1cee01083c70b8a020c2ad81ef14720f0c1d381490aee15bc265814b02a6054443184a90e762882431cc9711b9054e0a98611845208cc510414b80ae019c5198a1f09523222041c1ef01061d0467a8a36810707bc01083c714720efc1e180b5015e15dc2b784cb0296218c0418611041e302c51b461183de302c4dd40838b8e1714041838d07421842431c5bf0b8228f41278a6903ee325c184826b11b918462df85c11192232c28f88c6829707bc01083a7016a01d42df8151029a218c308814b041e28dc18483131469052e0f78021078e28e41df83a7136a052c4d9486383de00841e38a39077e0e9c51e8a29029708cc0a54611806e0e3404486110e021a344b841ef804207bc0618863191d329614784e310fd323e22882d294e70f0c53d486383de02ec06189c100f60304526887305a202e42bb856f069e218c46785ed1512132c51584a91175233e0318239016d218e01083bf10c521ce4e0820f147d218e0f780c30176030401083c7183e2a0452689c1041e28fc16884e3038e0d3c2bb856f0b82233c515412d8102170c2e083bf070e0ca418e802f004e08b403a8057145629cc0c6803d00da181c37f85e90c8e005c60b80d701b20a344e989eb022a04b452e41ef8b8600842df8c3703dd199e04085c30b820e1c19480270706171411c80b701962e9a0f7c0210b8616fc0f783a708dd131e12384c68bdb16fc2e0887283df17b4116816b004201d402b85c30b7e028c30e87010c7a195433381ef10c62fdc53c48458b7e1704422485984722162643c0571a0902360b58075011932061e183c714fd30c617381ea8ccf17b4116807502d6015c051861d0e0218f432a81ef10c630c430d86ff0c0e0b4433381eb038e08045254c7380ae31b6003806c986307bc1a785ed045a01d40b580570146187438086550c7a218c514824f1981218e168822d02d601d466641ef804216fc2e0886303de2a141e38845848e2112431cc310bda08b403a816b00ae028c30e87010caa0b446368a291496063443181ea986317b4116807502d6015c051861b0dfe1a2c01085c30b7e1704639823903de2a141e3854708d61534540847107a907be2f6822d00ea05ac02b80a30c3a1c0432a861b0dfe1a2c30382d10042170c2df85c1186225c41c48369071a338c3a281ef08de07f405583c7012a2712639c0210b7e17046368a85078e21ca636c5ed045a01d40b580570146187438086550c361bfc34582d1004230c42e185bf12e20da40f8846f031a0f1c5184c318b8616fc2378c1f878e2a224b8c5c30b7e31b41e745ed804225c42f64a17875628fa4b8c5c30b7e30da2f6c0210496307c4b8823502d6008403a80570146186c37f868b0bda28563a085c30b7e071c51f8a331363153c66845ed92e208d40b580211892052c2f6802102d601d411a80570146170c2df8c3100fe170c2df85c103ee07ec0fe8187031e2fdc30d86ff0cb6191411a8a49142a00ec0cc82dd04a117b611a816b02a701d402b80a30b8616fc0a98c3100fe186c37f860700ae17040fd818f141600ec036415380fe015c2e185bf0b8212a423780b503f6061c613414b80fe01d402b80a30042170411b873f041e07dc0fd81fd030e052c42a8a790c3a1c042f6861b0dfe183c03a8057142a26f401d8152829701d402b80a30c3a1c042f6861b0dfe183c4d8803b11ca28a44d983230295239602b88e49363187438085ed0c361bfc307807500ae285c4d88323006e052e0a58086989308d403a816b00ae028c30f86ef0cee170c2df8a3d143e31245fb8a3a989312a466c8a3e92e300841258971183f21546484971948601fc37a82e9197605ac03a80570146186c37f860711bf01fc02b85c30b7e17040368037007611bc4e28a1d016a320242bc61f0dde192c30d86ff0c0e290c03f86f514620ba465d80570b82312411b818918ce07ec0d6811f004a00b4146828f022a27ba334c66914f20ea453d466987620eac5404661844e08c4510439b8b7e1704121866084bf) (q (ReplayFast.packedGroup 6 0xf5453083c1146a2954307c0210b8616fc47182d108ae23620f7c1c3004d066630f86ef0cee1874380863d19b2053c0f78a68804f302c01341039742028a079c22b182d009e0138a6b0042170c2df80f3074e11bc1d385c30b82040c5df8a8d07720ed4664875c82070e9c2f640f381e6009c42980210b8615dc2b785bf0b8202bc05a83c3078e0efc60f8a7314562a0426584a912e6234c4bb84e305de146c62488f512ea09ac0fb40f3804e28ac0b5807500ae009c07985ed1976028c01085c30b7e17040818bc51512066416888d5183a23620ccca8700ca00842e185bf0ba21d7c06880b7046e28fa081ccbb0042170c2bb856f0b7e1704265875d020612a43aa897311a625dc16885d10a3629045c589748207187438086550c7a05ac0108075138d03ce0b58027004201d402b85c30b7e170405780b5136232ec051861b0dfe183c3038645150e2a242e888d905a228fc439873f03f607dc01b8a19003a00b40c381fd18ce0664043811f050203cc08189d2938f215c168818d137b30c40ac49b1816a05ac013807500ae0f041e28a81145629ec19182310146187c377867706aa0d462df85c10aad009e0138351074e214a1a8c351144a009c2e185bf08de008403a83c3078e0efc5338a3914d212a41918cd90c3219d44b8c7010d010d461a883a707560ebc1d485ed18090d4601385c30b7e0d44237480981020e0a22fc05710110d460b58027004201d402b83c3078e0efc65d80a30c36187437f87010d161a041a88a27145228c419189c712e10d4603a816b00ae028c30e87010d02195430d86ff0c0e15bc1e385770786132c1df80b30042117c53c83510e8f31cc1b6445f80ea05ac02b80a30c3a1c0431e861b0dfe181c01085c308be0b440ad88d301a6000c06c84a900d6334c4f7445f80ea05ac02b80a30e8e215a013c02100ea015c2e185c1004e117c1d689b114da2894533816d00ca2f1453485ed197628e4051861d0e021a044de8618875b170c2e083ad075231d24d8c45f004e00842f68cbb13621d72537c0d1016d26c603a816b00ae26c405149bd863a0054682835c936317042e18bc50c3a1c04340863d0c361bfc303816b004201d402b85bf137a29bc16888d902b6000c035811f1362336c53b49b19362298a537c5c10b862f1430e87010d02008403a85bf10ae29bc53849b181a226c23aec5c30aee15bc2df85c114fa29fc26585d112ee23644be875d0a320b444bf8a3b171708dc13649dd80ae028c30d86ff0c0e01b40028c2684db170403f81f704da02da22fc027004201d402b85c30b820e9c22f8a6d14ce05b45e283c514d232ec51c80a30c3a1c0431e86810c32004c0ad82db02ad186666d836d146e0e3410789ba88bf0e9c013802100ea015c0b5845f1976028c4ee861894ef17445414a71950629041b6820f071a270a516c5d1197127762e085c3178a18743808681004216fc4de8a2d13ba29be2e8893a93bb05ac1d380b5015e008403a89dc945b18743808681074e02ac057802100ea30141b6838907160e3453b89c5009e024a4eec9db1506336c52049bd8c361bfc3038c7293630c640be4619816a02bc01085c30aee15bc2df85c114fa29fc26585d111b225f44bb82d10a3228ec65e897e88bf05ac1d380b5015e01d42e083c1078a29e451382310146186c30e86ff0e02183c31e86550d020d441b68007199628ec10781f7137a07f40454351846202ac057807507120e2c1c68a71137a083c0278a3b17160252013c02100ea015c2e185770ade16fc2e0834f075618642f68cbb0996009c5368a25147205b425480a312ee25cc30d861f0a361bfc377868b0cee0f5422b8808804f18642f68cbb0756008403a814900ae170c2bd856f0b8205ac051861d0c3e188438086ef0dae18f433b86b1101203441a88081070e009c01780b7046e117c08e811702660a7a1a8c61f0dde19dc30e87010d0215bc1a7857709960eac010807506a2053c4d8824f09520db44e3ccdb071a287c10789b2936300842e1885711c30b4445a43518b8616fc191835115062a14407c5d112ed20261a7835306ae0c7419188c7049e2a1230cc3ab069e008403a80570b8615dc2b785bf0b8218645368a2502da202451c8cbb099612a4051897712e6186c30f851b0dfe1bbc345867707aa115c1ab4809816a0eac010807500ae16fc2e083c114d20c8c404855719b1202633a86770e021bbc340861f06da028c1c6822b0cfb26ec1078a368c330eac1a7807500ae05ac30c8cbb0792028c30d861f0dfe1bbc303868b0cee203c470867d023e04ac03580070072053c4eb84a9138d19f605980af0b86170408b867d005e11c440448e180ea05ac02b80a30c421b5c358861d0e0218f405a80af004205242e0845f19f2276c0fd8401030e23944ee480f8c3e1bbc33b861b0dfe1a2c30380ab015e0eac02b85c30b820d4c18e8007070a01ac1c4811f079e11c40bf461982d602d405980af075601d402b85c10c322384051822d046228bc50f840107fa07ec4ee8a2d005a04d408b467d815602cc2bd856f0236061418c829e8c330f040b580b5015e0eac03a80570b82238c051822d046233f450f8323041e07dc1a989b303fa19f41c68619101d238e02b861d0c3e1c04377863d0cee07bc1a948e1878202d41d585bf0b82187430f87010dde) (ReplayFast.packedGroup 6 0x1c0437786070c7a19dc0a582cf04b7008403a805710ad07a62e185bf0b821d0c52988d511b2054e28d88d6829717142ad85c30b7e170451b8a331486153c4bf89790ba2147c5208cd9077e28f2009c117016a16fc1e380130c8a232c62d401387820f1c08b8741016a009c01080570b8616fc2e0814b06120c34187828d052a0a6c0a980130446096c4b381e91199004e013807500ae028c30f86ef0cee18bc009825b14c217a466f425b94a210044f04153869e290451e89df0646313c2008635110e0d4a0a5c3c1078e02ac05a80af004e01d402b85bf0b82052c61580a30c36066437f84a10c0e1a2c2a18ce30a9a0f541e8838902a62a0c1c680931385054e30f86ef0cee008402b85c30b7e183c534832311920d4a0a5c3c1078e045c3a080b5004e008403a80570b8616fc2e08a37148228cc11388e2822f0d3c01380210aee15bc2e281170ab6132c0a9814b02d628e41cc854f04b6291a1ccc5c30b7e17044bf89790a3e25d212dc057144223842548c588297009c08b81a3004e045c0a9814b03ca01d402b80a3069e15bc2bb84cb0b8a156c1cc825b145e289451883bf05a2202c12788628733079401381530042096c51289c71461096e03a805701461874380863d0c361bfc30380210292277403684a9000628e4452815a82a732ec30882688297171401385c1016a02bc0a48117029607dc0fd818f043e00c41a7807500ae028c30d86ff0c0e1a2c12d83990792054c46f43998b8617041c2838907320f442a78b9e82970d3c2b78577099617142ad814b1485096e5108a0f14a606244724117816a009c02b85bf0b820f1c08b80a102da19145178a5106120c34187828d02b232745204159816a02bc2e081fb03ee061c0fe8c46822f0f1c05a802700ea015c2df8159061a0a3408b8a2f14a20894051896d13b5045e013811703ca096c34886098456288212dc1170b7e02d40ac830d051a0c2418783c1004e01d402b80a30c3e1bbc33b864b04b617a453a8a288bd301d402b80a30c3e1bbc33b861d0e021a0430d86ff0d1600842df85c1064633641b884a10a8630cc2a681e707aa11c430c425b816a015c525832306a629142008ca113c1045e05a85bf02b20c2418783c1015e009c03a80570b82199c0fd81f7005a061c0c781fd13b6045c1128a29141600ec03686070c121bfc37786730cbe336412d812f894232b208bc0b50166009c03a80571496283c191803b00da181c37f86730bd20d4c00b840107fa035c4f08a4f139604bc08b49db8b8202d405785bf06120c3c33381f703fa015c051861f0dde192c60988e18b7e02d4186828d015e31dc510466780ae16fc2e08a33143e089405189dd185a186a0acc3c7016a02bc01080750b86056453689db11c105661e080b5015e009c03a80570b82199c0ac81fb031e28545128a47142608946754a15804e008403a80570b8616fc2e0866111c7028c30d819911c61bfc250868b0a8615341ea88c988ae24ea333c3c1015602d4057802700ea015c2df85c11856028c30d81990dfe128434585430a9a0f541e8860f071229a4523838d07161d844dd8b8714c9056605580b5004e01d402b85bf0b8228cc51b8a1f044e028c4ee861b09421bfc2a186070cb615340368255006e00e40fe89b518122722013c0270e8208e40ac83a703de232467d8bbf142a28e41da8666942b2efc0108c8f0ebd23260f783a707620edc333c5c30b7e2a1c540866708d507be1d385c30b7e0eac1d783a9075a301423584c70cce29e20acc1ef02b205ac46449c78b8616fc16885d111b126c61e28a7a82b3302c0ac46a9878e2a1a0acc1ef004e1d04010805700ea29ac0ac8a3e83df170c2df81ef0d52302c3aec46f0c891aa660581ef004e1aa43ae8845136229b442a8a6693631d0401085c30b7e2166237875f8b86170453e8a41151a2f141688cb315051d7601386a90e8200842e185c110b21d7c3ae485983de216401346a983de1aa4013874110a629b401085c311c3238452046a983de009c3a0802100ea015c2e185c11362335c051861d0e021a043af8a371472204453480810d511d7e0f7802704721d0403180210292170c2df80d1016e1ce43af85d1114926c60f780270472018c01085c70b8617144d880d1016e01ec04089bb074229a43a9c38d0ea526c6013823903de16fc2e0854b0942018c010807500ae170c06880b701021ce43af819905ea028a0f7cc0b03dd23d61e28a5690230c8c66d401386a6004c191811313d118662e185bf11b2234422b88cc83df18640f7816b0c8a0f0c53341ef8c32009c3a081ef0042170c2e088110ebb28dc5338a39178a300453447558b8616fc5164619804e18640b5875c8c33009c3a081ef19ae008403a805701461d5430e87010d0220445368a39077e29a419186189023009c3a081ef19ae01d402b80a30c3a1c0431e861b0dfe181c3aa802110220b4442bc15b000601b2408c7411482186c37f868b142a215a3aac1ef004e1d543aec1c314a91d5601085c311c2204401341ef804e1d04010807500ae0f1c1e2864503de299c51d815985a208b4051861d0e0218f432a815902b60044618464582d605b453641ef80ea015c32280a303de1d541168a548eab009c3a081ef146919160f783c1078e009c11c87410b7e170430d81990dfe128434585430a9a))) (q (q (ReplayFast.packedGroup 6 0x17142e08a3f0ab62a240cc84a10eae0e620ccc07f0146186c37f865b0b82040c613828d030e23dc0fc81fd04a101be00980dd004e0084037414b83f207f43b0406f8ade15dc1a784cb0b8616fc2e285c11456156c54484a900de25d20a4c16b14d5037606e8027185602c400980210b8615ec2b78a2b14d606340b582d1033207fc50c81d7053e0c6c47b88a881bb02c400985c1145628fc535823100fe090c0fd81f702d6061c0fe81988163004c0138a4c8027004c1d583af07520eb41258c04815b0b44147887a8107170c2e08bb88027009c04181a3004e1714041855b002600842e185bf015a02c40a5874104b6037406d885881bb020c0a5874119ae01d402b80210026009c2e2855b015a096c0b580a30c3a1c0431e861b0dfe181c0a480dc829702c42e185bf0eba020c65d80ad004e17142ad8013004201d402b85c1029628e4512825b0a9e0bac03f84a10ec2309c0fe8ca28297020c65d807500ae028c30d86ff0cb602b401385c50ab600842e185bf0296153c4bf88d703d30bbc12c414b829601fc0418cbb00ea015c051861b0dfe181c00980ad180a28c4036807500ae028c30e87010d02008401a8007000a00dc1b68199138a0e240fe80988297020c65d85c3015a02c42df846f029502c605680270b8a020c2ad8013004202c43a08cd704b605ac0f4425b8b86170451c8a67146e153c5e285e883d301d402b80a30c3a1c0431e861b0dfe181c3a080270b8a020c2ad8013004205240f483c30ebe1d5406e41e98b8629fc51d854f05a2235a058c0ad004e1714041855b0026008405883c30c8a17042e180210026020c01385c50ab602b40588bc5197602d4057807500ae07a451c8a690a9e25e43b084e303fa07dc51b41e98042004c04180270b8a156c05883c3016a02bc2e0814b03f607dc0c381fd033228c406d8a2e833301d402b80a30c3e1bbc3258021182606b414688f6829701d402b80a30c3a1c0431e861b0dfe181c01385c50106156c009802102921d7c06d80dd914a096a06dc5c30b7e153c2e8897e816315dc2b78a7f09960baa056c0270b8a020c2ad80130042170c2df85c1148e292452981e9178a292c058885314a21744056816b00ea015c11a80a30c461acc36c86210dae1ac430e87010d02186c37f86070042174422e852907961d1a058c02700fe1bd4510823502d6008403a80570b8616fc2e080b5078607ec52881870ba2309c056c97d0a3225fa041c0130b7e02b4124830d0106211414a88f48107009c05880db01061a44112839b144d036e2df8249061a0a3403a8057078e0f145138a7d044a05b45ff80a312da28ea058ca49078a0e6c26380830c1228ca056c013004e008403a8057016202b43a0884519860f1c1e2864514ce28ec05182d10c3a1c0431e865502b6004413040ad802602c42e185bf03321d7400980b1033201d402b85bf0b82036c5338a250736089451b818d190e152c2a080ad015215343b081fd0406213a06dc0130162145c010807500ae170c2df85c1044e028c30e87010c7a052c16888d511b2056c00880dd01b6097c46984850b2e12ac65386c884bf12d46438a26829701d402b80130162089c051861f0dde192c0cc814b0b7e1704121839b0a96128412f4199804201d402b85bf0b8202bc05a83c7078a19145138a670462028c30d861f0dfe1bbc32d864b033212842a1854d0ec209640fe88f703ee0a3460b8a3a8333289c02b872504bd02c628b8027004201d402b85c30b7e17045238a4902d62f141e2839b1496131c5198743144219840c688d511b2321c05184e511a618742cb8701095618f4364815b0e06037406d86e68027009c01085c30aee15bc2df85c50b820d3c058855b0026002413484cb05d60e6451084a900df21444b940138026170c2df875d016201bc3a08cd70042009c2e2855b03d2004c03a80570b861704051861b0c3a1bfc380868b0d02066451c8a370a9e20443ac83d119d229a20ccc0b100de1d0466b807500ae028c30e87010c7a186c37f868b0c0e008401385c50ab607a4009819905a2096a0ccc5c30b7e290c2a7897f07aa1744238846b148101be01385c50162156c009834f004201d402b85770ade32ec265806f014605ac51c82eb148d01be1a7856f0aee132c65d85c50ab6170c2df861b0c3e1bfc37786070cee192c22f846f03320bac67c806100dd0bae2a7839880df015c5188cf900da01bc002811f035a0a3408d4199869e15bc2bb84cb0b8616fc5238a2114a6294408bc5d1095225da058c0130042170c2df85c10a2e02c417482490a8e152c268893b171a24e2058c013108a170c2df875d0026009c03a80570b7e170408b8c2b0146186c30e861f0dfe1c0437786070c7a19dc325825b05a228944ee8c1700da01bc250828d000e047c2a583530162043408d89e4822f009c08b81990cc208945124199822e004c03a80570b7e1704051814b1a12090c6308198829701d402b80a30c3e1bbc325861d0e0218f430d86ff0cb6181c01085bf0b82287c51b89dd00da128400180050a82056c0d6854d05d6096208bc027148e28cc6848243049628545284013804e00842e185c50b82045c3a080130012156c0f4814b02d6191451c8a37077e153c2f4ca6909c625e20a5c021004e045c3a080130012335c03a80570146186c30e861f0dfe) (ReplayFast.packedGroup 6 0x8d400985bf1512280c5158a870952216c2e889eb080225aa133c56f0aee0d3c2658a4104d2099a11ac1c7002608d416981e9016632ec17a42d3816a02bc009815f190221541df82d309c629e217ac0c3074e02d405780570b8617041a8885b02c600b406980e103f6019c1b28bc51822289c4f389cf00ee0a3c0908c6480cf0e9c009815f00ae019c03b80a30c3e1bbc317826109c628a44f482f513a1098602b89ef13ae0bd45184067874e02d4057805700ce098450f89df00f20a3c0518c690bf10d4606183a7016a02bc009815f00ae170c2e089ff14122f145cc8a010e7e083c0fb807913e226bc0fe80a300760e3464f808a846b02cc60d823485eb0a3c2fb42ef802607a41a7856f0aee132c60380570b7e2a345208a2f13da275403b84a9031a0a3c0908523114509a652184a9143d099e2df8a43143e277c2e8828f114508d60e38013141208d41a780c3074e057c2e185770ade16fc26589f3095209a45cc83bf140e099c40742698026015c1078c93135d099e0098a0913e612a41a7856f0aee132c11a80c3074e015c2df81e90792281c2e887630146186c30f86ff0dde1a2c33b880c8167004c2e1823d004202cc4fd807d02c6008c5378013094e27ec2e1807d02c603844e6812102c2015c1d383c1078e0f145348a6d14ce0c8c1a840b3816617b20f7c5c70b86171403e807b010226bc1d08753140102ce0f780210026170c2df80af074e0f041e381e904d202cc50186a91502216c0b1807913d6034c2008969119a0bd4133426980260f1c0f483c5074e02bc010823d00ae0b4c03b822d0146186c37f860705dd02ce00983c703d20f041d380af03de008411e85c30b7e02cc1308a01150601dc116885b02c627a4069840112d22334133c2f3060d02ce134874100260f1c0f483a7016602bc010823d00ae170c133885b02c600b406980e106d6128466c812d0cf208b436b8a4113be2724318840119c90dae2bd856f0376070c150426784d21d0400983c703d20e9c05580af004208f42df85c113ea08b40a4812d07120e2c1c684a113fa26bc2a1804f04ce0252134c013078e07a41e083a7015e008411e85c306d628a41308a01150608c403b826886d7004c1e381e9074e02bc11e85c30b820e640b1802d03f60dac11683ad8462287a1b5c021047a16fc2e0836a8733004c1e381e9074e008411e85bf0b8227cc118836b8aae04b20f7c021047a004c2e181ef13f601f40b1802314de004c25389fb0b8601f40b180e1139a04840b0815f00ae0e9c1e083c7078a29a4536836b14cd096e03e8163004629ba0f7c0210bda004c1e381e9078a0f041d380af03de08b403b823d00ae170c051861b0c3e1bfc37786070c5e0bbc12d8a030d52216c0b189eb01a603842008ce513a50bbe00980570b8627fc42d816313ce03844e78039024201a212dc01300ae170c12d8a011506216c0b189e901a603842008ce513a109a642d816313d2034c1478cc683df08f400982ef04d21d0451f89f503de01f41cc80d1119d0e6600989f510b6277c2e1807d02c603844e481210072057c02b83c1078e0f141308a4105a60dae1b58351880201ac1a982eb986a181a12fc0130b8617044fd8a3700fa097a134c5ed05de08f400980af07820f1c1e2826905a609840f4823105d50bbe05d80c310e50bae03c83a7047a004c02b80a30c3e1bbc33b825b14061aa41a8885b182a27aa169c0130b8617044ff825f147509a600985c30b8227cc12f8a1e84c3004c2e185c1140228f412fcc7b02c5096e009815f06d205220f4c16f02e627b442d8a06829301e402b85bf0b8204b405184a10c36150c37f854d1a0504b602b80790bf63362013ca251472170c2bb856f0b82132c53384a912e5004e00980218186030452681dd14b9004e01380130042068a06ec0571a19008601080130b8216fc1d3824918c5004e0a480dd0042004c2e185c114d604b453d8bc515020ecc169412d80420e9c422801307620edc540812d150d056647b888481bb03740a441538b86170463a41498042004c2e185c115120ee41da8a7b178a2a0206ec02100de285c60883b304962902037c3a71a120e6c3344021804e008403781a28163015c0ac406f804202c400985bf04920c34037822301ba0a3403a8a2b053621144f589b10d5203640b48cc681bb02c403782230b7e0084124830d051a0c24187801300ea015c2e08c170c9e191c35986ff0c46196c051825902da1534354854680df008412480b1002616fc186828d06120c3c02b85c1147e01fc37a8c2303f628ac0fe8187044a311a010c01314d601bc06e8013004e008416885bf0b8623642e088d50b8a156c0a98a8880df01bc3a08013147d0376009814900ea015c058802700de1d0466180a30c3a1c0432a863d01ba29ac009802100ea170c168873902b6004406b81eb03fa080c0ff89d31382286442280510156024206ec741147d01be0098149016201d402b80dd1976028c30d861d0c3e1bfc38086ef0c0e196c31e864b00de096c5358021002632ec2e185c105a223544c081e9094a28c20f4c013029201d401082d102b6000c06985c30e6e16fc46c8057182e1c94034828d03d2047c08a8cf684b7004c53580131456004c0a4807500ae037465d80b1004e008412d41e98b86170428f851d03d2235212dc5c30b7e)) (q (ReplayFast.packedGroup 6 0xf1c1d380af01a2171c3408013026202845358a6706460db41c4838d1376011404a8bab04c611f40c240a1878e0282009c6550c7a10a400480131335028632a863d0852004e16880131379026e004899503b628d2041c083045a08ac5124083875a28da034c98f03b627e201ac1df133500862148a60802700440c6815b145210a45174009806a302c0108013001200d2010cc1b006a004c2df8245061a0a6c3a0802118ba019c17a4013806a170c2e080830102004c42d8163005e0e1c05a82108027020c04080690042026c05080350026170c2df85c113e627dc05989f504820c2418681fb061e0a3401880b1070d02ce034801313ee27cc04180350346008404d80a1006a16fc2e0824907820c241868547061e0a342a680dc8107020c034803501b6068a04fc6d70c55020e03480210136028401a801300ae16fc2e089f313ee020c03f8c23048207ec0fe8309061a061c3b8408380262804010809b014200d42df85c105ea27d41248309061a0c3c14680dd013e153432785470a861acc1e284a10cf6280c66c89fe809f0f1c2f64021806a0084027808300130524004404f804202042e185c1009e058c0178387016a02ca027c02100d200d400989f313ee089402781a28043306c0104083981600d2010c035004216fc122830d052a004c4fc4021804200d40418221025a216c108412d806a16fc1108309002627cc112881913ed036e01a885b04920842041c035010631c4059c85b042200d2041c069002627dc50089f301060ea450140838026280403c803500ae16fc0518bff0c3e0bd44fa86ef0492192c425830c80d300d4009857b0ade16fc11d8309061a0c4c17682a280cf0f1c4224035802600d460d89fa806b019c00985c30b7e00d403480630e8202cc0a4812d0b82170c5e2808106ca004c02b85bf0b8a052c602808313fe3044060816300ee00bc1c38385074e0efc1c480a314f6156c0a9861b0a9e036c2e886ff12de1a2c22983d28297058460d814a845f153c1e8414b8026015c2e185bf13ee276462a8a0901820ee4051861b0c3e188c37f86ef0d661a2c33b86d90296231c18e8353080211bc50341618026015c42d89f718aa282406083b90146186c30f86230dfe1bbc35986070d1619dc36c814b118e00bc19489fd007a33fa0a5c01314120ee44fb80c10b8a0efc501855b140e149c06d414987822112034c5c3006a004c2df8069025b30dc0f4406980ce19842e085c3006a2f140408365002601a404189ff144e030442d816301c20522034c067006a306c330804f06ca004c02b8a0913ee27cc25183b90182277462c800d035d013e2e085c3178a004c02b83c11a12231c017832917f627f44fb89ff18aa00f4060806d0c0e1bfc30d80a30756280a01ac04f02c2013c65d8067025a306c0098a0905ea27dc50089ff13e601e41da803510aa07a201ac0c100fe004c0af80570b82028c30d861f0dfe1bbc303865b0c9600d44ec828f020606b428c8187029500d6060807f0026170401a802d03f207f42158254806b019403f801300ae08bc633806913e200d401e818f00660c9c4fe422f80ca334a096c04f025a05863a08c1b05e904b602780671976306c1a7856f0aee132c64880130b7e171450489f7140227cc254812d0ab6280c431854f05ee2612096c4a900f2004c4fb80c100ae309c0c489f103ae27e2027c04f108a019c027812d183605820a4c9e70292273a0b0c6610026170c2df8a0113e611bc00989ff073627d40c6807913ee030402b85bf0b8207a45038c6f190e343a096cc1b0259052614781210c6504b6027801314022114033801313ee170c2df846f002627cc506824313ea06341d88079044e03040af80570b8616fc2e081e90146309c30d861f09421bfc37785410cb61a2c325854d04aa09640d68a0303ce0bc41e8836911b102ce6158cc31465013e0338c1b00260f1c0f48021078a0e9c05580b5015e015c2df85c113ee28045018a0713fe089c03c8149025a0c8c051838907160e34250861b0c3e27f44d785430dfe1bbc02780950a9a1a2c33b81fd07aa0d4c619847108e610041878a0513b2061409c89f880cf004c0af80570b861704059806713f6129c51c807d02c6058401780e1139a048411a8077045e138c5348387074e0efc0108a6d02e2303211ac06704be08dc51b40678166171c2e185c50b82019c11a87410472096c17a808107060e1c1d288ce846b019c00985c30b8208d41308081178a0e1c4ff802f02c5098611a80b300ce306c00985c113fe0bd4032807f046e07dc13280b6846b019c2e185bf08de15bc0598577069e132c65d80670026015c2e185bf0b8207a411a836501020e1c017831d17f6282450384a3077217441aa87630cee1bbc30f8021014508d61308c1b04690986059834f1922004c0f48cbb00ce057c02b85c30af615bc061835100fa216c0b1825b054a034c070823704ce0bbc03b80a30c3e1bbc33b862f08be09842008c5686a3030c1a78c91002628244f98a01095204b212dc5c304b50bd60098cdc80cf071c03342d380ee0c1a11ac0131405019e009823505ea07a405a80af0166170c2e08cbb05a6280c42d8163005a034c07081fb102a008403342f5816a02bc009815f0b86170460f83bf14062a040b184e3005a07ec51f42d38ade02cc2bb834f0996) (ReplayFast.packedGroup 6 0x303a026c00903c2265a020c0090b8226544d082d109c61d9a013c30f0012269c5298a89019a07541d480c501b6028405689c4804b002401280270042004c004804f0162013402089a503c22982020c3b50cc205ac2bd856f0852174404d8159054a04cc0f080750e96170c2df875b008217cc05480a3030a188423886d70d621172026c0130042009c02780cf00d2013451740698042009c0278429138e01a450f40cf8012265434289c7134902c652880b10852033c04d404f801215ec2b789a7151a10a40ac8bb10549009e009831b0042078402782ad004e04cc032811a81b7287405e820b0141033e03f80090b82265c066814103aa033c00e8045043a07e2067c00900e2265a034c0210026033c0268068819f00240268994818f07fc41240b18012265c0268a20814328c402d8c1280df016c0d7404180fe17142e08c3d03ed00860048021004b267c0f08a588043171400985c1008201fc12181f703f6063c10f80c9004a19840b5807500de02dc1e383c518fa028405881e10042026a058c2430b8201fc0fb81fd001216fc4c9868518a606640978760814300244cb8a510852078404d40418026010451e82d1014200244cf8045016202ce0a08a5881630334038c05f00e1028651e8a4b0b8a086c4df82031039020e31080a28083004c2e280410106287c16880a1018e08640ea8a228143288450f8a2b0b8e171410d83a113660e34101881e8107004c020824b009b016c330816b009a0284168818d01062a1c1d480b08107013402280cd00be020a058c0cd00ea294406280a30c3a1c0432a81eb015b07f464d40a1808a033402f8a41010710a404d814100e101362e385c30b8a086c1d0804d05a202840418a4d150e080c21488248143171410d85c3136e270c21488250bd6075404dc57b0ade0a7c18d81588107170c1c6881f118a080c2148a50809b171410d85c30af615bc2df8a33136a290451f8429071a212446289650bd60bcc0ea829f11350106330816b00ea00244c989a1132a265c02d80c507520b440c680a30c3a1c0432a81eb03fa080c0ff898b132200d603d804d01920242013c0090b8616fc4c9898d134e1a144d2828f0141004e6588009006a01d402080130b8201fc11b81f703fa083c39f816b03be00244cf8009134e0ed44c9805b004d013e2b78577099600242e185bf1326269c4ce8685022e2692020c0130b8201fc11b81fb041e00242e3857b0ade17141d0804f078e0f140208a0713fe27ec500898f13e6280c4d7809b071a0a944ec828f08022262020c013009e0f141e385c50b8e083c1d085c100fe08dc0fd81e50012170c020899b14d229ac33e8a6d14ce026c1c6842913ca10044b1404f8b8201fc11b81fb004a16fc1368546808301d404185c1002601fc11b81f703fa07ec107873f18fa013c33480ad0136010451489e914f22a044df8a8304620a3c06c8401017e0c1a020c04f0ade15ec1528c7d00ea083c2e0807f046e07ec0c381f703fa1cfc05880d9008210a4131815880832a1c53e8a1b13860c8c020838d017e022c00b85f10c2502c62e285c70742170c2df8cf313d626b41c688c512ca0bcc44d40ad8012009c4cf409b805a00942bd856f03b60a7c08e40278012264c4d08991131608c4020838d017e1dac04540138aee15bc2e08013010633740b5864514d2289451b8a3910aa138c2658a67004e12a40a888da8107020c4fd804f03d1020e027864480270024009808319ba026c05880350af615bc15285c30b7e0b440568a2913d22a1414788810ba22fdc54140ad8af615bc05640b1801200d42b780830aee132c04d8cdd0af6004c15282d1016228a44f48a85049e0a3c43e40b18136020c66e857b0ade004c056c2a505a2077c00485c11326263465289a68137020c66e857b0ade004c15285c30b7e28dc50f89df14860a3c04d834f17ee170c2df8a4119de02862e888a0813715dc2b78a3b099609a4166887c810715ec2b78013054a00242e385c5047a020c0af89fb1402263c4f989f513b2280c02f80cf051e02841e280b700f6026c0f740a193e62764147804f13fe281c20082cb10f1020e0098083015a01941a783c510aa08f42bd856f054a171c2e185c50142033c05b807b074202c45348cf114d61d4c4dd40b18b86170416887270e721d1439a8cf306d20a3c51440ad8af615bc152804f014202b40ed8a54815b013c16880ad19e602c45148a7915060a3c2008878815b170c0ac887b119a02b418c81790eee04344f140b18b8e17142e08cf3085228bc53e828f10fe21e41b483ff10ee2a2c1d08045175502b62e1887b0c3228bc14789ec814315ec2b782a50012170c4c9898d13361a140564083847a15ec2b782a50012171c2e185c50b82265451b8a3d143e277c02f80cf051e020c1e280b700f61cbc395809b87420da4394408393be170c0278a3b14821004214889e8027026c0098cdd03be01a600485c30aee15bc2e089931336267c4d382d109c62354342885509960d9c4ce40138bda002403483c70012020c00989a517620c6453040838012267c17d8bb08027026c0418c5500261c0433a8649014204c4030857b0ade046c0ed829e814310a41e28c7d078e0e9c03080090b8e170c2df899313362674168832311b20284468847d026a212c08d40a188ae0d4a009c429078a))))) (q (q (q (ReplayFast.packedGroup 6 0x186c07885a302f2130c0ce87d10fb21f3c3e9861f87b2101c22b8bdf07d106762ba82bf02ba065c07f85a70b460b640ce87fb0fea1f043cb87f705e606a465487f905931c2424086c10931067616c8575057e05740cb85a70b4616342b982c90e321c6c3e188030f320674179827903521ffc240861f09320f6c35f87fd1712175c2ea84510a3e052c1be880085930b640cb83d905921e8c3e481a904f2187c40342c987b20b640cb86290f1e1f140d486230f8e0b2430f462987b20b640cb82f304f2188c30f879b0352201230fc481185d186e2d285750c360b6c16c861f057e05740d0879c8c47101c22b8ca90c4311dc176870c8c3f0b5c16d87b68c3b101c65483e90d321c2a30dc5a511750bbe34f82ef025118660d0815c8c2311242e6460f88920662304c51b0ba917ee32e86b708ed17e61ef81988bef140c2e645f5858a0562196c32d013517ce24b834d85f61b3a1a3c347003e0d322f8c45508ed17b622283df03d515860da86c1092e15841f345eb856e057a2f4c1a702bd179e1a181a28bcb162c2e645e3979a16d22f0c2670d19171e37985b4835f0f7c0d745c58e3a0b6c39e45bd84d6156a0fac18f03e9161e131831a8acb120c275443187b610c22abc05b0cf6320c6148c8d001a01ba293c079076a0bda291c07b1a151406404873b06522e9a27fc50102d213fa280c501162e05c4598450182de05ac0b98b1889ff05b40b58b2a89fb25ec33a44fb818602ec0608af885d70d54175806c89cb12340b140b381ce02ca268c0e702a5131e0768152898703840a9408b817e010c1c8808a87f714141fd44bd82a6306407781ae892301d402d823102d62e3a08ac491022912be25e84c30b050cbe198832f0b0512ae03b822d0e91008603b822d05a20082253c77300dd043e14780d501e6213408744a584f60572251c50703bd127e29d81f686270c4c182447380c202da22fc0bb006e01aa083c105020e038c0ae445d863e0d4a220c52f016d10fe1428650887b00bc1ad43d3878e0f4a21dc3c3013510e61248bae88570f0c0a043fb890e077a1fcc08701ee0be430943f787860d6a1e9c5df070d0e6e1cd80f6875f04cc063437182660dc21d6c32706b50e960188348874316142e6439b8c5a189a1ccc40102250e1e1248548870b14840364049809201c21c1c5070b990e06353842c86ff0c3c1824371852e031a1b7c1b118fe0d521b6c05b184d040e02d810286d70194257422f818a08ba06ec22501b90d9e02e8c58833b03f40ce436380ee1cb21b0c07910210236118808c829f0eac0a7406d80ae01b2035c05700d5055603a8154835b016c0d6408b80e6022a0f6c07703d9055e03a815682b701d40ad435580ba0d52043c073010d0d7e03c836e86a701741a9435980ba0d621abc05d06ad06ce02d81b28363016c0d8411380b2044a087c059021d0226039808883e301dc0f8435d80f20dc21a8c6f70dd10c6637b86a486231bdc33242fb8dee1b0a17cc6ef0c510bde37f8cc485eb1bfc36942f18dfe19fa177c66f0c710bb635e86ba859b1af435742cb8d7a1a72145c6e30da10a2637186c484bf1c1c12f42878e0e1b2a142c66d0db509b6336869284d31acc36c42678e0219c2132c6ed0ac90986375856484bf1b942b240178bea005a12dc2d102d608b417c40f380b603ca129c0d900b2312a127c07f179d092e040837e813301ec04c409580f6025211ac58b0511087604083808437170427e41bb80c606ea0fdc07f03f507ce03f81f283eb01fc0fa421180fe2e520fcc07f03f1083e2df85e6841716fc2f141f78b7e17820f7c5bf0bc907ae2c483f883d3170c21d41df8b8213fa0edc5c3087907162e1843e835f170c21c411d80c20472049c07b0125024603d8090812f01ec04b41a38b0e127a0ccc58907ed06062c483fa82fb170428041638b8213ea0b0c58b050d057e2c5828a82bb162c14241598b0a16f20a9c07d02b9052e2e18440829301941af414180ca0d82097c32d176d04b60318b80801300244d1411b8012265a08cc0091329045e004898a822b123c01940db81be033e0308118818f018408d40b380c204c408a40b18a26086202fcc6b0ca90116022805f108d02b624e83488147008c017835c814311e40bf409b80ca0d8a034c47908d9019e5dd846c809f11e40c0404d8d6619aa020c8330c9d009e3368686804b1bfc31d4013983600240098025131e07244fc4025802600240128013039a0134168802700261d040048041009e019c0df899880cf00244cb85c30b8a264410c80c6809f00240338684808300244cb899f0b8a269c2ad8040809b004c3a08c4c804f004c0e2800903862662012c99b03922952010c72103e1004e00989f9001207844c7401380260024129401380ea004c004816b0cc20084012899f1452292c5428a8100b60ebc062854f0146186c37f865b004e02cc32640279312292a012c021002617142ad857b0ade009c034804d004a0a7c188804f0b7e22b447d82f31111013e2a78a5c804b004c0108027001200940278992804b01d40b580130cc20084012802700d201340f0805b076a314c051861f0dde19dc004805b076a21544ce8323196901360268a4480d3298c00489a7009f03340a0817c804f19840b58075061e0c6c01383b5009a0784004899318a6268402d80a30a9e) (q (ReplayFast.packedGroup 6 0x140648e8789081624b21b9cbad0a020dcc5da4759864e05223abc48309cd1d4e22d87528e571cac2d847558d9a05723a9c3dd17a11d2e055846e8e930cec48047478a32081234ac69507d11d1628b81f68b6b163c2da46cd83360694019420988a20d94216420584121b7c36086cd0c060814274463d844618f23a1c0c50a9e08a43b046218b622e4c301438187021afa2ebc6210bad0d360e082a28413120c2a9820104120d34274c48309d11a1e34384e68e830cec371870709351ca619d87288e7f243c207877a8e7b248c205877e8e73145c228871a8e6f0efc4044735880e24aa2cbc597124d1cbe055846c8e5b0efc10e46018b2a180437146f58b2a164444e469f89521a7a218c72d0dea10c448e472d9226251420489228e57163c2ca859111451c661df83c10e35103620c840d0ef91c4e3bf84111245032e06580908d231b3c32987188bdb11141ef81990bda0ca434842fb85f61c4a2dec50d0b7918c631886788e5319e4332c6650d8d0f9e19d83e68e4f0cec2b04085810a2c12392c44b08f90bee36782fb0c551c4638886c68e4709c418d472188261f9a38fc5ad05451c76138855a8e37168c0fb47198b2216ca389c4850a3e139a388c2cb07d51c3619d8bca8e17169426545e38bc611da35ac4850b221ad2383c2cb0d8d1c162d484ca8a8f0f042a347038de616ca380c6f30b6d1bbe28d851f12a518ce20a86ee8863103448743e787b610c45eb83e68b6b18cc2da46ff86b6132a10fc263043d17862f089588dfb146c30246ed82f2108a2eac51d0ba912663798be4869b0d3424c42dd85ba1bb20c8c191047e07ea37bc5a303dd1bd6209840712591bbe203877c85bb0b7417282d70f951bb643282d510c1000e11380028a23166c28840ad80aa02b2255c16b095500860b58020821f05bc08740dd8182037234cc16d0d31100e11d8a6e86c70f64201422d845a0d8a1b0c3b106c11076162841c8bd30ad42f44211847e0842375c4a905d511d61e584748dd30ce43074155860205521b3c0c105d70bac1b346e785aa0b6c3ee459d8b3a164c2cc89868ceb17844ab851912b9178628e851b12a1150e0c48231035915061ef81e888d712d404d433d877e10dc23542678a0e123c1ba8162817f150405a854280870e4402180bf07560c7c2f0845d0cea320c133868f067a10541e745e18722010c05f840b081e0cf42f083ce8d03164424086810b651ad635a85b28c8712a43214181889a0602372c44b17791b8e1ed83e68c7b1c8c32c863c8dbb0a3415546db96f62dc42718b468db30c5418242c7858e075c11a46d78afa0602369c28d02051b462c985b48d9706341b646c984561d92362c50d0b991b0e42e806e8d7b14d410546bb89ee07ea35ac25f0de11ace0c4869e81b305a406c46b1888a1732175c015000a0baa357c481092d1ab60af81d306351aa622385e48d4f06cc42681128d4b2f4c35086b48d3f08941b6436786ce01ba34ec1890c8708cc0374385870a1a3a04dc3c50135185e246817c8c2b0ca412541558b56082a001c2d1040618540aa80030022185a30ac6430c82196430a8363000a021a34cc42902b5185e11186168d2704ac455469180a60d22346c58b17491a1e14586ac8d0b018450846818de61b0424b467f8a6619f62d481f68567169c15981588cf3120c24b46778b560c040f745f3890617cc273467384fe03ec11a46718a321214273466f81e2057a336c31b049a154a335c66100f601fc13186698342085a333c1a102bd107620e81588cc3198438f82e70e25129e253806c827704ec0af464b81ea192a330c2d90cc1199616583e68cab110c32a466185b61c4232dc2f317191956040807d08c6076a328c3db07d11916040807d088a1912327c5a117b9192e1ec840b07d1100e2d0810d081603d42018bd507d1191e24181e706d213aa322c3df038912b625685828c07120c24c45fd8bfa1c2a149c2930c061bf20cac0290239064e0c981950b0518f603b82230bdd036606c8110876701e41d982f68c770adc07e815e8bab165c2ea4397872e173231cc3c50281083611b820d0c6b063c0f946338e0a1bc2217c3db085d18c65c985b28c5f2bb40928ad48c5b032457546178406021c30b87228c5301fc12080b682230164088405f8446094402f872283db088c0c581ff03d9188e073811c865b0ef419642ab84820c1210ac5a70556056204ac21501960252288c2f317c106760ce8575057e144430dc2db05ae1ea2288c567033a15d443082bf857e05820cec511033a159e17287cc833b06744308511833a186c2d385a30b1a15c416d82d705b2188c314841d0f1a1ef43d787a505e609e40bc87b308ae32a438486c10cba14442e58445089a1ec43d583dd16fe329c1b2836909021ee43da816309ae145c3dd83cb0db914462b3856f0ae617340cc85090a220ce43dc87b5090a125a314c19d0c460b5c16d80f10b4e168c3de87af0f4a1eb4179861d02f21eca311c2d705b60b543d3419d8aea0afc0ae819d0c460b5416d82d903421e4a311c6230f960b7c0d087908c470b8417381a11035187e2038be2833b15d415f815d01fe03c42d1819d05ce0b6c31186290c5a20bc30f88228c5b0afc2ba86188c57120424c462983422082311c19d05b60b9c2ba82bf02ba06840bc88268c3b0f6430e419d81fe) (ReplayFast.packedGroup 6 0xe640898aef07fe11b423c8aec83870ebc0e18adf044e0c92114c229075d12fe25f84c4875f2b6c1128adf00520ebc1188ae30046100a1d7cadb044a2b7c1188ae304422fd41198af104562b74110802d0a7607ea0b9c173075e0a5c57144a787122e6a061c0c3087d0d56035800706a9124657484a106591166060843f83c22a3a192c32515c502ce1dc83b501650f460e48a8e845308a41e841c383862b821d6c3ad15c90f561ff814515d90ac61588ae087a3071c56f41c983922b821d9cadf03670774570401185a2056a005c16f00b20a3c0058c8d060e217400881b28017002c00686a6818b153c0628221048a090456d8add050e2b643648bc104a90e5e574832d15cd0dfe0678ad483ff088c0ff837f0f6504c6200813087270c4c570435795c206fc56c433d89c207ea0eac1d515b104e609c8aec853704cc570413982722b82100c3ab075202ce1008ae6807704d4455401b8312089406283c707822bbc57480790756017400d867b190630a464681ad02e205b41468ad501662b5a007c05d15be031401d806d0c0e31140078adb044a06240fe81ad15e20a341e383c115de2ba41d9817102da188c56a400f95be031401d806d0c1a09b43038c35074e003c25087d115e20f1c1e08aef15d201e43cb840107fa2b5457681350f861e9c14d8ad715c605ac1e8400f874e031466c8ae907822bc42a7800f07a9050e066862d151e00ec14c4131823a2b5200dc32307621e5c1aa801b15e212a40e68ada8037006c0a1813115a9050e06683ff08022bb45778143014104c606681310f4e031c3428ad7051a08f41248243048e2b7c5718add15b62bac062818d0921006e1e38aef07fa10045768ad5028622ac00d8baa8533030c036425583fe0952031c29915c1003e1dc814f19b20d5c0078ae908b2018c5774325852a2b82185c05b0c4a0db4013801506b90bd603b86ca850f07f412b428589520ee4641885d06aa005432141fd818a08cc3754187844a016c1b68761030e06340fe824f15b9095e54781d583aa2b82117c001001a129a100c12f15d107b64d589a90b99018e1d580630daa0bd4641868b06aa08bc18e8015063e0e240f68ae480c70efc04080630452153c06283ab0a4a14a427085cf04020d54641868f045e0f541c484710e5a0cf40178ad702d605a45718ad5048a0a6c05b830b02ea033a100c9ab13520c7418f872d176a2b94223839683db08a42a783ab0c2a1cb421b84e115ae05ac0b48ae315aa07b456d84a90a4a10fc03741ed853602b61d78ae0801f0c7c572800f063a08a42a780c50756017431285ef1a0e0a1432c8389040214942548adb015a2b640f68add042207f43a1420186460c7c1928015001e03141d5805d07261a2414384eb0402095c16a863c8fa32b7c11480c50dd62b6c3e887d3837e2b823e8cadf0452153c0628ad9007601b43058c5f04aa0b7c12c468783962b82311c62315ad12ce3218ae683c3078457044ad896612b22cbc15d17d20144082450f8a1e2c541c78aea8a1f0e441c58ae887a3089c3cc438581860e141c583d085c30b8416a87cc87d316642cb407b8a1e01ea1a1c3db01ea0fa203dc44d068601ea322c3690d0e10b230bc08100fe185a057c0af0c8a106c23347cf88da110c0e246d7889a0d0c36b85e6870f0f041c347cb819a01223e4c43708cd1f1e64a82588f8b309424b47c3819e00b40dd451d889a1472391c2b50e451d9615187651155161e18085868f8315842e343a5803a0e922cec3c70b391ef629a871a8f770f1c1df84e48f73015c02c805d153d1ece3d98c668d6316242e186b087030f6c241833b092e0da41c042a985521292375c3b90dd51ede05d806c8c231624308402b80560d220c9c19303e518561df861484a3080c11182508f6b064c12747b3992a09423d8c5950b26223a3d6c01b0f591ebe017801b0a0e14141a4418b80ee01d457a405f831607fc02f47ad805e0d223d5c7f30fce11543f247a781ce22aa3d2c00f002a0db23c9c5050f250eee1dd852a8f1f01140f142198a1a0862304c2c10e450f461d483d081f31d8c01980f902c1174e2c8851f0ba514762e0850707410b2628e82c88bab1754304466d834e1e722eac2e90f1d0b2631582c90d820ba436f866c85930b242ea47a3854e2fa23cec2a709491aa62e186a88f3701543b54367844a0d9a3ccc05719d91e5e1d8832306a50e660b883988f27121c10d4541888a15023c8c0c100d917f62cc85fd19511e3e126831a8f1b064c0fd45e78a1e179a2fcc4450bf11a4e06f8692873f0164632439d873e172c1ce477f823a1dde13f81608ee305ec1d146c58b7e1b123adc3a304160c6c2cec23d14dd0e8e18180b6854b2c445648121164d01ee03d808107450a8615081bf0549000e05e8002898b13142c1411b8b3a1d6a08bc5310ee2156a04ec11b013a045a3b9cb4516a2080c581476b81021daa3b8c237047a086a08cc23703e50276611809d040604623b5c32900651d9e45b841311610cce199824a8a9709242a540d98802036206ecad3169a2d5406e8b408527163c1498be48e270c9c3b1440d881a1c4a3b2c2a301d6160a3b1c27d04fe00ca39fc0a90156152a319c6330e7d038e07180e50b051d7e05581848ebb0bcc5ae4021831a00823adc59112d5102e48f892f08161e2a159c4050565))) (q (ReplayFast.packedGroup 6 0xa411e81c914de0054578801115aa05a403a80a315ce01640e183a707820f1c3128ae915de221c191840106a5008656f801115aa1a1c56d802115c20a3c571828d00be1b62010cadf00be028c57380230052039c56f802115c6116400a8af100222b540b4807501462b9c0e180d3060e10041ff8aef15da01361e385df00d1008602f8459002a2bc43438adb00222b540b4807501462b9c02c81c3005a03a43b4808d009a25c420083ff15ba2bbc576802103f6138427b8ae906460d74213847908cd03a60518ae7004600a4073c3a7075609a202fc459002a2bc43438adb00222b540b480a315ce070c069802f016a09241218ae315ba0a3c168805f009a056c1db83b1084e2bbc574873b0a7a11ba00ac1c90029013e147839315c500560518ae707721a1c56d84a900222b540b4807500b2070c2f786251852221c02780e715be07543218a8f002a00141ac810d1819039e0088ad50d0e2b6c57080a315ce0ee40b481c300ea01642f78c290952073c34e8ad8809f028c57383b900222b540b481c300ea1a1c56d84a9020501360518ae700222b5403a816901a6070c18383ff15da1004577839f023e01642f7804d04b60c3c02740a381ce028c25d8ada8147004456a802f014605c41fb8aee8147004456a80a3051e2b8c0e180e7094203a4075828d15c204cc1898ade826704cc1e2843c8267070c22c80e901ce128417a8add00222b54051828f15c60a3409b8133061e0aaa09bcaf10a9e2baa099c459030e096400686c30cbd03ae11d824115be2b7422c82f481d300bc1d3835a81cf00bc0a440a3805e052421e83c315de004456a83a702e22bac06181c3077a2ba403c80590bde30a425084bb03622b6a037c06f00d9026e3c8806f800a06b202fc63f10ba0634020c28f03590046017805f15e201041d48ae10266004402f8af1048e2b6c037824315ba03cc14680c680df004402f8af1048e2b6c02d80e715ae0924571824315ba0b440c6823d15be116409b80b500ea070c069802f0c9221744c18c41191a07c40ad83b109c205da020c01100be2bc41238adb04862b740c6823d15be11641248ae3016a039c56b80eb01d2070c4d589a9094212bc573809b008201ba02fc01100be2b7c11b823915ba2b6c10e86490146128436440a3843a1924008805f15be08e456d823715ba06342598011016a028a10ec0e715ae004402f8adf04762b8c11b8add05a208e456d818d026e02d40e180d3005e260c62081f102b613842718177884e1cec574405f82ee2b6c0738ad700220914571823f15ba0b44054805f061e0bf4570405f88b2017c1ab41d588b212a435981d482ef02cc22c813700b6039c56b80750386323400880b5005e0d6c1428ae6826f004405a80a901ce2b5c07580e9005e008c014816d02d62bbc571843903c2100c1228af1151e2b7c56d813715ce07f45754137935626a41b540638dd62a3a008c01115c60dc45704021874e00b41e283c707822b9c5778ae908520c8c114401180c62b6c02d80e715ae01d40e180d3005a05ac09b81c906aa190400883a7078a0f1c1e0862515ce2bbc574802708521a6419182d102ee0d72008c3550c8204dc0e480e715ae05ac0318adb00ea03ac07481c3005a26ac4d48011094212bc573809b15ba07ec01084e109ee2bbc57483b708520c2a04dc16b0386034c017818d05a20bd4364815b076219242138ae913061cec27081f0804307ec27a84f70a6a160c3e783b480230d5432081370392039c56b816b00c62b6c069802f005a0e6410e802115d20ebc0fd8bb515ba109c0084021805e04dc10e809b15ce07240738ad700ea070c0b5806315b6016c07480eb0732189401385ef0cb2034c0168323004207ec56e818d09560b9c116402180b626ac4d484e106ba109c1da858309ea00821dac5d908dd087609b81c901ce2b5c03a81c302d6018c56d805b005e03ac1cc8625004e0d5432080d3005a2bbc10e8ae908521a641688add03f613841ae83230751087656b83af0e76087422381e8875f016c27084f70043008456e43a981362b9a1ccc09b15ce0e5e1d58aea86ab04dc0e480e715ae05ac0318adb00b601d407580e9038626ac4d4808306aa0eac1d48ae715d212bc196435581ce2b5c0b580750386018c56d805b0392020c0148023074e09a631680b6826f04dc0e4c0c315d505de27081fb15b904de578817701ce2b5c03a81c302d6018c56d805b072e17bc134802f026e2bbc0e484a902922b9a0e4c5d103860eec27081c8826f0e5c017843b15ce2b840318adb0952016c0738ad700ea070c0b58c8d0a42320c1cc80c7023e04dc1aa8a8e8733018c56d84a901ce2b5c03a81c302d61b4a1cbc3b9076a0e5a0bbcaf100c62b6c02d80e709420e642b885a90b5a031c0e480b309c212845788ad702d601d40e1802d0bde09a429585d115de05dc1df87bb02fa14240f94177804600a405b817708d907260738ad702d6018c56d81c3005a07221ccc4a115e2039c56b816b00c62b6c07580e9038600b44d589a90b0612340e4c1fb15ba02cc17a406380c6072219ec1cd064a2a3a0e4c0eb01d200b44d589a90376072457384c10992160a0e4c9a9135603ac074802d037612fc57881c9151e2bac192c1c70fa108a619e835c844329bc3e841c3844208a4578802d075e070c25b81ba8227) (q (ReplayFast.packedGroup 6 0x9c0038ae700ca0ecc3438adb044a07845478001023a0a340268607188a03cc0d681b115ba0014250807f065a2e5c05b8ae915ca090c00d8af0809b2bac0038ae703c22a3c02c83ac807b009c0038ae707661a1c56d822503c22a3c22c804d15ca00f43cc822f00f21242026c00715ce0c9c0038ae706b62bac013800715ce0ecc3438adb08b20f141de8af115d2153c03c8149094201340c38ae280b300f414c404d804e0ecc3438adb044a0784547845900ae00041b68103000a0a341478c0d001e2b52013c0b315e2001c57384b50c71008e14d88aa80170a34000811f02120dfa003caeb069e0ecc3438adb044a0784547845903fa001c1d58af105d612840058add00fe090c05b806115aa008c387805705ee32343cc88dd0c0e21740028c8b021a06b2011c16f009a2b8a005c68715b6078454783b3044a0eac22c82eb094207f4578834f000e00040c6802715c60924005804d15aa11cc03e808115ae2ba40b6832315de177c01d854b0046138432b868303e205441ae404d800226ac4d4816902e22b5c57783d30aaa17342198bf880171a1c56d818d00ee0eac0f08a8f0766089422c805700020bdc64688dd0c0e217464581ad023e043400540278d0e2b6c0c680770756078454783b3044a116402b8001004e0bdc646860710ba322c0d6811f051e002a013c1e1151e0ecc3438adb044a1164000816f15aa009c0d68c450c0e322c08f88aa804f05bc56a828d01590086570817302e22b5200dc50f070a0c8414c85190c0e0bc41af400f823e033a003cae715b6001c56c800f15e207f421f4007844a017406183a700020a1c57883c1078e2ba457780790646001c2f782f7191a30a43038c8306a604c4146806f04ad001e000817115aa07840038a8f0f2e19ec4438c290c1a322c037811f0041003e12680b50036003c5474023844a1164000852110ba322c04d811f0c5e008614680ce802b121c0d14011896a2e5c235854509be0cc428281a2801722ac56a400780020ff409c88aa8003028c57383970016009c578808d00422bbc0e4800700022b6c0518ae700222b5402c81c3004600a40f0859d151e2b7c46e80150cf6221c614860d01360424645401581462b9c0008adb0052008c0138af100422bbc2ce8adf03c22a3c1b384a100222b540e18059000e002c0e4808d11ba05bc57183d30aaa0f1c00a8ad7005e1e5c1a98ae9063e10dc1258ae5072a07b2013c0a315ce000456d81c903860784031400b800e000456d80a315ce004456a81c30392009c57884a900162b8c11d8adf018a2baa013c00700022b6c0088ad50386034c124824315c62b740b7828f05a5001e0e480a315ce004456a83ff15da000456d802115de008c014800702de2b8c0f08479009a2a3c578802715d607f456f8a6f062e1d7c1ea8ae0804f11e405480b500d20c0c0c1400780022b6c0518ae7000e2b8c013823b0482092456f8add15e201dc0c6869e804f017c046802715e1017e0088ad500be043402c81c3191a1484645843e80bf001c57180a315ce004456a83ff15da0084577805f009a2bc2003c01115aa000456d805903860a3c003805f15e20234646852110ba150c037825715b1017e003800115b6028c57381c30952040c013c0a315ce000456d84a90a2e0084577801515ae00bc011802900ee01e42e28add15d20efc21b873b016e1d2c27c8704800f000456d802115de005456b80a315ce00bc05a800700ee01e456e8ae9048610dc39d8af108de13e425487050b89001e0008adb00222b5402c81c3191a21740038af1048603cc56e400781462b9c0e184a903610006000823f15ba01dc0e1823915be11640088ad500b20914571816f0c4a009c1238af1016a0084577801515ae028c573800707fe2bb423c805f08ce2ba42138360800f0784547800104722b7c22c801115aa0914571816f047e2b7403b80a900422bbc0e180d30222047c050862e80030084577801515ae03bc076801115aa070c0698023005200b44d589a9039200040038af1097e02341e381bb016e0a34183816f15c6177c236817b0611001e57581cd151e028c1928ae680032bac0518ae700020cf4578400180222b54000810b021a008457781c9002a2b5c07780ed01462b9c02c81c301a6008c014802d135626a425f808d078e06ec17b8083016e181c25c81130bbe16ac150814315b100061e880a315ce004456a83ff15da2bac0108aef0392070c069802d0002001c0b78ae3009a2bc403580ab01ce2fd43e840e780422bbc23c801515ae03bc076802d135626a42ee8583096206ec0aa82b1030901ae0518ae700222b541ff8aed009a2bc401180290441017e1df87c880030084577801515ae00bc03c800115d201ac1df843704961834233838904da11c41e7400780b20e7c3128c3b051a221c00381bb0942053a010c021009f1a1c56d40218392028c573804f15e212a40088ad502e210040e18020809f017c56f801115aa05c40518ae70802070c069823d03920234183828d009d0236016807700f22b7435d8ae880bf10fc22c801115aa05c40518ae70802070c016802109522bc402f807700f22b7457482430d75017e0088ad5038605c457080a315ce100400a8ad701da034c0888307023e18bc146828f0b762b8c18a82c68043155c3d28358802b008400a8af10046) (ReplayFast.packedGroup 6 0x7b40ff81d703b6087619d8213042e1014371869b05121abc10cc8bb05b2210210bc5a317b5084e106821185b20b54418420d903a0b7c45341c981e61d6c13781c88403064c26f81ff891a14d40be41fb9176077609b88b2832716fc0c981dd0b0a2f6427785cc83eb22bc0f8c2d9106907760c981dc83db22d40f0c2d91075077626f85a90d79076e45882d9106d075e04588b883ab0b5447741d18a122ef20e7c2db1169064e12085bf039e17242848b9d0325073e2df83a1177a15a40b1853509bd07362d183df0b121c6c2a0817309e6131c2c1411581e604520e1c46308f906f60798754832b111c1c1418d839a070a0c2c5f50ee905ae45984091161059629a867c82af142c5d34035880200d2087c48d0a1205f4108870a804b08cc01240578822015a07bc50708961792079c71505b61cc2076c4510e8903660cb866e81af112423e40d58b52008429a867d07ee132a044c5cb011101d6160866700ea027e16c80f281170b6441f408982c6077c121819280fb0b9c40e4075856e03fc333806d903a0b9c3e64061856e199a02ec1f70619016e21a83bf066500de18f8036807f01d406c40398b26188201bc05d07723212000c06d006e00e40004035830a13f4045402581761baa00bc45508a624ba007c44308c2076a001cb0f00fa1344596806105022fa40af8161032a09fc0018b4f042608340de8b0116862cec01f8165031a016c007831d0d99003e06b8075002e027c00780f68007057c0d08be902c209fc03e800316b6033c08f85750b02057c58784d1165a035c1408a5b14ba00d43da8b01168600fc0b280bd04060fe2001c16104fe057c5f48b0f00fa134459680d700ea0a04113816b0cce00d4580803f02ca02f40018b43042218d459d824300b6033c5ba811f01ee189c17c802505ee149c309815707722dbc0448427094e2da203ec07d02be068401a4087841616740f7407d82be06845878b2500fa2d3c10681bd16862cec04380d5021e2d6a06ac3170476300c182827b0b560a8a043c1d1004d01f65878b01007e2c94140824d00fa063c108824f16762d6c14780ed165a059406a831b010d035606a839b04a501f65808b0f05022d0c03e8165165a03b60a980ed02c1021e08f864d004d01f610180bd161e00fc59280d5010e184c17c807d01ed07362068945081e1e220e4c771063502ce33b8301054e02ca031c33b0e22018a0e1c40d125900ae29a84e48033006401541bf898e09cc0a941b3838e064410b412d825a06ec1238792836315d42b6857b0b021e320d7c8b9035b0b6c3f4418b82a60712093c48d024d062605e8250800705ac00140798ad201e20c3c5c1013506161d5845c8307144c354409d987e02720c0c2ad0b0d05de1358218806f00dc3db411b8b5e046a0b9c445035d01ce039818a81b30edc06c41718b4a1bfa0b7c5990ea5045e28181168237163c08d4123824614020b6c9211276115c49840c98192024a0adc24309ee07d2098c233026101e62b8857f0aee01e209bc481081204da0a8c33b08261f0202bc10d00ad050e0868142829f1a5c3684137826e2f2a0a1c2f304f217f209cc5a50be904de383849682672d24583820316a504c61dc84a906dd04a625e81da824f14d4272817d0a120842091c1230822105c48741238ef610243be41138c661cf44894111889a0662085c2d7102504260f18103848a06ea079c2db0f2903be15c815d0aea0562075c79505b62072074c5a30839039e180804c81a702cc0f740158a0a0052061c0c3106d031613c8ca68187101c41c40b98b52119429f81f681670c6c2ce820a815b0b9c16d882c80cb0194389401d803a00b408240ab848a0c1204bc0c9012d029e296815481470adc0ae409b8a120e82046c2bd0c31020e28686b080fb07640134079865e052203bc7f305b6230a037c3cb0aa101ae2e085f680d314c422040638676125a02fc345030101663ce80510f45015e2db81290c6e1bea027c1a10551013613d879d054e32ac18d404185aa23b201ec081077e02da013cb25161e04845634023854a008c58481271539008e092812315310086246848709bd006e039822304061d82006c2f304f204342088292801710243864007849202da002c0bf0a920f040ef4001809e2b84000822503ba2b7a000c005000208043164001800e2b6c000800501522b8414a86d8800f0004570831503c22a3c0068ad90312001405c80a90002006c3038c45035a0a3400381b315be07fc1558adc800f003456c81890036181c62281ad15c2000400280b903c22a3c02b800b05ee0c54003401b804200360eb8ae0800f01dc0068add0dba06b2000c0050036001405c81e1151e015c0038ad515c605bc0008c8d10ba0bdc303802315b60a3c04d4023800e2b54571816f03c22a3c02b80050172000417b860715c206fc010c02115b10006571800715aa0014053800100ee01e40068add15d2008c56c818f0f362b940138607188a01043e98ada804f00140f08a8f00b218b2011c00715aa2b8c002868715b60a3c2a18c450c0e050a010c1430009006e0688ade800f00040114005800e2b9c01e8005078600845774005800e2b9c1d9868715b600f40028ad502de2b8c0b48ad700fa01940b88aef08722bc4575854f0c522b741128459009a182c62f825515c2075c56c400595d6)))) (q (q (ReplayFast.packedGroup 6 0x2020b1c8b1001622bc0aa82df009e20720aac8b906762304110887508c6165434086311176059445e414d8ece2302005c00b03e1043e45f82db0fdd042e16c810a8017002c04f806c815722f440e8747011f135445d400b811602ac005810f0c36002c055808b05722e8c07682b90a260684333821f011e041a087c7cd021e04de1728860821f161428986e5116e22d43e682b91746101445984530c3e059c2fd842e81db04fc33340d592b21ef44a940ab83e2022c00581af01560354073c2db0fe10356005808b035e02ac16d87e505b60b5c00587a901aa03662d580e681ab162c1ed82db01aa1efc04f859505b6144c37287ed0fce120c209819281ab162c1ed82db0a0e1b943df87e70b2a104c2d886f30cba031424087eb005608240b240ab918222d41ed809b014f159c430409b8e66023443a8595013622f40b582b50c4203645f7409b8e66023443a85950b16141c37287cd0ece22dc5f785b101e203d437987750bc61b042f58451032e059431588ba811701fc020408185be207203fc2d505b61f6a005c07f09ba002a03fc00b00fe240445788fd0116239c26980ab07b6240c48589050902164404d8907014e145c0aa8081111502ae3a6827904ee222c0468866814f0d4412f86cf0d7e13a430181e503ce065c0bb88348137242c4828591120612041ed80a71116031437988ff08122fb2045c2d5115d01fe005808b01aa134c05581ff0156053403f8919123a245c2c880ed02aa223413c809b09060da41a882610d9e0a2427586470c56079441b819702ed03b648c848306d2145c3ab86cf0136043c322407f81da256c24183db067619e403f86bf0b1a16ac12f8279112d03b61ed81370e5201fc20485ab01da249a09bc33b12a204dc494414d829a026c053888d123a245c24086f5018a1bcc5f6843102f2048a0a6c0a706760f6c0a68955112e120413c81ca829b029c281852d07b60cec076889304f216543e2847f02c60d94493840907ce05343f540ed867612042c881370f8a09e444740ab926624544a683db01da252c1b48171129214cc33f815501561144448842d0d56194c5c2417187b62534242859102e2145c0aa80ab1122064e06285c682e30da432284e708a21b3c33b835104f22242076c52d05b216f441f40d581161b9c00584d301aa0cec07688f311e204dc47540ed85aa022a06ac1d5011502ae4a684091249022e00588b9116222d4460833b07b6010405588bd06d2022c45d867f02d611443718bd7085902ae45880a702d6180443a404185c2229a005c0f3015601040058901115e241c16a88e711fa0f6c48184830e9a168c16c82d70402034c41a886717460c04202888b04f21354482859f0cce097c07886948157010400580d501da02ac488893709060b6416a82d7107623b443682b91746101403180f10ccd043e1a8845104f219dc44640ab801603b408780ab0082078406a410f8082002c06a82db0fd903b6020800b035a035645e88b9116222d4055c33b06d20e0439c85f2801701040058901121622bc48388fd12060f6c241874d05aa0b5c4738867011a222c2ca80c50e05023607985ab0165020613c86b48017010400588b101e6244448c8915123a0da404089170b520b54474874f05ae21a4059888d04f21654046809b87ba243a046c48306d20984132828b059a15941678b908103246c348867080ff0da419d80808017010403f81ad0676023449c89370cf21b1c165800b1241023602084df00fe06b416d833b0b521fb41b48081870203b42f9407f917a22e445a88c107b605ac394405b8572076a020c5bf010215ac2b9857d0b02016c0ee80410f7a14d40158127021e0cbc1e181708083082c02d80ab03c202042be805b03ba026c2e581df00fe058c29d80ab035a064c055808d0081026e02d80ab03da016c055808107ae16fc06a833b0136074410e8217126a101433286ae83a316fc04d821d00810356040805b015615ac0e840ab917202ac458405b810216042be85730ad616fc26f853500b6049c265832f01a9016e2be857306662e6c02d80b50e0a083c0dc805c83a30b640e8883e841b1c9c38041dd8ae60ccc02d849e81170cec0ee408181161354040820b83ea22ba100c2d505ae239c15c886683eb0b6c3ef4081810207c645881e185b61f82040c08b035e02ac19d8081126a1abc16a86c711da0b2c10b840517962482040c081011606bc046c21d01560b541ed833b011a085c23d844e811b23c416e8481011a013c13a88830397167c3e240ab867622d445d80ab0d5e09d436382cb0dc6101410b820d011a0b720c9c0f30b460b0c0698771089d022e04085cb09be123429a861700562e6c38281b90402113a040c5bf032602042c285a30e32092c19a858304ea135404588af013607c2045c1f50b7e022c45a809b03c1022e1b280ab01160cec2df809b0426085c20283e70dc6053434d82890d5e1faa045c5bf0136022a055c3db117222ec19d84810d5e1f14363859f059621d415986e28103064c26f848d173614d438281b9039616a40408165077e082c05581c908cd088645c88c110ea22dc2ca8150840303cc2d480b904161dc405541ff922224e449a8749026e24820fac8b103db0b640f68509106d07b62df82d70bca21a20edc2d710e1064e2df81930402026c0fa85bf0136) (q (ReplayFast.packedGroup 6 0x101445c84490b120b9c035881d117a14342e685790dd218c2006c0570116023403b809b00b61f34006817700ea186a02dc00b00b60b6c005805b17ca1bec176806d116e0b9c40e808301d101b6036808300f901b65f286f10d4222d40bc806c80b71f34288800d00b61eaa006c1790eda00343f1409b8116031c05782db1162053420b809a815f1f84057841702f21db2063c077011a022c02b80c705b6015c045808d00ee031c5f286fb05da1bcc0da88b911620b9443082e7103a143407388b7044222bc35480e98be222d2073c1790eea03d41a183eb116a0cec0c188ae818f1f3417986050a2e16f404f4077801601da057c7210fc101860b6845508b6248a02bc02b030a002c03b808b011a1654030807500ae027c16d827905e61fbc32d8bf30a361bc43f686630a120a440d582b50342098c3c7821e80af0234030808b00ea1dd43e682e7103a029c07880571165029e15a866680db1dd40b788b280c3018430d80a700c300ac0058077011a018406382db05b21f843f787e900da0bcc2cd81630dfa1f7c3f68447015d031e45c88b10f9a05ac10682e7115e060c40e40af8b86162c2f281950a1220d2030c02b00c205ac16d806c80c3002c03b808d0b2a0184179809f05b618142da87e10fde1fa428d87ab02c61fb43ef85c108961a32030c08d0b2a16c437981b5011622c43e688b505ce0d0c328881d0eea03c4030408d811a21d204dc1790ee901b604d87e0808314dc29c807e8017010426e800b0057039c460400b805601b400582db00f9002e020800b0106073a036c02b0082002c3e687e500b7020c04f402b8116016c015818101b2042a015c02b0c36016a015c05b011a0b6c045800b00da01d402d81af0fce1db401587e2811b0b6c3df405b8f9a04dc03688b70116002c03a87750832016c459406d80da002c2c4804108921b1404f406d8016162402084490d8a01b2020c10f0082023430d8136811b064c020c0af05b603fc04582b9011a002c0748ba3083610142d187750e6622dc45980d305d2031c020845108ee1ae4188831917a6158c32740c7916605c445a847707ba1a92057c1af01fe022c15c808d051a002c0748ba3018e106c3f3876d0fc61f34086802b0fca027c3f382b903061f7c1e58b248057168422983dd17a61a8c32e80c516fe027c241848106ca1fb401587ea80830f7c2d185890b7e1c6c0e6854102e60102046c08d0016022c07f85a3035a06fc1578be7060219dc05780d2837f0b9442f41ad8b461c5c3df82af0602034a046c00b011603fc0d6808d05b621d2046c2b9174619dc057808c835b1c5c04687be830b186c05340ff830a0b6c1728861030a0b6c460818505b60b9c045881d0e66023443a85950b661bc433184df0b5206845e1827501fd06160c281938c361f320c2c7f10e2e022c04687bf0b2a16cc37886630f9a027c13c84df0b5203fe15a82630342199c06989b905d22fc40f1407581fe01d20bbc7f10eda10643f34173898e12b20b8c8b308a622d20b3caf31636081c58f4087862e021a0aac15502cb05941c6838b15f905965b0839115fd05565808b6f071e2d8a06ac66101a905464a6878108222492015c5090055053e2f68172803b007411a409b81361fc2079c0f30eb5021e079808681a703cc069403d81e600f2034c0f300d103e6079879a800f03cc00340d581e60e8a05bc0f301f102ce079876a815703cc3b1408f81e61b32040c0f30a4501fe07980b6806703cc019406f81e62e0a02dc453029d01060a983e5037d002e00584dd011d002e005805b088e023c02085bf0156027a02dc15102aa01fc04780410102016c1618ba3080a07d419d806f12561c3434d82890d5e13544a9406f8e4e1adc19d845100de02cc34d82890d5e135449f4081810201fc04781550b4601040b285f5080a07d406a892b00de248a06ac33b07b21c34394869b05120354357806f127e1ef44a041658842085a02dc05b0b4617d416282d905ae20fc076887080b7108402d8ba282ab01fc047800b08c6110c09480f30b46118c0f786550e321dc206ac7290d5e0352059c70d08ea248a03fc07f0081023e02080e7011e0204020800b02ca05540bb8451086203cc16c82d703c2059c0b885ab0bc6164c3a880b310d505c63d882db05b216c4379856106720ddc30d818302e21efa0bbc4310cee0b6416b81e102ee165440b818310bd05de16c82db0b621bcc30d85bf0b16060c3df819502e3210c24180c507b220e20b3c83d030621ba0b2c00b011e111c0aa84630dda11f20aac00b011e0104108818305b9023e047815183c20102047c08100820b6c3f8808f013710243f1408f841a1f7a040c1ad0083010426e80808083020445888b9001616fc45f8041011e22bc223809b10c202ac171881c8157144c1d0409b9162023c45786a90306141c055408f8b46023c45b806f080a10540c2406f8676158435b86df08ea1ce4037408f8676110c0e188b3080a2f2c34d82890d5e023a040c00b0102026c28586a9014d026e00588b90102230445888af013622c419d88c108c619fc0fd409b916e1d9c19d81510aba157c33284968103230445c808102aa029c458809b07b222ca0aac081118222fc45888b900160d1c457833b02aa19dc23188b70ece107c1e58b7c82c71c9c2e3408185ba229c00581630306) (ReplayFast.packedGroup 6 0x134c062400980721f2c15a80db0072000c0d084dd0246034c0cb854d01a20c6c5e484d909a606940e080ff0012172c2858555012e00f40118030807b0d1c1748123061e041401480e50016016c14682ff001e05ec23e807f08a200f42308155019616d4485400f977611b40f4801701b90026001831b007203fc26c81230012162c38e85e5001e1e8c02d400f8a2e0ba4004810517d600bc249834b0136176c39f854b02fe2f1c1e0800f019618140aa890a81b700e400184dd0845034e138800280730adc01c81d9027500e615b800302f209c426984dd083e011c01c879d02ba09f406240398342065c00184dd09b2182417481790862134c078800b015a05c408d80390c42181428f8948806309c42a6830f0061011e5f4804681832ccc57b8207166d00ae01580b5028102ee55b8abb15722afc54983910952241205bcaab15222ac45578aad15362a9401ac203006900de5af8afb16b22b045ab80bb095200da043c22b046608c45a54003800605ba027c2a70181011e3bf81468007162c0698003056a07645e1815f0af615d42bf80470135000e00185af01a6048c06d80b7009e0ad40d3866d17fa19ac2ba80c5010e1cac37c85ff01d9034e06982b70276076406940df8ee62c9c5bb8b0316d62dcc01a8b6481a70adc06f815d0aea129400185af02f210c4071804f0cd6034c39586f90bfe0c6c076c24d04c6086408785190aa5038e15b80df02ba09f42528003062e013c06240df834e000c06dc5af009e137a068c0cf04f605ca03bc27b0b5a0a7c13d85ad00ed02b605687f08183162c060406181f20ca40cf834a802f01840b68017128d032e005891f01b624343a0893a81931db4173876e812310840bd847b012202742e6407d97ce09ec2d3807c807f19d401f40c582120c6a038c51501960e72024c04900e204040af40bf9372057a046c3f3067e0232058cb7516de138c5a1405f889a04d408881eb067e03ec02f81bc811f01d415c808f080a08540778159174605aa047c08f09aa05dc05f8075009a02c433a80c50fc60b6c45940c58572033c5948bbb00ce2dec0a0840116d902c64a1895f0f0e22544958143117d023e15c80750836297c047405185721bdc18d80d1014100ce0198160805710ac31c871a8007000c01584050246085407782b9019e05645d185750b4a102c0b080bf00a20414017814903b21bbc5948b6d159a0ffc092877c805702c401540c18f4603242d680e2815309ec2d680a8816313540bb80c10572037c06780bf0cea2ca433a82b909b602c406280ed021a027c45940ed902e081444840c58f061dbc3a3878081871dec446810d121d030606f87870fde2254495891b0c9603d408682ee807f1bbc4af400382f200ac15b800301de2e8c09c8197007e250c49f87e7128e0b2449e81a905ce20f201fc2b7000603bc2fa857502c22e8c09c80bf007e19d45bc80fd056e05d40d081d30122030c09e8bc9026500fe15b81391746257c48d86ef0e6a2de2018cb7915922d4459e8b03046603043e3845e8007000c09f87a2800705dc0018031099a1fbc15b87bf0fc61f843e687f30fd2166c1ec8483018a04da018c0030fce05dc05f8003056e060c3f7803116f61f8c22b87f28063146464c400389aa05dc00182db116d000e15b8181031602d40a082b701fe060c05f811f021619ac076802d184200c40178003020604741e6867516522cfc5978b6d16922dec115803e83070adc0c1818b827e1ab20c1c46d016b02d41864181856e03b4087417789b6002a001c13f000505ce0ae816100a22ea20b8c9291232257430e894082df1fb416d88bc82d715bc04781d300ae0c6a026c5a704f61e7415c804d038201da029c05302bd02c613180a7034202c408341638bc22572047c2b902b215d40b0857301de112430780fb0bca127433580450336023c19f851481bf0ae43ce87a304f6169c06480df0699018e07a848100c504ae1b98724811b017c0b0407b8bce01ec04686d680bf160402f40f78b8203da06dc00b129d02f60c7824e803702f400d4011878a0042064c27b0b2d013e02782b5001a03242d6827b03722fa409582a2801b003413d85ad009e0ad4054c1b9054623e45f4400d8152133c00681d680a7014c083400d8b5e125400640cf81b61ddc067414d829a0b9c16c87d4829b20a416d879e8153013c13182b50cce06840588107008b0ad4333810104c602a4022404f8426013c064c4cf015d02c602580470366078a022c263014e0ad40d08101008a03240d940a9834202c40c880458c3206840f1804500e219a405481b0807325744a78039125d05160d2805302bd023e019808f02bd017e13e803300be02aa09bc51b0dbe1c242ea8552805b0aec055802c826b0ad42c083e307c206f2087c10f0fae0b643d0410f85b60b9c41540b7833e0072016c0b7005a06f205cc5a901720722085c1a50c7503fe26384c302c103a6054817e803b09f400e40e7868209f401940c78886062a057c5af0019026e0718104811b1224245803281070f7c222818b01c2071203bc077054501f60a28135054501de13d82971156037c0b04033820203ec019406d8a2a179202dc00d0055015e370817e801b015c045808d00ee026c02d800d00da0b6c45b84190eea01d409b406d801a015c045808d00ee026c02d859505b6))) (q (q (ReplayFast.packedGroup 6 0x15ec2f2855917d61604307841b0afe15d426584df00f61cdc0fb8317000e032c5b38b0707222dd200ec37900fd004600d801303c609740048001089205742bd85e50ab2008c0af810117d61604307841b0cc209f400281f90afe15d433980c7066e01c400884cf085607dc0a6839d01621b6c0b2806080370004004801302ba1604307827d0aea1e740e3831b018a11e412284b700b9004e009801b09ba069c02d401b802615340cb80010012008c03a858b051a1e8c02c827b01b203ec5f5801d06720fb41f98215004e12741d28349003207e4391827102f602a418e832b064e054c34982ff013a160c03f86110b1a0a741d380d70aaa114400d815109361afc5c4802912b61e142088928805300a40128aa9158a04c456640298f161e242e9878280371ee400d80250f021e24310878480372a8c55a8a97157a006c55040278a161ac4095401d834e0024000827b00ea162c00e860f0ae615e42be81c10ec90076004800100261c8c01187a317d611e407f854105d203ec01d80750152106c202815701b209ec0cb81c10546163400e815506ca05bc01385b10de61b0430181ae803705a400d402792c2255417d894c803b242c48680610b69004e0118001003a01543308027004619840008009003a01540148449033605ec02f80050126145419485e500260c5c04e402988920fcc0b086610af602ac04685e50682145200ec0010012008c00e860f0cc204d200ec0010012069c03a841b00b6069c006c4df038201da004c023000201d4004879d02ba057c2bd857504fa19840808005001a007419483f5010617942aa8559063603a45dd846700b90076004879d02ba003400e80ef0afe160400081990b96068c02d401d8002057c0ae857b0f3a01d421283f109ae0e842ac831b001f002c02b400d800200240ae827d02be04040118661000a15ec00680e707ea0cfc036400d80120074077800102ba16040cc85cb0afe068c3ce805a801300340d3805b03820024000819b034a01d4391817f014a0014014802f026a0034212818d00462f24138854d061e0a343d180d907ea054c00740298002002403a872302fe029409a800d084a2eec13881a70332172c269855b0016152a006c4dd001300340048034801b008c0008075001a13540564027833e0d040024023800201d4022401d800201d42128009811e0002003c03f02c5001605580328003000415a80bf03b20002001c24f000e05f2000c2b50006162c01580d1000a0004281806b0e4602bc0d381a50336068404880090ab61374269852f0a6214b431c8123010200740138023020a0384072802900d205ec397844f0296056c06f40278ef61e2c3c087790f121c9c24c401d8b16000400280030a0600ac15a80af03421c8c0d28091034e066c004855b09ba048c29680f706ee019c01c4001800a00ac15a8003006e00043ce801d00a601f400a84de800300dc00282b5005603440018197034e06940cd81a1009e00240058001004e0264064804b009a0c6c081805102aa0e1c0128063158e2b1456180431529018e5678a9707222b42028c00b0145012e01b8035834e137a013c001034e068400182b5005606940cd8009001603dc1bb811308d200e2000c1a700060ad401581a503360684004800b000a00dc02780d10b820c3c2c584230842013407b817b063619ac081847908f616e404c809100960904124809700a213c404d80270002018c05d8ac515862acc5658a95006a2a72031c0b7154d000627d80010c16317c031807302422c8c59081fd165101ce5868b0b03fa2c4a031cb39166e062457b405182520554030888b0fbe23f41b188fe804b0144031812516462bcc0128b2880c72c0c5b5802516f1014659e8125163900261a3834b0652141c133848f0012077a027c12f0c7201e40be80bd0635012e02584ed00b9012e03f83c90a760c3201bc02b0006170424684d5099e013c02d401f82fa093c18d4005856a00ac068800304e209bc131825d03a61e7400e805302ba057c00a85810aea15fc13f8119020e007c02580d301b606ec26f80ef080a108407b80d500a211ec0508153000a07a427f807301d6032c04b815509da059c06180c1010e00dc14788911126018c3df40d5861a035429d846500b9036e26a805a81a704bc235817c8197222c48688af00c21d72051c90d12122414164890280c32434480845b11fd00ae15a802b0f3a028c13e8031021600ac3ce866b014602ac13e82b5000601840f1807d02ea027c09684de813f06dc03f831b06f6049c05a407d89aa0312030c003021600ac051827f04fa098c08c807d0f3a016c015806101dd01f600a80b307f50186015813f0bd5011e5828b35040e2d1a015c003005605d4281866b00d21c72016c63902f900ae0d081a7056a07040bc802b09be107c02382830d261c7c01e402b805606745ed402b8006042c0e981c100fa19ac016848f005e06840ba82b5063613540bc819b034e10142dc813f057e1604015824f013e0d1c03084a2813f0ad418d81a10006123c174866b034e065c19b837d06ea0dec07980cb002e0fa42eb809f116d02be3ce850302ba0c6c2bf855b022e14b418640978eea0b6c3b6403d815e02b2002c005043500e600b8b768013090c0f940038012000c15a80be800700e4004801d0f3a000c15a803184e2) (ReplayFast.packedGroup 4 0x19ac0028135065200340b081eb0aea0222006c00b028a068400080070012069c335819b000a0ca409a84df03a600842e0858b050612b400f40038042170403a842507e60fbc07b85e502f6057c3d180a70bd200643d7819b03a603e426f80b900060c6a004c00b000200240af83f301dd0026005814509b60004003851d0f5a006408a83a5016613543ac8075034207040e9800901320c6c067800f174600340bd8003816a000a006c0e91776019c2a4814f0021002e003800b001a1e7400a805a802705ec0e3809e801b002c00080750342069c006803c8017001c2e0800109aa136c28e80130f3a05740af80ef0cd616042bf827d02020fc420d800500fa061c1d080950232006c19b837d01d6002c00b8469008d006e097802c80270004003851d09b6135403a81a1034a066c0e081d30012198404c806f0636033c00785f90c1e05645d180e917762ecc2a481410023005c00880251595003e20d800e80231dbc3bc80850ed9002603a804c800f000401180090892004c3ce815d02be19842bd827d020217940028007067e039c0188514800f00240008449002605742bd85e50aea008c330801b03c605ec2ac825d0022001c1e080f30a8d001e004802300261e74330800102be04040ae827d000a05ec00d81e304ba004400e812f0892)) (q (ReplayFast.packedGroup 2 0x3340244003800201d400385c10006140c30886b11776119c38e84dd0a5a10940c680388007001c00080750016051400480030ce61e740ae815f0cd615d413e806501ce001405984df001a078c18d81270026015a006c4df0042071c13780410995000e0008007001600240018021028a17042c581a10336) (ReplayFast.packedGroup 0 0x18501160ad400080750006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26004 : (runProg 6 (evenMask 217) (s26004,get4 s26004 0) p26004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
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
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h78 h79 h80 h84 h93 h100 h104 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s26004 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5025 u78 78) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u30 Z1078 30),Z6272,(R u30 Z1078 30),(R u30 Z1078 30)⟩,Z2207,Z3337⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5430 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1288,(R Z6656 u104 104),Z1288,Z1288⟩,(R u57 Z2509 57),Z3663⟩,⟨⟨Z486,(R (R Z5655 u36 36) u100 100),Z486,Z486⟩,⟨Z1586,(R (R Z6996 u28 28) u104 104),Z1586,Z1586⟩,Z2771,Z3868⟩,⟨⟨(R u80 (R (R Z807 u78 78) u79 79) 80),Z5859,(R u80 (R (R Z807 u78 78) u79 79) 80),(R u80 (R (R Z807 u78 78) u79 79) 80)⟩,Z1920,(R u121 Z2963 121),(R (R Z4843 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z5225 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1129,Z6408,Z1129,Z1129⟩,(R (R Z2290 u100 100) u107 107),Z3386⟩,⟨⟨(R u7 Z314 7),Z5487,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1390,Z6760,Z1390,Z1390⟩,Z2613,Z3716⟩,⟨⟨Z548,(R (R (R Z5672 u36 36) u100 100) u107 107),Z548,Z548⟩,⟨(R u1 Z1666 1),(R Z7238 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2837,Z4236⟩,⟨⟨(R u84 Z901 84),(R Z6012 u104 104),(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1974 u104 104),(R u57 Z3034 57),(R Z4934 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5253 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1169 71),Z6484,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2347,Z3446⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5530 u36 36) u93 93) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1437 84),(R Z6839 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2655,Z3776⟩,⟨⟨(R u80 Z589 80),(R (R Z5689 u36 36) u100 100),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1746,Z7627,Z1746,Z1746⟩,Z2872,(R Z4406 u93 93)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z6084 u104 104),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u71 Z2019 71),(R u126 (R u121 Z3155 121) 126),(R Z4956 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5328 u36 36) u93 93) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1217,(R Z6560 u28 28),Z1217,Z1217⟩,Z2429,Z3550⟩,⟨⟨(R u65 Z418 65),(R Z5581 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z6891 u28 28),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2719,Z3829⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5707 u36 36) u100 100),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7742 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u57 Z2945 57),Z4693⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z6192,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u121 Z2117 121),(R Z3258 u128 128),(R (R (R Z4992 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5047 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u30 Z1087 30),Z6292,(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2245,Z3353⟩,⟨⟨Z269,Z5440,Z269,Z269⟩,⟨(R Z1339 u94 94),(R Z6688 u104 104),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u121 Z2541 121),Z3671⟩,⟨⟨Z499,(R (R Z5660 u36 36) u100 100),Z499,Z499⟩,⟨(R (R Z1603 u79 79) u93 93),(R Z7043 u28 28),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,(R u126 Z2807 126),Z3882⟩,⟨⟨(R u1 Z814 1),Z5870,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1924,(R u126 (R u121 Z2997 121) 126),(R (R Z4847 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5231 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),Z6428,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2310,Z3415⟩,⟨⟨(R u71 Z321 71),(R Z5513 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1422 84),(R Z6808 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2632,Z3735⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z5676 u36 36) u100 100) u107 107),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u65 Z1692 65),(R Z7256 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2850,Z4328⟩,⟨⟨Z908,Z6030,Z908,Z908⟩,(R u7 Z1981 7),(R u121 Z3055 121),(R (R (R Z4940 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5260,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1175 71),Z6508,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 Z2386 126),Z3500⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5538 u93 93),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u30 Z1448 30),(R Z6844 u28 28),(R u30 Z1448 30),(R u30 Z1448 30)⟩,Z2659,Z3786⟩,⟨⟨Z599,(R (R Z5693 u36 36) u100 100),Z599,Z599⟩,⟨(R Z1761 u100 100),(R Z7651 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2876,Z4455⟩,⟨⟨(R u84 Z1004 84),Z6124,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R Z2024 u104 104),(R u126 Z3204 126),(R Z4965 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5353 u36 36) u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1222,Z6580,Z1222,Z1222⟩,(R (R Z2450 u79 79) u107 107),Z3610⟩,⟨⟨(R u65 Z427 65),(R (R Z5588 u36 36) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,Z6895,Z1553,Z1553⟩,(R (R Z2741 u54 54) u61 61),Z3837⟩,⟨⟨(R u7 Z716 7),(R Z5795 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1879,(R (R Z7749 u28 28) u104 104),Z1879,Z1879⟩,(R u121 Z2951 121),Z4719⟩,⟨⟨Z1038,Z6212,Z1038,Z1038⟩,(R (R Z2159 u46 46) u58 58),Z3317,(R (R (R Z4996 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5055 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,(R Z6364 u28 28),Z1108,Z1108⟩,Z2252,Z3373⟩,⟨⟨(R Z294 u78 78),(R (R Z5448 u36 36) u100 100),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1363 u28 28),Z6718,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2551 121),Z3694⟩,⟨⟨Z515,(R (R Z5664 u36 36) u100 100),Z515,Z515⟩,⟨(R u30 Z1608 30),(R Z7133 u28 28),(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R u126 Z2816 126),(R Z4056 u78 78)⟩,⟨⟨(R u65 Z849 65),Z5976,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1937,(R u57 Z3020 57),(R (R Z4923 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5235 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),Z6448,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2320 u46 46) u61 61),Z3427⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1428 84),Z6815,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u116 Z2643 116),Z3754⟩,⟨⟨(R u80 Z577 80),(R (R Z5680 u36 36) u100 100),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u65 Z1701 65),Z7367,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2855,(R (R (R Z4374 u36 36) u93 93) u100 100)⟩,⟨⟨(R Z942 u20 20),Z6048,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u7 Z1990 7),(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4944 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5303,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1203 u20 20),Z6524,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2401,Z3506⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5559 u93 93),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1461,(R Z6874 u104 104),Z1461,Z1461⟩,(R u116 Z2697 116),Z3806⟩,⟨⟨Z615,(R (R Z5698 u36 36) u100 100),Z615,Z615⟩,⟨Z1779,(R Z7693 u28 28),Z1779,Z1779⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z4480 u36 36) u100 100) u107 107)⟩,⟨⟨(R u84 Z1008 84),Z6148,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R Z2053 u36 36),Z3231,(R (R (R Z4970 u78 78) u93 93) u107 107)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5357 u36 36) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1226 84),Z6604,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2454,Z3633⟩,⟨⟨Z440,(R (R Z5593 u36 36) u100 100),Z440,Z440⟩,⟨Z1560,Z6900,Z1560,Z1560⟩,Z2751,Z3858⟩,⟨⟨(R u7 Z723 7),Z5824,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1897,(R Z7756 u28 28),Z1897,Z1897⟩,(R u121 Z2955 121),Z4776⟩,⟨⟨Z1049,Z6240,Z1049,Z1049⟩,Z2175,Z3321,(R (R (R Z5000 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5218,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1124 u94 94),(R Z6384 u104 104),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2261,Z3380⟩,⟨⟨(R Z298 u78 78),(R Z5455 u107 107),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1375,(R Z6738 u28 28),Z1375,Z1375⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3710⟩,⟨⟨(R Z543 u107 107),(R (R Z5668 u36 36) u100 100),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u80 Z1649 80),Z7185,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2826,(R (R Z4086 u78 78) u107 107)⟩,⟨⟨(R Z885 u20 20),(R Z5992 u28 28),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1957,(R u57 Z3030 57),(R (R Z4928 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5249 u36 36) u100 100) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1161 71),Z6464,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2342,Z3439⟩,⟨⟨Z334,(R (R (R Z5526 u36 36) u93 93) u100 100),Z334,Z334⟩,⟨Z1433,Z6832,Z1433,Z1433⟩,(R u116 Z2647 116),Z3760⟩,⟨⟨Z582,(R (R Z5685 u36 36) u100 100),Z582,Z582⟩,⟨Z1712,(R Z7578 u28 28),Z1712,Z1712⟩,Z2864,(R Z4392 u93 93)⟩,⟨⟨(R u84 Z952 84),(R Z6064 u28 28),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u7 Z1996 7),(R u116 Z3105 116),(R Z4948 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5309,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1207 u20 20),(R Z6548 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2408,Z3524⟩,⟨⟨(R u1 Z398 1),(R Z5565 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6887,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R u116 (R u84 Z2705 84) 116),Z3824⟩,⟨⟨Z623,(R (R Z5702 u36 36) u100 100),Z623,Z623⟩,⟨Z1791,(R Z7734 u28 28),Z1791,Z1791⟩,(R u116 Z2917 116),Z4640⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z6172,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u57 Z2086 57),Z3254,(R (R Z4978 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5422 u93 93) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),Z6632,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u80 Z2487 80),Z3647⟩,⟨⟨Z469,Z5649,Z469,Z469⟩,⟨Z1574,(R Z6987 u104 104),Z1574,Z1574⟩,Z2764,Z3862⟩,⟨⟨(R u80 Z803 80),Z5832,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1908,(R Z7765 u28 28),Z1908,Z1908⟩,(R u121 Z2959 121),(R (R Z4838 u36 36) u100 100)⟩,⟨⟨(R Z1074 u93 93),(R Z6256 u28 28),(R Z1074 u93 93),(R Z1074 u93 93)⟩,Z2185,Z3326,(R Z5015 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5028 u78 78) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,(R Z6276 u104 104),Z1079,Z1079⟩,Z2212,Z3339⟩,⟨⟨Z247,(R (R Z5431 u36 36) u100 100),Z247,Z247⟩,⟨Z1322,Z6664,Z1322,Z1322⟩,(R u57 Z2512 57),Z3665⟩,⟨⟨(R Z487 u78 78),(R (R Z5657 u36 36) u100 100),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1588,(R Z6997 u28 28),Z1588,Z1588⟩,(R u126 Z2800 126),Z3875⟩,⟨⟨(R u80 (R (R Z808 u78 78) u79 79) 80),Z5863,(R u80 (R (R Z808 u78 78) u79 79) 80),(R u80 (R (R Z808 u78 78) u79 79) 80)⟩,Z1921,(R u121 Z2964 121),(R (R Z4844 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5226 u93 93) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1132 7),(R Z6412 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2292 u100 100) u107 107),Z3388⟩,⟨⟨(R u7 Z317 7),Z5502,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1391,Z6775,Z1391,Z1391⟩,Z2625,Z3718⟩,⟨⟨Z550,(R (R (R Z5673 u36 36) u100 100) u107 107),Z550,Z550⟩,⟨(R u1 Z1672 1),(R Z7250 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2842,Z4240⟩,⟨⟨(R u84 Z903 84),Z6016,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1975,(R u121 Z3045 121),(R Z4936 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5254 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1171 71),Z6492,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2377 126),Z3447⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5531 u36 36) u93 93) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1438 84),(R Z6840 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2656,Z3778⟩,⟨⟨(R u80 Z590 80),(R (R Z5690 u36 36) u100 100),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1755,(R (R Z7647 u28 28) u104 104),Z1755,Z1755⟩,Z2873,(R Z4407 u93 93)⟩,⟨⟨(R u84 Z1001 84),Z6092,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u71 Z2021 71),(R u126 (R u121 Z3156 121) 126),(R (R Z4957 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5336 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1219 84),(R Z6568 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2430,Z3572⟩,⟨⟨(R u65 Z421 65),(R Z5583 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6892,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2735,Z3830⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5717 u107 107),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1817 u107 107),(R (R Z7743 u28 28) u104 104),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2947 57),Z4707⟩,⟨⟨(R u84 Z1017 84),(R Z6196 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u121 Z2119 121),(R Z3259 u128 128),(R (R (R (R Z4993 u36 36) u78 78) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5048 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1088,Z6352,Z1088,Z1088⟩,Z2246,Z3357⟩,⟨⟨Z270,(R (R Z5443 u36 36) u100 100),Z270,Z270⟩,⟨(R Z1340 u94 94),Z6692,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u121 Z2542 121),Z3689⟩,⟨⟨Z500,(R (R Z5661 u36 36) u100 100),Z500,Z500⟩,⟨(R Z1604 u79 79),(R Z7118 u28 28),(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u126 Z2812 126),Z3883⟩,⟨⟨(R u1 Z817 1),Z5956,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1925,(R u126 (R u121 Z2998 121) 126),(R (R Z4848 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5232 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),(R Z6432 u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2313,Z3417⟩,⟨⟨(R u71 Z322 71),(R Z5517 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1424,Z6810,Z1424,Z1424⟩,(R Z2634 u52 52),Z3737⟩,⟨⟨(R u80 Z573 80),(R (R (R Z5677 u36 36) u100 100) u107 107),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u65 Z1695 65),Z7262,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2851,Z4340⟩,⟨⟨Z917,Z6032,Z917,Z917⟩,(R u7 Z1984 7),(R u121 Z3057 121),(R Z4941 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5288,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1177,Z6512,Z1177,Z1177⟩,(R u126 Z2388 126),Z3501⟩,⟨⟨(R u71 Z363 71),(R Z5541 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u30 Z1449 30),(R Z6845 u28 28),(R u30 Z1449 30),(R u30 Z1449 30)⟩,Z2665,Z3801⟩,⟨⟨Z606,(R (R Z5694 u36 36) u100 100),Z606,Z606⟩,⟨(R Z1762 u100 100),Z7659,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2877,Z4456⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z6128,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,Z2044,(R u126 Z3207 126),(R (R Z4966 u78 78) u93 93)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z5354 u36 36) u100 100) u107 107),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1223,(R Z6584 u104 104),Z1223,Z1223⟩,(R Z2451 u79 79),Z3611⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5589 u36 36) u100 100) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1554,(R Z6896 u104 104),Z1554,Z1554⟩,(R (R Z2744 u54 54) u61 61),Z3839⟩,⟨⟨(R u7 Z719 7),(R Z5810 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1888,(R Z7750 u28 28),Z1888,Z1888⟩,(R u121 Z2952 121),Z4720⟩,⟨⟨Z1044,(R Z6216 u104 104),Z1044,Z1044⟩,(R (R Z2162 u46 46) u58 58),Z3318,(R (R (R Z4997 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5196 u36 36) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,Z6368,Z1114,Z1114⟩,Z2254,Z3375⟩,⟨⟨(R Z295 u78 78),(R (R Z5449 u36 36) u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1364 u28 28),Z6720,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2556,Z3696⟩,⟨⟨Z519,(R (R Z5665 u36 36) u100 100),Z519,Z519⟩,⟨Z1637,(R Z7136 u28 28),Z1637,Z1637⟩,(R u126 Z2818 126),(R (R Z4068 u78 78) u93 93)⟩,⟨⟨(R u65 Z854 65),Z5980,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1949 u46 46) u54 54),(R u57 Z3021 57),(R Z4924 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5243,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1148 7),Z6452,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2325,Z3428⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z5523 u36 36) u93 93) u100 100) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1429 84),(R Z6819 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u116 Z2644 116),Z3756⟩,⟨⟨(R u80 Z578 80),(R (R Z5681 u36 36) u100 100),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u65 Z1703 65),(R Z7491 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2856,(R (R (R Z4376 u36 36) u93 93) u100 100)⟩,⟨⟨Z943,Z6052,Z943,Z943⟩,(R u7 Z1992 7),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4945 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5304,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1204 u20 20),Z6532,(R Z1204 u20 20),(R Z1204 u20 20)⟩,Z2402,Z3517⟩,⟨⟨Z387,(R Z5561 u93 93),Z387,Z387⟩,⟨Z1464,Z6878,Z1464,Z1464⟩,(R u116 (R u84 Z2699 84) 116),Z3818⟩,⟨⟨Z618,(R (R Z5699 u36 36) u100 100),Z618,Z618⟩,⟨(R Z1787 u36 36),(R Z7696 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4524⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z6152 u104 104),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z2054,(R (R Z3232 u61 61) u64 64),(R (R Z4972 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5414,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1228,(R Z6612 u104 104),Z1228,Z1228⟩,Z2459,Z3642⟩,⟨⟨Z452,(R (R Z5596 u36 36) u100 100),Z452,Z452⟩,⟨Z1566,(R Z6907 u28 28),Z1566,Z1566⟩,Z2757,Z3859⟩,⟨⟨(R u7 Z725 7),Z5828,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1898,(R (R Z7759 u28 28) u104 104),Z1898,Z1898⟩,(R u121 Z2956 121),Z4783⟩,⟨⟨(R Z1070 u93 93),Z6244,(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2177,Z3322,(R (R (R Z5001 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5222 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1126 u94 94),Z6392,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2280,Z3382⟩,⟨⟨(R u7 Z304 7),Z5456,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1384,Z6751,Z1384,Z1384⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3712⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R (R Z5669 u36 36) u100 100),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7205 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2827,(R (R Z4088 u78 78) u107 107)⟩,⟨⟨(R u84 Z892 84),Z5996,(R u84 Z892 84),(R u84 Z892 84)⟩,(R Z1971 u104 104),(R u57 Z3031 57),(R Z4930 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5250 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1163 71),Z6468,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2344,Z3441⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5527 u36 36) u93 93) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1434 84),(R Z6834 u104 104),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u116 Z2649 116),Z3762⟩,⟨⟨(R u80 Z583 80),(R (R Z5686 u36 36) u100 100),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1729,(R (R Z7592 u28 28) u104 104),Z1729,Z1729⟩,Z2865,(R Z4402 u93 93)⟩,⟨⟨Z969,Z6068,Z969,Z969⟩,(R u7 Z1997 7),(R u116 Z3117 116),(R Z4949 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5311,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1208 u20 20),(R (R Z6550 u28 28) u104 104),(R Z1208 u20 20),(R Z1208 u20 20)⟩,Z2413,Z3545⟩,⟨⟨(R u1 Z404 1),(R Z5577 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z6888,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R u116 (R u84 Z2707 84) 116),Z3825⟩,⟨⟨Z625,(R (R Z5703 u36 36) u100 100),Z625,Z625⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z7736 u28 28) u104 104),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R (R Z2928 u104 104) u128 128),Z4645⟩,⟨⟨(R u84 Z1013 84),Z6180,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u57 Z2089 57),Z3255,(R (R (R Z4979 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5423 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1265 121),(R Z6636 u104 104),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u80 Z2493 80),Z3649⟩,⟨⟨Z476,Z5651,Z476,Z476⟩,⟨Z1577,(R Z6992 u28 28),Z1577,Z1577⟩,Z2766,Z3863⟩,⟨⟨(R u80 Z804 80),Z5833,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1909,(R Z7767 u28 28),Z1909,Z1909⟩,(R u121 Z2960 121),(R (R Z4839 u36 36) u100 100)⟩,⟨⟨(R Z1075 u93 93),Z6260,(R Z1075 u93 93),(R Z1075 u93 93)⟩,Z2187,Z3328,(R Z5020 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5036 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u30 Z1081 30),Z6280,(R u30 Z1081 30),(R u30 Z1081 30)⟩,Z2242,Z3341⟩,⟨⟨Z267,Z5435,Z267,Z267⟩,⟨(R Z1336 u94 94),Z6672,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u57 Z2518 57),Z3668⟩,⟨⟨(R Z488 u78 78),(R (R Z5658 u36 36) u100 100),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z6998 u28 28),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,(R u126 Z2803 126),Z3880⟩,⟨⟨(R u80 (R Z809 u79 79) 80),Z5867,(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,Z1922,(R u126 (R u121 Z2992 121) 126),(R (R Z4845 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5227 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1135 7),Z6416,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2293 u100 100) u107 107),Z3390⟩,⟨⟨(R u71 Z318 71),Z5505,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1393,Z6806,Z1393,Z1393⟩,Z2626,Z3719⟩,⟨⟨Z555,(R (R (R Z5674 u36 36) u100 100) u107 107),Z555,Z555⟩,⟨(R u1 Z1675 1),(R (R Z7252 u28 28) u104 104),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2848,Z4252⟩,⟨⟨(R u84 Z904 84),Z6020,(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z1976 u104 104),(R u121 Z3046 121),(R Z4937 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5256 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1172 71),(R Z6496 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2380 126),Z3488⟩,⟨⟨(R u7 Z344 7),(R Z5534 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1439,(R Z6841 u28 28),Z1439,Z1439⟩,Z2657,Z3780⟩,⟨⟨(R u80 Z591 80),(R (R Z5691 u36 36) u100 100),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1756,(R Z7648 u28 28),Z1756,Z1756⟩,Z2874,(R Z4408 u93 93)⟩,⟨⟨(R u84 Z1002 84),Z6100,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u71 Z2022 71),(R u126 Z3197 126),(R Z4959 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5340 u36 36) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1220 84),Z6572,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2435,Z3575⟩,⟨⟨(R u65 Z422 65),(R Z5585 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6893,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2738,Z3833⟩,⟨⟨Z657,Z5731,Z657,Z657⟩,⟨Z1871,(R Z7744 u28 28),Z1871,Z1871⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4709⟩,⟨⟨Z1023,Z6200,Z1023,Z1023⟩,(R u121 Z2128 121),(R Z3260 u128 128),(R (R (R Z4994 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5050 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1103,Z6356,Z1103,Z1103⟩,Z2248,Z3359⟩,⟨⟨Z271,(R (R Z5444 u36 36) u100 100),Z271,Z271⟩,⟨Z1341,Z6708,Z1341,Z1341⟩,(R u121 Z2544 121),Z3690⟩,⟨⟨Z503,(R (R Z5662 u36 36) u100 100),Z503,Z503⟩,⟨(R (R Z1605 u79 79) u93 93),(R Z7130 u28 28),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,(R u126 Z2813 126),Z3885⟩,⟨⟨(R u1 Z823 1),Z5964,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1928,Z3018,(R Z4921 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5233 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),Z6436,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2316 u46 46) u61 61),Z3422⟩,⟨⟨(R u71 Z325 71),(R Z5518 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1425 84),Z6811,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u116 Z2640 116),Z3738⟩,⟨⟨Z575,(R (R (R Z5678 u36 36) u100 100) u107 107),Z575,Z575⟩,⟨(R u65 Z1698 65),(R (R Z7357 u28 28) u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2853,Z4355⟩,⟨⟨(R Z938 u20 20),Z6036,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u7 Z1986 7),(R u121 Z3059 121),(R Z4942 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5290,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R Z6516 u104 104),Z1182,Z1182⟩,(R u126 Z2391 126),Z3503⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5551 u93 93) u107 107),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u30 Z1450 30),(R Z6847 u28 28),(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R u116 Z2694 116),Z3803⟩,⟨⟨Z609,(R (R Z5696 u36 36) u100 100),Z609,Z609⟩,⟨(R Z1764 u100 100),Z7682,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2878,(R (R Z4472 u36 36) u100 100)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z6136,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,Z2050,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R (R (R Z4967 u36 36) u78 78) u93 93) u100 100)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5355 u36 36) u100 100),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1224,Z6592,Z1224,Z1224⟩,(R (R Z2452 u79 79) u107 107),Z3613⟩,⟨⟨(R u65 Z430 65),(R (R Z5590 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1556,Z6897,Z1556,Z1556⟩,Z2748,Z3840⟩,⟨⟨(R u7 Z720 7),(R Z5811 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,(R Z7753 u28 28),Z1893,Z1893⟩,(R u121 Z2953 121),(R (R (R Z4739 u36 36) u78 78) u100 100)⟩,⟨⟨Z1046,Z6224,Z1046,Z1046⟩,Z2171,Z3319,(R (R (R Z4998 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5207,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1118,Z6376,Z1118,Z1118⟩,Z2255,Z3376⟩,⟨⟨Z296,(R (R Z5451 u36 36) u100 100),Z296,Z296⟩,⟨Z1372,(R Z6721 u28 28),Z1372,Z1372⟩,Z2560,Z3707⟩,⟨⟨(R Z540 u79 79),(R (R Z5666 u36 36) u100 100),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u80 Z1638 80),(R Z7158 u104 104),(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2821,(R (R (R Z4074 u36 36) u78 78) u100 100)⟩,⟨⟨(R u65 Z856 65),Z5984,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1955,(R u57 Z3022 57),(R (R (R Z4925 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z5247 u36 36) u100 100),Z35,Z35⟩,⟨(R u7 Z1149 7),(R Z6456 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2332,Z3430⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5524 u36 36) u93 93) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1431 84),Z6825,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u116 Z2645 116),Z3758⟩,⟨⟨(R u80 Z579 80),(R (R Z5682 u36 36) u100 100),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u65 Z1704 65),(R Z7528 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2862,(R Z4380 u93 93)⟩,⟨⟨(R u84 Z948 84),Z6056,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u7 Z1993 7),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4946 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5306,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1205 u20 20),(R Z6536 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2404,Z3519⟩,⟨⟨(R u1 Z389 1),(R Z5562 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6884,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R u116 (R u84 Z2701 84) 116),Z3821⟩,⟨⟨Z620,(R (R Z5700 u36 36) u100 100),Z620,Z620⟩,⟨(R Z1788 u36 36),Z7727,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u116 Z2905 116),Z4630⟩,⟨⟨(R u84 Z1010 84),Z6160,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R Z2055 u36 36),(R (R Z3233 u61 61) u64 64),(R (R Z4975 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,Z6620,Z1235,Z1235⟩,(R (R Z2475 u46 46) u64 64),Z3644⟩,⟨⟨Z453,Z5627,Z453,Z453⟩,⟨Z1568,Z6920,Z1568,Z1568⟩,Z2758,Z3860⟩,⟨⟨(R u80 Z801 80),Z5829,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1903,(R (R Z7762 u28 28) u104 104),Z1903,Z1903⟩,(R u121 Z2957 121),(R (R (R Z4814 u36 36) u93 93) u100 100)⟩,⟨⟨Z1072,Z6248,Z1072,Z1072⟩,Z2180,Z3323,(R (R Z5012 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5223 u36 36) u93 93) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1127 u94 94),Z6400,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2284,Z3384⟩,⟨⟨(R u7 Z306 7),Z5468,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1385,(R Z6754 u28 28),Z1385,Z1385⟩,(R u116 Z2602 116),Z3713⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R (R Z5670 u36 36) u100 100),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1659,(R Z7217 u28 28),Z1659,Z1659⟩,Z2830,(R Z4103 u78 78)⟩,⟨⟨Z895,Z6004,Z895,Z895⟩,(R Z1972 u104 104),(R u57 Z3032 57),(R Z4932 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5251 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1165 71),Z6472,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2345,Z3443⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5528 u36 36) u93 93) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1435 84),Z6835,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2651,Z3763⟩,⟨⟨(R u80 Z584 80),(R (R Z5687 u36 36) u100 100),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R Z1734 u36 36),(R Z7593 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2866,(R Z4403 u93 93)⟩,⟨⟨(R u84 Z997 84),Z6076,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u71 Z2016 71),(R Z3120 u128 128),(R Z4951 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5312,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1213 84),(R (R Z6552 u28 28) u104 104),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2425,Z3546⟩,⟨⟨(R u1 Z405 1),(R Z5578 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6889,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R u116 (R u84 Z2710 84) 116),Z3826⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R (R Z5704 u36 36) u100 100),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R Z1814 u100 100),(R Z7738 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z2939 57),Z4646⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z6184,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u57 Z2095 57),Z3256,(R Z4981 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5426 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1270 121),Z6644,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2501 u104 104) u128 128),Z3651⟩,⟨⟨Z480,(R (R Z5653 u36 36) u100 100),Z480,Z480⟩,⟨Z1579,(R Z6993 u28 28),Z1579,Z1579⟩,Z2767,Z3864⟩,⟨⟨(R u80 (R (R Z805 u78 78) u79 79) 80),Z5834,(R u80 (R (R Z805 u78 78) u79 79) 80),(R u80 (R (R Z805 u78 78) u79 79) 80)⟩,⟨Z1914,(R Z7808 u104 104),Z1914,Z1914⟩,(R u121 Z2961 121),(R (R (R Z4840 u36 36) u100 100) u107 107)⟩,⟨⟨Z1076,Z6264,Z1076,Z1076⟩,Z2194,Z3333,(R (R Z5021 u78 78) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5046 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1082,Z6284,Z1082,Z1082⟩,Z2243,Z3351⟩,⟨⟨Z268,Z5439,Z268,Z268⟩,⟨(R Z1337 u94 94),(R Z6680 u104 104),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u121 Z2538 121),Z3670⟩,⟨⟨(R Z492 u78 78),(R (R Z5659 u36 36) u100 100),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z7000 u28 28),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,(R u126 Z2806 126),Z3881⟩,⟨⟨Z811,Z5868,Z811,Z811⟩,Z1923,(R u126 (R u121 Z2996 121) 126),(R (R Z4846 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5228 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1137 7),Z6424,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2295,Z3412⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5509 u36 36) u93 93) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1421,Z6807,Z1421,Z1421⟩,Z2631,Z3733⟩,⟨⟨Z561,(R (R (R Z5675 u36 36) u100 100) u107 107),Z561,Z561⟩,⟨(R u65 Z1689 65),(R Z7253 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2849,(R Z4316 u93 93)⟩,⟨⟨(R u84 Z905 84),Z6028,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1977,(R u121 Z3048 121),(R Z4939 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5257 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1174 71),Z6500,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 Z2382 126),Z3498⟩,⟨⟨(R u71 Z361 71),(R Z5537 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1443,(R (R Z6843 u28 28) u104 104),Z1443,Z1443⟩,Z2658,Z3782⟩,⟨⟨Z596,(R (R Z5692 u36 36) u100 100),Z596,Z596⟩,⟨(R Z1759 u100 100),(R Z7649 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2875,(R Z4420 u93 93)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z6120,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u71 Z2023 71),(R u126 Z3198 126),(R Z4960 u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5352 u36 36) u100 100),Z141,Z141⟩,⟨(R u84 Z1221 84),Z6576,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R Z2449 u79 79) u107 107),Z3579⟩,⟨⟨(R u65 Z424 65),(R (R Z5587 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6894,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R (R Z2740 u54 54) u61 61),Z3835⟩,⟨⟨(R u30 Z658 30),(R Z5792 u107 107),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1876,(R Z7747 u28 28),Z1876,Z1876⟩,(R u121 Z2949 121),Z4718⟩,⟨⟨Z1032,Z6208,Z1032,Z1032⟩,(R (R Z2157 u46 46) u58 58),Z3263,(R (R (R Z4995 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5053 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1105,Z6360,Z1105,Z1105⟩,Z2249,Z3372⟩,⟨⟨Z292,(R (R (R Z5445 u36 36) u100 100) u107 107),Z292,Z292⟩,⟨Z1358,Z6713,Z1358,Z1358⟩,(R u121 Z2550 121),Z3691⟩,⟨⟨Z514,(R (R (R Z5663 u36 36) u100 100) u107 107),Z514,Z514⟩,⟨Z1606,(R (R Z7132 u28 28) u104 104),Z1606,Z1606⟩,(R u126 Z2815 126),(R (R Z3927 u36 36) u100 100)⟩,⟨⟨(R u65 Z843 65),Z5968,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1931,(R u57 Z3019 57),(R Z4922 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5234 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),Z6440,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2318 u46 46) u61 61),Z3425⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1427,(R Z6813 u104 104),Z1427,Z1427⟩,(R u116 Z2642 116),Z3739⟩,⟨⟨Z576,(R (R (R Z5679 u36 36) u100 100) u107 107),Z576,Z576⟩,⟨(R u65 Z1700 65),(R Z7361 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2854,Z4356⟩,⟨⟨(R Z940 u20 20),Z6040,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u7 Z1987 7),Z3071,(R (R Z4943 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5291,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1198,Z6520,Z1198,Z1198⟩,(R Z2396 u78 78),Z3505⟩,⟨⟨(R u71 Z366 71),(R (R Z5558 u93 93) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 Z1455 30),Z6859,(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R u116 (R u84 Z2696 84) 116),Z3805⟩,⟨⟨Z612,(R (R Z5697 u36 36) u100 100),Z612,Z612⟩,⟨Z1765,(R (R Z7692 u28 28) u104 104),Z1765,Z1765⟩,Z2888,(R (R Z4476 u36 36) u100 100)⟩,⟨⟨(R u84 Z1007 84),Z6144,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R Z2052 u36 36),Z3211,(R (R Z4969 u78 78) u93 93)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z5356 u36 36) u100 100),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1225 84),Z6600,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2453 u79 79) u107 107),Z3620⟩,⟨⟨(R u65 Z431 65),(R (R Z5592 u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1557,Z6898,Z1557,Z1557⟩,Z2749,Z3854⟩,⟨⟨(R u7 Z722 7),(R Z5815 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1894,(R (R Z7754 u28 28) u104 104),Z1894,Z1894⟩,(R u121 Z2954 121),(R (R Z4772 u36 36) u100 100)⟩,⟨⟨Z1047,Z6232,Z1047,Z1047⟩,Z2173,Z3320,(R (R (R Z4999 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5210 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1123 u94 94),Z6380,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2258,Z3378⟩,⟨⟨(R Z297 u78 78),(R (R Z5452 u36 36) u100 100),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1373,Z6727,Z1373,Z1373⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3708⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R (R Z5667 u36 36) u100 100),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R u80 Z1640 80),Z7179,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2825,(R (R (R Z4076 u36 36) u78 78) u100 100)⟩,⟨⟨Z864,Z5988,Z864,Z864⟩,Z1956,(R u57 Z3029 57),(R Z4927 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5248 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),Z6460,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2336,Z3437⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z5525 u36 36) u93 93) u100 100),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1432,Z6831,Z1432,Z1432⟩,(R u116 Z2646 116),Z3759⟩,⟨⟨Z580,(R (R Z5683 u36 36) u100 100),Z580,Z580⟩,⟨Z1706,(R Z7568 u28 28),Z1706,Z1706⟩,Z2863,(R Z4390 u93 93)⟩,⟨⟨(R u84 Z950 84),Z6060,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u7 Z1995 7),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4947 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5307,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1206,(R Z6544 u28 28),Z1206,Z1206⟩,Z2407,Z3521⟩,⟨⟨(R u1 Z392 1),(R Z5563 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6885,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u116 Z2703 116),Z3823⟩,⟨⟨Z621,(R (R Z5701 u36 36) u100 100),Z621,Z621⟩,⟨(R Z1790 u36 36),(R Z7733 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u116 Z2911 116),Z4633⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z6168,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z2083,(R (R Z3234 u61 61) u64 64),(R (R Z4976 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5420 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),Z6628,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3645⟩,⟨⟨Z461,Z5631,Z461,Z461⟩,⟨Z1569,(R Z6961 u28 28),Z1569,Z1569⟩,Z2761,Z3861⟩,⟨⟨(R u80 Z802 80),Z5831,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1905,(R Z7763 u28 28),Z1905,Z1905⟩,(R u121 Z2958 121),(R Z4818 u93 93)⟩,⟨⟨(R Z1073 u93 93),Z6252,(R Z1073 u93 93),(R Z1073 u93 93)⟩,Z2183,Z3324,(R Z5014 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5224 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1128 u94 94),Z6404,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R Z2289 u100 100) u107 107),Z3385⟩,⟨⟨(R u7 Z311 7),(R Z5473 u107 107),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1389,Z6757,Z1389,Z1389⟩,Z2611,Z3715⟩,⟨⟨Z546,(R (R Z5671 u36 36) u100 100),Z546,Z546⟩,⟨(R u1 Z1663 1),(R Z7228 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2836,(R Z4200 u93 93)⟩,⟨⟨Z899,Z6008,Z899,Z899⟩,(R Z1973 u104 104),(R u57 Z3033 57),(R Z4933 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5252 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1167 71),(R Z6476 u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2346,Z3445⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5529 u36 36) u93 93) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1436,Z6838,Z1436,Z1436⟩,Z2652,Z3775⟩,⟨⟨(R u80 Z585 80),(R (R Z5688 u36 36) u100 100),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1743,(R Z7596 u28 28),Z1743,Z1743⟩,Z2868,(R Z4405 u93 93)⟩,⟨⟨(R u84 Z998 84),Z6080,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u71 Z2018 71),(R u126 (R u121 Z3151 121) 126),(R (R (R Z4954 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5315 u36 36) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1215 84),(R Z6556 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2427,Z3547⟩,⟨⟨(R u65 Z415 65),(R Z5580 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6890,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R u116 (R Z2713 u100 100) 116),Z3827⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R (R Z5706 u36 36) u100 100),(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7740 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u57 Z2940 57),Z4648⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z6188,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u121 Z2115 121),Z3257,(R (R (R Z4991 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5427 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1271 121),Z6652,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2507,Z3661⟩,⟨⟨Z482,(R (R (R Z5654 u36 36) u100 100) u107 107),Z482,Z482⟩,⟨Z1584,(R Z6995 u28 28),Z1584,Z1584⟩,Z2770,Z3866⟩,⟨⟨(R u80 (R (R Z806 u78 78) u79 79) 80),Z5836,(R u80 (R (R Z806 u78 78) u79 79) 80),(R u80 (R (R Z806 u78 78) u79 79) 80)⟩,Z1919,(R u121 Z2962 121),(R (R Z4842 u36 36) u100 100)⟩,⟨⟨Z1077,Z6268,Z1077,Z1077⟩,Z2198,Z3335,(R (R Z5023 u78 78) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26004 ok26004)
