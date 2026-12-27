import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s33959 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457325) (lf 108857557303352) (lf 90117)) (node (lf 4228112407) (lf 7379508363183486566428) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 1026940570264436826) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772475619) (lf 5903651734897633214476) (lf 15772475619) (lf 15772475619))) (node (node (lf 106507) (lf 3490135) (lf 106507) (lf 106507)) (node (lf 12282290339) (lf 981879284283686956) (lf 12282290339) (lf 12282290339)) (node (lf 50033081294923) (lf 1103492968776024076) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411765419) (lf 5682272796012252938260) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1220629) (lf 1116978477548142603) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 954863184077553718) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 138000118644778) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 693636811892932630) (lf 8121147495) (lf 8121147495))) (node (node (lf 48932092911641) (lf 810731504266543128) (lf 48932092911641) (lf 48932092911641)) (node (lf 1405189058262908980) (lf 1035937873914544200) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1794139) (lf 675614717875765256) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 909815090625511456) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3178809) (lf 909835983359918150) (lf 1204359)) (node (lf 123705863905425) (lf 900805695837372444) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111478853765) (lf 123153758945376) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820260036) (lf 7231844329804901122060) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 112711552868493) (lf 3309923) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831877675) (lf 8412535051706494795828) (lf 58827831877675) (lf 58827831877675)) (node (lf 128657491845314) (lf 1130493676490096662) (lf 128657491845314) (lf 128657491845314)) (node (lf 69826572574827) (lf 6125039689778361270292) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117108257235077) (lf 1117009263874179083) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959873587) (lf 9150639002936354357302) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269653250196) (lf 16845045816) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2039929) (lf 82469278122006) (lf 2039929) (lf 2039929))) (node (node (lf 32437539397651) (lf 8265042148516679974936) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227824150620029082) (lf 9150639015030982262860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 7305649318299359805448) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 765702100364902436) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 9150611967044938924060) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 126452293828710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 747674507178983436) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81605370723245044590002182) (lf 3506539) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1053944579064422562) (lf 9150539922645040398388) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15906480269) (lf 1130512368456482842) (lf 15906480269) (lf 15906480269)) (node (lf 131407344877742) (lf 765693303735009300) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84023517438318590189256710) (lf 136347495825419) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363446580124630417428) (lf 8634112156672061128762) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1108007568553951430) (lf 138001997692998) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056381) (lf 747682204297248794) (lf 2056381) (lf 2056381))) (node (node (lf 18143888236565) (lf 8043744270026546003992) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732412989545260630046) (lf 8486529211176512684116) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 69825498701855) (lf 7305793433487435923464) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490073) (lf 855775192826708006) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122439) (lf 3195211) (lf 1122439) (lf 1122439)) (node (lf 12148121765) (lf 819749698637578284) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 134699302060040) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 891789696731381772) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187977) (lf 3375481) (lf 1187977) (lf 1187977)) (node (lf 1062952877763674252) (lf 1035926877858742324) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15034056848) (lf 1130496976098770982) (lf 15034056848) (lf 15034056848)) (node (lf 2056439) (lf 882786896731209748) (lf 2056439) (lf 2056439))) (node (node (lf 31337759301653) (lf 702645112269930520) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015642841239) (lf 8634040106774604464200) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332425) (lf 630578717843881992) (lf 53332287332425) (lf 53332287332425)) (node (lf 1040481) (lf 6125057710773940551712) (lf 1040481) (lf 1040481))) (node (node (lf 121506840682637) (lf 8486529178191163850776) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033730115) (lf 1008923971792142422) (lf 5033730115) (lf 5033730115)) (node (lf 15101321437) (lf 666609714423037964) (lf 15101321437) (lf 15101321437)) (node (lf 3178789) (lf 93464394399786) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155655) (lf 3211569) (lf 999910174259494968) (lf 155655)) (node (lf 18144022470681) (lf 810733702350274588) (lf 18144022470681) (lf 18144022470681)) (node (lf 97926681079912863791333380) (lf 1053962168028708954) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772442787) (lf 693631311650439180) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155085) (lf 3293529) (lf 1155085) (lf 1155085)) (node (lf 15503646887) (lf 9150611975841031946284) (lf 15503646887) (lf 15503646887)) (node (lf 58829979607107) (lf 1130534357749841932) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224444023324234301610) (lf 7453160227091591118868) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801187861) (lf 1116987273641295883) (lf 46732801187861) (lf 46732801187861)) (node (lf 1071961176664260774) (lf 9150548930943806783542) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972369477) (lf 134703328297008) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523800663) (lf 720658407509721110) (lf 8523800663) (lf 8523800663))) (node (node (lf 88520954929301) (lf 819738702581776408) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576050203) (lf 1117002666804641864) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 693629113164054536) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211529) (lf 87966836260896) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3309881) (lf 999907975907491910) (lf 1597587)) (node (lf 1335331) (lf 8265096193911231774748) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 9150621013826612281444) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099008066820014244) (lf 720652913172807692) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 774704907479523460) (lf 3457381) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90068884478223274941366282) (lf 7822257255745224917044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 182524098199564) (lf 1130511268676403222) (lf 182524098199564) (lf 182524098199564)) (node (lf 61030076833839) (lf 7305631310497920057364) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 117110136348821) (lf 1117012562409111563) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170899) (lf 1116992771602710582) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 134706147213368) (lf 48934106488855) (lf 48934106488855)) (node (lf 8120901689) (lf 82470352125974) (lf 8120901689) (lf 8120901689))) (node (node (lf 85232590831888008332066826) (lf 9150485864056349065240) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107381) (lf 8043744303011894837332) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 8781388844198808289288) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 90163711967268) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338083) (lf 9150620974244193681436) (lf 29140078338083) (lf 29140078338083)) (node (lf 118210990497987) (lf 1117021358905032810) (lf 118210990497987) (lf 118210990497987)) (node (lf 135805189808295) (lf 7453250294686092181516) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11678122118) (lf 3260783) (lf 11678122118) (lf 11678122118)) (node (lf 24741897609229) (lf 963869283820683316) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 1130534358689366042) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 8781415872393642328084) (lf 974947) (lf 974947))) (node (node (lf 100615582834835) (lf 136347898544135) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098981675319574692) (lf 1116994970223247418) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108007568553853078) (lf 1130534361910591562) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1941725) (lf 765696604954247194) (lf 1941725) (lf 1941725))) (node (node (lf 1279039888305635348) (lf 963853890657894424) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325103) (lf 1035944470044786772) (lf 12819325103) (lf 12819325103)) (node (lf 69825364418639) (lf 891787499989942280) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277083) (lf 91265371144230) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122313) (lf 3391821) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 9150422824656682041388) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745221) (lf 1130484879725854732) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 1071933684510556172) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812111379) (lf 3539321) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 1116991671688364084) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 1130512369261789222) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 891794095985967124) (lf 2056419) (lf 2056419))) (node (node (lf 48930482233367) (lf 7379472332187444281368) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802505322647) (lf 8634085142770878251080) (lf 135802505322647) (lf 135802505322647)) (node (lf 48933972287513) (lf 5903624711100845686792) (lf 48933972287513) (lf 48933972287513)) (node (lf 1729451534196801632) (lf 7453223284083444187168) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 8117288054694580748428) (lf 1035911484695953432) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14161584323) (lf 9150611998930776129622) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 7453151215494289850380) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 8781541985277836836906) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548875) (lf 3375413) (lf 130849266401336) (lf 548875)) (node (lf 10625756950164884619280) (lf 819740901605031964) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907571876035) (lf 8634103170363527299168) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139018789) (lf 7453178237092054122508) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 42334217805837) (lf 3440987) (lf 42334217805837) (lf 42334217805837)) (node (lf 11141415048) (lf 9150620983040286703660) (lf 11141415048) (lf 11141415048)) (node (lf 120410282221763) (lf 1103490770289606676) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726093) (lf 693635709696950292) (lf 15906726093) (lf 15906726093))) (node (node (lf 86321931657363) (lf 98963563118603) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124826914795126800) (lf 1008906380545622070) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531270608053633044) (lf 16845176880) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986667575) (lf 6272631657866327261206) (lf 7986667575) (lf 7986667575))) (node (node (lf 720660063086346376) (lf 7822257240352062128152) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1414164371814563866) (lf 9150548943038434689100) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610379350219) (lf 693629116385280008) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 8781532972581023940640) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3473723) (lf 872488965) (lf 872488965)) (node (lf 3422871587) (lf 8265105201110486532124) (lf 3422871587) (lf 3422871587)) (node (lf 8412634141899923931268) (lf 1053967665586847844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 738667308461096972) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828892453707908) (lf 3408231) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 129204361715875) (lf 8412616116499787612212) (lf 129204361715875) (lf 129204361715875)) (node (lf 14832738507) (lf 1130525562327777302) (lf 14832738507) (lf 14832738507)) (node (lf 110621361578709332299202606) (lf 6272631656766815633428) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7822230220957885309074) (lf 125352782102539) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550824099) (lf 7896161328929044070458) (lf 12550824099) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 1130525565414785092) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712122612) (lf 720660606532976666) (lf 16712122612) (lf 16712122612))) (node (node (lf 120409073885339) (lf 7896161310237346398232) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548461) (lf 9150548947436481200212) (lf 1548461) (lf 1548461)) (node (lf 15101304989) (lf 7305676339897124077576) (lf 15101304989) (lf 15101304989)) (node (lf 3326229) (lf 90165859516452) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 13221601413) (lf 13221601413)) (node (lf 55528894275589) (lf 85770363600924) (lf 55528894275589) (lf 55528894275589)) (node (lf 963880284776317062) (lf 1130491476527284232) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1108012517094375590) (lf 76969572433932) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288473613) (lf 3482023) (lf 3288473613) (lf 3288473613)) (node (lf 1351104630041640972) (lf 981883682330198068) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449862223) (lf 137999447556128) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 81369766428692) (lf 811059) (lf 811059))) (node (node (lf 819738705199775878) (lf 6641530511643681980440) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1499191) (lf 7896161336625625464904) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 134706147213400) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800671) (lf 855768595756941338) (lf 8523800671) (lf 8523800671))) (node (node (lf 88521223397517) (lf 8634058094784834912280) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819341473) (lf 1117009263874408532) (lf 12819341473) (lf 12819341473)) (node (lf 123710025195735) (lf 74773770731528) (lf 123710025195735) (lf 123710025195735)) (node (lf 3473693) (lf 7453376409769309945894) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205143286557491204) (lf 3375445) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125906229436549) (lf 8633995055385167888428) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101532535098123534404) (lf 1130494775330652172) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 61030076604459) (lf 7453376395475658784780) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 8486340043499488362550) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 137999850209318) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 81370840498196) (lf 1859763) (lf 1859763))) (node (node (lf 18143619751945) (lf 774702707247513624) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107989974220161174) (lf 8486529204579442917448) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769369) (lf 5682272789415183171592) (lf 66526963769369) (lf 66526963769369)) (node (lf 3219847) (lf 747685502832132128) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615890572) (lf 1116976278525575192) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235342531) (lf 1035945570495938646) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 8781316788803793485836) (lf 7181492323) (lf 7181492323)) (node (lf 3326247) (lf 5906038832) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 104460584681534) (lf 77978150488493595035746308)) (node (lf 123705863938201) (lf 837755301054070812) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111747322053) (lf 8634112177562782056544) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603338648727093284) (lf 6125039685380314759180) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 81000834017453136398098442) (lf 3211615) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1360008) (lf 1053936879261270060) (lf 1360008) (lf 1360008)) (node (lf 119860459299010) (lf 137998642249748) (lf 119860459299010) (lf 119860459299010)) (node (lf 15906480301) (lf 693635712381304852) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525670547) (lf 954873077803057159) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 8634112154473037873206) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 138001997414456) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781975) (lf 747680007421476886) (lf 16577781975) (lf 16577781975))) (node (node (lf 87971199107208) (lf 837753102030815256) (lf 87971199107208) (lf 87971199107208)) (node (lf 105015911276715) (lf 1026932872743518284) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 720650714149552136) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 909815092638990368) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3211583) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 9150593952646429409308) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1053968764158951526) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 738667310608580620) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 3342697) (lf 647185) (lf 647185)) (node (lf 8633913991695816810658) (lf 9150503893848021368884) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 112713566560397) (lf 1130493676758532122) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 747678905225494548) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1237015) (lf 128650377510923) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 963872582355566650) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068487) (lf 1130534361507938372) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056411) (lf 6272631660065350516762) (lf 2056411) (lf 2056411))) (node (node (lf 119859250954395) (lf 8634031073187070640152) (lf 119859250954395) (lf 119859250954395)) (node (lf 12684992669) (lf 981901275455766612) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 909801896485978120) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 90166933520420) (lf 3277079) (lf 3277079)))) (node (node (node (lf 73735) (lf 3342663) (lf 73735) (lf 73735)) (node (lf 12148056227) (lf 9150395803058917769260) (lf 12148056227) (lf 12148056227)) (node (lf 1035945575395639430) (lf 1103490769484300296) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500755045) (lf 76971719917580) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731940489) (lf 3473779) (lf 9731940489) (lf 9731940489)) (node (lf 130303739076749) (lf 8486529193584326639668) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101141137) (lf 134701180977188) (lf 15101141137) (lf 15101141137)) (node (lf 2056437) (lf 81369766494228) (lf 2056437) (lf 2056437))) (node (node (lf 963870385950048390) (lf 7895909108658213191704) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638307581975) (lf 954873079682203720) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 138004682096744) (lf 53332287348761) (lf 53332287348761)) (node (lf 69826438225983) (lf 1071941381091950618) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88521223348365) (lf 8412724187497681911832) (lf 88521223348365) (lf 88521223348365)) (node (lf 1556640) (lf 8634058128869695373398) (lf 1556640) (lf 1556640)) (node (lf 15034212566) (lf 6051198665889813790732) (lf 15034212566) (lf 15034212566)) (node (lf 3211553) (lf 93462246850602) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10268844169) (lf 3490133) (lf 10268844169) (lf 10268844169)) (node (lf 10847144907794593103878) (lf 8634040091381441675308) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512009) (lf 134699570102284) (lf 13490512009) (lf 13490512009)) (node (lf 1630361895557480490) (lf 909804097522712588) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161207443) (lf 1026904284635267079) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 900819988549009462) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 1130512369530224682) (lf 14295916739) (lf 14295916739)) (node (lf 2007269) (lf 6272586621870053474326) (lf 2007269) (lf 2007269))) (node (node (lf 48929945329673) (lf 8043591147639215128600) (lf 48929945329673) (lf 48929945329673)) (node (lf 66524279136309) (lf 1026930674659786824) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048137830297584173080) (lf 675614714654539784) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3285391) (lf 7231889376796291186720) (lf 3285391) (lf 3285391))) (node (node (lf 6375612447) (lf 7822194192156302082076) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 8412724223781565628506) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 675616913140924428) (lf 15504023779) (lf 15504023779)) (node (lf 3260715) (lf 104459510726712) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 155653) (lf 3506477) (lf 999907975236206648) (lf 155653)) (node (lf 6375596055) (lf 7822230220953321111580) (lf 6375596055) (lf 6375596055)) (node (lf 55530236715013) (lf 8634112174264247173210) (lf 55530236715013) (lf 55530236715013)) (node (lf 15504007363) (lf 6051225687487578062860) (lf 15504007363) (lf 15504007363))) (node (node (lf 221195) (lf 3178841) (lf 221195) (lf 221195)) (node (lf 15503515811) (lf 9150566939844758159404) (lf 15503515811) (lf 15503515811)) (node (lf 58829174317131) (lf 1130514566540247052) (lf 58829174317131) (lf 58829174317131)) (node (lf 129207851638955) (lf 5903633724897170210836) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 29139004497941) (lf 981879282806915079) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 9150539923744552026166) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 1130534359763107882) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 693636812966674454) (lf 8121147479) (lf 8121147479))) (node (node (lf 48932092846089) (lf 7379517368183718068248) (lf 48932092846089) (lf 48932092846089)) (node (lf 1405189058262908952) (lf 1053952271484534856) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 52232909905947) (lf 6051225685288554807304) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 1071944679626768416) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335431) (lf 3211577) (lf 8781560015069509140550) (lf 1335431)) (node (lf 15100813465) (lf 9150503880653881835548) (lf 15100813465) (lf 15100813465)) (node (lf 125907571875973) (lf 1117015861346893920) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820260004) (lf 7305631306099873546252) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 95118293049477) (lf 3375461) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827831894059) (lf 819754095744565300) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 1130494776001740822) (lf 1679437) (lf 1679437)) (node (lf 69826572574823) (lf 720657307461222420) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136316053) (lf 1117010363385823243) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282405043) (lf 1053942376819408950) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 138003608223800) (lf 1761367) (lf 1761367)) (node (lf 8121147497) (lf 82470351863830) (lf 8121147497) (lf 8121147497))) (node (node (lf 50031738724379) (lf 8412616101106624823320) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150619963546) (lf 1117004865827897420) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224362949183415074970) (lf 7453223270889304653832) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260687) (lf 7453250307880231714852) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 1026906485403975708) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821732469624815622) (lf 1117019159881777254) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726941383) (lf 747674507715854348) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187975) (lf 3539307) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 954862085505450036) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1130514567479771162) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913457) (lf 7231889370199221420052) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84023517546404981246148614) (lf 8456634375) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1387137825643986964) (lf 1035930176393625658) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999917328870719638) (lf 1130534361642156102) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007277) (lf 7453232287984164061210) (lf 2007277) (lf 2007277))) (node (node (lf 18143888236557) (lf 8265105198911463276568) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732696719070832476190) (lf 1026937270790029396) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 52232909938767) (lf 882780299661443080) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162395) (lf 882796790993584166) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1237127) (lf 3260747) (lf 1237127) (lf 1237127)) (node (lf 11611185285) (lf 7896044227642150830124) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745223) (lf 1103512759717183496) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642341) (lf 909804095509299212) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1319057) (lf 3408249) (lf 1319057) (lf 1319057)) (node (lf 8707709974640019669132) (lf 9150620987438333214772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15034024080) (lf 137999849750566) (lf 15034024080) (lf 15034024080)) (node (lf 2023651) (lf 882786897804951572) (lf 2023651) (lf 2023651))) (node (node (lf 48929945346069) (lf 9150287705672744402968) (lf 48929945346069) (lf 48929945346069)) (node (lf 100617327796375) (lf 963880278936961096) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 630578721601978376) (lf 66526963769429) (lf 66526963769429)) (node (lf 991345) (lf 6272631663363885400096) (lf 991345) (lf 991345))) (node (node (lf 103914386137229) (lf 1026904285441196056) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033746499) (lf 9150593984532266614870) (lf 5033746499) (lf 5033746499)) (node (lf 15101321377) (lf 7010429357724455305228) (lf 15101321377) (lf 15101321377)) (node (lf 3195173) (lf 999892582073303082) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286727) (lf 3244337) (lf 111057654333496) (lf 286727)) (node (lf 10625473221738958618640) (lf 9150395794262824747036) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 97926681115941660810297348) (lf 1117012562409291866) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8634112179769926238370) (lf 693631312187310092) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 42333143965709) (lf 3342681) (lf 42333143965709) (lf 42333143965709)) (node (lf 127005875298467) (lf 1026915281496997932) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 1103475377126588436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224435015574619766954) (lf 675621313871790100) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 83417800140907063963435012) (lf 94566456066055) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695672337) (lf 963870384271835190) (lf 62125695672337) (lf 62125695672337)) (node (lf 48933972254741) (lf 134703462531120) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 7453205264187376533526) (lf 8523800631) (lf 8523800631))) (node (node (lf 84122774184073) (lf 9150404799263056248856) (lf 84122774184073) (lf 84122774184073)) (node (lf 32439015923739) (lf 109959619412040) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224275482) (lf 7010456377123196321800) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227913) (lf 87967910002720) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3359035) (lf 1071967769371410506) (lf 1597603)) (node (lf 2617548835) (lf 954848890426392604) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 1035953267077333092) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 8781370831999322030092) (lf 1892455) (lf 1892455))) (node (node (lf 918820095555379332) (lf 3506533) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 90068884532267569981440010) (lf 837768495193604148) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495237412451287052) (lf 1130512368188047382) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438324303) (lf 720657310145576980) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117110136283269) (lf 1117015860944044043) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550856883) (lf 900822187572265018) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 138004682096696) (lf 52232641372183) (lf 52232641372183)) (node (lf 66527500640313) (lf 6051252716781923729434) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85232590957989897410068490) (lf 900803496814116888) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107373) (lf 8265105231896812109908) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 747672308155727880) (lf 14832853149) (lf 14832853149)) (node (lf 3195157) (lf 909817289648767012) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275619) (lf 1053928082228723740) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007083520195) (lf 136347898544240) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720846534) (lf 765688908372852748) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 963869284760207412) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 1130496975696117792) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 882786895388868628) (lf 974931) (lf 974931))) (node (node (lf 118207768879251) (lf 136348502573176) (lf 118207768879251) (lf 118207768879251)) (node (lf 1098981675319574676) (lf 102263038017594) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798001593970114710) (lf 138003608223832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1941693) (lf 8781415875692177211418) (lf 1941693) (lf 1941693))) (node (node (lf 1279038238836817932) (lf 9150548914451132366872) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819292335) (lf 9150621005030519259220) (lf 12819292335) (lf 12819292335)) (node (lf 105784551419033653416149022) (lf 909801897425715208) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293467) (lf 999890383050047526) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9739988966106397196292) (lf 3440973) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 837764097147093036) (lf 15369281669) (lf 15369281669)) (node (lf 48933166948361) (lf 1130485979237498892) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040712) (lf 882782498684698636) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 98964503134260) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 1130514568285077542) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 891794097059708948) (lf 2056403) (lf 2056403))) (node (node (lf 31337759301641) (lf 7822194189957278826520) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968320663) (lf 1008916275210747976) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865689) (lf 666607515399782408) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162371) (lf 738678305724858400) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939732) (lf 9150620972045170425880) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15235326147) (lf 1026938371241181270) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 666609716570521612) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 93465468403754) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 122052770775096) (lf 286739)) (node (lf 10625756950164750401552) (lf 9150404801462079504412) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 117111747289283) (lf 1026943867859796064) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727339076) (lf 693631314334793740) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 80999653353768227677749252) (lf 3490139) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1360036) (lf 1035922480751755308) (lf 1360036) (lf 1360036)) (node (lf 129206375243971) (lf 1130514567077117972) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726061) (lf 693635710233821204) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190675) (lf 1116991671687872523) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124826914795126800) (lf 8486529194683838267446) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531272257522401300) (lf 138004682096688) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130791) (lf 738672805482364950) (lf 16712130791) (lf 16712130791))) (node (node (lf 720660063086346376) (lf 7896044216647034552344) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1414162721943142426) (lf 9150593979034708475980) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610379350171) (lf 6051252706886319079432) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 891800693055733792) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 963856089681149980) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 1117018059967430756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808365607) (lf 7231862344203410636812) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 139271) (lf 3457383) (lf 139271) (lf 139271)) (node (lf 129205167055019) (lf 900818889037381684) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906480331) (lf 137998776467478) (lf 15906480331) (lf 15906480331)) (node (lf 110621361574202983892762670) (lf 738671705970737172) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7822230218758660702340) (lf 1117019159478976523) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824083) (lf 8634031091878768312378) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 134703328591940) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712122612) (lf 7231844337501482516506) (lf 16712122612) (lf 16712122612))) (node (node (lf 120409073868947) (lf 8043735262827291246616) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548445) (lf 963886876946251860) (lf 1548445) (lf 1548445)) (node (lf 14832804045) (lf 765686709349597192) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 90166933258276) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3227975) (lf 11074183301) (lf 11074183301)) (node (lf 10773132750418740527108) (lf 1116978477951549468) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035937878814244998) (lf 1130496974085505032) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1108016365720617126) (lf 882782497342357516) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 2214731785) (lf 3359091) (lf 2214731785) (lf 2214731785)) (node (lf 103915460059301) (lf 981883683269722164) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101173961) (lf 1130534359092019232) (lf 15101173961) (lf 15101173961)) (node (lf 679987) (lf 1071938082557001748) (lf 679987) (lf 679987))) (node (node (lf 963853893275631750) (lf 6862891440528599253016) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638441930791) (lf 8265096218100487585864) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106603545) (lf 138004682096728) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523735135) (lf 909811792090693658) (lf 8523735135) (lf 8523735135))) (node (node (lf 86322065875085) (lf 981868289167409176) (lf 86322065875085) (lf 86322065875085)) (node (lf 1556668) (lf 116556689178708) (lf 1556668) (lf 1556668)) (node (lf 123160269373654) (lf 5534689831825006821388) (lf 123160269373654) (lf 123160269373654)) (node (lf 3490077) (lf 909818391173873702) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205143287027277830) (lf 3391829) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8412526040113556504708) (lf 9150503889449974857772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101532535098123517960) (lf 1103475376589717516) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1630363545429098570) (lf 891789697939456012) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 4228243499) (lf 837769593765707830) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 1130534359494672422) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 1071938082557329428) (lf 1728691) (lf 1728691))) (node (node (lf 31338296188949) (lf 6862999526919656341528) (lf 31338296188949) (lf 31338296188949)) (node (lf 1107986125593821334) (lf 8634103157169387765832) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426767385) (lf 5903633718300100444168) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227907) (lf 7231871362397781671968) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 83571340345368) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 1117010363386036310) (lf 14161633475) (lf 14161633475)) (node (lf 6913024067) (lf 5682272791614206427148) (lf 6913024067) (lf 6913024067)) (node (lf 3162411) (lf 6979780656) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 891820484265033796) (lf 1204357)) (node (lf 10805813393) (lf 7822320292945868685340) (lf 10805813393) (lf 10805813393)) (node (lf 125907840344261) (lf 1053965465624068192) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307497681093) (lf 6272613637970259607564) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 95117487743109) (lf 3277151) (lf 95117487743109) (lf 95117487743109)) (node (lf 1343624) (lf 1116987273641852972) (lf 1343624) (lf 1343624)) (node (lf 128656552321218) (lf 1103512760522489876) (lf 128656552321218) (lf 128656552321218)) (node (lf 1067481769849749676) (lf 693635713455046676) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283283) (lf 112157702848523) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 1035927977370370102) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269653364884) (lf 134703730999352) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781943) (lf 765694403246637078) (lf 16577781943) (lf 16577781943))) (node (node (lf 87971199090824) (lf 7527172385566955733016) (lf 87971199090824) (lf 87971199090824)) (node (lf 105015911276699) (lf 9150611993433217990732) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 6125057697579801018376) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 87967910264864) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3244351) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 1008892086894460956) (lf 11476983971) (lf 11476983971)) (node (lf 47833655337027) (lf 9150639029324633423974) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214782563847118798918) (lf 738667311682322444) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385055) (lf 3359083) (lf 385055) (lf 385055)) (node (lf 1053937981860438178) (lf 8043735278220454035508) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 15906480325) (lf 1130494776270176282) (lf 15906480325) (lf 15906480325)) (node (lf 131407344877742) (lf 747678905762365460) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832447000599) (lf 1117021358502264843) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339638464533) (lf 9150548933142830039098) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976533143) (lf 1130514570432561222) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056379) (lf 738675004505620506) (lf 2056379) (lf 2056379))) (node (node (lf 981886983818403986) (lf 954846691403137048) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564735) (lf 8634085149367948017748) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 891787497708126216) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293463) (lf 765703199876530214) (lf 3293463) (lf 3293463)))) (node (node (node (lf 188423) (lf 3408201) (lf 188423) (lf 188423)) (node (lf 15369281699) (lf 8043600165833586163756) (lf 15369281699) (lf 15369281699)) (node (lf 1646665) (lf 1130514566271811592) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 76972793659404) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805715085) (lf 3506547) (lf 10805715085) (lf 10805715085)) (node (lf 846771849111306380) (lf 1026919678603984948) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15034056904) (lf 137999715860516) (lf 15034056904) (lf 15034056904)) (node (lf 2007267) (lf 999880487445397524) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 8043483061248158040088) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 9150539933640156676168) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882121) (lf 5460866824533992112136) (lf 66526426882121) (lf 66526426882121)) (node (lf 14093884494345342271550) (lf 855768597501820954) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 103914654638229) (lf 1008889886931681304) (lf 103914654638229) (lf 103914654638229)) (node (lf 1540256) (lf 9150566962934502342742) (lf 1540256) (lf 1540256)) (node (lf 14967062742) (lf 6124985642184786214924) (lf 14967062742) (lf 14967062742)) (node (lf 3244321) (lf 882798990016774186) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13490069641) (lf 3539285) (lf 13490069641) (lf 13490069641)) (node (lf 10847144912193109417990) (lf 9150548925446248644652) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13490495625) (lf 137998104985612) (lf 13490495625) (lf 13490495625)) (node (lf 131407546245347) (lf 8781559983183671934988) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 12013756563) (lf 1026904286984699928) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 900819989488533558) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 1130514568553513002) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 693636809208578070) (lf 2007253) (lf 2007253))) (node (node (lf 48932092846101) (lf 8412526029114077249560) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279136281) (lf 8634112164368642523208) (lf 66524279136281) (lf 66524279136281)) (node (lf 103972048106303450790821912) (lf 7305586267904576503816) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3293443) (lf 765699903489130528) (lf 3293443) (lf 3293443))) (node (node (lf 2080595991) (lf 8043555121041219354652) (lf 2080595991) (lf 2080595991)) (node (lf 55530236715075) (lf 8634085152666482901082) (lf 55530236715075) (lf 55530236715075)) (node (lf 15772459235) (lf 675616913677795340) (lf 15772459235) (lf 15772459235)) (node (lf 3309867) (lf 104460584468536) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3522861) (lf 108858631045176) (lf 286725)) (node (lf 6375858207) (lf 7896017197248293535772) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 1035947768579670106) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 6125012663782550487052) (lf 15504007331) (lf 15504007331))) (node (node (lf 352267) (lf 3227993) (lf 352267) (lf 352267)) (node (lf 12282355879) (lf 9150593961442522431532) (lf 12282355879) (lf 12282355879)) (node (lf 50032947060803) (lf 1130525561656688652) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224444023324234498250) (lf 675621311724306452) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 46731190542357) (lf 981879285827190828) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 954863185017077814) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 16442130480) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 8781343815899115896854) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252200188107210772) (lf 8412535036313332006936) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1405189058262892568) (lf 9150639012831959007304) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 52232909840411) (lf 6272586614173472079880) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 882793492458700832) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3227961) (lf 999907975236354118) (lf 1597575)) (node (lf 15100813457) (lf 7896161312436369653788) (lf 15100813457) (lf 15100813457)) (node (lf 125908377247941) (lf 8634112179761805312100) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099004218327990436) (lf 7453205258689818394636) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112711552835717) (lf 3391845) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827831861283) (lf 9150404814656219037748) (lf 58827831861283) (lf 58827831861283)) (node (lf 42336231399437) (lf 1130496975025029142) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 720657307998093332) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516339626117) (lf 117656200593419) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550840499) (lf 1116992771199991862) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 16442523704) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121032793) (lf 891795195497594902) (lf 8121032793) (lf 8121032793))) (node (node (lf 50031738740763) (lf 8633977029991542095896) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224218816401005428890) (lf 112158642667596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305051) (lf 738665111585325064) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 765702102512386084) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 8634112140179386712092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 1117021358502314090) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941351) (lf 765688905688498188) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433745) (lf 3162479) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 8043744285419708792884) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 1130525562596212762) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210993) (lf 7305676346494193844244) (lf 7584210993) (lf 7584210993))) (node (node (lf 84023517546408279848181766) (lf 9060728944) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1387139475112755220) (lf 1035930177333149754) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1108007568553951382) (lf 1130525565817438282) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007261) (lf 8781397861293667696666) (lf 2007261) (lf 2007261))) (node (node (lf 15944730714125) (lf 8412679151501408124952) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732696719070564040734) (lf 9150611997831264501844) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825364451415) (lf 882780300735184904) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195163) (lf 891803990382542886) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1368199) (lf 3342667) (lf 1368199) (lf 1368199)) (node (lf 15369347237) (lf 8043618180232095678508) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964745) (lf 1130534357481406472) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454227529) (lf 76971719983116) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 1062952877763625100) (lf 9150639001836842729524) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 134701314932774) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 8781532965983954173972) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768329) (lf 702645113209454616) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642742935) (lf 9150548940839411433544) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 5534689829625983565832) (lf 53332287332377) (lf 53332287332377)) (node (lf 991329) (lf 7231862355198526914592) (lf 991329) (lf 991329))) (node (node (lf 121506572181645) (lf 9150611964845915668504) (lf 121506572181645) (lf 121506572181645)) (node (lf 13356277955) (lf 8486529212276024311894) (lf 13356277955) (lf 13356277955)) (node (lf 15101304993) (lf 7231790286609372577804) (lf 15101304993) (lf 15101304993)) (node (lf 3227941) (lf 93465468141610) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3260721) (lf 122052099637304) (lf 155659)) (node (lf 87046200935750735069642768) (lf 810733703289798684) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 112713432342723) (lf 119855224062042) (lf 112713432342723) (lf 112713432342723)) (node (lf 1876069) (lf 7231817308207136849932) (lf 1876069) (lf 1876069))) (node (node (lf 24740957888517) (lf 3359067) (lf 24740957888517) (lf 24740957888517)) (node (lf 8486322024707295297670) (lf 8634112148975479734316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 134700106973204) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444022773874507946) (lf 6051225691885624573972) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 83418980732527781374738436) (lf 94567060717612) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369121227842879504) (lf 8634058111277509328950) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1531272257522516036) (lf 16442392624) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798679) (lf 720658409657204758) (lf 7986798679) (lf 7986798679))) (node (node (lf 88520954929289) (lf 819738703521300504) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414164371814629418) (lf 1117002667207360584) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224209946) (lf 7305604282303086018568) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260681) (lf 882793493800976416) (lf 3260681) (lf 3260681)))) (node (node (node (lf 873787397950718084) (lf 3391803) (lf 122052770775128) (lf 873787397950718084)) (node (lf 2885984291) (lf 9150539909450900865052) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 1053967664647323748) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616135) (lf 6125057699778824273932) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 918828891648401540) (lf 3539301) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129204361732267) (lf 7822320306140008218676) (lf 129204361732267) (lf 129204361732267)) (node (lf 182524098150412) (lf 1130514567211335702) (lf 182524098150412) (lf 182524098150412)) (node (lf 110620845065368920025317422) (lf 720657311219318804) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6641530511650192507012) (lf 125351842578443) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388643) (lf 9150485882748046737466) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 134703328460868) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543862660726840) (lf 6272613645666841002010) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 102814874558611) (lf 7822338305145354944536) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 8634040113371674230868) (lf 12685107357) (lf 12685107357)) (node (lf 15101305045) (lf 747672308692598792) (lf 15101305045) (lf 15101305045)) (node (lf 3227925) (lf 90165859450916) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (node (lf 29140078338053) (lf 1053928083168247836) (lf 29140078338053) (lf 29140078338053)) (node (lf 127008023060679) (lf 1130480481410842632) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720846502) (lf 765688909446594572) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1140957193) (lf 3309935) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510458404) (lf 8265123228703135580212) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989319) (lf 1103490771094913056) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 891794094777827348) (lf 974899) (lf 974899))) (node (node (lf 118209782161559) (lf 136347898544139) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857884217955877012) (lf 1116994970625966138) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 16442523736) (lf 53332287348821) (lf 53332287348821)) (node (lf 1810621) (lf 891797393312710682) (lf 1810621) (lf 1810621))) (node (node (lf 1279039888305586188) (lf 963853891597418520) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911309487) (lf 9150639019429028773972) (lf 105015911309487) (lf 105015911309487)) (node (lf 105785658228184424395685918) (lf 909801898499457032) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3375389) (lf 91266444886054) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79791760533807327459983364) (lf 3457357) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 8486403088396713525292) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 1130488178260787212) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044872) (lf 882782499758440460) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 1116991672091082804) (lf 4228259887) (lf 4228259887)) (node (lf 5839151171) (lf 137999850078246) (lf 5839151171) (lf 5839151171)) (node (lf 2056371) (lf 909808494495481876) (lf 2056371) (lf 2056371))) (node (node (lf 48929945346057) (lf 774702706307989528) (lf 48929945346057) (lf 48929945346057)) (node (lf 855784546461073558) (lf 9150593976835685220424) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769417) (lf 7305577260705321746440) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 8781388857392947822624) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939724) (lf 1053925883205468184) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13624729795) (lf 1035945569556414550) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 8191020978444014092300) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 107756703383600) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 1071978764487606328) (lf 548883)) (node (lf 88521223381137) (lf 819740902544556060) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907840311491) (lf 9150612004428334268512) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339044) (lf 8781343810401557757964) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 81000833945388945089052676) (lf 3539291) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11141415048) (lf 1053936878321745964) (lf 11141415048) (lf 11141415048)) (node (lf 129207314784459) (lf 1130525562193559572) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676941) (lf 7231817312605183361044) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108257235091) (lf 98964502642699) (lf 117108257235091) (lf 117108257235091)) (node (lf 1369155862660497424) (lf 1026920778115612726) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 117112149942421) (lf 134703328297016) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130775) (lf 738672808166719510) (lf 16712130775) (lf 16712130775))) (node (node (lf 87971199107220) (lf 837753101091291160) (lf 87971199107220) (lf 87971199107220)) (node (lf 105016045559979) (lf 1008918475173527628) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510733373595) (lf 720650710928326664) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 891800694129475616) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 9150548916650155622428) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 125352782200932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 56631493189671) (lf 7305649320498383061004) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 253969) (lf 3178857) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 9150485879449511854132) (lf 129205167022243) (lf 129205167022243)) (node (lf 13758980237) (lf 1130534358420930582) (lf 13758980237) (lf 13758980237)) (node (lf 131407411994799) (lf 7231862348601457147924) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7822230220957683957892) (lf 126452293746699) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6863008549520194945170) (lf 9150539925943575281722) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609976631447) (lf 138001863475268) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040052) (lf 7305631313796454940698) (lf 2040052) (lf 2040052))) (node (node (lf 102265051635858) (lf 8265096191712208519192) (lf 102265051635858) (lf 102265051635858)) (node (lf 12685058221) (lf 8265123246295321624660) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 765686710423339016) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 7453376408669798318116) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 13221666949) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 7822230229749414133804) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466154191170060422) (lf 134699301666824) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 891789696731316236) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473609) (lf 3391859) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 9150593965840568942644) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758963857) (lf 1130494776941264932) (lf 13758963857) (lf 13758963857)) (node (lf 1666396739890462770) (lf 855765297222058004) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7896026202252887867526) (lf 7379400274593406222360) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638441930775) (lf 8412670170690432434248) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348809) (lf 138003608305758) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523735103) (lf 84668301377562) (lf 8523735103) (lf 8523735103))) (node (node (lf 103914386186389) (lf 9150566928849641881624) (lf 103914386186389) (lf 103914386186389)) (node (lf 12752224416) (lf 1117009264277127252) (lf 12752224416) (lf 12752224416)) (node (lf 123160269373654) (lf 5682263784414951669772) (lf 123160269373654) (lf 123160269373654)) (node (lf 3522845) (lf 8781559997477323096102) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10268778629) (lf 3424597) (lf 10268778629) (lf 10268778629)) (node (lf 1368103) (lf 9150539918246993887276) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1130496974353940492) (lf 13490512069) (lf 13490512069)) (node (lf 1630363545429098538) (lf 891789699013197836) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10403111059) (lf 3277185) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 9150422830154240180278) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 138000118251562) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 6051225692985136201750) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 48930482233365) (lf 7379508360984463310872) (lf 48930482233365) (lf 48930482233365)) (node (lf 1107989974220062870) (lf 1026930673720262728) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 103972048137830297584173128) (lf 6051207670890045292552) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3252619) (lf 747685504979615776) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 1116976278928293912) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 117656200806486) (lf 15235375299) (lf 15235375299)) (node (lf 7181459523) (lf 6051207673089068548108) (lf 7181459523) (lf 7181459523)) (node (lf 3195179) (lf 130849266139184) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 891820485338775620) (lf 1335429)) (node (lf 15100813469) (lf 8412616103305648078876) (lf 15100813469) (lf 15100813469)) (node (lf 112713432342661) (lf 9150639026026098540640) (lf 112713432342661) (lf 112713432342661)) (node (lf 125909316706469) (lf 720652909414711308) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 95118293082253) (lf 3318163) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 94566456623148) (lf 1400875) (lf 1400875)) (node (lf 128657491853515) (lf 1130534358286712852) (lf 128657491853515) (lf 128657491853515)) (node (lf 1957999) (lf 8781343814799604269076) (lf 1957999) (lf 1957999))) (node (node (lf 99516339658901) (lf 1117004865827602443) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187619) (lf 1035927978309894198) (lf 3557187619) (lf 3557187619)) (node (lf 1098995421161226388) (lf 138002265882680) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577650871) (lf 891795194289455126) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 7822320290746845429784) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 1035940071998275660) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675210) (lf 6272631650169745866760) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162383) (lf 1071944679627096096) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3277119) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 8486529180390187106332) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 1053968765098475622) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 8781388846397831544844) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647199) (lf 3441003) (lf 647199) (lf 647199)) (node (lf 1053944579064430763) (lf 8265096207105371308084) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 13758931085) (lf 1130496975293464602) (lf 13758931085) (lf 13758931085)) (node (lf 16040935598) (lf 747678907909849108) (lf 16040935598) (lf 16040935598))) (node (node (lf 47832446984211) (lf 136347495825415) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387139475112869924) (lf 9150593969139103825978) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804653068439) (lf 138001997561926) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056429) (lf 7305649328194964455450) (lf 2056429) (lf 2056429))) (node (node (lf 119859250946194) (lf 9150539907251877609496) (lf 119859250946194) (lf 119859250946194)) (node (lf 69823216705591) (lf 9150593983432754987092) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 74772696727560) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 91263223595046) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3457353) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 819749697698054188) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 134699301928968) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642343) (lf 1071933684510490636) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187981) (lf 3539315) (lf 1187981) (lf 1187981)) (node (lf 1062952877763674276) (lf 9150611980239078457396) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 123158994157712) (lf 1130525563267301412) (lf 123158994157712) (lf 123158994157712)) (node (lf 2007251) (lf 81370840236052) (lf 2007251) (lf 2007251))) (node (node (lf 18143619768341) (lf 8412417942723020161048) (lf 18143619768341) (lf 18143619768341)) (node (lf 93696104703966975552176150) (lf 954873080621727816) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106505241) (lf 6051162634893771505672) (lf 48934106505241) (lf 48934106505241)) (node (lf 1040505) (lf 855768598575562778) (lf 1040505) (lf 1040505))) (node (node (lf 121506840682645) (lf 9150593950447406153752) (lf 121506840682645) (lf 121506840682645)) (node (lf 1597507) (lf 8412724221582542372950) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 6272559594774731063308) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 93464394334250) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13490135177) (lf 3359063) (lf 13490135177) (lf 13490135177)) (node (lf 88859811120685952352403462) (lf 8486484153190006341676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514207752328) (lf 1103490769752735756) (lf 110514207752328) (lf 110514207752328)) (node (lf 131407411962059) (lf 76972793987084) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161240211) (lf 83570400100359) (lf 14161240211) (lf 14161240211)) (node (lf 11745452199) (lf 918834387058524214) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 138000118513706) (lf 14698602707) (lf 14698602707)) (node (lf 2007221) (lf 693636809745448982) (lf 2007221) (lf 2007221))) (node (node (lf 31338296188937) (lf 810731503327019032) (lf 31338296188937) (lf 31338296188937)) (node (lf 66524279119897) (lf 1035937872975020104) (lf 66524279119897) (lf 66524279119897)) (node (lf 103972048137830297584074776) (lf 7453160220494521352200) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3318163) (lf 882793492458635296) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 8633850931400998748188) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 9150593986731289870426) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 675616915825278988) (lf 15369789635) (lf 15369789635)) (node (lf 3375405) (lf 107758045659192) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 548869) (lf 3178801) (lf 1071965570347876408) (lf 548869)) (node (lf 1318945) (lf 8043591149838238384156) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 1053962167089184858) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772442819) (lf 6272586616372495335436) (lf 15772442819) (lf 15772442819))) (node (node (lf 614411) (lf 3277145) (lf 614411) (lf 614411)) (node (lf 15503581351) (lf 1008900882987483180) (lf 15503581351) (lf 15503581351)) (node (lf 58829979623499) (lf 134699570495500) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444023324234498218) (lf 7305586274501646270484) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 46732801155093) (lf 94565516541963) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 8412679167994082541622) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 16844783664) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 6051252714582900473878) (lf 8523800679) (lf 8523800679))) (node (node (lf 84628054252196339615170568) (lf 8633895965198249279512) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1531963) (lf 1053952272424058952) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 693629112627183624) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 891800691847659552) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3277113) (lf 108858631192646) (lf 1335443)) (node (lf 1008894837687255184) (lf 8043735265026314502172) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 117111747289221) (lf 1035953266137808996) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074083391570215076) (lf 720652912099065868) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552966797) (lf 3424613) (lf 112711552966797) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 819754096684089396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 182524098199620) (lf 137998776074262) (lf 182524098199620) (lf 182524098199620)) (node (lf 69826438324327) (lf 7231844334202947633172) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117108525670533) (lf 1053962166686400519) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170915) (lf 100064014762038) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 16845176888) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121032761) (lf 909809595080851478) (lf 8121032761) (lf 8121032761))) (node (node (lf 85231410240267290920763402) (lf 900803495874592792) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1548475) (lf 1117004866230616140) (lf 1548475) (lf 1548475)) (node (lf 14832853205) (lf 738665112659066888) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 765702103586127908) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 1035913683719208988) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 128651317084266) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 765688906225369100) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433735) (lf 3244399) (lf 1433735) (lf 1433735)) (node (lf 26941055131661) (lf 8265105214304626065460) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 137999044902938) (lf 5302214727) (lf 5302214727)) (node (lf 7584161841) (lf 765693306419363860) (lf 7584161841) (lf 7584161841))) (node (node (lf 84023517546408279781031942) (lf 8456634379) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 99517816152213) (lf 1053944575842664506) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108003719927611542) (lf 138002266128458) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007229) (lf 7305676349792728727578) (lf 2007229) (lf 2007229))) (node (node (lf 18143888187405) (lf 8634040080386325397528) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325111) (lf 1026937271729553492) (lf 12819325111) (lf 12819325111)) (node (lf 69825364451359) (lf 891787498916200456) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244315) (lf 909818389160460326) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1630343) (lf 3375437) (lf 1630343) (lf 1630343)) (node (lf 12148056197) (lf 8633913990591875072044) (lf 12148056197) (lf 12148056197)) (node (lf 57729259986953) (lf 1103463281961631756) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 76972793724940) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1543675923) (lf 3473785) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 1053941277307781172) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 137999849816102) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 7453376399873705295892) (lf 2023603) (lf 2023603))) (node (node (lf 31338296188951) (lf 6641602569237720039448) (lf 31338296188951) (lf 31338296188951)) (node (lf 135802505322663) (lf 963880279876485192) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865737) (lf 5682263782215928414216) (lf 66526426865737) (lf 66526426865737)) (node (lf 925793) (lf 7305649331493499338784) (lf 925793) (lf 925793))) (node (node (lf 6936696433977169445004) (lf 1026904286380720152) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13624713411) (lf 1026938370301657174) (lf 13624713411) (lf 13624713411)) (node (lf 123709958095008) (lf 7305577262904345001996) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162407) (lf 1071950177184972842) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286731) (lf 3309873) (lf 6980042808) (lf 286731)) (node (lf 10625756950164884652048) (lf 7896026204447548293148) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111478853827) (lf 1117012562812010586) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139264581) (lf 7305604284502109274124) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 42333143932933) (lf 3391835) (lf 42333143932933) (lf 42333143932933)) (node (lf 11208532105) (lf 1035922479812231212) (lf 11208532105) (lf 11208532105)) (node (lf 99740291233317385788735498) (lf 137998641856532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726117) (lf 6125012668180596998164) (lf 15906726117) (lf 15906726117))) (node (node (lf 83418980840614172431630340) (lf 94566456066059) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1369155862660497452) (lf 9150566945342316298294) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1531272257522515988) (lf 16845045808) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986798647) (lf 720658410730946582) (lf 7986798647) (lf 7986798647))) (node (node (lf 88520954912905) (lf 7379535382582227583000) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414164371814629402) (lf 954875278705459276) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558295504352788506) (lf 693629115311538184) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 882793494874718240) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 954848891365916700) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 9150639028225121796196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616103) (lf 6272631652368769122316) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 918828892453732493) (lf 3359079) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 129205167038635) (lf 8265042163909842763828) (lf 129205167038635) (lf 129205167038635)) (node (lf 13758980293) (lf 137998776336406) (lf 13758980293) (lf 13758980293)) (node (lf 110621361578709332567638062) (lf 8781370836397368541204) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7822122132367603810436) (lf 1117018059967332363) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 9150503897146556252218) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 138001863344196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712122612) (lf 720660605996105754) (lf 16712122612) (lf 16712122612))) (node (node (lf 120407060603027) (lf 9150503878454858579992) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548469) (lf 963886876006727764) (lf 1548469) (lf 1548469)) (node (lf 15101305037) (lf 765686706665242632) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 90166933192740) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 11074117765) (lf 11074117765)) (node (lf 55528894341157) (lf 1116978477548830748) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 1130488177992351752) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071983720075411622) (lf 8781415867995595816972) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 2214731789) (lf 3342703) (lf 2214731789) (lf 2214731789)) (node (lf 1351106279510458380) (lf 8634058110177997701172) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731143) (lf 1130514567882424352) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 909808493555744788) (lf 811091) (lf 811091))) (node (node (lf 118209782145171) (lf 6346382606463792283672) (lf 118209782145171) (lf 118209782145171)) (node (lf 1098981675319459988) (lf 918844282663174216) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 48934106603593) (lf 16845176920) (lf 48934106603593) (lf 48934106603593)) (node (lf 1126034063100707004) (lf 84668301312026) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 88521223397525) (lf 8265123213309972791320) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015844192430) (lf 1053958869493825620) (lf 105015844192430) (lf 105015844192430)) (node (lf 105785658223678075989245982) (lf 999873890375893000) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440925) (lf 1071947978161717286) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205138888510980100) (lf 3490125) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125905692565637) (lf 9150485875051465343020) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 1130491476795719692) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925227) (lf 8781532961585907662860) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 8264979114614571089974) (lf 7449485359) (lf 7449485359)) (node (lf 5839151123) (lf 1130525563401519142) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 999880487445659668) (lf 1859795) (lf 1859795))) (node (node (lf 48932092846103) (lf 9150359763266782461976) (lf 48932092846103) (lf 48932092846103)) (node (lf 1107989974220161190) (lf 1008916276150272072) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287234073) (lf 666607517547266056) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 747685502295261216) (lf 3195139) (lf 3195139))) (node (node (lf 8117414155484147122316) (lf 9150638986443679940632) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161600707) (lf 9150621006130030886998) (lf 14161600707) (lf 14161600707)) (node (lf 6778806339) (lf 666609717644263436) (lf 6778806339) (lf 6778806339)) (node (lf 3309863) (lf 108856349229104) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548899) (lf 3473717) (lf 130849266532408) (lf 548899)) (node (lf 10805813401) (lf 7822257242551085383708) (lf 10805813401) (lf 10805813401)) (node (lf 125908377182403) (lf 1026943868799320160) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 6051252709085342334988) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81000834017446539126980612) (lf 3162463) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11141415048) (lf 9150638997438796218412) (lf 11141415048) (lf 11141415048)) (node (lf 129207314768067) (lf 134700107366420) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906676909) (lf 7305604288900155785236) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339626131) (lf 1116994970222805003) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 9150611981338590085174) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 134703462531128) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 747680005273993238) (lf 16712130743) (lf 16712130743))) (node (node (lf 84122707067016) (lf 9150422813661565763608) (lf 84122707067016) (lf 84122707067016)) (node (lf 103916399583387) (lf 8486529206778466173004) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066955) (lf 720650713075810312) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 8781541979780278698016) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3162431) (lf 4630585349) (lf 4630585349)) (node (lf 12013838499) (lf 963856090620674076) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 1117018060370149476) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 65428391780391) (lf 7453223273088327909388) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 385041) (lf 3309929) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 918833287546896436) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 121509793849541) (lf 1130491477735243802) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040935654) (lf 738671708655091732) (lf 16040935654) (lf 16040935654))) (node (node (lf 7822230220957885309060) (lf 128650377510919) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 954865384040333370) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1103512763743715396) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056427) (lf 720660608680460314) (lf 2056427) (lf 2056427))) (node (node (lf 119857237680274) (lf 8412670144302153367576) (lf 119857237680274) (lf 119857237680274)) (node (lf 12685058205) (lf 9150566961834990714964) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 891787497708060680) (lf 14832738461) (lf 14832738461)) (node (lf 3227927) (lf 891802893152731172) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 13221798021) (lf 13221798021)) (node (lf 11611185315) (lf 810742498443296812) (lf 11611185315) (lf 11611185315)) (node (lf 1035945575462789254) (lf 1103489669972656136) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 62129454243941) (lf 909804095509233676) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288604689) (lf 3424627) (lf 3288604689) (lf 3288604689)) (node (lf 103915460010125) (lf 1008905281033994292) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101173905) (lf 1130514568150859812) (lf 15101173905) (lf 15101173905)) (node (lf 2023669) (lf 882786895388934164) (lf 2023669) (lf 2023669))) (node (node (lf 963870386017198214) (lf 7822122132363240767512) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 31339772698647) (lf 8634031099575349706824) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769431) (lf 1130534363252768862) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523604031) (lf 84669375119386) (lf 8523604031) (lf 8523604031))) (node (node (lf 103914386186381) (lf 981868290106933272) (lf 103914386186381) (lf 103914386186381)) (node (lf 12752224416) (lf 8412697199984778100822) (lf 12752224416) (lf 12752224416)) (node (lf 15034212570) (lf 5903624713299868942348) (lf 15034212570) (lf 15034212570)) (node (lf 3178785) (lf 91266445148198) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13490004101) (lf 3473749) (lf 13490004101) (lf 13490004101)) (node (lf 10846928735012479320070) (lf 8486466138791496826924) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514274869385) (lf 134699570036748) (lf 110514274869385) (lf 110514274869385)) (node (lf 1630363545428901930) (lf 8781541968785162420236) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12013723795) (lf 900803497418096664) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 837769594705231926) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 1130511270018580522) (lf 14698586323) (lf 14698586323)) (node (lf 2040053) (lf 6125012669280108625942) (lf 2040053) (lf 2040053))) (node (node (lf 31337759285257) (lf 7822230218754297856024) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813337) (lf 9150611991234194735176) (lf 31339772813337) (lf 31339772813337)) (node (lf 103971162662587912732344344) (lf 675614714117668872) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3260675) (lf 765699900804775968) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 6641602571436743295004) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 1117010363788755030) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 106993846205060452603936802) (lf 6272568601973985820684) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3244331) (lf 6980042800) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 107759119564868) (lf 1597573)) (node (lf 10805780625) (lf 900805694897848348) (lf 10805780625) (lf 10805780625)) (node (lf 125908377215173) (lf 1117015860944175200) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497435301) (lf 720652909951582220) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112710479126669) (lf 3514795) (lf 112710479126669) (lf 112710479126669)) (node (lf 25841543503907) (lf 1116987274044571692) (lf 25841543503907) (lf 25841543503907)) (node (lf 1053962173263995074) (lf 1130488178931875862) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 62129856929895) (lf 6051252713483388846100) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117108525703317) (lf 112158642372619) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 1053942375879884854) (lf 3557187603) (lf 3557187603)) (node (lf 9003002017000365523092) (lf 16442392632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1117028512710705334) (lf 82469278056470) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 32437673631771) (lf 7896107267041817853976) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150620029098) (lf 9150621000632472748108) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675162) (lf 738665108900970504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 747687701855387684) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483200005) (lf 3309887) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 1026906484464451612) (lf 15235080355) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 1117019159479058534) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526567) (lf 6272640659568023879692) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647215) (lf 3457387) (lf 647215) (lf 647215)) (node (lf 1053944578930204834) (lf 954862084565925940) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14832738445) (lf 137999044509722) (lf 14832738445) (lf 14832738445)) (node (lf 16040902830) (lf 747678908983590932) (lf 16040902830) (lf 16040902830))) (node (node (lf 84022336846697872777953286) (lf 136348502524016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387139475112869908) (lf 1008908579568877626) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 135804116066455) (lf 1130525565549002822) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056413) (lf 738675007189975066) (lf 2056413) (lf 2056413))) (node (node (lf 1286173) (lf 954846692342661144) (lf 1286173) (lf 1286173)) (node (lf 69823216705567) (lf 1008922873220038740) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701911) (lf 74773770469384) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408153) (lf 1071947978161651750) (lf 3408153) (lf 3408153)))) (node (node (node (lf 581639) (lf 3162443) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 9150404810258172526636) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259987013) (lf 1130525561388253192) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243913) (lf 882782497342423052) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10805715081) (lf 3252619) (lf 10805715081) (lf 10805715081)) (node (lf 1062944631225090188) (lf 1026919679543509044) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13691846800) (lf 1130534359360454692) (lf 13691846800) (lf 13691846800)) (node (lf 2007219) (lf 1071938082557067284) (lf 2007219) (lf 2007219))) (node (node (lf 13745439023113) (lf 8633778871607937433624) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841255) (lf 8265105225299742343240) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882073) (lf 6272523563778688778248) (lf 66526426882073) (lf 66526426882073)) (node (lf 1040497) (lf 84669375381530) (lf 1040497) (lf 1040497))) (node (node (lf 103914654638221) (lf 1008889887871205400) (lf 103914654638221) (lf 103914654638221)) (node (lf 4765294659) (lf 8634085150467459645526) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 666609713886167052) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293473) (lf 93465468076074) (lf 3293473) (lf 3293473)))) (node (node (node (lf 7379382255801213173892) (lf 3424599) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419427) (lf 8634058105779951190060) (lf 11745419427) (lf 11745419427)) (node (lf 1663051) (lf 1130512367516958732) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 1071933684510818316) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7748434236364146507923) (lf 83571944325144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226795) (lf 9150503894947532996662) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 1130525563669954602) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 7453178242589612261398) (lf 8523817079) (lf 8523817079))) (node (node (lf 48930482233353) (lf 9150395792063801491480) (lf 48930482233353) (lf 48930482233353)) (node (lf 1405154423445291032) (lf 9150620998433449492552) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 103972048137830297449857048) (lf 675614716802023432) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3326211) (lf 891800691847594016) (lf 3326211) (lf 3326211))) (node (node (lf 6375596059) (lf 774704905331245084) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 9150612001129799385178) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 675616916899020812) (lf 15369789603) (lf 15369789603)) (node (lf 3440941) (lf 107759119401016) (lf 3440941) (lf 3440941)))))))
set_option maxRecDepth 524288 in
private def p33959 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1140c6815700fe11e42a04583857243a42c18d028573027c4fd8a8b0e761ce437686e1196a0ae41e78373051229f454086571ab10ae639c809f06060f2c6798a5b06ae34aa04fca8321d2340c042873b0e721cdc04f890b14d62a6415188bd018a0c0c1e58cf31a2629843bc8cd320ae355c69582b906ae32d246bc8f311a522f68748d03013e2434410c74107b6092e07180c8813f027c5418739010a20846ab8583018a0b9c1818cf31a26017412545838e760f3c1a8836519e6017411782f104ee1f9c3b688071a26160c1864821810a027c0318a830e76436415c83cf06a20d94679805d045e0bc413b87eb0eea1e8406087e1819603222c1c0cb0913018c06442b9a1b21ce439b82e7060643ac6798d1319920174871858501a20ae46a44381896a127215cc49d096a3222128c0e501d6434a04fc5831aae32d402d8a830e72027c06282e705fe344c681808504971de482b8cd2813f32d454189fb15161cec39c87370dda1b841e783511a560dcc03282810572340c3f08cc901d6094412583dd013e12846a4424b8f6a1dc43b787b30eda1e4c075808500b6092c0178019045a337c029804f051e32746448c65019a0714049425180b604fc0b78d528497016c3d987b50eda1dc4410876f091209cc1c0825119be092c00c44898dda0cdc83d837f051e05ac632425184e60e041288cde813f332439d8737091212145338a71034627f404f80c887031d741c047e19a56016c3a0873b0e721bb436c81bd003603940778c9d06960584139813f19be1ecc19d876d10420dfa2c1ccb500b62a0c4fd87410e761ce437686d921b217142c180870b0a33240de90e90036009c07280ef1a06327445e83cf06a2051c695834b0f6609cc3b68cdf0fc208b4129c33b007e094a45ec7390e7606e454180c505ce344c3bc90e319a603440e88c888f071df43f745838b8a16e44fd8a8b0e761ce439b86eb0dc2352483e90e90a96340c5318a790bda19cc45e878311ae160c66481bd005212822c1c58307161d4481d50ed8fde03043be87a4a1d71cec39c90e4a1d31cec39b90e785fe0af2541c74115060f6a870c22f04ed2a0e39c8a83199207fc864d0571aad2a0e39c90e921ce175c6ab49fb8e722a0c86b90e105ce0c0c17f8cf31a26340c02e822f010a432405a830d100e1db43f982a721ce355c2eb90e9199206940f9819f19a608744fd50e98e761ce40dc81bd043a03d466981f51969439e39d8739040607fc65a8cc921cb03d40de50c98e7a1ce437486d90ef2334c82b8d5721b2438c06880d51912319486480ad097a1882871c30d0182201c86ec8eb0f391de639d873901ae0c34403880d0eda1de43ce87dd018243646ab85d70bba083c0df90dd03723322870ca8321bf1cec1e750dd837e07040e18c9d1912436e02680a8a1b31ce439b84cd0992350c83e8d48818f1cec06383cea1af1cec86ac0c5079d432639e86e90db20124025862695071cf437486e10db2354c8648a830c421cbc6ac8a6f08c6350c82c82890c99434e8658cc8952f434454f4a838e7a1ce439b86e90dc21b64310872f0836104454b8a8314e6127c2438d48a1a31d7c54d50cf8e7e1bac36c841f0a3125c64b8875f12d94336134907aa1971cec39c81bca193354c695872b1ab1431e37d84190b66146285ad0b51055431637d8732847b08f411f86f4813f0ecc2db809ea18701e40cc50c1829a0dca85fc1a30391204e4778812a1771bf485d50bd8e1a10f429650bb86460d2a38bc717215942e611b802c903b23cc40e50b78df613d42da811f0a3542d64798810a16713a4287487582760d6a3e7c7cf11ca21d2446c88d11e61f323e0c0e307b51e163c287c095172a2c3ae8735151142c6449889f106542be479888ca15b1bdc39750ab90fe16243c18890a15314b4853c87110fb23cc43e50a5867e428e3e7881591ca2052850c4eb0b15427e01380290c15027e10d809f03d942763888559213704ec297509987661d3a84bc2ff056d425617e82baa1271be431087490a3142462a7908f89ce1432846c01b005210ba845c3a120ea422611a908785fe0aea169c23505a60ada842c53b0a6603fa841c5ad044d42061a380f1025941fe1f68498a0fb0fb4250507b8dfa0ebc1a44b9d831203b40964b97972e2e665cc86570cc62e7a5cccba30cb22e725cbcb9b173219745cb5079862241de3f388eb100d0e9639d83ab074941d639d83a4a0e714ec2e9483791d620da229c3b10e9d114603384530e321142838c06101be063c03f506f90aa41b646587b8a0d70ea41928348846f08dc11c86f48a871c642a1906980ce114a833c06708a1419606f818d044d317e2c0905718bd225e4758896a0c703b409747358dee1cd2830c5e309c5417e39b873b168d15262a486e50a8541762f2874e8bc317843a74c5f98b6161462f505b8a8a150c38c9058a0a30f9c828505980ce11d41f28452a0af178c2eb505580c211e4229505380c2038423d807ea0a312bc24c504f88f21142826c47909c509c6138825f005914d629a8194a09716dc1dc874ea09316dc3a7504786020af2822c23b056d410e2438676914b23bc45250418b5e1d3a81fc4870b1d40f63239032a07717b436a503989b20322478c8f311e140de07e81b6a06b13e427d802ca06708ec17e828ca06316ec817c4eb0b11) (ReplayFast.packedGroup 6 0x1e1c00b876d109e11023c0c0b310c6116c41086e10dd219540118ce305de1cdc3c08c4f19820b1c5468a93151f1a845474cc199a231c463f8c4d21b2133c6644c4f80fa33b23c0c73901ae03540688c6f189a415c6aa40b388b6208437086e90caa43ac6718023016634bc65a8d4f20760bbc39c873719821e0406b80d518a2313c62d8c5f0ce2300a660c4cb099e34ea3c0ccd10e761ce439b878119d2330469d90d90ce21fac5a08c030eea069469a47818f0243643f78cc90efa316c42b90d28f031cec39c8737197633ac33883e31682300c22081a510b203043c087a699931f9c3f7876d0efa1e1c42b8cc89a9f20846978cd10046338c1778ce119f2314c26780d5207633ec1f18441109e215c3b6877d0f0e1fbc037800504f134f63f581ff0eea34d63d080c09a5f1cec39b82ff057a0b541484cdb81821e743d0876d0eea1e1c4298cc9999201ba059c8210dc21ba432a802319c601f40598ced19b5344646f885299b701f4671882100461cec39b847b19b61b0c6888d0099b71b8436c872f0e7e1bac28c873d0dd2188439d873713d2309c5e48c3f0ad633f46a78d2f05fe0af430882d519b533b622d8cd10dc21ba432a82ef0e7e1bac36c847b0a321cbc69a86c313d234f45e48c3f100e15ac3b68ced0fce436269accd11a8234d467884cf07be436422090dd8fde227442b4d3d8e761cdc61c8b4305420c42668c05d00be33a2059c0d910421b8437486550046338c06b80b31a7a1ce439b90572076334466786c30ce230e269ec0630e72415c06482ff199502ce05982ef1aaa437469e807d008a018c3a0873d0dda1bac37486e10db211ec310854102ae054c1a8802701da09ec149834b19c20b5413950dd8e761cdc6888cfe9aab02cc22d82ef21ba33bc86c87e71a46352c6aa876d0e561b0c45a866ca1bb02cc17786eb0dc21b6469e90d919d233c43988ced0a82339c395852517dd436611782789a7b02e4059845b0fce1fbc3b6877d116a215c86c8d191a7a350439586c30cd9436622d8441088a0f7c292847b1a5d434e1f18440a193128c056503b8e721cdc1c04d5985422d0a6abc3e30a56111a683c7391a0d344617f82bd05aa0a4a687c21d0bad341e29d85da99c7208467180230e6e1b8436c8d071aae1cc4688862f1a1e1cac6218c3b0d4230fa6abc6e90dc2193254ac737151e355c54a4821860601944104d578d4e2a72005c085058e03440054d5381d633ca6a4c06b000604fa189c3130181350e049830d0f2a34e6476880899e733cc06047b791be1eda689c7b71a07237c3d04cf38f4641b409f4cd380ca0322189c7a50626203e3be880e998b415c6698cc50406327a669c1fb03fe32c2664c0070881002e17787390e6e0c3487188070016016c02f876d194a32ac3f9907d055219c46564cb58106021465e4c6583b2436a541c86109191ece47587b294f301ac538c0c121ba1e1a535c6c31a011f2646587c8818f11d4218409f94ce1f5a011c0c714e2027c3a0873d0e761cdc16e82ff0582008c06449058a82054a128c2eb00ba438a063ca79013e344c16a8d0305d2021416187410e76031c0df89fd1992094418183cf06ca0f6c65a828f00b607ec63280d51209094653c809f1a26094463280d505aa340c679822f00ba031c0df89fd1992013c53880ab05d20214161830d100e1db425e84b50ed61fcc69c8d49054e00dc1f081a100311de63bc87e6920b1ce453590e284a329e404f82d51a0633cc11780c7037e27f4664804f14e202ac68982e900c234ac541825100fe134c113425180ba056c0c68cb504a20d5c0fd890495072a0c6694cdf83f604fa64ec30306e5031e0638a71079624340644a0f83a227f2063ca79013e344c5078c6501aa01645418cd305aa340c17482c30e76031c1e783031a5633cc117830d100e202c3b687750fce1e2c13b8357196a337c0a880ed193a00cc0bb806a99bf01640ad818900d600cc64e4a0f9506334c53c809f1a260b5468182e9009e29c416187390dd61b84695828f19e608bc81d8cdf031a085c1118cb51aa6175c1ab8d570a8a149c5074cdf80ba018403f845b1ab243243f387ef0eda1df44038857061a02e482984791a72350c1ef8cdea193017413c863108f2350a81dc06114e20f2c0644cdf8c621102644c76d100e0c32545c8eb0fcd2a0e10389fa950323b43e24a79813e218e3a0873d0e761cdc17082e505fe218a538c09f0e821cf439d8737018a037417082e510c708d4160409fa1d2340c04f89fb1a260b1c64480db21d2340c4fd8d13013e0b1c64482c519be013c05481d1199206fc4314a6ba1b24322431c09f21d2340c4fd8d13058e32241628cdf009e02a4056873910c612d46a485852191299e475884e90c7344c1638c8910c612d46a44a6581821f14531c8ed0f3d218e68982c71912076464e80e9010a128c39c9057097a355c69c90d903fe0f840d4848b0f92232c4314a618fae083252dc05d04ee082c3f388eb0fad27f639d8739037127ee3a083da921b1bb4370806300ca0dcc063490b81da0542482c13f04ee1ee63dc88cb0fd9240e09f806b117b1ecc3bcc8eb0f0d160e3ec82b991da1eaa04fd0e91a061ce439d809f14ca1cdc53f82a3120a240c54180850dd61b8415c8583018a0f2c689877919a6415c6ab90d921c6034406a8c8918ca)) (q (ReplayFast.packedGroup 6 0x175c1638cb11532171c53f484f816627ec39c8cc48c67208405989fb034a0bfc37086ed06e61cc40118739109e07ec101863306ae331439c8737219627f4077821d042e175c67f8c950ce2249e0b089868c671ce465f86331a45213e41080b313f6069417f86e10046132c67187390e6e1bac4278cf50ce2002c63d8a0f197e415c69185851a4215142938bd8909f208405981a505fe1b8437683730e62008c6718357109d235e0239070909f1ba4370864d0f2a19c468087c58d8618bc58d47958e6e2c8c58f86a316311cc601180b319c6208439b86e10db20c2c670867119ce33c439886c30e4e31123c0c73903f6080c65d8cef0c67343c4fe45c18d860c52185c2ff034b1cec37686e106e60f3a059c8210e761cdc2e080b310420694319830b19d51dd647687948617208401187370e7241f41854637a07631c2319c0230166069439c87370c5e18cc83e8d468c67008c31c862f1a8109464038314834b43ac05988210046069465d862f198d06960118251016620840d286710e721cdc3ba8cef1a0e0c2e674862d19e1069601182510ce2132c23f90eb196a02cc67182ef00ba08bc31786390f8a0e2c1858633034a1db440386c5062906963ce87f30182069415546338e721cdc60486a3180d0c2e16190eb0e721cdc06580d701aa03441858637180e18cc5a2878108f2350231bcc7f1a0e3212319cc5f18a10e2e31786330c6e08bc33882ef0e821cf439c873705521fcc3b68807061e1a8c54c8c0920be0b7413285870716091c61886150daa235c45147c58046094433887390e6e1dd62c28753181109468758cb50166008c67182ef10421ce439b8ce1197a017431c8cf920fa341c3e28cfb19fe132c0ff858501821e743b68807062a1a8c34f8c08816743ac0118ce305de208439c8737016641f46838251124e338467f8cbd19f6134404387c500ba341c67f81ff0eea438a3e2c0630196035c06a80d11996314c4278c748eeb341c67f858503fe021c02e90eb05861dd406080cb01aa03446298c75168a11e43c047758586021c02e879f0f421dc43ba87c510c21fac13d827906a2004c00b90d70352122c0df84a3012202bc63a49278e761cdc2e0c2ff057a0b0412b829284a302cc68390eb0046338c17788210b8209443388a6b1976249c6774a6b810a017411790d905521fa449bc8ed0fe9249e011882119c602cc2e082510ce21ce439b86e90dc216143268c0284a3021468387370e7241f48758063198633ac6a281ff09a2094406580d701aa03446678c5b1906213e0c680450d4b11e403f45c1810a341c39b873920fa43ac17782c3058a0b1c35286c3061617046618ceb1a8a07fc02e90d909a243b2399cd030fd5170639c8737099619c442785c100ba1ccc49345c1899619c4427808514d617043ba87eb21b233c2463c21d07b5170639c87370f42231c06086b303fe17040fc85c719722fec65b804f01ba0874054484f810a321466e8cef009e017406e80ad21b2128c25e87e91a621dc41f08a828d4b341c87582ef0d4a132c33886ad118e1dd43f5884f19de241602e90d8909f1ce439b8937180e4364399c58519751a9616382c50586021468387370e7241f41778c8319d6335c6a2805d21b2013c26887e90fd61dc43ba87c50f42231c35682a10e6e1ce483e90eb19860bbc06e80a91a0e06fc6a284d103fe03040d380d701d2333c6328c92816743ac0118ce310421ba43708655109e1ccc0598905058a0b0c0428cd105de1ce439b86c316820c2c1508c3d18061a9406e903b14ee03040d28cc694ef0214668879f0f421dc43ba88610fd643646748ceb19aa0f8c246804f2191241639d87371ab230e2059c733109e02144108cd121d6008c67182ef016632ec11790d90fd21dc43fa82a90ce240ec66140b3909e1ccc059882119a21b84374865521d6008c67182ef01ba40ec53b8a7d16861e044824a7d8d86351a53bc7370ce21b1461c490599d6316c86c80d520f11cce427882119a21b84374865521d6008c67182ef10c61ccc53b8905010a31c46368c6f21b2035c0f990ec94ef133c63f8905858e29da399c0b319c6008c39c89050e66134426790571a7d241603187390dd61b8406580d501a2313482b818d00fe006c482473390c6213c05988210dc21ba432a8ce30e66008a53bc737151a2a4c3508a948e67334487582ef0e721bac37086d920ae29ac1638a7d152629b43998541152229dc2e2855b1a9529ae0428c7118da321469e90d8909f2084668802319c60bbc5358c0519c233e462984cf01aa330463a8c4f109d33de0f981c3018202543ce88eb0f2533066608a6b104230146298cf91a9e118467b8cfd81ba12f4676c051015933065358821180a314c67c88631a9e313e2328cfc980b1cec39b82ff057a34bc4314a6b8166018c3a0873b0e6e29ac17f82bd0582218c00e80d900fe06341ed4a6b8166208437086e90caa43ac0118ce3197a03843c08a6b16852d1602280a896831cec39b8b450d422d025a1c73b0e7230145a181a3148d1e0603187410e7e1e0403f818d031607aa3c0c7410e7e011402381ee8167208466886e10dd219540118ce305de116c059886321d21e0463a8ce119f20344267884f18a601f439f86eb0dc21b6423d8d010e5e33f428c86c3179227a42b58c3e909f00c4664806f04f2) (ReplayFast.packedGroup 6 0x232c3b4489b9196226a443c8cb110d209e46588268fbb232c3ee476f91da1dba423c8ed108d1f8e47687e28ed323d43b446d591ba1b52469c8db0da9228646c86d48eff234c36a45f7914217da00cc77f00311dee3bd80188eef1ddc00c47738ee600623b7c76f00311dae3b58018951b034c02c8a8c989f01746274cbb81d6016c66f47158e2a431265cc053210132de033904e996b03848264cb381c64182311c6f90c450d3637e834c9963019481e46878e6e1a1a146c06505190e8639d83a08a371bec28d459f8e72167a345c7370d15168639c85a08b471ce42d1459d8e7216720abc06302ad0566031815880ff018403f415580c605520a9c06302a5188637c86208c531be431446258df21892313c6f90c4d148637d85208a3b1bec28e45198df6146228fc6fb0a3d1a2639b86888d1b1cdc34646858e6e1a121a5c6fd06950d3e37e834e86931bf41a443a38e760e8a1cfc73b073d1156033845488af019c22b47138e2642b2657c6fd20d532b61f690669957019481942d785ae1d3a654c3070191329e0bf820c951b2a34035490b80c606244854ca58c0e00b2651c0ed02a3018c0a84ca18d221d3a400c8d110013256260905c99071a646414c938d2a1d3a0f4c063031a05420f3c1e90e9a079a397c7150e5d32261768c8581ae0c323facd390fe9320e1d882dc8ba7178c2e94c7f8ece084263dc5dd09c51166033845895ef175c2ec84fd0b452a4e07184de907f227441f47eb85ee01740fe87eb15ed1fbe54987ee98eb1d341e94c7186ae240a432c84110c91f0e47587c298df020406882cb0076024a636c029086931ae226854698cb012c829483b85961e8e06890e284f3017413c40c18f4603023f5c7eb10751ebe46587ae98bf02140594c5b94ce1e1a629ca8110a12c363d58307161922c631d88d5116131461f18b448e671ccc0604c4f85e24382626c85110c323b4430479d80b203043ce88eb0f0e01bc0028b1e8b9f1d642e748538182344c0a047a181821e743d088eb11be1e1c429806d000e10fa61ec365079d30e602c800700dd30c629185da98130d644814c0786b202ca602c031012d2d0e06a84c716851e2e3c588df10160c52601c3650ca12fee18386bc8f4f1e9c0604bd980b205940a04b458ce2123a5a1c4671683016466d492782ca249a591c79d01812c7e8768278963341dc18a48d591de235436a4b0d8e6e1af2578c05915e12bde1c483c080e701640394af1806a01aa573c16501a60bac4814acf80b200dc236806c92070164567889d0fde09dc009800512052b3e02c878f0f763522399c73304f520f6465883c95331edc3e34a6380320304531876e8ff722743fd4a9583fa020c54a484991be212242cc84110b12a561e081a7107e2a4e44e87ca8f3f1e7c0604a8d8716082a541c75d186929fe02c80cd012601b453ec30b0f2d0a9e1c482a694ef13ac2dd858a94d716ec60b4a0f810a0a9a4e8d0cb01de07c24c3c7370e76223a416c8ef1059249e02c80d303ea082c09f87b70fb51e6e3fd889d0f3524363ae8ae6911f08ec17e82c090e723bc44747a58f4a0302427c8ef10e520ae18d833e90430c6c1c746a58d4a1eaa3f5c8df0fd643823f9c763188d1f9e18d833c8f8b0eec3d5c74107a51e56183800a8f03036c632477d8f5623b43c446a58e76002c18383cf1042002c183890d0e821bb4370837307b61df414c829301be063402486a48efb1ba437087370ca21b023b8c0d916891db647587f28c6f237c3f5438b8fb60c2e46f878a834b059410540b380b60304689814680170c2c410838b19d6008c67180b30e6e1ce483e8ce9099e328c4fd81a505fe1e04670800b0c6d0c2e18580b30046338c17788210e721cdc37686e90dc201741b981a505fe1dc483e84a10caa00a41ee83e721961db46558ca9194a133c31c90d90fde1df442b844108ba32ba3b6c7370e7241f43b68cf51a3232fc26781fb001640ec63d476d8e6e1ce483e83570eda33e431c8b1d0d422c6a3b6c05d05de1cec87087e70eda201c3ca80d1130e18e458e8af10d420a841874771904202cc37086ed06e60e2c0118ce3195a34741ab87708f2b0bbc39d830d062a0a843508af68ee31ba4370864d0f8a351a319c8f310550c2e05988210c661dc41858ca48ee318cc1c580b31042008c39c87370dd21b843b8907d0caa1e541858ce08f2b1cdc39c907d0dda1b841b990df05fe33e467a863906ae2c623b8c30b19f518ce1c580b30046338c17788210e6e1bb4370808506e627ec86b8633195a33ac68e805b045e0d5c87087e90ee21fd415482c3058a0b1c66b8c8318ca013c0548c93042e249a319c82101661b841c5802319c61ce439b86e920fa195437086ed06e61cdc3ca884f0c66171c1ab8d26930f1ce439b907d093a12d463f484f8e721cdc6758cf120fa1b0c674862d18711cc61548c890fe51b663fa8d39062118ce39b86e90dc2193465985c78d8618bc61c438b8e62008c26580b319c6208439c87370dda1b841b989fb21ae069417f8633194a329c33885c7001631ac5078c9f07160b0c1628ca1009e02a410e85d71962161436c8b0c871719c404382ef071629aa36cc7410e721cdc37686d9042e07644e8834b06ee2b3a2e3c023016620844fd81a505fe18cc652867119c61ce439b884f13fa283c10e886318d6))) (q (q (ReplayFast.packedGroup 6 0x1d8c8d0c75d1715467e5ae875d16b546762f68616a33732ac14a51999d9e3b4c3388ec0a1c7438c21f51979bd605b46e951958d1a1a4424c51938b0a122a3cdc2c70f35283e02981328f37024c3cd8a0ea323191c146518f83f603ac0d3518d94fa024a674c04119d1462e17f80c8a3131a4434351878a1615da3bec46b0a161df4036518581ce03ac6ea477d8efa04328c1c4c109c1460607d81bc90a7016c429517f80ae00b28bec22d0592283a8bdc60322f31c6c37a5177818a1af28bac3b10d320284170517385d20c343fa8a0ea2e30ba411682c5055145be267862d088145b607a8158a2d70c8c1db834aa2d30e7484b5105812212b488281ca873f0f1c195839ea2cf16dc05381f0a2cb088c1ed51638bd61852457c8af11454586091834aa2bf16b428c515d89fa167a09bc0ef036904c609b801b0261456e3778620a2b313dc863515789ee14628aac30105a524d61f69068926724d439a8932886f1b4430b425d8bfe0974311442d885a007c21b515381ba02b28a8c6e30c45453e40d833ca29b081c2f3514b8b4e13dc28d5149909e229430986cf0a19451e27b851ea28b1c741b85143883e450627a851ca27f107c290513d875e09a41a7513b89ea146a89cc3af0e9d44de1d7834aa26b10943135133a16a20aa898c71d029a0dc21d2c2af074944be3508676a25b17ec342512b843a0f52894c71d029a1512893c41f212544962ff802ca24717fc2fe802ca2430eac3a7511f82520d3288ec11f0a35446e08481caa233201416851178c661f3288ac2ff05a5444e157839ea2230c6c1c9510f846a0aea886c087010a442a49ac75d1269442e2f68678a21313a42c7510785fe0e741e7510590da1f42881c05d10ae34443c18d352203003c13c50ff810e132c44f50fd8b52168a87dc051015543e61f1846721ef110487acc5b00dd43ce0e3809287830bb41e050f1806e0354236806ea1df180434250ed85da1e9441f83c0a1d716c40f850e9806e118422090e398b601b273dce7b0c7239c2870c0450155437e07a81e8a1bb03d40da50d98b3240da869c355027d432e37a8237005a17f413950c989fa16942e8859ca18b066c0a8508b81de073c0da4d1d87ca14ec8334ca58d1e347236cc2c5045a1b62321c609194918f631e86430de9420e30586f4a10316d43a743f187e20fbc37a50798ef209e2838c4f50a3141ae1a88150a0c321bc40c505f86460d22085c0e90215414e036904f94fa0252826c6910d153d4e1ab8f5294c31ecc530503d8bf6188281dc3530fd540ce2f586169ab303346abc03100d5355617a8d349a9f04bc09b80f10691352e35f86bd0c021a2a6a4c4f5218d351e1ef843e9a8b03b40ac4d4380c632a26a0c1531a7f00a48334d3d841a025469dc7750fb1042e01f833b021534e616c84329a630d5c65d4d2f86d20d8437a4d2385d618bc36186ac9a4314ec22b4d1d8bf61a2a68cc0930216344e3d687969a1f1ee413d4d078716083216fc2df189d340e3e181a899870c2c3d687b7198601b2680c031038607cc5464cff86360e323bbc5b30a3512fe0a0906d0eed078e0f1874e83cb03740f284bf015533ee015843099f311bc0394cf78dee1d3a67ac2eb0c5e1b0c83c827899e31ecc3d44cef8a56051a675c89f14c133a6285810c99c70c1c35f4ce18d1617ec304827299bf0f9422c4cdd8b661d3a66dc23704e5335e1f2906885bf1fb4413837e85b70b7c3a582da8db30ba436c82a899ab009c07b834b04e5220644088d299a31ecc65d4ccf861601ca665c30b00d533261f28432998b1a4c1704731810a0b143984cc3821a153c0a04cc180d632fe3c78cbd901e0c32628c0e3044d1cc6116873085b30fac1f486f485af0b6416b4c0585d20c325ecc81d10212d161758b4381a200ec16588f49647038c26e437586ea054a58fc16519750dd638e836e86db0db4373837495cf43742204a958e560e0a53fc0e91529296e06b8a5a8e630ba439848f58102350a41dc081107523ce02e8b1e8e67017439948ef819e33da476c087168523ae02f8cc88a87150c2a242a7810a0a9a472c2ed0629237e0438b4491bb021c62845cf89a2173a46dc4c91aad23660408a7e91a316d484148cf8e76422a466c1f517b123160fa8ae6917f0204602406f80b201ba035c05900d501c602c807080db016403641a78106069a13bc05d04ed025e04080968553021415441a9810606a20d5c0830355110e02f84428883017c22040938102024a246c087091910fe02f843e888f017c223444580be111213ec05d04f909ee02e827a828f016c0a3414180b605020a1c05b0285051602d8144827f016c09f448b810e122a04ac08101290266040809885570214155448f810e123a397c6f70e5d21fe472887e914f2394453486991de21a23b9c8df0ee5221646f8884904b237c41247e591be1f923d6c8df0f59227e4758b228ed723ac3b5485f91d62312421c8eb10bd20d642188349037210c40d4805908620123eac8430fa9224e44f88929103227c4404879913e21e2437c89f10dd1f4e44f87d29177234445f48b391a222ca436c8d110d92176468885c91532344454477f91e61dfa45cc8f3117522be47988ae90832104467489d908222e2445c84111152136420884c8bef22742fb48cb913a233245bc89d116d20a644e88288ed3) (ReplayFast.packedGroup 6 0x93c16847ff8ec61d7c39a894c8ffb1ff434a87ff12351ff63fe892d0ebe24c23fec081010a1ff4487891b0d2224e44839119a21a093c88c88c2921f1a6448d47fd8ffa243a3ffc7350ec624723fec081010a093c16887fd117244343ff85eb12661d8c96447ff810a020412782d10ffa22e488687ff114e185432b866312664b26389893b0d222472871c32b06dd247e08391d0921f1d7c4878699123d24561fc915e922324544884677810e02143628676922b1d7c48a47a18f42000400890e2a58f1bc432852c58bf61a3c3115195a32a1a1a961c6f306e54b061ef8442a57f055c6a2819aa44f037405750f786021a0435d48eba1ee23aa8dcc22f244d3cde02981349c27384c8dc8f36a57b16b428d4b818e1a1c0c3848c4282f705ec6b24b7f8cca197c3348c2896ef2d545c0869f170d2d5635186a116f52ac62fc864a943b2ac45aa810914392dd632b86650cc62dfa5b8cb7716ea2dc28c6c0312319166607e8598a1c3036487052bb808e03b40c5812ea57313dc2cf52b78dea0b6495ac60500594ace1f29066931b26344c0837913e94ac61e783a720e9425611d9094a55f0bdc1a98732a31b03348c6806aa55b166c2eb52378d22181c249868486d7018c1b58363047a1bd41fa802ca45b007c1f3922d064648da955c23305194aa615782dc95332a640d547e39ade05ac745425384a61f8c18652398aa615642af8bbc8fcb18e491c42558f2e1f9412a52a78b66147a952c1d101551436274850ca51300e494452a38fd209da950c7e904f14a7e2cd81b6872b0e54169529d83ea035c4294e13838e07047095009896a02aa7f1d015201219c47f1529b840614ac0a05299895e414494bd14b085d4a560fa8d0781a6341a948c1c725214a4e042822f0edd4a460678094a51f16d489d528d80720714086528b8f5a1f1a944c1c71a794a1e25280949a2700e40678d12a50b1bbc28f52838c620bac06b9103088e004400b9240a50316cc27a851ea4ff019c03287190ca149f61ac88c49a0f0594683806aa4f71e1c03540978596025a813c87b10360d122a5c6f30dce152a80ec0d505d6227c4298787000601aa6e0c46308d2370280dd027203611bc80e502788d611b4813501f88c2119c232901ea4f308bc4795277849e0d1493ad1e30c3124161788904a4e743f42ed47e38fc620226e2cdc908ba37126e1cdc71b86117c6e8527182d207d4108526f858e0b2c6ce526d859236ba935c5f90c4549a637786e30a8d23be04188eea4cf119c2328ef08ca7204c1a2464f8ca61b8c32752658b6644ea931c69908a53cd623290049a27071c6894e0f9c1e3cd40e28e229c1f071c0e08e0ea4c30594745525f8456490292ec3e30915496e12786189a270254689810ca1ef005c00290f6a4b300dc03692578812211c3c452558bd6184a85ec4e72179494e34b874ea1d30f7c8744f09a29e458a752c4f50a8d3a160b38d649d0705746bc47b98f7205f40b281711d091ee63dc8ea502d63a0a3dcc15f02ee3c220a3c27d0f72051a928c3b3044d459e1dc9166a49f0e9c1eb524d820e20ac40c887923a1492e8e4882aa493019c03292478bf21942922c6810d06192a1e0c1f70781490e38e83f0a4830bac4794c7182d631c2475c8eb04f148fe1d583a0a47b0f7c22e843ea47708ac91cc2f904f148de099812d0b6a146291ac04501b201fa012c01f004a00ac81a851c987b0c0c61e5233818a1b02918c4b90ff70f9c24c479b81d207140d445998b3206f23ccc389058e1e640d3800300261e6a3ccc7cb0f921fec3cc82a7000a024a824c3ad209148be2c281aa8f370ba43cd522d89fe0fd437a522b81e20074193812ca45306240a9522785e209f2912c201028d488e0ea8136a44322e4408439f874e0e7a307c81110361dfc474860f0e59480e0489202a43f1cec1d3874ea43b13d490dc71d0de9486622c847ca42f13e421852158802484e2f68612a4231c742a246cb8d961b348e640238e6e008c35cc3070d71483e2009148a2ab17ec65291550d0948362fc8620a41721bc45552098e3a1502903c3b90d32029c17052058822108c0165203839a1f3c2884c6d803631b2900c051016147fe6d68fc308c23f128fecfbb1f8e19c47e751fb8bda18548a7d14f115947e613082daa0f341e403751f780fa0a6a8facfe51cce0b1c7f951f38dca42b28f8c8d323df21e428651ed85423f828f5c87911a547a603e91e7889a11f2749cea51d26070c6f051e58c2a478e4548816a3c30c64081833ea3bf0c6419f4c6b8e3231aa8eec5ad2275094636190ff04a1476e1dd83d6a3b317b430a51d7890e19ca8eac5ed054219d22c4c4870b11474e7408dd303863a0a43ac71110e9474627385530a1d429e388813b0aa6041429790a70a1d473e2438678a39b143c8e5c33f2393206c43d51c789ee168a8e2c2a1072619d48e1c8bb106147064548612a37f22ec33a50f980623d7626390f89ea33d443958f5ca2731bf489c4ccb99961f6a8dec03100da29f445f4bd98e0a0c841bc833f06b72f641ad51bb8e9a0f6a8dcc1c51c4d46de12082430de946d68a983b9015546ce26383e3088e3134247476b80ba08ac3b551b189960f8c31c8446a35f126c25091ad8b5245728d5c39d036946a611a82b6a34f012403f51a58cce198c5be4b758cba198432c8b74a347)) (q (ReplayFast.packedGroup 6 0x2d6a818c0f902a92e0e5c19030a79f09a431253cd89fe1bd29e5c2b910a14f26857858aa13b13ac2dd909ca78f108c312535b820e4d6a9e2c3fd21214efe38c93bea78717e43125331889a4cc29e0c71b277f113432853178eba4c5a9dec1eb03de036c05653bb803a00ac21753b780960a528bcc6f90bf245e29dac26b0c51416e82d8b5ea553158c2b3856b134146d62ff825b0c4d416e2b2856916d92af65df856d16b92ad6485905a955f2abc55a8ad50ac22b02557caaf236a15b45564aaf955e159c55e4b5f93ba26a42b089bc96a32d7c9548b5127692d7e9dd8b5f276d4eee5d58bbd0ab62d4a5afc5510ace2d7a9dcd0670c9d4ede5b6854f17c54ed65d8855516b52c7637f87050e022c729d9c6510c962b2e14386bc958b2b1456985bb15952b162df85bd15894ec619883a0a75f15c42ab856d133d4eb69d6855f0ae62d7a9d6c9a10ab6270a198c331066600b29d5c4a109894ea613586248b0704342c1820ca74f10949d2c3e709354e8e37c873b066217fc37a44a7890e129a4c6c37d1319354e02d8d52a72f16d49cb5373823e4dca9d0c71b051217e432650e3878e438a9cfc5f920d14e768338650a41b1a54906539b8df21a54824535d8e7600b419892b6a29f0e7c1e3935c90ff224443f909c985b0f9c24f4b8390fe22425b9cb830cc619a45b94b83985a199c5c146cd8d9a453a9ccc1cf036d4e5e08f8520a72b040c76a4bd78b7a2f5a8abc5a722ad4e4e2128518985317c461453918e36181437a538f8b8a16f45f15087a0ea421c1d0498586f20df44c2538d8b8a2f729bfc815114e0d0c9bf8616a14b0c640818377214a072a9c5c75d14194e262d384f70a32452c1f3938780aa10c29c2c5ff04b6188a9c1c3f90a314e0638c86f4a6cb4d948ce537f87f2040428f537d8e364ada9bdc5a709ee4de602b91ef80a6147a455d21323de22aa9bbc4e717b54dd64658856a6e7085c0f853718eca305a522c6391489412639d9048a66b4a3499a5149880a45229a1c28926854dbe0828980a6db1b5c36d864aa397472c289536b82121b4c8ce5339a67222aa9b4c3190e1e1dfa971c5f10d4e4b8a892c6290c4610a4892536786320cf29b2d1e306894d8e38d8372a6c313f4904533d8e364cf299bca3b266d4d7e0838954a6bb4254871535ba396247a905c719089a1502255c4ab2416185a9acc6e721594d5e02780b0a6ab088c2f3535386320de419e4a85953e1d8454253518be21a9c339534f812212aa946c76525194d363ae8ade979f1d745e74a3b8eca28ea9a5c81b06854d2618c834297272e4c3b08ba6a68f30dc3b08c14a68b0e9c19583c707414d0e38d90e2a683013c055533fa3c60d0a369c8ab115a206c43c86d306854cf61448650a677099416e46d38da6144299cc8790a254a4694887610eca2f5299bca530ec228e299acaed0ec22b52999c8131da93abe74e8eaf038637c2998c7190c954cbe39d832b22f54cb61cc86f4a6570fb424d4a318aa228c2446c88d22114ca62d984af0a3213e427b84a0a2431cec89046558e321952993c3b105c94b2e016812d25952f5e2df8bd6a64b198c3328b84a6470de458a532181de04b298fd08b0bcd4c7698d875f0eba2f4298dcbd30ec62f5298cc73526274c4c98b875f0eba307a98bd313262b30843b18c22a6271d843b3876518954c46014801f02654c3e26a80c8a61b13fc016530b829a1522984c7190a8142d685a8cfea60f21e445553058a0200b2981c5630ace2da2980c6ef0dc61502906c41b24194bfe1b892fd81ea06da97dc2470c4d4be64718813109e0cfc369850ea5ef038c27152f58ebe2bb2979c2650c514bc613282e4a5df1a843538b7ca5db16f42df8ba892cb0424083896496a3155c2b68b50a5d700b419992e98a021bd2973c81511212236446911aa5cb1b5c3a752bfa57e0662971c43d0c7547ae18d91ea9db710048484b5596aa2e0a76ac37923bd09be214826f0c4d252e76a8edf0eb23b6a4a2ca4f02122f423f9c7f30ebe1d7462247f38fe6312249fc93f0ebe1d8c4a5493f928a1d7449f52e18eba1d8c57552df95da1d7c57452dda5ae4b6e3af876315d9409e8138512a5b31d7452852d795d61d7457452d587620f4a969c01b03694b4601381b4a55315842b1854d16c94a4e2ab89b0a5232ef43ae8bbe94771d7451d528d8eba2b5a917c20723b548763ae8980a36b15842b18ab48f330bb43cc4cd581da335247ac0d111e946960679288994f034c65351918d264aa28c1c0e92519025e01d8096a03f0174949501ba03e406a8aac74b22a945ae0ff922ea2c71bec90e516181ba460a896c6592349429e27390a6a1e700e487950d38402434a153c2f3054d239606b88e491bf132c46f48dd898e23722e7c2050b9d236e02f88da91b300c446c504580724a42496c3af22c1246e32b916292230c148c8490781ba46d245fc0cd117d21be347912c872b0bfc1ca411d823a45aa0f2c04d03c91ffe17e90448ffb246c3ff868f125a24443fe8081010e0214349886f120d4b3e0278272a59b127424d84f725970f9c28f52c98c7223aa437c24f05a2200c43784a89273020c042911092371ffc49c89110ffe246a498c30101911e2e3c5806e92371ff40438085123625044988867117219e42f88713126524c604380810951246e3ae8946921f) (q (ReplayFast.packedGroup 6 0x33baa55c3df08ba142c20354a981ba12d4055801f0931529e34985fb04ca188aa52c5fb0d0d4ae62d392b890b7213c42d4f1582ca3c52a51c0d500dd52863c6806ca93f067441050a3a1460722a4ec0d304160e2e1c5806ca13316d484c549b86361dfaa4cc5a70b39525e05582e4a2270eac88954958d2e4a1431352f187624bc2916c15d292944762da911c84df1a6413751918d2e4bca89ac695226943ce1d59190812f034404b4d95819e43ca3f1c5a51b2906be2d581ae84bb1a5c12e43a987521f8a914c0ed24510fce1f9922c9987058c6614cf380b633ca876c1f721d9296e1758a5a95cf18e457387e4a92b07d478654938fda1e34035800504f1524602490b8a91f1a5c890548d808e01faa45c3b504c20d22a44c621270a4812a43c109105552161da874ea7530154217530386520d2a5b0d0bf214620aa3e7c4e9020a143c3e790be96af2d842e88b56a4930cbc196871b249217e49f49205275240725abd30316ae15b45dd4fb1813a0b925a2cff11f6239945a28fc89b87406c6e15483829e49a2816c14f20d2151a812c14f06e5373e816902508ce373aa40d01d27a151fe0a48372a8fb1b9437380fea8f71c6c144939c81b3036405654798bfa105c310547797ee2e342a78bd48f3303443cc54758c52188c2fe842ea8732a043c4542b876650e24e0d42b0eba27025f7c6ff17dd51ce32286f4a8e30ecc10e90eaa8df13a4288546d8e361942a35c079053151a627b84fb0379519e02a813297fb0cbc0de45bfa71e16fc5fe543b805a06b49d853cd8e3a4f325f8cb8117e13a0e08f82190bce079c2cc851a859b0a841664d958ba245726b5c7b91b2a3a0c6b55221a44219d2974c43d17ed3f7640d8fd991d21cb27d5c41709f2147a7d1c71925d138de71b8fab058e3e8a7d0cfd91f420b2c7234fad9fc23fc41638e649f4b3e947ee8e5905923eb27d2cfa5058a0b2c7254fa59c720b1c7d241af835e50ea90dc4fd24354ee6a1993b8a8cb0a841c65463846a0afa3f1c325069505de3f1817702c235faa30c199029a0f3aa2fc0f502a127464e881eca8bb0f9c016545b893e17f41f38626a4c3365c75592611add3c3607381409b2f365c6bf81711e19365e0ae815f1b2d516617f82c0a8af0fcc24c545580c603e49868158a897054c1b94bef97022fba53fc2f3071229fa9fbd44b153d047608e832306eb0dd41b653778b564dda7fccff9201a1d6480853778a0a06bca0e4bb7a7ee4ddc5db54538e36407437a53af87ca416a9d6d3af275951461b9944f81f21bd2a26cff11f620b147f0544b98920a845a653d18e3a4ba2976c6230de20d2282dc327065200b280ec32d065e00b24d0c9a1133a15c45a949a18ad6158c4d04bdb80ba40722dfc5bf17b5270e97689c2977b16ec5d94b5fa0b62d7c9e88bbc96df1c74280832f0de92af62da9035005a046428d49cf96de273c55e5449829a0db2a23d2090e3a2ed6379836e96df2e345ea85611845273e2b3856316dd270e5d585c5176916f62de89cf0b8a270a4ebc9d70b7627323d0c05f0f41511607880f30de9510e34987370e9d4fe637f93f8a8830cbc1b74215842a0322a1fc5ab0b392bbe18d831915dd50f604e81eca87714142cf4bf18e022fc2a1cc5b10e9d50de3b687d6a85f0f2406449c1938250bc2b4854f139927065d989bf0aba2d724dcc9b90aa215ac4e0542f96ce154c4d5542d97ea156c5c54ba98abe26ea4dcc9b30abe2ea24d2c9a5137150aea16942b0ad2154c5b24bad97a227c42a98bf296c32eb42b3855116c12eb65ab855b1759271e259874e934b50bc4e3854f134950d64fa8569171950ce38c864ca863176c2f3542f8ad2154c5b049b9975a26e42ae8b56a85b2ec44de855d16b550ae4d4854f139549d693a833ca1571d744c04aa78ec62c9a4c0caa706f6260284dc71109d6121c2e290ab213550a60a88546a84f1bfc3818bf4a84b1bfc3828b2695c319643318ae0a8471b9428c541fa6320eb427b81b1210e00aca0f54218b46176a5f7c70717dd507e2d8941d8936168aa0dc3e508a950662f68672a82f0a64a0ad1a70525504e32d8c3ea8231c843f9509b8b8a426aa07c8e30e59500610e83ad2801503609d8f20a8170c648e3540980fa066aa03d3eb0691426e275909aa80b2a6c1278ae8a8072e343af8b88a7fb4ff46075401878e0f529ffc75f17e54ff63af8c0aa7f716e42f353f98e121c2c58448ab8802199445553f789d213ac5d84bdd89ae0322550c5b50a3527664ec855f17b9261699593b292f72614550837b12f527162ab857113894f8e9f1833ca62f1cd498b53f5849e4cfc8ce46cd8d9a18529f9c6ef09f24e729f8c7190dea4ad630192b4a7df18141418650a7b7104c28f48a7914e20541a2833d02021b449ed851ea7db0a748e753eb84b2099c01653e98e360a24301844b0ca1430638e90c0a7cf01f423e479390861e4a9f2c56b0aa2270a9e4d3c910214e0e2729382969f10142008b4e9afb05c46be53e3a3c646729f0c0c11136172a9efc19d03d50cce1999086a7bb16d483853db87f2185a2dec5bd0b7e27029ecc5ed0ce92a3e3538a8ea38f093c8fd47bf90261efa53bc5b50362471a43fc4eb0b7621fc53b53d787e21162983d3070c314f562eb8544a39b0c6427491cca3e31c3427391f0a7a71c4429753d18ade) (ReplayFast.packedGroup 6 0x66c4cd8d071d1530166b78d6502d214a44ac499ba3ba16b428d84fb02a5260e2d685e69113116c959899a811b081c0df81c3038e023422d888923ba4acc4c18d891d32119474b49839112081c06781a7037e070c0e38d891acd22261038889074e0f6a4b4c2c7180922262d6808d019e069c0df81c31b16081c2f380550bba04dc44483af076225a4a5980ed025a056c65e89829b0746dc84b4cc186d214f495f4cbd8386033c0188cbd08ca3d34035878d0f1e1f74407821101760c3416382cb1e8e0e5479e4cbd8062070c0678f4f00d61e343c787dd101e084405d830d058e0b2c7a483951e7d25a60df813700aa070c0678207033225a40968027212e32f40188d831e9e3d2416382e91981360e4b4846f1e0600c40678ccb24e132f60678d711b1e361c6c292711b060ba465e87de9307260c6c6496992d2363c0b28f009b17081c1ec4d898b5a179c86c851a93373a5c6b384651d31260e4c1846508c636424c1cd8f08ce3d7a046c08d11ef1d2c444c20707b520362948576871711d4959408d8b5a474c02a81c3037e033c0d385dd0df6141c90f81370d4a1d3c89c8889011a136423a880d071623dc93887db06162214a8185770a523632406c1bf026e22240e180cf0a0e260c4cd878d101a540c6c88d890e5615fc44287db042202ec0fb8d8a9337141c3ee8887042215fc2bb81f70a4635147a8898f8796122247bc8890386033c1c58d711e06540c3c688870afe1cac77e4889838606fc0ad812d01da25a41c5408d811a16b406781a70386081c8e981bf0df6487c09b86a52272114c3a781c70bba141c44495030f1a1f74443821103ee07d44c185770a463d442d685e7037e04dc28a80550df623dc08a819900c635141b083690796176c16c86f517ba00b430483f49307070c7ad48f7933623dc4c7897517ba2f641e58982911302342d680cf034e070c8e981bf0df6487c09b8888a22b0f8c26384409113363c3948d88811b16b406781a70386474c0df86fb243e04dc352913908a61d3c2ee8507011a056c7ad857f11122214443880f0fb61e3410880bb03ee540c6c5cd8b1b0e0c346c1c2c70596361488a8d829eb7033c6c7803100da1e343c787dd101e084405d81f71eb63d3c18682c705963d2488a8f3eaa0700c4036408d80aa070c0df80cf025a009c076838b011a25a60bf81691ae10236283899b12d225d42bf8425011a221c9ac89a30f1a093c0368d828717033c6c78f01006207d40b2838b0421474e8e992bca9ff1d8c4d3499b933602444b451d3840e033c0d3819b23ba071c0e181bf011216b42ee84fb0bce43646b38e99006205fc036878d0fba49c40a991d2a84327d43af89f09df7006c77d438f86420e3a8b9c37912f93a160b982070f723a146b54f5380ae00b420b93589e870d941ec41a781c2069a129c2c504a53c1604280831c0d3bfe11682c522e53bde0738ef69df700a42184ef5805600a477a4ef992c61d8c4b04ef783ea05740e380390b053bd619a82d89bf7057464fc1671bc1069e1038c65034e45941d983a721ba04dc0ca41a78b5a31940ad8f430bba141c7a98523227642dc0c59501193e07cc10887db110a069c6fe8dfb0af21cac6ff41a78b5a31940ad85dd193e07cc10887d90eea2a047a9913b0246040485b872f08f60fe40e184df0946109404c9421012a000c0d38ef50ec61d7c5294ef59412287c51f8a4f0636199c99f925a9be70ba418a4c9f88f6137c2d6820718ca3d4c89d818b02b63d0c85b95011be6327c2f385d120a23bfc77e8f01024613d4291804b00c2177437d8507094612ec212845329fe3bd414793591e063bdc1ec8efb046a08dc6548ef919c21c6478286710b8d53fea7f8797110a15e43958f02aa0312f487054ff812e3bea7a9c5ad040e3d4c2f35421838600ec04a4f5388f63d4c7acc4f70bb53d0e2d6820718ca04e40ca81f50bce11ec03085dd04221f6c3eb87b71e86051429183d90a2a047c7a9942f026d3d4e26f84af28413d0e2d68c650272065428a811f0bce11ec03083db07b20e9c09b94b919520b9c1818f431e8b12bc26f4f4380b6168c2ed8523028203ac7a190ff1e8a0d5c7ac4f439ea63d0aa7ec6970c4153ee07a8152a477011c099489d87da1162335c62f24761fc444e866aa9f3440c22094f7802253d600b88f2a94b0fd42d193a50c494dd69ba86aca5431a3ca52501fa03e4a82a79d235052153c624a90fca9df03b40aa54ed874e50bc1e954eb8212477aa74c14d03311b3636486cca9cf0c1495554e586320de49ad54e3a9ae4074860535980ae09ca8a8c26926b20d243a59150a9c30a1c06454dfa0b600b4089834aa9bb11dc14a54db84d217e4a6cc3490e96188aa6bc603089e19421fac6ef0b460fd424d54d58de61b9c2a254d38b9606a45408898a9a340d428c54cf8e9a146aa66c6cf0a6145468a890aca9970ebc82f54c9875e09a482f54c7892e1672a62c735266d530e2808546a983015ca2e50b1a162162a00cc859003150e601980e90382034c0d4943900d952fe1ab8c4ea97b080c2938f0ca977133491e410f8f6a0ae408754b981c2018406454b785fa0322a5ac4c707c610faa59c4751a3952c607481f30351414e23584a520a5090e15e82b704861a12653c5df03f2329aa57c0f5253d1df6019877ca95b0f443a74cef8406))))) (q (q (q (ReplayFast.packedGroup 6 0x387c70d8e191c4e38ac2e3872b08be4bbc9fb425384a63e3c7c28f911f1a3de47be8f730b8e1cac1638a8f27ed15e67c98f7f1f2a3e1c7cb84819c1e095639586c3149d094e01c83df041e3dd47ce8f7b045e18e480f420f8a1611748cf41a7834e083c1098f651ed63d9c79581c50131083e7198e2d1c6a38bc71e8e3908ba0f7c11784cf15cd069e74f8dd91d663ad47468eb1007a070c085c2c711e9026622e850b143500fe2f385dd296611ec0d385230a6a174429e814b20a211ec025815b01c2018c1ed83d90e961d043a383b3075e0e9c8c58c3d2a0206dc1e78ef505ce0c1c219842f005a5244344860d094608a493580990216375c7128e011c32385c7158f051c460f8c8d880e900ba00fc00c410b821600e412a820f1e5e3dbc7bf8f811eee094c7c142559eda3d847b38f2b1ed23d8c129c63901d20f8c80f410b9d46083c74f409982160264129803b04263ae47678e911d9a017426388ee8427033c0e390451a76084a129c0cf1d66094c79d4099819e083c12a82c712d220243ba8d950132070c7464255819e3ce4758825383e64a22107c03b0596095404b410b841e035c0858e2d1c8638fc1298dda8217035c782805d0216120471a8de704a63982085cddd1c5e381c7278e491c8e070408581f321fe1ea2240c0d7090207cc7018e151c2219c4398448180ba08443ed87d70c6e227c48284c71cf5083e72a8ddf1c12395c7228e411cba07043388a44834f05648b680f9211a12bc939408d819e069c240808d041e15e40b481671b7915e61078d79030235fa107c17f02fa05947904093812605fc78a40939b4a05a46ba408d8d4a081c06781a7011a083c24085dd04261f6c3ec8775198223ec2bc8d0711ee1bec2d687d70616487c09b809300aa040489c845313f606644a9894f12a20c6c3ef834319c220444af8633054244446808db31b62118c6da49fb91ee16b437d84532272081c06781a7041e1204683921f00aa06641ec812d004e425a3b5c0270259024e90f803b01260b0c63780811aae27ec6658d871b7236dc3ff80eb07c61dac6d54d579e3e35dc2328f1c9a8b00c404947df81123e943ef8da708ca3eda683c20711f130163ae88fd8ec627ca3efc46308de49bc6db45798fbe081c2d6820f0bce145404486fb00ce0f942289059256617442bc88fd111115e637d85790d4a1f7c1f2820f08a2145482c8055019e02342ee82130fb21dd40188095094610c42fc86f5288a019c602905b025925763ae89558ec629422bcc5ad040e083c2f387df25661744291905907ca114403388fb0bba023406782130fb622143db84810a2a069c04486fb0a0e23f444489550af2341c072811501e225740fa814092bb1a9437a85f91b02199c4ae4d07840e022444483e500ce0154016905908a21a9495b8199245525566bf8d8f03ea23fe075814091fb0154077935d037923ee0678481040e069c0cc808d0fbe081c4aa88f987660f6a3efccc10bba023406782130fb60c2c2408207041e01540d3808108b6103c20f84752a06066428385dd04261f6c442845b1a0e1f7c40786371a221f5c6a288f911fe23f44f18abd207208a41738d650afe196413c89e9062a0a1c6d548f98766141c2ee845b1a0e081c26c8d5711f623e455e903905ce35942bf865d13c20a0c3278ca907ad35966bf8dc71b9607d4263889e9aaf198c32b857f1b8e44546e54d4592ba2584331873512c5341e6c08dd1101a3722660c5dd011a033c10987db061612042d68207041e179c28a8055034e022437d84af20a20f9c9d287390ba2166c4448c0512b233044ae843108b611d439a950312c2258c3318d811ba214a46e44cc18d1e330490f913908a61b9c096802707b2425c9508307256245e46714cc18d1e17ec89c8cbda88a04b2602c207019e12040d3819893f700ec03544818b5a081c10785e70a2a015404680cf034e177437d806301da120410987db0fb23444185877513f63014257905107ce51749d285d10c12351480e86f506d20f62602c5ad01da145460290c90b46054c8b283a7244530161ec85ad13f6179c07694b300c6145402a86fb07b60ecc1d783b1074e04b46608d83180a0f2c18383031a8a3bd4291802d046e355c6658cbd1b45332e01d8c6f24da024a65ecd9b1b5246c46d04c058bce51842ed4481840e179c076815b02a617440a8871d00aa02243528481111204b44cdc3af07b522261d981ec890b46dc15b448180c643940db83a7073e0f1c19591b705b250ea107c0cf034e081c0cd820f090205d44cd92608903033c0d3808d011251c410785070bba3bdc24082070336084c3ed87ad230636244cd8d7089031774067820f007202340b88ccb0425083e10380cf034e066c0449471011a083c2408031090a081c4cd8d891d163a040bf81f3293912160fa8165293912068ee899b1ade30146b281691ada11d44aa420f840e0224a388d89041d0a7e0189294841f477422d92b3040e033c0d3819b011251c404680810bba22240f9820f0fb61f643eb8a810eea32f46b68031012a024c16184a300b207cc2d6899b0a36452c7748e8728ae05fc8c780eb1dce256c1c3848509021dcc44f8229053e0b9c15b8ec4997b033c04681a723ba081c0cd808928e232f44cd8c04997b033c0d391dd111207cc067808d0bba00c423281a7040e) (ReplayFast.packedGroup 6 0x1fc442086ad0ce237a48d7932b01ea12bca488de51bb23824234866a9c571b0c6ef4df98c720f7c267844696bf44cc410409d877202740f849a18a36447409b456d96be268495485730ada26d26fac3492176014c097423984723a4a543d2ab0535069606981a4950b2a143ae8765150d295652a82c9058a37e252acdf5058e3c4a4fcc965137d27de29f86f492cf40748a2494f929e259c4fc810713ed259e081810514a9253e4b5894f0212259a714c3df22dd389e02b84349c4b03348de4e23809a04d26c6c0510df21bec6c64e2180aa04d26c6c3e71b19387e17c879c9c3b005421f4d6b8b2606e24b2c96526de28326b4c0e129191ee6285845d1339164689c83b3026105863dc8d6b1d0a35a40b08d72896f12dc2c887fa9c3717c48eb4e1989ea4e0270bc2890531385627385510a1d384e20f90709c2316b489f4e0f85920b1c7594e0d8d32412a6cfc6e70de2192a256c09109590d6e388813b06b5365e2759368834305e46cb419f833e06845314d618d2e4bc26afc6f10c4935766af8d9f1aba0b146b04d9f858e0b246cf4e0b8dce4b1a704cdd90c2237926d7c5d91b3b16942d14c538386083246dc8db18a645aa6afcd5f1b3a0b2c6d74e078d2a4492702c6e30dce5362701c6950c41380608a814b032d372e2d98425250a44d26e4c0290a0606d487e4dc7805a06cc9d84a7d8df2523a45fca7d117d36e606f91a69b6f0d94a0b4db58eba2baa6d9c75d13e52b8632c89e895b32b8456c865d15b536c60738142846308ac118833c9b571b4419e4da594ce220a6d1c1b126892abe3ae8a2e807f368c01f8aaf020e36943ae8da3007e2abc08388fd1b4936a60388da798b652d26d2c6f72841037625a80dd09bd2abe37b86fd25be15ac5574da38dee1bec98e4da1843a179a557c6fd0dee48744bf49df84ea0a5201fc03f020201f40cd82230dee4c4a01fcda10202277c65a87450df6088c01f819493bf04044ef819b04462aba6d0c7471b4636841ed4da382021b5c37b86fb0dba066c1118b51196615026d0c6d70dee1bec36e8223031a151c5a84d9b83f246926cacc5b00e136464438d8f8aee1d942bd4d8d897210d26c4c0dd097a43ea699c4751a65361e1008f0c955f361c37e86f70df62abc08494c49b0f1bdc37d92909b0b012c6644d8398661d7c61b4d798df21bdc37d8bc49aeb1be46b8856b1aea27846bbc65d13c5282e5168107141535d66b886630cb235d25e2cbc517a2195c5e54d758ad627a26b8c6f90df635c432e8663178135c637c86fb17932f0c32c8bc89493292432b8a4e93bf085c0cd49d7808252aa2dec5bd13ae277a1c9c31b05420e4a6b6c0ef253d359e37d83b92101359637d837328a2458c0a94cfb803a33ea6abc04d016134fe13286970c4534ee06f82269a0f16cc9c94ccba90200b2660c4fd28ad0bc617a82f105d23efa65fccbf15e128f63318a3c98df13d45dac71d029a151a5bec6fb0e72169c3a7458381ce07d42c14b2b8b4a16c40db4af98e921d341704ae78b6a534206cc04501b12ace27a9128951f47742d68a4580aa1462502d08f09ce42a247bc3bd06420e3211cc8f7047207147984a038d2a18a24fdc0ef01e6167a4afc5b50a3d25461a988ee91f70c0412548f7838e08e247ac75f13e923be17b827a90131b945da47df899e4b22398c5292459171e01b83e1094a495c2bcc0cd00dd120618082c086770a2414942558b661482129c0e30bcd083e1078fd3204218e4815420f841e3f443168fd4841f18c43179022807f00fc085c0e100c6042a0d3c0e10217032404cc3cb07b100fe2f3803f08f214ec69f8158807f00fc070806307b60f641d983af07620e9c8c5877121ba03246a182e7060601f40858099041e094c12a8b43034e37c212acecb1d723b342408ed284a737ac5a18ed0841f3abc1078deb1d32070c755420f834e083c115825504a63a540e18ea684ab3aa40e18e9684a7133c12a420f9d1e070c75041a79bca376c2408de68133083c0d380991c1e08e419d8253038238547028e0d0903133c115825587be117457342539c3a388470d850b058a295211cce1f0382382a04cc2390676397c04c8e608473280450185670a9e282c3978a04841f091c7d28e1313ee0cec5a241a7834e07140e38f311e5a3ccc797833b058e142c52a41a79686069c7f68fdb06760b244fb41a78a160264501833b1fdd042e03a807d07b2038403183db07620e9c064830305ce350c1d990dd0ee2462c1d7874b007e056c2ee810b041e069c109c4a309bd083e07085e704e6009c015823909be056434384c50ba21282085c07500fa0f64070806307b60ec41d380c906060b9c6a183b321ba1dc48c583bb075e1d1c3a0874b007e056c2ee8139236a4a84a2a84df0946069c39a86210de21b8c86580e5041e084c0858deb1da23bc474c8ee91de63aac36181c308be287a085c10b1bbe37bc1298df08217193c01e82551d5e3b4c0858ec884ab00f412a846904a62ddc75c862f16f909567568ebf1d363bac02e84cf11dd094e23486c315662be45958bd91711084e7618ee51dae3b847718de51d960b1c39586c31535083e12982130902083c72f8e0d1ca639bc7368e6b03820952240ce551ce6398473a84811ced083e1078e7f1cb239f4709845f0d86287a129c64f0af2094c7148e1d1c42)) (q (ReplayFast.packedGroup 6 0x375c0308def08c603246ef80d7034e1e2c18283011bc6376c6ee81f70c6224143f687dd18f608420d3cdef1bce37c43168ddf00c2038406481a7296e0a3c1438ddd05b637641628a6c834f379c6f88ddf0fca376a0a2c1450052004c03088291ba614ec0d3815890530514070801f00fe004c09c8194828b018483481451bb60384a70478385de377a0a2c0131bae419c29d8dd303ea148c834862b00c203844148df10f16378c1ac80c9028a0c043dd8ddd0f0646e2414c0131bae374c0fa8e7a8feb004c64f8dd685f30be460447eba36e0b022e6c6010d0219322e0d1971ab506060c08dea88db035c06a8dd70026356a222c2ef0b81110665d87bb10522a546f5439588de37aa189c3551bc1051e03380c923160b9c1818ddd1bb6377c042822f028e09e406a92410fe20e54420846d1a4637943388de90b9a4142187c62d08ce365422242a7854e18ac655827d84fa3772153cddf08ce0f8c05f844110b21e4405b8c6918ce0ba47ae80731bba00bc11d8cab0c8a18fc6f0816b1ba630f4a2a932c84fb0ba46ef40139bbe037c6f7801304fa0c4c6f886c300260a3c6ec89cf1bc60bb406f8061019252dc1428ddd21be0b141168dd5061e1fd41534313860a122213ecdef0026018406f80c9060a37c46ef86c305ce52dc6ee8dd3051e09f46ec8825058a202c187427d8026273c6f18def1bc20d546f5816f1529004e6f5801300c209f447d8ddc84fb376c6f7827d1bce18c400983131bca11a4030824b060e378c6ef8b57116a24146e987f110b24b04291815729f60d443f58dd4916b0d6462787f110b214a4960427d88f2037c13e8dd3031a505213ecdef0626379423480df04fa469c03f8e09003e41a49e189a302de378213ecddb04fa004a189c01318ca376c13ec27d1bba2d5c6ef40139bb637bc0308c6918ce37c43178313009637ac632815b031a01f46e98de106ae004c73b84630fda379c836905925660f9438c93b90a461bbc378814301ca4ada009cdeb1bde376c6f8862f1bbe37843618012862737bc6ed8df10c5e37945e68deb08d2377c6f080138e5619b445a8a8b12a2004c1898de2979b38ac6f74b57845e0bac6f7815b031a374c6f0835704ee1fb44138a94939f018406f830301911aae687814484fb037c0308930828f18bc6548df0802702dc0658061120a09ec6ee8de106a6462c6f1400f8402016c1ac800f1a6a02cc31b801304f9003e006800f028d15866f880c5099e13442658de71bda37a4227844d1bd6158430091950ba2138a2b0c44d265641f493285d10e26273c3558b57170a30742b08bcc9d2f3a3c1084e9583ea07dc6e983651bc53a4e0708d5a9d2303dca274e8f82b605940a88dd2997f0ba41628cbe9d1b0c0c6348c67004e03ec74686f527a21c641464e8d8c7e338a745ca670f663a2c1a883651ba637840b581449d1732c46558de70c5619ac2224e8788b6032c07180e11bae356c6f5817f00e53a166d785da9d03038c6eb4c7198e2378273dc5231cf639dc73fc62f1bdd39ee3f6906d1cba051273bc2f904f639761ab8de09cb30e1c72bc1bf036939063ae938e99bf07dc176889e98b7119c2208c5b00e51de604282f31a69042e031815b06a2042c6ad8deb1cba1de46f384cf1cb237c47208dda8ef3018c0a6810b1cba356c05c815b06a21de444e8cdf1bd237946f784cb159e03246f88787060a0c045458ddb189e37723bcc0630216066c6f58d5b0172056c1a88e571be2132c3bc8de89caf18ac47d86471bba376c6f791b908de395a3bcc06906a2056c0a687791bda066c73ac5e30bb11de605c80bf09a213346f88de707da22746568cb70c56191c23a8d5b1bb637bc6f28acf0ef209ea736c2eb1bbd042e0c6810a9cd752e41838df09cbf0fc465b4e5d81c603840cd410b8216066a72cc0b9017e11942678df101920c046ee822f04ee395e3bc80729cab0fb465b4e5385b245fa727c06518d2319c578806b1bb200bc1198037005a0b646f24e498c6237ba723c303297139162948dea9c830c140644311858a0c4271fc05d0f4e23cc4328017091d38f604292789633462c6ee47e59bde2c646f786c30c72133c6f58de10e5619b445a8a6715161f9271ac639099e344431b87e58882005c3f24e2fa0ee09ea716cde51c3f12bc9d24b1988c637aa3c5c06101c232a21ccc59b20f90e5605a83138d860bac1898005045e377417f94b90f16356a189c6c30c5e0bac58c8278857b1b0c31782eb06260214041800f1bba375467a8279073a0bfc16187f1057a210433786ac86270bac02e88f30f4a497c1898229045e232c6ec82c31bba1ab41ca9169212e19bc1cc9086981318bc6048e1e8b9b0fb403386c30c5e1a741758c6918ce462c6ee822f120a33d43f687f115160b1483688410f0e3764356866f265612bc6f290f11ab611e465b91a70b9a114429184fd1bc2056c6e9949106ae03940a14c39840a07f46f6859b1ba93026000800f20f123266e991971811215e42b878f187245ba358cdeb08c637ba335c4651bd517366f880e108f232dc82a85230a7618ac6f68deb09a219ac6f182fb0eb2081435888c9113617342ee85df09ba375c3899265031a15b2335cdf101c2018c8c58ddd05ea32dc29d8ded09a237ac82a862b0a6e11e42288c6918ce37bc06483031bb64ee4117860104f2) (ReplayFast.packedGroup 6 0x19fe0608dd301ca19fa3cec0c11ba60394100867f827e17063fa85c08cfb03041898dd2857b465c03940f98f8e18dc117835904ed030613e80e5005231a463380f501ee03e46ea8083018219f415e8df1060e0c041828ddf1bc637746ed846d071201743ce867f1bce226c6f688411bd245ac2648a648cff030415e8df1060a376c33f83011bba08bc13e8e4904f119fe06082bd1be20c146ed805d01ea37541838de3060237741c4822f1bbe11b433e808304fa039401487e90c6e24dc5408d35055606ac263866f0cfd1e7606082bd1be20c146ed83011bba08bc6ef846d060e378c07a8dd501f203dc13e8c6918ce18ac31e8de716ae1fbc13c42bd857a377a33fc581094237a215ec2bd1bb619fc6ad805901ea3754060846d0cfa020c13e8287151a1e94407846d0f0711146f7467f81ea375406082bd1bb60c0c6f182fd1bba0e242368eff051e376215ec67d018203d46ea808304fa0af46f684d11cfe11b471e8ddd05fe2d046f14395872a37ba17cc2f91bdd0af601482bd099e132c5468deb1bce37a4315853b20ce52cc72a845b1bca356c6f786c321e21e3c45b866d0e56378215ec05d08da19f407a8dd5010609f43d2880f057a378c33f8d5b0026375c47286b38d8637ba33fc67d00ba03d46ea808304fa34d4014867f1bce19ac71a467f8a761164833862b08b61e7215ec46d057a37ba33ec0c1018a03d46ea827d004202d405e81f303fa375c6f18ca900260c0c6f88d5b1bb608846f383698cd61f7a110c1471bdd030601080c91d0219fc6f383691be2008401480c109a237b429d86b2818303d46ea81f3116a376c1b48df11cfe22d46ed805d01ea3754041827d0042032406587a5119603043e4867d1bd20da46f882211bc60394014873306a20f3c1c381ab0b0212843378bcd0d5919fe1b48df10042032406588b51bb603d46ea827d0c72133c3c1467d86d237c426580210192032c1108de3116a376c02e80f51baa020c07b827d01ca19f46f3867f029e42141e78ded070e07fc532916a8cff19f46f383691be2132c23f80210192032c1108de3116a376c07a8dd501f209f4072802908b218ac33f8e851bd919f61b48df1116a376c31c87e086d31afc6338c6901ea03dc07c82211bc61af41b48de90c5618f43f08de686d319f434083690de91f8601080c9019622d46ed80f51baa09f426387838f061ac4a7c467f80ba020c0ff873301820d443e483cf070e45aa1b4c369256108863f087c90442173c07a8dd503fa0eec45a8ddb010603e407b827d004e31a463389f70c5618f46f38b571bba29b433f866f0d0237b46f484cd0b0a38fa5abc1fd04fa0394014822f071238f448281ab098e1fa42c08de9126e128433782aa8cff29b433f86810dea1c646d7853d0bb527de35f82209083116442089f6913714ec22c47e1805203dc07c82210f1a03d46ea81fd010609f445a8ddb00ba173c060802101921fb41dd80270fc2379c2638de90d7e18ac4828ddd0d0229b23f0cc6918ce18f474390688b9f00843f0422180421f846f880f51baa07f445a8ddb00ba020c13e8221151a030469a889b1a222d5c29185cf1bce18e4a7a84468b9f148c07a8dd50052008429d8ded0b9e16042c28de920d24c3c83f4b57916a376c07a8dd5010607f4546802908b2379c31c8b41a55e3782546c0f701ea134426784cb1bda379c6f49085113908866f888b51bb6017407a8029004218ac5a087190e36055c546822109a2133c6f68de70d67176481c9066844319bc3158df11baa07f4041827d0f4a030446587dd0d661d646f6815b03fa008406485d90bba08841088dd6951b03d46ea81fd077622d46ed805d01ee09f40138a8c968318ac6f880f51baa07f41dd88b51bb6017407c80f704fa009c6348c670dea1804546ca6d1bba08bc1c48a8d055619c46f48e3d01ee03d4014802109a2133c24d8ded1bce4c3c8429066951b020c13e80e50ff224dc3e4879f0356133c26585811bce41f46f44a6d858248fc15d48b5916a00841258f42916b03e407b802718d2319c14688b51bce254632086490de9236e4078444916b00840648e93004203240658c6718d203e407b8027051a18fc6f884cf0c5603d46ea808304fa22d43358b40916b0084064878383e63a0213ec02718d2319c17388b50f0637c413e828d11b6374c07b80f90c7d236e17380210192236c6f380bb01ca25440708d5b139e059474049cf9c8a05024a8c2e7004203246f788db1bce02dc836878d0883038c0708dd71ab60594233807284fb0cbc1a887831be2236c6f3827d116a02ec05b80e518d2319c6ef82e905da37746f1867f06ca0d9c37a8dd31bc203f46ea89511ab6004c6eb8def1bf611024a8c16b027e41b43c6866b00e5236e45a8951065e273c6f1836511b600a432384590a023a3407f49cf865e09f445a802918d2319c17d82f31be23774323867f27a211624d1c02101c203224a8c8b5004e244446d427d84fa236e3c18df08d8337b48b58de884fb0b9c01386c1058209f2360c2e7004222d4014801b18d2319c19888db0d8218fe31f947291b700a41c388b505ce039407c850501fa14046e984a11baa37a4360862b0c8e379c46d85db1bd922d67368dda908319f48d7482982ca07d40728003230a395c546478b81a605fc03641a79bd603840a28de70026))) (q (q (ReplayFast.packedGroup 6 0x375c6ef8d8b1bae356c0598ddb004203e406092ad1bd2131c6f3864719c503062ec85230042059405c8011230a37540608387119a0f3c836835f06ce1e3472740f99bae356c0b2813917ba40e46f5819319c6191c3228de724ce131c294899f1bd233042a340b38042059405c80bd017e0044462927d06a2378c1e78387016646146ea80c10bba3a5c67187dd0c56524a060c0bd0bb2175c291858115322332059c0c9002231a4633839b016637a42638de7018217642eb85330a72164c31e86f5243e19ec91940c1a8e2338c86c863c81674ab4a38929e80430c141838ddb24fa378a008c021005203046e981431bce03e46ea8011099e13342638df11bda37a42cd849920ae4ab46eb8bdd09a637ac182830702d2376c6ef8de3034e49f46ad40118182374c13e80e50042111c00880b31be219fc06480e301c2375c6ef8d5b02ca4a72059c1431bce0c4c6ed86390022173c22380c11ba609f401081ab03ea02ca008c4470626376c0a18de70182374c13e8011072a11046f88639001e378c17f8ddd120a1fc442c91b11bf237a48288de48883111c1898ddb0182374c13e80e5060e0c046f18ddd04020d6462f4011888e0c4c6ed80111bda03e46ea80c11ba609f4072859b1bd2021c1ca84411be20c1c6f18201180d11061ca80f91baa00446f6859b1bd2160422383131bb6050c6f380c11ba609f431c800f2366378c33882ff1bb90c4e0088ded08820bf46ee83051be2021413e8ddf08da03046e9805b0606378c10087a710ca19f407283131bae30c4360467d81f237540a18de70b02166c46e8de8862703046e981431bce39140098d5b0882377c23680c11ba60c0c6f1820105fa3774042827d0625111e0a18de7018239146e944418b9e050c6f380c11ba600841258dd7019207d40708d5b02ca39140088ded01f237540a18de70182374c13e80e510a61e8404384611bd237942cd905080230e5407c8dd50cfa00441a884411bb60c0c8838ddd010a03046e982030286379c295827d01ca00844298dfb0167092c6eb40118882376c33e83030182374c10181431bce14ac07c8dd501fa03ec13e80e5004e31a46338cef0f7a21642e780b3010a021c0088ddd1bd2111c1ce862b111e0a3434183670de919f61ca8de30286379c07280c11ba619f467787bd10b21edc2208ddb040614ac07c8dd501f6016c13e802701661de40088ddd088e0bf4315867f051a37c48a28759124911062208dde8cff03e46ea8029004e02140438ddd0cfe37a2360cdfb10a511060608dd30406050c6f3852b0882356c0098dd7250637ba356c6390355110623680c11ba6080c0a18de70a5603e46ea827d0052009c0d586391be2110404280871bba37a4180867f8d020b040d984a0888303046e9827d0406050c6f3852b062703948cb88528357440ca7b844681f303046e980f9062639746ed40f99bbe03e41898ddb0182374c01094b90192038c6ad88c51bad03e623684411be20c4c6ed80c1033a51f46e981fb0286379c13e80e5060e0c046f18ddd06b20e2407c86ad035613342c08ded2986176a220c3131bb603046e981fb0286379c13e8639099e19fc6ef846d08820d643f08de28cff173c0608dd30626376c72e84418286379c26780c11ba607ec13e80830626376c31c873286270c4c1cac46d1bbd0c4e0ce8395088203046e9867f0606378c18986ac8cff020c0608dd303f609f40ce83950882050c6f380e5004e0a341a8867e8883050c6f380c1004e133c2668df11bda0c14146832f01fe141428085da872b0e5418185cf0182374c0fd81431bce0394010824b1bde03246eb844101c21e1c6ad87b302ca273a356c1431bce03046e9808303f6039413e867f9c8a02ca1cac19d028603040108395060a03240718d8b1bad0e56a3e8d9f0c961bbc07f414382860e5433e8de2872b03046e9805b072a319c634867f0fde376c3fa8dd503f609f404188410f4a232c3cf8a811bde191c6f882870c921904315814306a20394014801b0042009c71583cf070e0cc497589510a0a1ab4337907d0bb61b02420c67f0fde376c14385ce8feb03ec07e89508fdf03046e98e5d02851f8617f8ddf1bba11b471e4395828603046e983950d570c4c6f14395872a356c33f802900420384064918b060e158465b43958182465c35580b9072a01ca355c02901ca02f40608dd30f0e1ecc0a0852320ce37ac6f785271bda377c35584d90bb11aae3c7880f0f0e2a2c05c867f0d56376c32384451be11aae33f862b028603046e9802106b2241458c8de28cff03046e980e500521164834852308f2356c8cb867f017a02e40a088bd0f9119fe6ef802920d211e46ad8def0182374c010846d0cfe07d41008dd71bc6038c65481471be119fe014906908b6116429180c11ba609f4072867f0282214c8368001294119fe06091968b8317046e941438182374c13e8029003619fc83390690a4618ac0a18d5b0026268c0708dd700fe07d4143815b0d56376a0a1cddf08da00a433f9067018237ac8cb814320da1e3467c8dee8cff030422d867f20da1e3423c8d5b1bbe465c23680728f9311d48cb8def159e37923ced4a3000a09da33fc0c11ba600a46348c670f3a378c33f80bd03ea07ec6eb8dd5002603ec07e8d5b0286116431e80e3044237c20a1c0c11ba6039429191970285) (ReplayFast.packedGroup 6 0x30c0098d5b00220a34315802d28ba0f946f48de711da37ba085c0b3001e374c6f182010026356c02c800701960034008810b14f104fe0098d5b006e04fa006c0b31bc6003c6e980131ab60004006813f0f0e1ecc6f0816b21a504fe00380cb0026356c008806b0217038c0c040b39bc6377c05980831baa00341a8800f1ba6080400380131ab600440718dd702ca04fc49387bb037e20fc1e040b386a2003c6e98201000e032c0098d5b00b2227c69a87d70f6e018e0078dd30402001c06580131ab6016400880e31bae377c58f90ed1baa39640d240178b82003e6f580131ab6003c2378dee801f004c6ad8ddf001e376c1ca87db00c6005c6f3853b1bda37ac0098d5b000e032c0718dd702fe07e405940179bbe003c6ed82eb00c6148c085878714ce2a2c3588e4904f2005c221410b8026356c00380cb1bd61194220400f8216379c0098d5b001e001c6f784670286111c6f5414380220a240a8410b8026356c008800f02a20d8c031871d000e31a4633853707e237ac4a8906908b6173a031c01102a6003e003801301c6066a003c063000e379c0338ddf0286376c17580131ab611b402c800f1bde03241808ddd010a042c69a8e3d061618ac87890591bc9042e00780071bce019c06483070215003e6f7800f1bd237c40038de700c6377c0a18ddb05d6004c6ad846d00b2051c128810b9bc6080410281f71ba637b46eb853b1ce9003e6f88063000e379c6ef81431bb60bac0098d5b08da042c6f1800f113a24d422d8def0626302429d82051bd9003e0a180071bce019c0648ddf1be2042c1848de300c6376c17580131ab611b4008862b001e116c226831302b20be438d8c390b9a41f2007c143000e379c6ef8df10216378c0318ddb05d6004c6ad846d195a148c0078dd30a7637ac6f682051bde11bc604410b800e379c03180130442356a031c0071bce019c6ef81431bb60bac0098d5b08da018c18991971bc6462c6ee810b028a37c482c8de5006e01ac3c38def151618bc4824145800e379c033810b1be2132c6f480c91bbe050c6ed82eb08da004c6ad80630626378c8c58ddd0c5615844828cad15161e1c3e4410b9bbe050c6ed82eb08da004c6ad80630626378c0038de700ce32a2031c0071bce019c0098d5b1bbe050c6ed801118d2319c031815102a60d4429b853b1bd637b426884c91be237a46f783ed019211bc1808ddd189e2a2c3c394a321e200bc6f2901d26fa4162031c0071bce019c0098d5b1bbe050c6ed846d0022056c08581590a7637ac6f684d11be237bc064846f00e6350c18087871bc637745458c4f06a63782003c01100c602f40a280070a46054c085815880c7050c6ed8e491bbe0bac0098d5b08da069a003c14500c6004c6ad80c90cd6377c0a18ddb05d6004c6ad846d0fbe37c46f783010c62377448287f1151621643c38443000e528a0a2c4391bbe050c6ed82eb0026356c2368dd3045e18ac13b8df11bde119c0a284cd1bda00842f18e450556378c65485d924d249fa155c35911de1fb4545906d0f0e489400194a284ef004c6ad8ddf0286376c175846d06d108be6e98ddf0286376c17580131ab611b402c822f1be218e426786ad126623cc399889f000a04ec93d422f9bbe050c6ed82eb0026356c2368def0c62119c4768de921ee37744828a8b0f0e0af20a1ccd31bbe050c1828df10d660b9c1828df105fa37741818de3045e11b413b82ab100e37ca155c08508da004c6ad80590eda210c42f889f19be1abc10281fd1bae0efc6f68dd50bc6175c15592ad0b02005c46f8de884ef0c146f882fd1bba004c6ad846d099e379c23a8def1bca43c43c7880f1be508be0098d5b08da116c33786711bd2387c6f2803700de1e3c40786b31be5050e66982fd1bba0c146f88ddf08da004c6ad8def0d86050c6ec86d9045e19bc338880b1bd20c2c70f90f11bc9050e6ef8cd31bde050c0098d5b060a37c42368287126a379c2228467101e215a0a1c2331bbe004c6ad8cd305fa37741828df100ca00446f48671028643c46f28057005a0f941f58de70d1a119c316828716f508be17483108327137c0c99262834f19ac47541819d1e375a0a2c46711d5004e6ef8def00c211b407081a708f20324173822f1be2004c14791a71bb637840ad805d0c5e06040a284451bda202c40784d10c6e44043d24013845e37c403080e10192004c6ec82771bb60c0c1ec42779bde1b0c173846d0026375c317822b04f233d431b82c51016377447282ff1bc508be03080e101920c1414980131bae018407081a701920c1c6f181f7060a376c1808ddd045e0b9c23c8011234e37840ad8353207609dc52d8dd50fda06fc41e83c1878206d20d3cde700260f647238ddb0fca39aa0c0c0131bae07e46f68181034d173e2238dee87830e1c1e045939bbe164c74a835108da00442e78de306ca0d9c1af8dd31c9e1e1c1e387b3105204fa2e7c20707760f622c9c17d1bc1111e2238de08a6732fc6ee4447888e1e344138069018a060c54383511529111e06584419bc2060c039439585d611b4008830b0c6e01cc3ce815b20d6465a189cdd30402232213ec5fb0c4d06ae6ee91ab1ba9064e26f85af09c5050e032878f101e03241828ddf1be203e62368444818343c446d878e8167177c10840219ab602e405e80bf004201946388dda8043)) (q (ReplayFast.packedGroup 6 0x1c8452d43bf83b20efa55ac68f20792a660408f04951f13d45474a958b5a14821f9c71d07e501860309490951b039c6614a87865e51424e8c74113a129e62d88e8294db006c66a4a658e72486a52dc6ff17e129562fe939e944f0cb49c84a0987ca0fbc28f4a0781b643ea3cdc79b2516460a4fbc4f5216e52640db49cf81b64a924dac0532171268e0678c52933f04b4098805522ad23fe0fd88fe926f0b1c6a24933809611ec6329501097a33f41328431085a0fa488e468186021a04887445f88be38a2493c6e52585031e1f280c6924b048c89d490d877621d2482c12108421472481c32110e9226e44d8eda91e7103c28c48ef82024f7a476c41b25e523ae144836c91cb113438c84f50a8123762d88da091b71a6489048cb8abe5032464c7df22bd2316486873515c922d62d693549137470443b48858e122812432c40509ce0414901485f8d2e0ec499d485784a6137a420c1090a2520fe08481c8907b18548f187a6905330340d18a508feb3f9c73482c71fe91fc63f88c3f0d4e31123f8c6a10d4630ea34fcc4318961a7c624437586ea05423f7cbb30ad627323f6c68b0d0a0c0435f47e58b66146233ec67d14aa37da3f0ce1f21911f7e55a85e68f9317e49c047bf8a8e03b4a1447bb82760d723d3c31b06851e7e148828d86060a323cec3c7065644c213ec68f04f91e0e19088d48ef3093c45288130e6736ac30a46d98cca198c5c646c1969e2d641ff8b8e8d6707d410646b182ea33a2357c17128711ab6153860b213e007409646ab863649d2341c41b140519fe32c8f0880cf019c9d7467d8112295478882cb1e3519ee04482c71f4119d61f890668cd70074013812e824b009c01593bb1c0e10ca08bc125022e4ad2322c0db015d18f608490268c7306341b645cf8aee220c4428a670fb610fc05e80b90419173626685df0a4a10fc6d285768b8321443c4843f017201b22c9c4c90bbe172a2b2c0e90ef9158626491928a67014c02781ee88db43d4a5a444781e64c32222c21f2185110614283cb28910fae33a91c307190f06224871d09ea1bec2108477203a1a9470090c1047a00b21dfc0db076f0134055418582060ddc0c287bf23bd0e763b28b94872b16fc611400380062dfc1ca86670cc2309a1cacb7f186618345bf9412871300ac15b82bf060248da1b8d1230c490da61e3934501ea0dc21b1c4f509f251ea1afd489270a448c90293b486b3357c866434d8c4a18a4378874b06990c4e21392a6862317e49e34309875e532c02990ba85fb0ee40f542f99ff63f941c48f56857b15cc80742ab889a491a153c029003e04b213bc277020a041c50442779456040c55f425184a2289c0818aba84a304140838a06844348e4110856b0ae22eaa003c0071cb638ec1628e4c8477293c0818ae8845f1d2c1e94221a4722f8c91c85651761080607781b6834f069c4ee89bd0a9a272a0d5c32b17f9069e0d393e51369069e2b19292834b1b94379837083031be4929417b876644aa0bbc2ef1685051e1d983a70369051634c84de82870c6c12783930542243c0e28342827f13d4683410b8212492c28940f98dfa5212065c41904a9030e34b8626817f1b8c372912681670edc88f409da58a5292031c2a111ed00be0ce911080431a4c157868a802f1254826401381de4e62008c69704ca49aa007c17702de060c0bd400d87660f5a003c0071fbe0b247d7400785960b1c7d34005875e42ea001cb71225a2dd45c44001801e374c00886ab00220d440068ddb001e374c0098d5b0006375c0b28001017e001c0658ddf05de0ba40028df11bba379c6f78cab054e18ac3228de921d249147164011801a376c0078dd30026356c0018dd702ca000400380cb0022377c17482ed000a37746f18de71bde08ec2338073002e1e1c6688dd4802f0e748d59169037a16ac04e400d9cda0002002c00105da378c1748ddd05de37c41758ddb017e02ec0078dd3000e032c0098d5b002231a4633864719620d7c1b38de127ae05ac2918e4f1d161e1a000c00701c6004c6eb8299001e374c0098d5b02ca377c0068001000a379c00380cb002e376411989111bde37c407c8deb101611bc6674017801e374c0098d5b02ca377c00380cb15e214cc3c7880f1bbe003400080051bce001c0658cb10f0637c2006c00106a200346ed80bd001e374c00380cb0026356c8cb8902801b001c74080130b26356a002c00f1ba6001c00984cf099a038c6f880211bd9000600b80630001000e0718006800300340008ddb000a377c0078dd3000e032c0098d5b00b229e40178003006e00d46798de51bb20d440614005800e00446348c67010a021c0418ddd1bd2375411d839d235645a444781bd0d261654a56809c8003003c0098d5b232e00340078dd3000e032c6ef80010f0e1e343c780b30fba203c6eb831503ea31fa000c0070196004c6ad806b00c6000400240b395161ecc0078dd3000e004410d8de1297e34c40d54063800e003c6e981f51d0100166ef800f1ba6001c06580131ab6016444f8d3514f22f6c3c38637000a148c039827908b610f431584571bcd00366ef80070196004c6ad8059001e374c6f18201001a34d43db889f0fae02cc6ed835900c502ce059800f1ba6378c10080131ab6016400380cb001a227c3c3813f1bca042c01780351bb2030e1198007018a) (q (ReplayFast.packedGroup 6 0x45e1918005022e03b41b94ea7950e512a751c28927812fc6273810917e2143a750ce2b1995045e71494ca82270ea4192907b04b2099c6fd86fd0e76111c7508e53022e180408d8113119d3a8622393809d3f1d2428c4e9b89fe394a74bc3a71c7a3a5611283da919f0c941d3907b04ce233c1d48e9381de04ba2c1c15d0b053a468ee8c0702023a3a464c4f50b5a23248ee4e8f839202340e54e8d84460f626f9c5d119a92f66190813b10ea2f6440f81011be5327e64f85489d1753cc9934e878ba24d5236cc75d0db103e62d780f89d0b468ca0146d996f21b645c54e838d6a032242dc85b0935314e0818c529d031bec84c4e7f83464f2273dc4f51ca539de379915e9ceb380428d4e6d854e126a735c0c509bd364e062830500fe0a52049c0931b263dac0b68f069b27024c6c94e5d837a07ba72dcd9519d939666e8816b1e5122268a981bd1111243648683d694f33bd421842e387720b8a483c003201d0d8e37783628b3316d453c911d023e08646b885e700a212f42cc89069abf25d49af493f927e357a698c93f1a6124c649f893099f324fc67c4505927e1412665c93f1995348e49f8d229a1f24fc6874d6b927e35aa4fcc93f13f126d649f89b4936724fc4d94b7b927e2dea4b3c93f12cd2dd649f8b74878324fc1e04371927e0dc2092c93f0249111e49f84469caf24fc95a4e53927e4fc208bc93f022d393e49f94e29c9b24fc7294e49927e5302723c93f28a5371e49f8dc69c8b24fc8914e3f927e3d4a573c93f15cd23ee49f88fa9c7b24fca764e3b927e537a1afc93f06bd085649f82149c6b24fca174abd927e2af2716c93f20b52f7649f8bdc9c5724fc80e4e29927e4faa198c93f0661386649f92ca9c1f24fc9024e09927e462a125c93f049532a649f8ca884e324fc13840c9927e0322703c93f207100b649f802c9c0324fc81a4975821204144ba4dfb864a522a07cc69901f137e643c8e149bef4524a074df3905a527c0f54df186f6503a171c699014e0b8a6f7c1a30122072a6f6c0b12402013c13e4deb927e1414a63802c9bd3190c37a4de78b4e0fd4321c93f0c8531fe49f94068ab3156463f45918e9616426f2c4130fc9378e07681529bc33a440a9417d9b0205f47874ddf82d6059c6cc4ddd87be101a136c26d0d2e4bb26edc22307a9376634885af2271231e1d988c6927f1cd449f489b880217ac44d4dd78b4e451a6eac5810351241e0f5890703cd374e1dc80a70d320b9245ec8bd11fd37262948fc89b5f107c55a4dab820214826d0c5eb0cae184a402c21b2879050e45188ad0c66201440d81429b3f13dc81b4d95843e0f6a496c123125a1bcc95e86e7215a4c4a6bcc6850d160c042424b3f8eba2cfa6b8c5b50a4135ae37c873b27464baa6afc6fb288a14544da4b738eba4dc2596c88f05b92b365a4866516592b1e5b98c2f264a3112562cac5158e2b326adc09100010b161628e309aa71d745c44d458106354a2cbc59728ad304e3b28c128dff1c0c37f4d31a06a147a665d3cd1995069e11081a69a472dec28e440b8a1601042054d198eba1d8c5d24cf98e721bd4282c50519f1343e63584ff260933e6281802c99eb17ec60e87ec99e717eca7e45798ae6156c4e4406f80de15e4019800099df0eac1578cc4975315445d44ad78a4e23fa563cad70b8a2b1a671d38d182d337637d8cdc99bf0d941464cd589fa15124b0c27712c204244be4cd394a61d7c5274cd1a14e2fca667cbf30ebe2fda661ce0f000132fe39793129977310c6258657186d2a265488a9b0cae2a22658c03901a20b1c07481c51a31327e49a87190a89327683788fe96db00cc069817100d51fc61da8261069d156629193ad16da15644d4469f8fe21a7a626cb41189a52d263fd3ad13962d942b78be298f7166409b8d6b0a3531c605386992755216e15392cc88e3153c848885b08e131a603c829098cf13ec0964c5f9a0e1bbc89a4ac389ea2b0a629cfdd10552b0e28c8cd718dd28be03e94e893f313d489d8c6f16f60f9428c496592ca27e45178103158530e60988a8f025930c6014801f026903fe0a780fe984f1d343a387410e96114a611d06924d1307635a90ee9813068c27493c910550e3e0d184e9071d25e64bc87da871f42c41c74967a03a259a50ccaab1432042459b4aa98106161426493e09367095c131802c92f31edc47f4973a11a38824b3c71d193a259a128c251136604244bc49539552254c4b94aa9820604145544c0789ea457a505cc07141604140818ac0980f26f44b1810912fd2f365e691dc942f08ec4f84953980e285c0838952980f042408189908a871744269854297fb0bdc1798fba8a8713f48ae90dd0a85144e28991c90f4d2fc68e4834297b706d43f14bcd8fc6174498f47eb8dce1b7c37686f30fd52eae3b2876317c1120637886e70dda1bcc8db888f090219325cac1b50b452c2e07d81ba8dff1c1437f8b0a971f4fe43888b2896ff16fc6074b7b822a048401649a383e6268a5bac0e319510da6197836886b309a41ac46af83e61aba5b8c6fb1c3112462488dc892d303444b44b5981aa01ca5abc22303352d3e1d98fb08f3307f43cc4b41898e4972476c69911d92c7e2d993da963335c46bc4af1819a540a2bcc0310af12b9638c94d6959f058ca5e4abf8a4a52ea55dc1c12961019603294b694b7) (ReplayFast.packedGroup 6 0x67442d8f4718190fa63348e5b0cce2a0c7b086690eba2bac72d8669262e3d8c1f48f670e4e22243ae8599043a0ecc2d68b4b13e62fd48ed8bd8911308742d691dd151e2f3408c88889ecf19a40858f658eba2c9a1f4ce5b1d9e3d8472d8669262e3d8c76783e902161c843ae92dd164e294454e8ba5012227cc852819d10b620a64148b4a87d316b426f80e116ae04541f484171e7a0a6a7b1ce5b1d9e2a8e2fc836293132a8c1be89889ec30d3489e90cd1eb7105c1938ec29cf71bec73d4f53a002119c6de4f51a46a0a6a7a7c4f50b6637947a6cb7b227536566ca8e349e97045479e4f49a3ba3ad422787be9e8f121c254485b8b5a13dc42d85a29cb73c440088d931cb63cfe46393189cb7396c78882691e22396c79f93c324d61a548468f469e7f09a479f4f47a7860ebc1a7805522ca04ba79fd26b0d2a136a79dc74b043233f48754f2f8262000272dc7252346396c1238f110bf21c8433492dd0eba4c4c3938f2f0c7a231c5284f2f87f20ff47018ba49cb7468c78893c324d61a543348f2f24d61a543a593c307f2042c39092dd0eba4c4c3938b270632472c080810728e2396c4f94f2f8cd225cc900872125ba1d7454e8ba514a2024408480009e3b0c6c5f84f138b4a2e526fcd487021237e440c4f11a3463b3e333866915053b2610b83da9d7f0314143941695cb4c8c56d49d3882a380a442d445025d20fe2808f1e86c71094701410b82161c841b186a68d7b107c4e9434d84d20d321b1c76306c50fa631288850a310d8e0858363156a0fa420f8ae502160d8c55a83e90d1e51e439b93851e5e26521b1c3e902161c841b1883f0d7a393e46393128d7b107c0ad83370e424c4c708915f054e1af43124cf9833a0e4a4e9d15f0c4a221627c86bd89f63cf21b1c83f02160fa41b183370d7a36cc20f807d243217f427c9092907f2b941b189948d7b0fa4085871d09ea1af420f91431c26457c3a485b51e263c4479546bd87d2042c35e89e90cc2269a35ecac31e3a1d24a3c436387d2042c2fc86bd107e0d8ca3d841721250fa6390810b0d4e1d8c1f4483fa7421c6c1448bfb24920dba1f4c10b0e4220fc9628ab5048e0fe41f4931d06fa041c2b5902687d34c5c41f83e9021617ec69f92c50eba27cc1118ec91d8a46a479c43e982162ad41fc92c504d61a3c9c285fb0e6e0fa437c871b0512491c21c83e51c5651ec67c8ecf13a627244dd89f30b8a1544442483f907e364e390931c907f364c1f493170eba2fd4083837d23a2493443d8b4b0faa0f1c9a28ec502f60674103883f14a1364e6c993170eba27cc62086611d962e2a724d43f21b9364e08593a122ee2fec6d9871b0512491c2fc836f1d7e0a4c9248f3d07ca380c26f4b6f8542068c7a543e98e42042c1f486a7a9924b721f4c76307d1183e34b845287d34c5c08583e917c21af435b89950e4a0cdc353837d0eba2f4c08388c70c1d1a9e4dd89f313da1a9c463813112c23bca1f4c71d0df21cdc2fd868f258a2ad45188d3f270a3cf47248e4d07d20cac6bc4ae58cc2468235ec6f90bf20a249d08ea315ca2c345b78e4f1e763cf43478d930d793cf6135825b0059364e9e18ead1b253cee935938504d600b2727c71d05124e84a248e4f17f609ac9624f2d9c023cb279cc6bf25413cce24d90c89d3f0f2c1b646258c4a18a43778e9e869b18941a685fd0bfe3b0a798c0c509c13a8620a8ea09e5f17e42158ee48f831f042704f2d96f64af2795d0710b4e4f52518c6f90e6e17ec5b74a29946228a278fc71d20593c7627a906917693c46076812d00a63c4278dd34105c13c5638e84f51dd53c4ea3c86210dde17fc6914f118c52188c2158e449e1f10948ad8d069e1317fc5bd4c238bfa308a783c40f15793c162d2874e99c70ecc9b94bf999c62fe2781d22906d9090e12186889e0313dc2d38efd972a03bc2d14ef79d9a0dca775c6fb0dea1cfc28d4ee78df61ce427b86f49dcb1bec7008e469dc7013417243cd879a032276bc36f06e60f342444ecd8646054c076834a9d8704ac76646038c0a1bbc3018b7b0a352916522851a9d6b2a3c2188c069d5b015c9db47ef8fde15442af89be9d5713dc756410b9d721964331810b13292f860a684410db31114064410b8e42042c75c86671dae1b62085ceb90cc6196408589958eba3102085ceb90cce1c8436c810b05121c6c39093e9022e4b72085ceb90cc6042c3ae8bf482173ae433387210db23aac754833717c206fc38d8eb90cc64c5c085855f06fa040c4ca8ec31db21d74585cb0b169620a47aa4b0b81de06ea4cac37d0abe0cdc307c1311db1042e3928eab1d72198c7548be105124c5c3938995066e06fc38d9427021626ec76189d303463d54a7d8b0b06e5042e18d84e7290e183c0854eab9d72199c3908eab0db12f8675c8663262e4b6475c86670e423ad436c49db86560f1c97f93448ae315c45f0855f13b515c62b8855713913b8603e822329d13b5e226871d05124fa475193ef290600b403b847d00ae0a52769c5d126c13b3e03e8ebf052e393401683f108f939fe73f882a9d9b046c0164ecb9c0e3b261e58e8c9d8b0f1c9274ec38b4a1ce437d91592296267c07794450c020fd275fc32f28fd3ae63b18a829d6b0ecc10e83d51d670f2c7034eaf851651b2756c6fb0e724dec66d4eab80fa385a754c3c72685)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd6424091f9077e0f6a2b8c40107fe26b2277c7f1291604ac3798de51c590d361308f5123f1019e14d848121c247e2021c04304d217e49e7913d219a381402a806705262b2c55843178e46457a122c5670ae626fa115c75d0fdd045e390875d263a15445fa404380860ebc8b293168087010c38d832305120dcc1d794cb14da0c8c38d828906e60ebc08b8ecc80871d8c021822b139250940598721262e1d7498e87f313e62fd45938c350bda139c1bd872d118e238c18b88d48457010c3b180b3069a468c58d94250e421d7498e89f3164e2f3461a40438e42010c089ce972625010e08984ed0ec6509431580b30e4209143ae87f313e62fd45a58943164e30d44a385ed06420dec39688e311c222943c191d9242613bc021822a848b1c842b8857922be091474241138ec61c840898bed23461d7498989f3164e29dc8ee857306f6231c5854bcda41e37c258dc5670ae626ea32ac75d06132c6c5b3855116b9045e18483230e360a241b781171cae113c5fd86549637156c2b38bb296230ebc8b249d98052113c5e649c5864e3b0c1898e2c85bf3fac80782df1fad240e6588ff68fd30ef4481434d889a1c649f7834c84db38b413644ed875e1bcc27d84f918fd0916210840f1c5a1c8c3028259050613b412247238842103c7618e01257917d6132829a89db411ca6e864e881b136471a817a86b31a6439140b38ec602ca17bc5ad17b109e64e289d88457207409d887506ba08ac17b82790fd21dbc2fa84ed0efd0d36568907b226e099c5884311a8be35f2136ce3b004e31fa059c0b3262d061609191dc816706143ae80b3069a24b44638311132902ce05987250eba1c9c58d88c704da489c54e8a51175e2e920c2c8c703090d3698b88c701660614206834d06b2103258dc41b1c0616bc34a86e922710d660c2835901650d3620f834c86b344f486683590cd60ca4707440d8eba10340858b26881b1d74206818501664c5c0858b1b13e631b45fa88cb86f6232a636c15529de13ec95e4bed89ea2f6438c844d0e9a2b443df834a96370ebc8ee8a8f180e046c2078b1a95c32f9c32c8bec91a72b844f14723875e1bf41308dfb2916120416e440d8eba1c84528931d0eba042c593875d13e604144ca81850eba27cc39187250e4e02cc085840d186a1d743908bf523a2139c43c83170fe617b44694317862e0c84a4588cf1695103638c844d1db24fbc56887bf20f6099c22343118166061418880b3262e042c03e8e4b00fa479c38c844d081a31b49d98e5724d24c0402a85e32189392e11192be862317e418893cf29b610447164b1b9c5a31fa51ecb1b0cba28f2188c26b06212ebe0488e64975313f42e8920a93932ea45d7856b139138e63ae8b2717a62fd4a7289f297872c545e189e329ca2f9a70ad0e123352c6e5238659147d10760858b150cb22c6a0c2c0b30e42243420e81850e424c4c35e80b2830b1d8c0c2810b0e424c5c3ae87270e4a4b7498e8a9d164e29445d294eb0212024440c87d310f2072c70a90b3033a2fd43f18c0c883b1d8c20e863d016524362699312883b107437d81850e42489c34d875d0e4a4b7498987f3153a30d45288ba50b5a487c1278091169638e415094631c9510760c280b3083a18f62699316883b1c843ae87270e4a4b7498e8a9d186a29445d28405049e18f20c2c41d0ec602cc98b8185076224343ae8995932a196461a490d89b21c642268f3b2612151c2f183d71c6a2fec61e864e830b1d8c98b810b0e4a0ec48b2872125ba3d941bc83190eba2fd452889f3027647840c28811040e20744864d0f8762459220ed1911b123582206c719089a4f9c9f7840d083a00b40a58d0e9ecf0c6442d4b078e061c145834f63883e46427a3c19b01da066279dc6e50dde4eca78dc6e527de3802579c31915e53c3e327864d0716508a785c0530a412fe670088f3025a00b42078d3091e7146c4798b7a97af2f5c5fc4b2d965a0a52767c01d04ae525a744c5f12389162627485889cb74cac70f847c9c632f1c2b589e6866706cc1994d7da65615226b5c5b5216e2f6638c844d09ea1efc89d4bcd89fe50a2588c4470f7d2b46379832928512b26588856316092ade367861685571c641554a83849e02447184841880a2102136c3b504d929de2e888c892fb1a5478748899e360b7242dc109239519869138d5a8167468c33086690166265224fc0db05c102ce05991a287d306740e543419e02452a198d1dd054e3ad2059c0b300223b3a094c69919b902ce3928e5b262e16b437d8f6307d20e9c90f869b10b608741988325025202cc7d581eb035a09c2198c10b1cb619a498b8f6307d2216c7b286fb0b5a487c34d8985111217e419888c5156e25f45758ac90682426c56843319cb64c5c1f48f630df616b490f869b130a216c444821d0bf20e9c0858669284a1c841bc83190eba1fcc4f98ba517ea0d0409d8c0d090e13ac1988fab03d607c424f945f246a3c2c6be8e88866304041988811103221f43c2853108ce061a4c2c5f90e3213d45478c07082e35aa1a0d41f14ee1b9c4c24331843a17e439d85ad0202049c1a082472786105c2f3849b066229dc5b885da9113047c79d8d7090b73d8c72d86fb262e16b41f4921f0d360e9c8b28f610cd2042c3908f650eba1c9c96e87f314a227cc5d28a9d23c2024440b90a510da) (ReplayFast.packedGroup 6 0x59e741864e82370a6c0958737001e0ebc37e826704b20a640b38dc5000a0c8c08d864309da1bd40b6c36707a5059e14c825904ce04ac12f800f125a0ebc75f84ed0f06059c249816c82cf180439b86fd07ee25443248167064a1214346434da9f60db212fc261053504ae00783af069a15642d6825f20f60d3c3768327025644e43c1890308263d6c34d4903801e156412f8dd8820b0414592425f801e0ebc481805704be0d3400785590b5a271434d86a52271240e007855909da457a465c9f10cca2792413c9cb13aa17144fa4559939a003a2aac5550ab1097e12f84170f050d36007892d069920965bb8b548f0738b43c14555a75a1552323c5ad08a505b632384da82d705ac7e4816d1e2d05ae0c1816b1e3119ae3499326801f003c1d7862f1452191e74a84de8c5f0ebc5ef4385870a18bc3189006870b3f143168fce86b31afc34342df86020ada0b3c64708ad019e82e8c50808741ec1938d62801f0ebc007806700862694412873506b2059c6cc4067801e010c4d2873506b2019a0becddf02f9010e588800f0fe6003c38991510085019e16f806686b302cc56342df904a3964807406793de1d8c4f6404396d22eec60d400f875e1bf400787210166019c4e08043104a059c83d834f0dda1b9c37880471109059e19b828f04b209846dc8f9b1e52403c46782bf02ce0b7a021c00f0e42019c4e080b3075e0cdc0218825201e39641c28c7f06b209a412c8261085a10cc467849100520afc09781bb1fd612f47788f5f120639f21c2c721138253fc22b8dc286ff1d8c3ae8b2717ea232c4f943579f4a0d4e3b1875d153909b6062822680cf003c1d7806704da41ec82f834f064e063c02183d9051a0a4a16fc385201d09b60ad80b30e420ebc19b8049051e45945a8900f1fae09841bf826d00520d5c1ec901911ae0d4c1d4946305bd0d5e7eb900f2112056416f83571e510dfe147815b066e0d4400282df031642241b64067801e1c846fa80671831087e111931680cf056c00780b30e420ebc19b8067043e088c5a8900f0086099c12c8261015237443c6882706fe0d44136802902b23ca41ab83551fae0a3480c4067801e010c12c81990532337c1ec400f875e1cd4007834f00ce353c4e0801f00aa011c4cd4067801e0ebc1a78067031e0f6a1c2cf291fae0d5c16f40678536003e1348385075e003c6dc83da801f1cd41c2866b00ce20944e0800f00a604bc014843313373a148338dc2904b0ebc0aa8323069119ae4e0866b13510e1613483af22ca056c19b8067070a209c3c6882510161cd41308267075e2d444cd821f0152380c46b828f07520d2ca318dfb000632d47054e03843e2d440ad8dd100060a6414380c89bf739f47f589691fed37466e88d591cf937d6111931298330ebc82f92be8cd719ac4f84b7796ee30626e2c299051a0f4a6ccc34f008e353a108c0d30421358e3cf83d298ff015402b834e984b406c6e24c119e6a36fa5f4cd99011a358a5f1c75f174d284e4ee866517d22ffc2e28c3693bb2fcc60585c5189515be8d3807f02560d3a2aac9dd0ade15544e549dd93ba15745f149cd89b627162d983af09da1f9428d84130236271463f48ab884a136a3c1cec30695019e60880670e6a2702033c73500ce3a12082c75f1651019e0338735163e0ebc3c1810506461c6c1448ef6820b055479081050cca2fa44f2813b162d04163358105176204ec581466b915626f2082c66b02760412335ca13184a2c5a082ca35184a2fa2033c735163e2f444f88a4f020a3b643358067119e2a6c5a482bf23d922ae4e684e7115637c63af89e6939b1d7c4e64c25820a100499c921498334bbc5c54c1196224c625efd2f707b52e1e07184e086930d241a5805320c52c7e34f8b1e96d32e1c3b08b6897772eec332865f18492eee3b38bdf1776306444d8c10970b10049838eda958f2e1462283af158e197c7b087831875376673b907a9837306c3b08c4686b30d641a74b5596aa2e1a238c65f07fa11c26e5c71d029a37ca6bece451c56458a3f0c7e1180d028e08f80a2966313dc59883e70b45357e8bd8e571c8d32c62f492fa9847091c1684bed9b9644d408a81211c892f362fc8e02971f13d43f24551978e15445f546138bda184c9c1877e8b33080483a41f1875a1662051c2190b620ee40f880a322ce447490b8d70966313dca0e49bb8b5a384a4acc9570aa22562284c509242525864b0827713752c7e35b90109637002c3d54ad18dce2b442248e2c96171c6427a8f48959735a4500c4611b7d25d64ba8d5f140129f62da8a7c932303344c849c58de62712558c5f9184520161d88804951b1c0c5c74937819a24da2c8c7410b2129b65b9934694531cdc6ec4a2586ee47824e9c02926ed274639f89d0935b17f44e949a189f22c7a0cfc083033d0fce01483f293270c8c6fa430f899e0c3a4c8c03d20a5250e0ff94d291ab00cc5464125803a04922c9c1f90b2515960bc85648fdf51a44d0477d82f21df22b1ca290ac6155c51247838bf209a49e7913d06b301546a74155a9de0554194913680cf37eca4582610dfa0d64033434d8fe204ac6fd8783111e0d32311c6950c450ed61da85510ad6264a1dac9910abe2cc2021c0431bf60ed23c1d48b04c20a4491a807f23f203143f5448189363c021dac04304c20ed437e87f120f6)) (q (ReplayFast.packedGroup 6 0x25b60848a1490d321a42ad87211b26159c74248698ab609643b1875d17a62e945288b2715d62e2c1fe831906f2216a2adc721262609643b188690c4a4b144b68d19244e1c843ae8e8506a61fcc3948a51181a156c048848717ea301c6168e6292db16b427b914b22ae29149d38b311e0206cc1d39165025921a6390931310d23462459c3a722c921a65a882590ec650944c688e310264b1443484f714ee18942d688b324d64f0c04e874b240245b48b2896d25b202443ae8dff164e2fd409d89f2931b1d743968b2706f22baa459c86914ee509447188e7116626345198a51143e291c9718a4a931b21a453b87210eba3a141a992dd164e2fd46208091131a0de421e920128363982434d4250e421d741a987f31a324b746068a51164e02441bc84870e5a238c43484a8931b204c2d68dab1da92606390898d1301269e3b287631756156c5b545798ec615e45b1855f134d22fe45f8d5893ff12543f6496d94ae27fc52e939512d926ae16e83b7018a0b0247ec75d11fa15ac5b442458eba09145ae856b13552da63b18bd296ab159c2864ad18ec61d7498e8ad10ad627ca585cbd916152d4696280b2962716942cf4ad18ec62f4c6fb8d1890df1fec4374acb8e6e37a2563c55f17e929ae16c89ea94734b4c05849d593aa121c4d74a358b52324a514cb9b17fe121c6174a13a06e421a4f6c091174527ae11b90828a6714cc9de48818e2222024e6c47f19491d9e3b38c1493971d9c6194881910242724e4c5ad1f55153651c8a2d0a9a28d24e2c49522a926a655a80b2932b134c24c49938b6e31c24c5c6c305991c3602882e489271c342494963a5d22e32469d0af205d233e8028acb1ffd232e2148626892f125c4f848af89363bf2249c43d092522165d88bcb087a2d6a312c41f0c4913fe140828504c105f60be8ba2808713fc02148658c2e46742f58c3a888f00b422380ed0a891fc66618eb0824713d409187f0869b0d341d0482798d203223f8d4cf21751f3e58a865d16250c9e34883268f2b50d45ea47238c024cc2321c6431dcd1a6e4e48bac8cfb0a0c14a415f8cfa057c6ae468d8a3644ec37293f28d0b41c42aa463b81c61222276c601183a46a4345449793d61a8c4fa44938bd618ec45786148713181c1c4849287930fb43f643af97922f421d4c691209a0b7c342426984d232ea1a7c65713e10d2e33188d286530ca446543498e6e32821a3c7391e090ca6334866713c50c9e39b8cdc862f00a42d3849717290c0e32b8a9084b30ebc12c9165263109a64ca865d0cc630aa133ca6b1801098615b835884b30ebc98c800f0dfa098489e87f106961bb412c88c7068e0f6a12cc2610fe20ebc98c834f04ce00141d4834b118e003c37390ad227a09641938ad11c5a0ca43798a29060609a41e983bb152e1a3439183db040e13b2134c22b04d10c0e24b8f1284d30f6c103826884c34c6413083af001e3acc1e9418382fe060c7c542698ec61f3c6d94261a632231c98c83af001e0f4c13083c91c0d09861d79319062e0f4c1ed83cf0f2a0984134800f0dfa0c0c1a3c4d30d36019a181c3af26320c5c18183d307b6098412c832704d2003c39a82070776099c09780f301de0d1c1a48a29104e2a5c2f184790bca15242cf868d0e4613b63af84ec8e4727743914827862e4c6412c8327075e0c0c1ed800f068e0d242f184790a920dfa3e7c75d1696294460687cf17a51c8e5e88b2519a2293a276cbf7174e30dc5ea886514a50c0e18b826726320964193812f01de0ebc1308347001e0c0c46790750566381a181c31704ce4c6412c8327025e03bc1d78261068e0f4c84b92b106060a62193c00f0b5a1c8c2768518862f4c6400786fd20f61bcc37686e70de20c9c18b88c7110a01dc14d468d92c6209c4ea898b137a0e3c4cb4641a83230a4339462f9e060f622dfc7172625124e249904c873b2e4c3ae839c872b17642cf417d880a2f420b2c17d1b7e3e2c0b28f2286e716fc1ca8b7f0b762fda007c62f001e0ebc74a9165234e01fc023834e80870fc42a3400f801e231c317400f8d4a010c007871d064618bc3208373075e4594144868d132620fe014883e8d1b1bf46038ea505b241a2320c3af07a60f6c11291651b6d010e021862f001e0ebc8b283db0d1a19041a586f30dce0ca41938547001e0ebc714844f1b891906317804300a60ebc8b283db0d1a003c12c84471b8a1c6432049a5980e0f9475a4043801e41ec37386f3075e0d3c1ed8043121619063208546933741a42b746418dfa0a6c029834704b21214320829880870ebc021492d86060f3a481c825202d1e0e2528c4c8d1b242c98181508c7f0d4c54b456f9b86406c6e08c248ab31cdc30084859f463a6c01643678ff61fb2087c0e7021e3c3212fc7370c022dc20b7c3c917b905b66f889e2801f1cd4727800e82ab0f6c5ba83d282571eac43190d72681046e1009086801f003c49683af023615bc06f83da82370a6c1d7800f023609641b3829904d231fc12f873502561cdc49686fd09da1e0c30383e502da05546e28ebf090a0c941d4863f0a2e43bc346822f07b645a42d18e85196615641bf88cb1426373c2319003030605bc6bd45598c9215641bf94208c93304480745599cb2060c0b78d80890b46a434583cf045d05b60148737075e1bf4191816d1c990d9e63f83e70f05) (ReplayFast.packedGroup 6 0x1ca45ab92bf0202301c1fc8eb91a1e28cc3b187fb06f23d923fdc75d24ee2a72394c07d066100d6003803506fe253c12c87fb0ec625ec58389e30e522f9c40d855f1fb1253e2d68b0a8ff70dfc3b1807984b201e450c86c90eba184a364c2591b6901e66da837b0eba01e454e88171036093c45488e90d910dfe12c87fb000e253c3fd8a3306f20dfc687876316022bf45088a5d080a042412786d324b5253e3b18ae48ff7001c75c837f1466343c3f7c7630eba2f4c5d28a51153a10144a7437f84b226043f740358ec600d46878259000e0dfc50c8db50eba30d4309c5ad284a01e46238b27102e204418c88a90c250dfe1bf80351a1e23f21bfc0351a1e09644c0837e86f726241bd87fa8e53278c51f8adb144a2c521bfc0351a1e096458e872d11c6204c3ae876300f327cc5758a51272a2c9a01ac0350e520dfc01a8079244e290c0ad822300fa4afc7a38c0714ee06dc5f48f5f1cfa34047cd4a4384b2260203cc03504b2260403c84de8ff745cc4c4437f806a09641bf89810f3f0964111879e86ff09645e4407980f20a6a198c0e109bd00d65ec92270662116c1bf8223116a01f40cc92bf0a76148c6038a770ff62fa47d98f8b200a402c01a80d308d90dfe8078bd9244e399c521837f180e02342f18f8a8663403c12c8007066224b68b28e8d05260e9c4964bd984b21fbc1118bc90f3f01f45ab8f47026a00743cf8e8c97932c744c64a439192269e3ae8763134d1fbe00388fd04b2290c3f749818eba26025e3c51b148a146477d812c862f13dc18b4b318b4e2cc25ddc68f19e92a362918a8c8b231d342c84bad89f237925cdd4331e1d2e5627a8f2a97271cdc6bc43c1878231ba5bcc25919b52aa60ff8aa896c707ec6a24953837e254a2bcc81314490cc612283310af11fbe3ae87ef178d2b463ae8964958f069c807496d8ace2c6a4add31d066e101430c88ad10364d9c4ad896d068929f624c802094871c843b1942515a1286637d87370d26191a364c6190c2a0fe43648c070e5a269e56389f292b71f9c1a289651432088c762455194862b7c0858bc70eca2c6c60b8e310aa2159c7708b78929f042493b437f98da0dfa434c4050c311fbe5218b1b15bd1bd62b3931c8d0b0c1c1eb46398df21bd4784851a8c4b13d469145ff8b5a2b0c509455b89d6526a128c25112b512061d98ec8800f0d5c003434d8e3a0d32003c007262d030e09a819a800f001c31280c311fa156c00380c31dc2045e3b181168187001c31292c50ab6120434b83b100760b74352818116c631d406185ff28b112062ad84810796381c00344819d1a2d4412c92c50526489c84a894e85570a2415542178856105c6be40df8682452c8ab83e70901001e0038b9501be0ecc2da86390d2e0b9453e821710d24eb489d81d907b5085e2da811f042e1fbc17e46398b6a001c2ad87210c72231c9d68685227610ac20b81190d4a35f231cc11f042e2e4c06c819a81bf2e54003855b04b2269c5cd93ad09ea1c7419d86390e9a169c63a83db11a24f5406f836505212e6e12c8007134e2e542ad85790676284a5aec5ad268a367c95e8a452641269e5ca8007258a156c5ae80d1134e31bc50f932b06812d768b28b5d0e9649aa01dc3b100752e5639093130ab6001c12284458446137c07084451e860a425c9c5b519c5296e3ae872114b52dfe19583a7078e0e7c84a834c929f04c47f58fb91cfa3bc4164894e94b71d8c96e931d16362942003c55b0676001c1abc7211c9d001e00392c50ab60d5c34b83b105ca438416e8a5b16ef223c1484a5b8d2e0ec417283c718ea0f6450383bf29290d5e390931316ee001c962855b04b22d445098a5b06ae1d8c3ae89f314a22bac5a5837d18a52dde962855b000e1c849898b5d8b5a45941118ac3074e2d0ca1893a522ad2d0e45a83410bb5287e27a871d029a4f5231cc4f52276291431c4a13a3ba2a3c27a8639854e3c7c096461b878e5162003c007262d0d5e19583a7078e0e7c84a834d033f18e414840d1874e00ee1e383d2800f231c962855b000e1d2c34b80d1045e0f6c873864506ad001e31488c7000e1a5c5b1400784b225cc9dd92c50ab62d44900803b0e96034415f800722ca287a068c3c7045d00ee30d941b240209644b9908d27764b142ad86f91426516c5ae82bf03762ddc7d2894f1d6e00047638ee91da23bb474c803b01a208b4174805f1dfe0f8c263819f16852dde12c855b12e625840259474943f253c7784a13a58a48049dd86f9068e0e9c15f835692c3088c1488f430321186e900908d27764b142ad8b510df21c744b0873d0e96186c50f8a13057e001c1a94a138656284c37a4a1f97b60cac5324961a58a156c35b920104b225cc84693bb0df21c845ae8b75057e2f6ca2d875d0ec61fcc1a98d1912c2287c606848723320b2c71b4b75844605340ca46398c720f625b5cd2f03312da61d383c7073e0ad46e34b6387620b9450383da96bb487c59593448ab74c5c463855a8a1b30342868bd29637042436592f90e59295e2d28e8694973d1c710498d8ec61c8498e8e8525ba159c4c64a47834644122adc55b0d2e4c9c42f80111c2921a600886970df2191c39b86b71635156e434855b04b22d443b194251466364c4c6856b23ee36ca4c6c75d131a294459388e302124cca519c25925c1287e09889610001))) (q (q (ReplayFast.packedGroup 6 0x1b3444d8e01005a124c28d49a585c20b9411a861a84871afc12184990056181c130498f95d2501441e498d8d92049c210895e92c709cc1494395a9f60e52391c2590e46477454784930259050e54f8c4914a62bb40a18b4c8e47231c3918a1292b71bbc3798ea691370a2438d801b00ee1084a2582970de647ba3f7c77708621472249c32f01da110204cc5bf12b60264249834b8446096451788c70695124e4ad85bf0132088c687871704b2124c351c8c700fa19a633487ef0335124e09182590926183400192dd1d0a226c1278963170a4ffa249c60d00062f545e58bd116b61a8c24940998512088c04c946b0191260674683cb17b9050e127814289272f2c5608a7509262ec244dca6f14f6226c548496d95d2195c57149678bd620f24b1cb8d17ee310c32d8b848927093c2494961a8b251224adc60d0b7e0d062d688c706820f024aad1b705b9253e4b18c428a032e4421e8b9e8247096409142538b4a231c38e85d10fc637cc12990dd09120a14871412382460dea220c28926c5048e12c81228783088c1e08441297253a2091c60d0a020d5c98b812304463a341e58bdd2972210601a87ef16ad1b0698e8a5117ea3c745a54123824616b41a083c1844650c21a0c2231d8a455c1a084af1d964e22145c32d0d81048e09188411e9e0cb414590c0824742dc091871d078200d47558a1e91df3a0c8c4450184b223ba07fc50101fd23be477837a91fb32e450448ef9a1e4c5a333c5ad0ccd23ae1428292908335242d98ac28abf0a2438d855e8e4f38045e347059c5e0c32366c027065a0a04a2546c99e0e2b9a355d0c718ce032a333ce0111e5184e139823519c116ae2d581af1bd5124698b88c709210f2622583c88a871b849724509905623bc410449184b21d741bc8078864f12442d4854280f301e419386630eba1d94610407980f20c9c33384d323450c9e12c8721262601e428485b30df60c9c337875d0d561a641d8864711b60d1c36487631a1e184a364c9fd141a2aac56981a3198d1aae97083270eba1d8c593940b1539142635583270e421b24948875d0d9a142451d46c9a51a1aae6c992e1064e1d744aa875d00f21b24284c3190e0a17b4a758b1b102e204445485090efd0c9e39087f30e4e1aac03c83b1064d0ffe39b86990b5e114c36f83fe8d9b28545648b1b16091aae98b872725c2504403c85b30df61d74348921f00f20d4c3bc824f0d9a1d8c4718b4b0e5a1aac1fc8c0709a650b2366c24f0d991c9e98b8763284a01e4269898c8d932c144b684d315f50ffe157911322ea38d21d2c7d3039501e612c8078864b10045aa41b7864a0e9453e8029036d01e603c8d188287050c8ec407980f21c9c390931307fe1b2403c8663016600d412387210eba2c9c9b3881910f21c94420931d14324d5c5d783528d9301e433186c880f31d7403c8379a5c20de455340798eba4b8403c931689f70c6c579407980f213ea30cc729257d01e62d68035048e1d8c3908b2706324d9c33f91fb102e31043f988a900f2286430c916507f21d2c1d3851922ae515c27647fb99f64d6227dc035048e1c844ad43ff8eba0ffc3318a5087ff4e2c3ae88eb27161d743fd8a3b006a091c50a8319067a00d42d68247102e22a430c83f907fe301c8af852109f6014c096898914411fee3fd88eb86f228523fdc035048e28549b38763102e22a430c840514551fbe7a38f368d830a0486043c1980e0f0436047cf93560b923cfc4050a211b064d28c6e888b1804751419f82161f3a01ad317033e001c01a8669088a3ae2334c2231d8a01f40cc8e8d187a1fea222c035033e19a447584450f3e343c003842d0eba1d8c68c835314a21b043f748eb84463b1437d88b518f61ca40cc8b571e8e04845a185db0b2e1ce46f38d2f1d191fee03e82968fdf093c0488e328f3f343c6ab90e112c1154611283d8888b00d4a6592e0833f00d4a65819f06f74b841be8c0486d7432449a8ed2833f00d42a886692996088c7628007033e0dec37d88b50e522d5c0cc86a51e8e04845a1859706d60a5a0cfc0350aa219a468782231d8a532c222807d16ae06643528f470f3e1bec45a8121168613642cb836b131e067a222c035088a15423cfc10b0e421fbc96e4669844628bc22245518aa21fea2afc8eb2882054a2a8c551006a042ca65879f25aa0dfc1e3872325c21d743b189f317ea157c334479f806a532c91392e10eba1d8c68c835315062942391c5ad180e2a3c89d840f025a03b44b38e068cd3509c5a589f318a629422a8c035299604c43ae896511fa3b621bfc3b125aa3a541e3829b21c201fc33582db003a51621bdc75d0aa10d2e1118b7529d220fc03a8134806b096401a8729053500d6003803506961fec1bd80b31432489c63686630e4a1d744f98ba517ea29445938a9d027602446fe437b8e42253c391434b806a001c390834b06f6088c3cf866923460dfc4c446698cce19a4572437b86f6198c4bd434b800e00d41a589811e222626111807d257d26061a5800713024d343b18bc2930300d41a586631c72198c6da479f8f3e000a1a5c34b0ff7001c75c47238eba09a21a5c0350cce468c1a582230f3e0dfe03e9409149647a21a5c007006a199c8d180b325c20d2c39186b51c0d0d2e3318721172e28f41a5841d075e10142b58f66806b001c1bf80350446) (ReplayFast.packedGroup 6 0x358496a8e951d9e43ec679861a869716fc01182530b5e0b2e34b82650df2217c745898708a5008e011871707060b2a1a0c85f06d20b02165c2cb18650c9e2d68f2d1c02105c28c4253864e2f842df832704a60d041b386bd06950d9e2df88c70b7e0c9c129834106fe0d9c32a8007048e088c762837f0e421a9c3ae87630d810d9e2df8981064d0d2e11188c709a601f4420434180463ae4129432786f6094a165cadb06fa278a07fc32f01fd050e2fd814304f901d603a8638855716b44fc42538b7e0b2c39788c706ce0dac35e83270556106c129834b09a6282c09893fd244e0004669869f152e024459781a306810dae37c88c70e5e1c7419d85ff0696282c098847106d60cac166844513b50dae669836b0b8a00046f68a390d3e1adc9fe83eb1d39171654b80910a032f8c5d14471918e0cec2ff834b02621cbc50586f90b5e1a5490f836b07121a7c35b81b91d3a4ff466983eb83460ca21c4c5af0df21a5490f85fb14620e243f684af23690d9e165872f06cd0d0655c8b2f173e29cc5d0831b1d110b2e2df82cb06821af41ca82230d450e5635e8395118e0f021cac6f907290f0638b8a0b0262134c1e08a9f14a619845d343c189a61c5c5f783c1059a1d7c5f989f115d230fc5e88b490c8a31121e0c717141604c46f68001152e1d7c4f68cd286830b2c38b85bf004630cc1e08223118e01f41a0866887831c5c01183838ebe1882165c5bf06a20b2c0ad871704460e0c762882310c20fac37c833b06fe11c41e0848f8e6e1a3ca1544718e2e0dfc19d82231d8a26042388b8915362fcc5748a4f189630fc5d18bd116921c2421e83fd0a9e4f1418d8a0523e221dc2e285c90be217cc436848f269d11c63af8b8d17ee310c5ea8ba7129e11c21e0c69f07821a7c6258b8d15da2fdc6218bd5169a31244a78b810cbe139c18d85f111610f065f7875f15362fcc5748c3f188a2f445a485f10542139c18d91bf11410dfe37c822322ca16b43a0897d078213dc1bf87290dc62dac74643eb8e2e0d9e0118d82859716fc1f5871706760b2c46381311382282c32884571dd2253c44283671bda000454b8e8519a6024428046518d3e1adc77943678d2a17ec4ff87ed176e11fc287875f10e22fcc60589dd11a50b2e2df88c70e2e4b742df83eb057e489c19d871706ce2e3454f8bf713ea310c5298ba7087a157408182ca88471be490f868f16fd0d9e15f92270e2e0cec3af8b8915362fcc4f88a4f142e30fc5d1843d0aba0b2e0488001054e115473942bf8e2e0cec34a8425084626848da845506ce1a7c35b82bf05961d7c5c68bf718864fdc21e8fe885972e2454d8bf3187e2d24622843d05950d9e34a8425236a108c2fd83671bc62a52322c91f09ce17c48f543eb80461c5c56e8c330ebe0faa211c5ad0df6487c3488b7e82471dc43228122835b2ad420f81ac88372ad49628a3108223cf21cac71b24920a242fc93a1161a3a9a1b3c4ff1d3e09820d6c6f90e6e2ad496285fb0d1e108c208841b04b60d7c0d683670e360a2454341ad834e4d145b481ad13550d9e27f836704c214141e58c75072a0db231cc9ad005918861f58ade8a2717ec1b1442997da001a1c4c389005a3cf4214827c86770a242fc871b0df24e845868a8728da0cec79e83e5156a18845fd822e888b17ec53243eb93ce0df461b437f89ee455c52284171c5618e2165c2a11fd1050e9dd82608247355c0cd40998002330c1658ec080df0a9c50440238b7e231c38b85bf0132048c011806e81a3068c410402384b24b746698023142e040c47a402399a64b541e3832904b24b74506820707760ec406887f300464c740a1936b080a100474284d317c605f20a1c3b125aa0eec506820704b24b741e3832919a603441e5824702861a6416e888f09a63a2a0a1ce0706fd008e3f985ed25aa0f1c194825925ba008c123825704c61e9c7008817115224548ce402387623a5450692d5067616b43f9825925ba0f1c194831b07760ec434f802307d604a414e82db076e281c29040d18d2603443d3824705ca0b74044829d039a445c67f40d19022206431987d319fe073414e8089198901be38b809904b2048c03782cd25ba03440a142cda29e1c745bf4143a5ba2a5c12787f302860ca43d382a1102e204440088bb0c660b349ec8cff0d8e1d54625432986522d320a1d2dd152e093c3f985ed028620f4194c75f16910c9e38e825313b50c0e1818a9a80df1c5c04c825902464b7403780d1942e1d7c4fa810314a501be12c80990b7e1c5c96e8123152e093c30683510ca204c498e80d10e360a247548601064e1114366864d0d6a0adc037869b0ebe27d42a98bf680df116c12c8eb71d8e3af413992cf189e01dc0008a8b1ade1e1c066806e864f093c3068e8508021b4c92d8acd065215a428940d184b2048c068931d25ba2a5c127860d131e09a43af8b49187e1e9c18d85eb0e0e205c40d86d51152139c274861717e6302c193817c8ca31cdc2d6872314261c6c144860111363594149865111fa4e72509c72304b22d7496e8a97049e18344c7826917de1d7c5a48c3f0f4e0c6c2f5881710221dfc45484e5122a185a4c7d2dd152e093c509875f169230fc2f5898e94272d344b38c4294230cbc8124a0d87620f6a4d5c131141617541b98eee92374cfc48d49a1854e268244dd3e90e36)) (q (ReplayFast.packedGroup 6 0x1dc11783cb07aa231c39181a70bf61a3c20d833b00ea0d641c491a90285069e12c8239118e1cdc03b872302621cbc01181a707621a4c506826f191a41720d3c22f0796032412c8239118e1cdc03b8723026208bc1e583d51d2a089438e872f04b2008c5ee8e0701c2090c01a82910512069a121c7470e961cdc169824319c233045bc42438036007c0da87e3048612642764239847208bc1b283cb17ba1ca414c4239845e0f2c36c422f845e3a3412c873700ed08be2a8822f06da0a14064422f82f60f5486e87e307b22f8411782590e4604c4397855100460324142880920ae48241f6899520d21ad411c82451416252c3ca423982623fe44b28ed8845f2f8438e92d507aa08e437986df0de208bc5c9423984b205ec391813125aa432438e83d5228a0dbc87287ff194a0a14144872f04b2008c70380031dba0be44a9823887ab0e7c1d382b3078e092c1ea434d878e0e9c195834d21c514ce39a8e8489ff2e2c39a8d52899f0a84266d0b51055127e1509221105511c65b3873508e1125e2fc8623000d11c63ae8b648893158c2a640db81b64d02222c0570e19108e6938e8086e7042c248426786e612441338bd717d50fae11a825904e50f4634889fe87831a84594439b994a2eec8d443958212068c3d392e722110dc6127837086ff093c819422b8df208aa0f8c11f03e20864875437184b22a921b3c44d0e321efa184c30928ed0d2e29d916c85af00cc7ae42cb8736460215fc7b314ce14ac2668e1d25350ade16b853284cf2f5c133427b8962271a130c6750add08ae34a9040834f000c35f8dbf202e3b747c58171092d01ee011900e80ef008c0d280770b7e1af40d3807b072906b63418006834f231c476836680f7231c098822a80ef01dc1e8807a813b03848d3407b853201de0d282810512069c14781ad00ee01ec3418007013a16fc4638367078102763418007258a1c5c01186bd083e38041b58d3106e209ec077809c835b0a3c96282890e2e008c91a8d61059a42540d689c1201e51340858a5914f629a44b7924d14e906b69628d61059a1c5c01183410d6e1a7c7f387f521a24fda0d3c1a50e2e008c0d381ad0bea0dfc09882610216231c56342618e2e0d2c13041ad834e069438b8023035a270409888c7093e09840858ac684c3231c14487170046111458f8da30bf61a3c27f41ad8e2e008c0d6810b04c2231c01181a50e2e0a240d6810b04c216b416584230ffe069c14282b7057d0d0662f8006857f008c6df80591fca0d447f98de3026e03541748f231eae07ec5b183eb0f020592130c555201d06b60d281ad118e06940d38281053609ac70081ad0b5a0b2c2118137054e1ffc38b8289050a0afc79c88af068106b64be84da834f0a2414281a50e2e008c13085f50892069c0858e07158d069e1ca87170046069c0d68b1e88930694130837f8e2e1af49894261834a1c5c011837f13823b64238871713820a2414282810046282c4638449163e368c2fd868f04c2127e26d82651ba50dfe0d2837f0b5a0a0414d826b1ce90dfe38b80230aaa452c24f41a586fe069475985be86ff0dfc26781a500ee4b541b68153004e258a1bfc1a50b7e133c75992d506fd08ae568822b1db1133e2df81a5050a381a24fc44508e3042c80744498baa40342de8ac5020e270c5dc8bbd177d11162ea837320190fae7f98a9923ea1e8c733436b91a246ea1b4c6e512b509ee35b85d506e61a7c80a423980460d447fd8fe51dba29fc7ab41a5847206941e594b884730da413d836b0e2e08e21c1c95d19a508e6506871b0d9a0a2401183db118e0a4413992cf0036014c0a9814702c208e477c436b86d20a2413d8225282d0da60d2871706d20e0c1b583d181c2505a1c1c29906d728341e383cb004630f43ff836b246a0a3c0018e671f163f9415b8ff31e463ecc174805b03ea20ea1b5c3c7141a1ffc61e82810046000c14d8165259e47d44b8436984f60894a0b827b044a1c5c011836911ae01fc0258a9507050da613d81a500461c5c10e83d10502241c4e0829b0b5a0da413181290e4d06961ec855f04f6154438b802306d6235c03f801b02a6069495e83839382241a1b5c71725aa31d41b5837f86da0a440a98027003609ca1b5c02305020da648389c1053609cc9ac8f0a861b3f142668fca856f115c35f9005099e405a13dc7170046155415b81bf06d6241c315871b05121b3447c80231f920f1c1e583511fe20bac13d863710160c3491a8db916890c367e48ff105d636f414880d5061a0b0c8d492cf1f590ade38b855500460d441b492351cca0dfc1e583c71a763e2406783830c561c6c14486cd1f920adc1618ff105d61c1215bc02306a20adc7f091b90c6e202c4b48ff087071554483437f8aaa0dae011855f120d0da638b85550046385c483402384b2008a1a5c8c7034d0d0634f86b7152e334c19487f316de4ff207fce2b005a332c4fe80fe84df2b4450542538762127c444407586ce0994341869704de3a2c1298291051601d2137cd61014a217c37c871d05020a141378341058239141958a6513b509be37c87370bf633cc1378ea084bb31bc2248b7a84a71c7450840238046094c68785be8047094c1a5802304ca1a5ca53835f04ba34fc47586e306810d2e2df825300460d2c2d882ca8697094c011834b0b7e0d9e34b83b110be) (q (ReplayFast.packedGroup 6 0x4ce0768055031204ca00aca670f6610fc00a8140883303b4023818b02650fce1db8e42877f3f241bacfc3069f11a47e6434d8e2e4afa180c019097a12bc72181df1f8d027e04f94b485db16c427142e9904a1adc7e742b784b2388213bc52320cd099e2948de31e2d09161228d7713c9091632c834e82ff148c292822680cf019c31c41638a46176208ecda50af5019e6728ce7175a019c7e2811d0832015428a84bb084a114466e83b116f20a4a08ecbad0b6616c46728ce71f861f948ab86e50dde1bcc27a90ad0cea397c22c8dad241a2e6c08e90731a863f2c4048266823b1b9485684f51e2e249c0b1811d1ee1058e2e982671f95019e7e485070032058c7b8817f1f861f948ab845d07be13d42e6806682ff058c7b88fc90a0e006425e84af1c863f1c1f1817f044236b423281df0b9a148c113c5d91f9508860c58c6483bf11940b5417f895e3f1c0b18f711f92128c2838f1702fe076e2318fcc82ff14a41f180190b9a31347e585810bad05a647f8f4082c73f2400c8ce702c612f420c84bb095e390c66e8fc702d2235c0c48dad1e2e05de232852902d7369c57841698b6249420b1cfc900323f0c3f2915709ea174c00992291f963d0478b8527193a2afa08ec45b1f92128c28380370f161e1c3c487b3108e101c00a88cd0a4e019e2ea8fca803305a47b8806725ee096467381691ee200646d6816b1f9205e475d92291216019c0ad80ed02c6076c672905d02ee06fc08e87e30bc63f2c7a0817f1c8600c4066931128ce3f0c1228fc704f612620bbc5e50bc6301c25d885682c7003c61c411d839e0d340da406782d23dc400c8dad02d63f240bc8ebb121603b42d88067023a073c1e681b4823b3ef40b48f71003236b40b5811d0b62019c7048fbb05d2178c7e585dd1f9205e475d92290a46242c0bf8e43019a01640ad8ce519ce3d043f18aa91f8e0fcc4ca406782d23dc408e85e31f96134c2ee8fbd003236b40b58fc902f23aec9148523121603b40bf8e43019a01640ad8fc106ea2024a2382ed00cd04762d8815b02d23dc40bf8e43003236b40b58fc902f23aec7de9229121603b411381bf039e3d040b18fc1023a1e647dd8b8711f635247e78a0f02ee3e7a0b1c1691ee200646d68fc902f23aec2d8816b121603ae1e580c880cf1884589907f1e822aa47e3401982b631940b48f7100ce179400c80eb0a42011c12c81dc81d700640b48f7100ce178c7e58fc902b631947e180eb08b611e439a8fcd1f8a0f7c55f8851108e09640ad81311d7609dc2058663141503ae00c8fc902b616c46b4807f1d76006c12c81630ac23c5c2b981530e5e282a00cc15b0b62505c7e4815b18ca3f0c00c8ebb0a16019c0b48f710bc63f2c2ee845b08f23f347e28525157e215444387250ae900660df81691ee2019c2f18fcb0bca3f240ad8c651f8635a402381cf08f2134c12c8f411f8a07fc55f801910a248ec9888a8101ca27ec24c86510351019e7e4815b18ca3f0c0bf8e4302d23dc46728ce703be3aec6b4804708b611e412c8fcd1f8a0f7c03381dd037e073c7a08019247603940768f1703f614a407585810352092c3e387cb1a22203c7de844312d20e141808fba81d7175c7e485490e6a088200cc1691ee2073c7a08fc307be017c7e4817f1c8600f404086c927ba455c11485d324523f2c78b8abf01d600620eec131025a03cc28c40678e921d340ee806683bf3f240b48f710b62058c78b906503be16dc0f7cf310191077e0ad8c65020205a47b88fc902c63c5c8328d710b6249447e1817f1c8607bc07a945f29f60d3438b85231cba15b42c084fd08b611e49048fc5255a1e0c7e3417f82d23dc40ad8ce7077e07640f081df1d760adc32a84a3096a130425e8fc71f860f840bf8dad246a116c23c8fc901963f1426389d7108a299c67b9239087d05fe0b48f71077e07640bf4655856e18e62d884e0856f05a47b883bf03b2077c0f081d119ca339c64a82b705250efe0b48f7102b616c432a8dad044e3f240b581791d760efc26986388cab05a47b8815b246a0114870825909a63f24355813120ca3aec0b18f168ca316147e34639809a07640078b9c80ef096403b417f8c723aea0b4c16902fe3aec0ba8fc882ff056c0bf8dad18ca03b40ad817f1b5a011c12c812d24764f746f1464584b204c2099c259026518e60bc8fc88b93071c2e446219f9218840b541699f9205a478b463784b204d2310c15b02f2517c75d832b211517262e48eba8c37070c2c085ff84023d022fcc5251f9117d60e38a61245917ce2378fcc8b9306fc0e185c59ada3d022ded29f1e81025e712809705860b1c7cf86811f7516c6070829882ff05fc7e4456f9932325c3a74563934a0f4a017c1ef053a00ba2b0c975133a286c0818aac89871be434b855504ca280c1d884c28abf153c85e44c38e9e130c17245558dd234fa2a6c1f7113d123e3e98e90883724fc962438d902a28921c4c6f9091d0d9614e89cd0b1d0d66150838d077605ea17ccc3f0ebe310a169c0d319d50a4613e93c30d6d047e387870716510446632819500a2319423d84bd1b1233f4088811f085a391469f42858b361262122c3e1094a15843c9809482bf25b456e409982be02643f84243803a1daa11cc0851aa908be0118ae51865069e59284911629050e0748585128501d612c87370472) (ReplayFast.packedGroup 6 0x177400c85b100d202e40cc878d0fba268c721804d21b60edc09784ef025903e603380f90bc63f2a0a0c259025903e60098f411f92025403385dd0032149c56b87bd20da222c3c685770a0e03cc6d6818f0c8903ce04a8067003216c46738af11c86436c07c83b68027050404a908b011a004c8ab80f30446019a0a0c1411f96080c7e48527007a3f140468fc3012a019c2ee80191ee205fc6d680b90f1a1f74108417f808e11e42388c070c6d050609c808d012a019c86c813722be03cc0a08199008e18da0a0c5e300cd03ce098812f00a632ba05cc0370f1500f60468fc31f92025403385dd0032117401e85070b5a146407980b91e2e14a4406888314ce1ecc15f94b511fe3f2c2de8fc68173019c01e85ad011a14640799157180e141c7e18fc908ba02542ee80190b6248a497e8f711e82054c0c58dad006e034c03687890f1a211c3ee8ddd1346128c1f9403d812a019c2d88ce7017200f472190db02823c5c07680f981f2388a0a0c0b900ce3f240468fc308ba14a40a084d308e1050609c80b90b62025401e8e4321b61a6421c806719ca339c2a483b10bc100f605c8fc9011a3f0c22e8439012a019c2ee801909a600f478b852908e215242e885e304023dc40bf8f40807b02e403384d3011a02242d78fc91f86117404a8019257600f46d68fc7098a0334263869121d218ac17440b99f9202347e1845d012a00642d883b71c8602e47e384a502823c5c95d8dad13222bc40ef87870a46210c9148b410c363dc20a0c0b91f8e131c2d88095076e390c0468fc3094a3f2422e80190a52351c62688550b0241b40a040b98b6202541db8e4308723f2403385dd003200f478b852901720c342f18f710b8a05fe4bc89a2807b3f240468fc308ba02540338019257636b4578878714ce2afc7e585e3295e3dc42e4803c817302547e4808d1f86117403385dd003214a46a3885520da221c47f857d1e8200d4077817e811b3f2404a80670bba00642d8808d1f8a017c6c48e43010207647e384c703ca02e46d68af1019a077c3c3878d0a46149413387dd1f96178c7b892bf13463d0409b80c9079a0b9c2a68fc0817307940468fc503b23f1c26380951b12390c7e480670bba006423d822111ae3c5c7b88529019e02e423881c3219217fa0f2c08d1f8a078e0ed8fc883b302347e28fc903c636b423281e31b5a0f9c2578e1f012a3624721808d1f8a01547e4801915e21e1c3c687b30fba221c0ec8507086a4b140f280ed01de3c5c7a0852911fd0796138813483b33f2404a80670bba006440685771e2e148c29280ed24523f2c94f81d883c70f9c2578e1f20a211ec63293a92712045479e92c483b33d044d18f7082d309646184141840205a2046c1e31b5a11dc0a08095056e019c0ec8e4311ae02347b841e383b2390c0a08055012a00646728ce700d20e2c82c8719056e14540f184a31a0e22fc1618b79052d078e23a85b109bd076604a8d88828302540a081d59b12390a0a0c3e508ea03b478b80ef1e8207ec0728fc900ce177400c827702821edc83687db0f1a268c7b888d71b5a17cc578416b88ca3f22099cfbb126e3ef205cc1f50d6614a400a87d6807b3d0401e80670bba0064235818913222bc42518fc70f1a1f744d18f710bc6242c914871d19821f8c83f8540813f16042ed4095918e019e00c8ce519ce019c176845b013e3f0c099816b037e18e425184b51c8600f40c48dad08f210647e48fc51e2e14a405c80950f2e1edc47f8f4103aa09ea05cc2ed0032116c0b581bf0c72128c09984b51c86027c7e1803d031236b423c8fc51f92019c20c8f170a5202e4067923d1ee221540e7906d02d1062657880cd209d05ae09985b102d612d41db416b82d636b4033864500fa0bb20b5c2ed08b6390c00c8af10f0e1ecc2d88189004e006c01480ed01de3c5c7a088ff0a4605ac12c84e105da116c00c8069013e128c71282c304e6483490c418980ce05ac0bfc2591e6d05ae0348296826705ac7218067026605fc0b58e4322c207946728ce703c505fe07682591c4505ae7e680670266106404f82ed1b5a3f0c7e383e108b6006406684a51c4a4964161860d0c223e7c02983eb1f760b1c7de416385ce0322099cfc7013e3f0c176845b1f9a3f24099804d008e014c7218dad1f3e18442e341339e2e04cc2918527044d04ce78b8fc7013e3f0c176845b003204cc23c8fc5296a214442a877520da23fc7a08163037e073c0e98f711c8600f4067928682c70064176845b08f23f14a5a885520da23fc7a0809f1f86058c25184a521c2390a0b1c2ed08b631342c0820082673c5c7e3809f1f860bb422d8067003216c46d68037026601c43c387b311fe3d0474981991c7a422a038cdad003201c2099c09f1f8600dc176845b003206fc4c88e4303b2074c7b88f41117a1e2a04fc2ed08f611d404f8dad1f8a3f2478b8529060218e204fc5b1013e12bc0f7409f80ce0bb40998f7108ea3f1423d8dad1f92116c00c8fc7031205fc0df81d3013e390c7e5816302d505fe00c8d891c8605fc0b541899f8e019c17681331ee203b423a8fc508f636b47e4805508b600647a081891b1204bc721816b0386148c1a68448831316c403382ed02663dc47a081f308ea3f147e384c708f636b40698fc908b600640df809f1f96032417381630f41027e292809f194d))))) (q (q (q (ReplayFast.packedGroup 6 0x16c46728ced096e4e9487d83b9288501ae0468e4308fe16c46728ce7096a02547e580dd037e438401ecdad00d600f206ec0dd0b2a004c8a58ce70b62023472184b51f923aec06480f30156489c6c493410036007c7e18035036a126c2858a2d07561a4c67b40f381ba339c67285b1011a390c04a8fcb096a3f2423f81d1035e3dc40fc80f3093603ec6d680d3007903ee33782e7008a036401682c3055a08a47dd82a9286e03e2079c5df00263aec00c83dd07ce0fb47e18fc50a16117429285ce81bb339c67285b1011a390c04a8fcb096a3f240098ebb003252a4918907f093207447e18fc507ba3dc4285845d0b99025625a859b050a0e04a54801f03ae02b434985e10bad02367e480131d76022401c80951ee2033c0e381471f9602347a0859b20a23f0c28580dd1e2e160c2ee92ac81bb166ca5790e5075a43ac956408d812a3dc40098ebb038e3f2407481f3019a1eb4358808d1f861f648288a811ba903363ed812e812b3f240098ebb003203746d680cd01e63f142328af101f63d040e28565026602547e140fb81ba36b400c8fc901e63f142328af10f1a221c23f81891f96004c75d859b20a2174c7e185230a16363a079c47f01ba06247e58dad1f9203cc7a085e3255903ce1f680cd00263aec0e2856502fe05a47e140dd9f92004c75d80190b62339408783ed01e63f0c2858479196e415426f80dd0386148c78b80fb1e82460c67888fe81f741f4300824b01f623bc15981bc81f70fb42288935195a009c00d80fd01f615142ac839881e7004c079410f802604d47e28fc903b2054c78b845d021e3f320a9cfc900263aec00c85b1031a01fc00d804b02a63f0c8a087b883b33f147e480131d76006422d80f31f863f34285810f1e2e06340ec8fcb0a4a2afc42888550572221c8c1857b1e82042ca2f41d9831a178c83287351ae226f408580b309222ad44db410f9f8a0f7c0098ebb0a16017c01c8081003216c4073852903b248f496080bd070a3c3408784bf12621ed43de831d1f76211c445822d081619fc2bd41d98a16364442a41c3831a3f240098ebb003216c46728ce7195a24d403f91a70a6e012c7cf825927861c4c28e8fc30ada142c4ce8977136e15c412784b312d6309c82e414788fe06240098ebb00723f2400c85b1019e07e40e385df1a7a083425180f30fb63f0c6888abf1f8a11e426f40dd80263aec7e48ce719ca16c426f84af1f86142c25984a307da1144656801901ba3f2c66a91ad09c617740a38d9b1ee1051e07a814720b906266d680cd007903762c080131d76006429d859b1e2e3d040fd879a812f037423c8dad00d703547de403d9f8e3f246d685b1007a13840098ebb006600642d88ce519ce128c25a84b1095e12cc7218fc308d601b40c487870f1206fc0e381c5106e1ecc3ba8f711e822b3c0648f1705ce52b486e8fbd1f820e1c04b820507861d647e7403d9f92004c75d8dad003200f426984af04aa3f0c235850b16ae267201ec5dd0b723f240098ebb1b5a00cc00c85b100d61e1c3c68a670f66225c4438acf1e2e070c7e1846b0a162afc2bb857f1f8a148c995907f07da22747e68601021645b4741803c838717747e48dad20a216042dc80131d7600cc00c85b11e8a3f3423a8fc5061a149418785cb1f9e08146a18fc0831f3f340c78dad1f7a11ec36384fe831f01a414c418b87ce4a5c83f417f80263aec01c801915e20624251907f050a16040998f4082d3116c2d88f448267004c75d81c501d21e1c3c487c30eea06a40098ebb038a16c40fe8fc11c1204ca09cc1f500263aec06780190b6248b42fa87b50bba1dd482284a3094a3f0c23d84dc811b004c75d81c101d200647e4808d19d236b409ac0f31f8504be0f980f9803201c60388fbc81e70f9c025847b253102360098ebb011a034c65385651f963f0ca5990511f8a160423286ae811b07cc0098ebb01d23c5c0468dad01a623542b287c71f8606a404ac58120a102361038013032a3c5c75d80e9003231947e18ce90f521ecc39888ff1f8a148c72a407181ae082a033cabf279633a201ec7e316261164372864c806f4d0401a4013807a3f140468fc300ce339467380f9002616b460385190dca1bcc72f86751b5a116c01b80708027004c78b80ed011a3f0c7e48095257636b423580f281f300f47e280131e2e03b4046809500ce339467380f9026a419c2288c070a6e4aec0974135807a3f14046809500ce0fbc8af816881f31e24423803d1f8a02347e1809500ce16c422d847909a636b41db8fcd0e6a00dc72180f907ba0fb42258fc7094a2e6420440f9807a3f1423c80131e2e03b46728ce701f21bcc373812f936a0a5a07cc03d1f8a16c404a806709a60edc721878d0fba004c78b85dd003203e47b889a31e824374097853b0696116438d8ed6825f004c78b806701da2cac2d8803d1f8a179c07cd2290912242c29f83cb06dd004e01e8fc5011a3f0c7e4809500ce177400c85b1002600a40778f4101f204bc6d6803700e21e1c3c687b30fba23fc56b82771f96134c2f183b71ee2268c721412f802603e4014803d1f8a11e465b872f1d0903e604683be808f0d3c7e44013811a3f0c7e4834f027200f47e2808d012a019c6728ce700263d0407c812f1b5a011c12c81350b5a301c28c86e50de6397a097cf71011a3f0c7e4809500ce) (ReplayFast.packedGroup 6 0x3d497e8d71069e00247e485df0b72081c5a98b2b0bcd017e01e8fc7010e00947e18009099207e403080971b5a004c75d850b07c2006422d84790b9a3f12023c03d1f8e021c0128fc3001213240fc80611f92025c6d680131d76142c2ef801900be220c035845b008e15da035cfc900263aec01e8fc7001200947e180591e82021c26481f900c2025c6d683e10b62016c035859311322184109848a80d716e401e8ce519ce148c292916d1f8a419c22b83ef22f64cbc72481aa80bf00f47e38087004a3f0c00484c903f2018404b8dad07c216c442188970916164c251804709bd016607481c10b0a1ac49458aba808f11e42fc8fc4804b00240098ebb00b23c5c023922d20da1e340128b6d1b59009602c8f1700263aec0048047245a1edc3ed80250032017c05b86b30bba063c22d803d1f8e04e472184bd09b5017e00480591e2e011c0098ebb01ce00f47e384c903f2081c043801910a6033c0698e43022236b2023c5230a56011a02cc02500be36b402c8fc880c316c40b1405980b200f47e38009099207e404380190b62177c0b182d280bf009401e8fc7001213240098ebb1f92177c02f806102863d02030cc650096063c22d80090b7200f46728ce701ea01ac7e283e50716114401689f70a6e0184092406b9f92076c0c7405f8a461494023c38b1f8900e64998292804b004c75d81bf038e0752004c207007a3f1c0098ebb1f963f2400484c71f8a011c0128dad00661e2c3c387b300723f0c23a8d1d07ca3c5c13b922c8073081c7e5803d1f8e00242638fc509963f3c0238fc900263aec0128dad00661e2c3c687dd0f12211c3c3876d017a16c428583e1080e128c25284831c8624c47dd80f91f7a06fc8b893411f3d00961038fcb007a3f1c00484c71f8a011c7e480131d7611e401c8fc30a16016c29d8d2120ce1c4c01480251f9a2d6c085815880b7004c75d8fc90a16081c01e8fc700323c5c0ca80e7246a02e472140479f92004c22d85f31b5a0dd401cc06b18c900267e480090be636b422d8fcb040e004c01c80ad1f8500e67e4834f001300247e7808d1f8207dc7e4803d1f8e021c0098ebb0b6200e46d6803301a6016c066403980123f3c0468fc10b6202d4023803900b724c45fe40479f96017c7e2805b1e2e14ec7e480131d7652cc23c90671f8600942858918807302347e081f7007a3f1c04385b10f4a227c40787d70072390c0228047037e02a41618c891f79011e0fb803d1f8e021c44f87d701f100e60fb80131d7600640e3820a801302347e081f71f923f2c103803d1f8e021c0098ebb00320bec0048fc3008e390c01c80cf038e03740668dad18ca0654a598fc500be43fc3eb8070819b016406640dd80263aec0238e43038e033c0048fc3011a3f0417d81f71f923f2c01e8fc7010e116c06e8dad00b2119469a8fc511aa347478b40dd88b6004c0048fc31f923f2c10380ad8b62012c03f81952966076c7e2404780123f0c7e585b119ca339c056845b19fa362425e8046815b02347e082fb03ee3f2401e8fc7010e004c75d80ad1b5a016401980d3019b29c43c540ad80123f0c7e585b119ca339c67e8d89097a11ec023c3b9028a178426e4009811a3f0417d81f71f9200f47e3808700263aec00c83f90a16025c6d680ad00b6002402f8f171f8a02e47218047019a128c8708d7108f22462066c03d1f8e0f840098ebb0082006420388451096210c3d7848b021a16040df81c125fa3d0205cc4a51a2502b67e4834f1f9202347e080ad016b035c7de40ad807a3f1c04381f705f6025c6d683e100263aec2858041003234d487f88490fae101c25184a51c8643840df8070812f016423580d314e202e2046cfc9040e00f47e380130b6238247dd808d1f860f8404b8dad0336016423580d301721e1c185884319523f3c11c88df03e607d42c08f411e2e439407a83cd02a1025e2d8809719523f3a04bc08d0b6238247de8fbb05ea00f47e386711f923f0c7e684690d86025c7e2847909fd025e22f862d26e902367e585b11c123eec7e48207007a3f1c009808d1b5a31940ca94b31f8a0f8c7e6846319523f3c8fe82f1070a3ef48b786c326e902367e485f3031d01ae68e819480cf1604250404fa53614ac3de88591a8d00f6009808d1c8600f40228067009e3f0c25c84770315013e04b81bf00ce0fb40358f41009e3f2c0ff80131d7603a40468e431f92006467487a90f8606a42c084b50931025e0468e43007a01142d8900880cf0234721803d008a16c4804804f1f963f247e2803d00263aec0358f4101d200640df8067026900f60278fcb08fe00f204ac52500263aec00c8d89006a3f0c285811d157d013e027808d096a390a027c0131d7601ac7a080e9011a390c7e480190b6202547e1804f015e02b406c81bf003e36b4674856509321ea405a85811a05013e0098ebb012a3f0c020806b1e8203a4041808d1c863f2400c85b10586033400f8045009e126c6d68f9f0cde016423580c905ce0ab47dd822d05521fdc185877300da0f7c04b8fc4819b02547e1859700263aec0358f4101d202347218fc9003216c46728ce7015606fc67487a90f8603347b881e101ba12744e983f50b0206a405a81fb03fa1df478b8fc11b5a34bc0f440cd80263aec7e4806b1e8203a400c8ce90f5a033206ec3b919ca510a04ac08d1c86)) (q (ReplayFast.packedGroup 6 0x4be290804b1ce904969fc8a8d17ed046e86c8a452642146a055ce35074102a60548c83015501be0379066822f195c32d84fe81bf2ddc16d40cf819e269c4598117019e269c06cc8c7116a176c07d932901bd033e5d585570eba1d8c61040cb9056033a05ec027023203c408d40b58196040409082590026041c081812f016a02f498985b522760ecc0f594fb152a31940b040b58242040412c80130206041c06580bd025e048417c8259002603640928c330bd608742da913b17e60c6460f80b52296302a05ac87f016a161c440412585f2195c10e876681b304bc06c89cb043a305206cc2f90cae2c94097821d0b7d032e09082590026041c05e8103020228f42da913b01b2032c3b18373043a304a06cc1250cc6036420e4125824a067c09d8be4824b196432e819f01b304ec57040cb8202048412c8013020e02f40858103147a04cc2da80cb1632036403481a081b30dcc89d8d7301b209e46328a9481b3000c0928b728197048412c8013020e02f4081810102ea05740b98171019628f408580d8826716d489d81568197032c09740d98b6a44ec55090311e41032e79080030b6a081c0658dbd154213d4a7d81e705fa0362097ca49148104962d6913b257a2a5421086e50dd61bbc700812502160a0417c8de11afe3c6423b86311e4904966368c651afd02f605e83af178a124432e8bc0824309144f489e1023f198c17c411d918a02cc8ec41118e6a265c3ae8998821f048408a83171c56190a05cc37d017104361ea82cc820b1bec32340fd8c0a3aba07dc8c7168503e622d88ce81ef301c5ca40f58c0e0f22079c2650986001a073c4f523ba260c54788dd173a1512072c5b90abd0376946873515a9023e27a898c8117121c0d18b6116be20ac0fb88171022206445d90af0c661f4c81f858d2222072c36784f109e60a8c152808f011619cc2688a6281a70c6c12787e7102e204445d863323aa1d54a3240cf967e1cd459e40cd86320d6c8ef40bd82162f1205cc02306ee2c3a02cc05914bd02de1d89442816b2e0c84e40ad8046124204bc41f1351025616f886e811b487439a897e80f316bc46d4071883e16b4708805303b901b67cc8dcd1cf20a7c793406b93aa27ba030c5fd0c4d017e013833280b71be43e4405986e22c5a027c7470dbe41d2023c00f0b5a433c89c403382b600ca022c25926690106011849112f500f60199420807300e4019873513e21cd401c803311e900e612c837a806f282c797403384b200cc39a803706ee2ba439a8033006e0ddc97a403780661cd40118104806709641be8023215500be13290f2804b1be430740198b6e0ee4053802f05c50056015801f04e5004e56c815e80131c0408f40058532001423c80091ee2004c6728ce7002a0e2c82c804b18ca0f940c68019085e332425d8ab1270a121465994d4803349948ee8b22802b3f24002847900123dc401e80131d7600647e1850b002a009478b818d20ca350491a8a952192390c4ab92fd038a3d02012c01500263aec7e48fc30a1600f47e383e10082001423c80091ee23f3439a8469004a390c2528407108a1ecc5678cb31f950096870825904aa2d6c059810b156a01e450e401580263aec7e48fc30a1600f47e383e10082001423c80091ee200642d881bf002a063410c8f1709ba039c251810d0f6221347e68469080d00560098d711d763f247e1850b000a11e400c834f133900160048f71007a3f1c0098ebb00323f142638015004a00140df8033031a31947e18fc91ae2142c91e89b110a23f3439782b9137a33a408580e503d100ce7e28dad02d6004c75d8033004a00f47e38fc5003236a2002c025002a3f140048f71007a3f1c0098ebb003200dc2ee85e30bca3f247e58005007206346d681df08ca390ca5a8d8910aa3f0c4439186807300f47e380131d7600640ab815128be44ec86480f71e8244dc2c28250800b00dc00a8ce519ce011401c80091ee200dc0228013000a1c5c2f28ebb227609ba022c0091ee200dc2f18fcb1f92009400a8fc5007a3f1c00c85b1031a05346d681df08ca390c23884d32682025201bc02500123dc400a803d1f8e3f141f180131d7600642d890651b5a00cc7e481df08ca390ca5a85c11b1221544238fc3110e275c28584a3006e15ea012cfc50a463f242928fcb0bb23f147e48525004a3f2a01cc36900264af47e4803d1d7600640ab94fb268a1c5c0028f411b3a282c4ac89b903460ed2012c0090bc63dc200acfc51e2e372400a8f17007a3f1c7e2802503c652d2012c0131d7600f47e383e3098e00642d8885110aa2184836848d1b6223fc6c383511e823f04654910723f900560098ebb1e2e039c01e8fc71f8a131c0048f71003216c425180251f861294721801523fe013c7e585e309c100560098ebb01ce00f47e384c700123dc400c804521c2273c0df8f411f9207ec22e852919d200543d440259e2e128c7e280091ee216c40128e43007236b423d80591f96080c02340598bc61372023cfc90a52004c75d803d1f8e006478687bd10b2076ca5a4039807a3f1c00c81771f91009678b803d1f8e3f1426380091ee2004c75d80191b1207447a081fb1f7a00e46d6803301aa3f24232852900da00543c3400980c200f47e380251f86002426481f9010e004c75d8fc90a16025c6d680591e82011c2c0805f00b6) (ReplayFast.packedGroup 6 0x1cd4047409b84b21ff2047c94d0ec224aa045c3f9010e0204042890f125e4d3c212891c80db032c06e406b87ca4e1a026c0430b6a013435286fb100a064a026c71502c24a3c0e781d30232049c85b801f28be06fc02186fb1ac24c4c2ee8c070fc205ec4e88e1f059638346b48e7b000601b40b2816d092201aa021c01f0086239402682f709ea0d9c8a585d680871cbc0218a192625010e094913b04b2013404d8421011e04b407780f1003e1cbc0218491083e0fe46a483b11662022c2cc829d0d3e02e445c93d90fe502e624882f91146204492a8da10242004c5248a25034d022e121810105f204ac12387cf0ffa1fcc05c92551b422e5c0098a49181624f45a48039011502e634f87f3114622b445c881b0c82036c19492dd00d6121c05c882a82572194456881b06521e9c96e41298e5e043e2d69312811f1cbc04793128087010c50c809b083e1cbc53640438136107c3978a6d1a92026c20f872f04b21084207804d0086007c27a86fb23ba16b479987df011e04b435694450a72043c75c82f8821f090c1d88c2d0d6e178c1eb828d041e3ae4514408fa3ba026c207804d1c0e04644d9808f18ca09fc14a40db94462ae44d78a2515fd0136026809b8762301c6a487c0809b4b5485b8d49003e026c02683b11b29026e04d840f01b6043c2a4814b1365043e8a591dd0bad036e20781151365026e20f8d4909ea2414063404da1aa43ec70482da8087352400f8043216e04ac8fb4043803e1cdc3d586e109ea1bb43748eeb06ce1ae4005401f89ea1c74026801f02d6010c09c809b01b6015c08786e91dd6096412b808f02d1043e04d804d003e05ac021813901b61c7427a86fb046e29ac635814f1c99036e838914127ba1cfc029916302a613d40b88c6a813704e4021816b0e5e007c026871d004613d437d812901b61a944f58a6b07e2257c04d810e81b704a400786a50272010c0b5801f009a1c7427a86fb22c629ac3568043009a0ec427a851f25021d2406d41298086098c0a183b1025213d400f86fb028645ec38e804302d610c40a0851f092626d20a0c4f5003e1bec0a1917b02d610c409c85b502ba05140a0415d89ea007c37d814322f605ac218914081b7283406d85628287050c374871d0f56300c75241438e7e13d4227851904b213d4021873f26f205ac21887ab0e72050c2eb84f500861cfc9bc86e9003e1c747758257088d050e27a80430e7e4de409c91dd17ba05a417f9206827305ac00f84f518de2acc0a18139089e057439c873f0f56175c28c8863097a3ad20aecc6f09ea1bec4a890c0827331bc37d8ac320d21cfc921404382e6010c09c814382860a2c12e404382e6053400f871d076213d437d91410a321d2439f82dd008646dc5bd4139827205cc637816b076233ec77d83e513f200b43a4870c827305cc0a684f51a921a645c78777084e04e20a9c2590d59050e0b5801f009a1c741d884f50df644ec0a991411e2a1d2439f8421028639ec0ae417382e605ac00f804d0e3a0ec427a86fb02ea05dc8b1817f2276054c3a4815c82ff01340bb8173003e05d40b5916329961ab4047823f052505dea65801f0e3a13d439e86e90e7e3bac28c8a4502d21eac5a780ea82eb05cc0ba86e91d4505d60b984f518d6053ca658d49003e013438e83b10df645ec5138177011e357c4cf92fd148a4d143a4817482ef4504210802c82e70ec40b986a5025105ce0b991dd09b505ce0b5801f009a1c7427a86fb02e61cf434c9163052608f40bb860b05b2301c26d417782d605cc34c84f5003e1cf437d917b1d6a32fa0b9c3b11dc605cc0b5801f009a1c7427a86fb02ee458c0bf8e8b047a182c4a8854682ff007c0bb81730e3a1bec021417782e604e427a817682730ec40b5801f0e3a13d42a3921107ca41a421881390e721eac16e82ff17ba175a09cc4f50df604e46af417382d6007c38e84f50df6053c0b980550d4a0b64218802d236e0b8c12c816882ef1cfc28c417592aa1f3a0b9d3dd07623b8c0b8c14f028105ae34b855504ca05ac0a782170c5105ae00f855522c63d8c5584169827204b20aec60b13d6255207cc33d25ad026e00180f8803f2834196832b009a026c00f83b109ea1a64052831300a60b9200fc01f076213d452287490b6a1114312914119721f3a04dc32f065a0c8c016809b23ba0aac10e82a6821f000c35b890281371bb41d881290656013404d8b7d1ace287c13687eb04a5026e196832f005a0cac19186ed076213d43a489f9013638640da812d02ba282457b854a8137086c1d880eb07a501360af83b10df6013428b9442809b026c0af832b0e3a301c02690b71566043c2eb404d809a026c197869304b2057c39b8d67025901360af80530d260134993416389321a2a0b0c6930e6e359a0afd1dd0e2a4c4a0aec36107a5054e2079140828f0cf406e409b828e477438e84f5013605348a593d48137051c39b91630c0e17ec27a91410136015c3f781431365026e0a3914109ea1c7437d809b02861084565409b84be20fc0a3871d09ea1bec565866b013601441b5851e828f1c7412c873722c618243038153076213d437d8b7b1596049c0a34153827205120a3c6930e6e0a9c4da8ee302590516603814f09ea48448ab85d6827304e40a1c14f0e3a11d4a614139892620fa09acc8d191e1d3a099c71913b1))) (q (q (ReplayFast.packedGroup 6 0x1bfc042416b92fa03520aad31701aa050c0aa84171e962d5a0aac0310a664c5c2d68c070a321b9437586f304c1050e06a800718be03540aa811f04b214cc0038b510e421d743b192dd26264c749cd94250ace2d2c396814311c5055606a834101aa2d4408f82590a661c8437a8a5a826b16a401f411f84b21d741bc410783e24e5c0518cfc81ab124475c40cb8c923d4c231846f1b7500fe39a803e8183197c299409582c6025415891a8807f00fc9fe40bb880214ca03cc03100f102e6269853280cb101455b879e807f1d7406540318dba1d0c37d86f70e8e1b5c3a2803102aa02ec032807d08f24db401f80650062055403e816d01761bdc37d869b1a5234143618d24807f151c01f8419193632442b78d7501a90196032803102da35a405c40bb8062030403e80ba8183055401886f90db61b5c37b86fd1aa234346a680030d86192c32680c1051e34b466c8d1f0c2208ba06ac62d05f1030601886f90df6361205dc16d1a3d023e4f9810717a501ce1438e0680af195c08f4031853600c40b6805700cb1d1c1ed916525ed015e02b847d006200cc060805718ae342406a845b00e61e3c45b80231a660a64696823312221cac69b86c3011e05aa02bc03100461be43a386fb0dfa015c0bb813518b201940158029002a0b0c0b9842d017637120b9c033094612f40b940bb82ee316468580d502da00cc22d807305321e343c782870fba203c0bd81bf042a02ec666413580ae05dc09a817502aa4db205dcc850176082a0bac03100460a646308c5d29ce1cac0b58c62826b00c4011874700ca00ac6e280310df20a6437e8065002a0b0c1ee802900ae04d40bb816d00661d0c315828726da05ec0df918d02ea0b546a5417b8df61bf471080c30c76065a0bac03318ee320464380d5098e316a032c0570dfa1be43a386fb0e8610cc21a84bd09aa0a64119935900ca0b8209ac6f90df60f9c25784348063030437c87470e861bf462a8d1500ae0a641198d2526b205dc68b8467026a18ac3168b191a520c14a7386bb021600c46c690f705c100c668f82c318aa341406a86db0dee1bec3a186fd1a361a2c16a8c79006211b42a9942111b223ec0df80c2826b345402b81771a2e119c68280d50e8a1be43a386fb0e861bf40ba8e2707ce346c16b9115026a2164988879102b62d620bacd0501aa3454257817521f2346a0bbc6f90df611d4664416b8db61bdc3a18cab0d0e1a7a060c15502d6341462a8d291a4a035406041558e8e05520bacd15097a31e20b9c8bf18f905c61aa93d282db1bf401986f90dee0104a10416b8dee00e4989874722c90516135814482cb21f440e83191b2e04ec1ae86350a6105866198a4f280a2fc20aecc3325ae2d24a02896681373e8404d82c51ca1051e3b2814681873d1c06140858e5a238c40987630e42021497041539e7a01f47a3414f9e7a125a0a5c41700c1051646580068287204c2db882d076608ac10e87c50a1100962d78555004905063ae8b3682731c8498981390ec6042c011875d028605046e588c7037220a47ab41418ec6042c011814082871d8c085802302860506a1381410e59050e3ae876313e6050c2b588c70e462f4a0a1c10b00461d743b189f30e5a0964970814317a647745478c07118e05a20a0c075019d04e63b287630216008c3ae872107aa0e9c61081390e5a1c04a138c410f3a27cc0a0931d1466050e08386ca82830cac39d86fb09ea4774547801f0fc202f4729413986560e7c1d383d50e76033c38e879d13e615ac5e986fb09ea47745478c07003e1f8416c91b7017a00b2095d30b0a6a2ed2023d2a3008e1dba093c0470ef502e605c8d1e82433ffc500900481f3088c30c40dd8c6642bc0d183652221021e3b2808681b709940d640cb981a1cd43b18c0e81373e8433d82c91f5101ae1f68475095e387c04d806b14aa106a05cc03f1919026e25793a8811f18ac336408b84b2007c0d2408781ba2bbc0a3408589f603e2041c98b093d0066080801881030e9c8434047808e1d743b18946809f127424d85031625011e39a80cb1202013c49d89410242242402389210172020c040808522361f4440088bb0cee0b3a023c0cb12020484484804f1276023c06d892f0df2026c0418087010202142d68047243e244c48b83931062200443688bb01160b4465886788243036c49786f90136023c041808707620d1c49481211126049c2c7858d124213ac2dc85ad008e248c2a180e682432504027893b010e0214460812081b7026c027893b011e443446188c1106a036c48483b10256049c48b89210e76041206dc0db0171013e05c80cb1202013c48480830102021419b87fd02720e9c48b8939106220cc400886d0fa6243c88d892f1242022c611827c8273013c48481390e6e032c480808f0106021c040874f068e16b4494888d124104e604080850dfa1d0c37d87470df2244c490892f024e200c487404f819624040478081010a0ec450c86931242049c419812b122e0ffc1578139068e1bf40278c73122606cc7118109191504e648e89010106021c0408929221222543ea911b122606dc87985e90bf6091c4978405095504ae1d88083010a0e441dd83d2824f032c480808f0106021c04087d31126446c884891312521bf41a34121a25e253206dc081010a4462065c8c7011d02e612c8912811f) (ReplayFast.packedGroup 6 0x9e0028cce802f1a5420a8060800f13dc01f4005800e005c02e8005003601bc35e9318800b017400b800704b20014037803b07aa0f1c1cf934506560434898909508520db412d814925fa38fc3178dd6800b01740038027000a116c06d8095035a36bc20f809726ae00d403e8fff1cce396c6df85c7201500d602e800704b206b403893168037500498c4017a62e001c002801712fa3ae200bc01b0a66005c463813911c6204c0858259004e00d4123806d057a0122036c01700ea001c00d83310053088ca7480d88037006c0034017800e01bc00b801b8d7a017200bc00700de00a400b8007083e384c8a18749017e0d7c07680f6802f009c37f800700de00a404b8daf019e1cb44718813035a091c12c8086800f001c079805c800f4c5c3ae80170166001c6c9805d146609640138763033e01b45939425048e096c1359367103623a439685670ad614cc4f9840d00fa006a00bc0071b26017451980270d1e005c3b1807b016e067c08485a5164e473401f407b8ec60e24528401780ba364c2b3856b0a6606b455a84110ec600644f940078ec60174003806d048e364c5198027284a2c9c54e84fb16964d4c408881b0c6623a400b80b3188e1cb4a32856b07763a344f9401780ba2d2c54e800700da09ac1238d931466009c39b868f073611fc1c48a5102120e546fc803f17ea005c0bb8a57174a02c42c88d5a800f364c02e8a33004e04e447188e11026213c43e876316960c6ca4387e7105629441238101011e06b424b82190a6631042b3807b04fa335c1fc812b0a1a2fd4072800680f72a744168359188d01b60d68142800f06bc34785fb028a16ac015825b029e0f4400340698b5e02da02ec0051d71012601381110fce0232023c99b0a6500a6390800514d9009e011811e8037088c19380c28033088c0a94005815a0964248810b0272238c4528005003600d412386150da2204c00c8197004e28640a340278922042c09c88e3114a001400d8035048e009a00dc19700321244306801a804f204c08e401b8d4a120404540198922364c09c88e3114a042c0028721003221a41238e4f0069006668c8005800a1cec0d44005800a16a40cb86990e72032a002c1ab1466124409c88e310e620b440988e106a2128c0cb803f00360064002819309d617b42f7875d149a068c85091111042163c2e1820505e60f1424688611071001651984910272238c409801b105a065c00c803f000a007c013875d146d009e2488a330272238c41681a310420eec96a8196800b124409c88e3102628cc00d882b020220b40cb8019000a213c31e8533007e0c9455781030eba26fc5d9814d043e064200dca33092204e4471801b0202194c12381ab032e001434c81a680371244085813911c606ac452801b07f2484c013401b8052006c0d592a7004e17b42488197003e011c3b18b38808f1bac2728a33066e124409c88e3102623840cb87030efe0ce43b2815500d900a6248810b0272238c0d588a523b2009e3ae8b46800b06ac24881970272238c4098a33000a0404415801b003e033c085807a8037124409c88e3109e18f4299803f064a0502002c1ab0c7a065c34c860d000a009c00d8029008e10cc024923500fe4eac06282c115f1012602384910c7a28cc0d580050052065c306801b0866264c19b832f004e042c0a484410c1603fc0678a5a808f001401385b3025d0016034800507f21244085813911c62294909884f0c7a14cc01f83250356065c5e7813911ce2174085801f019e11ca002c4910272238c427863d0a6600fc19281ab1466204c452810b032e0014123804904ae47643f381b3166500160cb81b7014e06ec24883510272238c4098a330c7a14cc0d592350142223c0028231014a033c023833f063e0172023c0050a660d447fe8f5501d2011a052c88f0516258202ecffd008f01741fd8403008e0bac7f840a1832e028405380a5015106de0cb8699264d06ce2d98d3083571cdc0d4c19702aa4c5a0d3c3b100762cb20d2cba9007d065e0cb83528343167401f419f878e0e9c6ed810c832f124408580230272238c3bc8a32832b4ae401f41938e06156a08ec7330239063e1fe8532831b2cc46eb418b8a9e14ca0c4c3f9080247a429940b98a9e02e20bfc10916bd055634c85af0195007600e815482f7093c1a240198fce20ac1238018806300c453c40ff806203fa0bbc031068d05d6018834882e700c4a15416d8062236a0b5c0311c8d058e0188ef482ab00c469c412180624cba06ac0312091032e0188452816f00c490f409d806208f204ac90d23e6431a042c7110f75010601880b6807b010401e408398962d345768c37153e31242f6882b102e200418d824f0106471a00bc0310bf628d400b89c5072e08d428294f080df4c5c0a180d504b603540a1806f00920c9c037809d028501be01883570286047c12c80d502aa01bc39b85fb262e04841358095010a32f204ac03101aa050c0b5806f262e16b412c835702aa0484132868f243e09ac2fd80cb22961a3c2fd809482430a9c4e440cb9a62375c11a8162810b14cc22880ca80df1c8498985ad016605541ab811f04b20214603853300de0482042c0310286047c0aa80b31a4e0354135835704b214cc30e808523ba232465e853901950216018814301aa16b430f921f04b2047c0598247019e)) (q (ReplayFast.packedGroup 6 0x424030402180424c72026c5b9009716243f9404383524d5201cc191034100b601688b4804300e445a8735118e008201cc101005b47747ac92bc8043051c12c810b0ebe01bc0818060802b00343898042801b010c989800d0842109c215804b00aa0144547800504b206cc07292d7002a051c756803904ea0a24036831928e2021405f8579103d0056549819a801b0034021833b001a1094021801119fa107c735841726260084070804d005a3cb403981470b5a0f3c4c283a7016e055c30f868f0576017c00a407381c60f62026c25b0cf900860068425083e137a00ac0990c7d00369898043001a0f9c2578e1f0862031c26c807302cd003600a8005001a06cc23a8043262616b41fc8021009a199c30180fd05064efc4c4404d800a06cc78d8259012a00e402685ad25ba1d7c1c1863f114e02d4050404d800a4b74018c24f0c7d008623a840f262613640218abd0506193c10e83b30d0a032200ad313118e001400681b308ea010c989847b07f2362412c92dd09b216b478d80150a3500360068043262602540618475000a16b41fc82591e364b5c28d8101004202b408f88c7017e12b44358815114e1e9c06a807e80434c4c463931304b216b402184751e36146c96b84d908f600141fc8d89002b040412c8d0f143200e409687f326ca03bc07882470156037a006d3130b5a010c12c92d701823bec67d80c71cae380499e806d002a003403f80a5077a008405f81b5035a0344687882f071a051a010c06d00424c4a006c043267a01b477d931307f20034010c04d014603940ac814718ca03da006c0210fe60eac39d933d00da030c12c92d7017e09648b2800d028e129c8308a24802b096496b80c11df633ec70080c30862001498985ad07f202b400a811f00620354453886b095a02fc083809281ab22cc01c4031808603040638efb1cae4cf467d8e0104b24c4c19a80a5006200e48b280fb0e822dc2018d2d7015a001408f806d0632030c2d683f9114e4d9c9f1886b10221fcc256881d0e6e02fc0188107028d00c603f806d00621fa438c80e48127047c6329313028e010c0908151043a024a060c25925ae0014989804307f2104c25d80c1015a047c0798c6500720414352811b0c021fcc9f193650636042c06a810c82373b94036831927c61fcc03483a8820b00e40028283020a01a4086410584b2001418d93e30fe6184c14a40f384b24b5c20985ad07f23cb430182830d1a4ee40808515161a05ac036831927ea0d0c3f98811209a18cc14e82b5014a23dc03f40c1a626343c9898039097a12ec12c800500f24b5c1fc807f063628643f993e3048e4c9a053c1970341010e39a804301e609a439a80430ec2030420f800500ae029a060c7610e6a051402180c1014d03ce20f88aa80870fe4079847b083e041439a8259000a04bc18c81450bd6015c04a8b9706a216b40218989118e343c27a80bf029a047c9bf80b590d612b2021c259000a04bc18c8057028a00e40a380b5023604e450c8043118e1fcc07280bf144a20449b2881d048e277c042411b82f6478c1bf410581e6107c26c83f904b204140118717000a004c02b8ecb01d601d405a92d50fe6047c9b241058e6a001402b806c81e71cd407940f7837204ec79281bd1afd03ce82c81450006030421280c30306051c01c82590bba0fe407b873d0c3e1a3c34b87f31c3e33f405685f1001a121c253886711724d4470d91cf01e618b435482a10ff239c48be8fb4801b16b400381ad034206a42f1811b00ee137c00681a721a903de06192d70b5a02dc03f831b037e05a40828173015a03dc05f84ad20c20cfa0dfc0c30d4a16b405b807f020a05cc05680f7148e02fa0c1c42b064e4e140bcc74b22c901ae39a81470b5a00e46938c651b7e403c0df818302f240142f18edd07ca0e2c22888c92026145412c80bd00d6073c80581a10b0a3d5a0e3ce41262a16ec0474135835604d41d492d10359071600381a0838710ec29941c188c214ca0dfc4650a6506f62338532837715a429941b98aba14ca0dbc43d0a6506ce3328532836316040de403f8b3e00fa0d7c5a1007d06b62d1803e8357125401f41a98ba200fa0d3c1b1007d065e2d3803e8327169401f419189fa00fa0b4c739007d02f602a816881570e9c055405f80be02f20c6c0950a6619941b1800482fb1c7407340b3a5421fca038d31b01660ef4038417786360c6403d4047a432011a0b0c6d328de185c43d86d126950576251847f090e00fc780818c82a717b49f64005800a360a041c0050105053e002815c829b00145444149800a05820a3c00528410496002812480b3001402c4037800a00da0a2c00505f1050e0028500828300144a74139800a0c0a097c00512d904ae0028328823f0014a02411d800a2512088c00502f904360028acc8217001450b40ff800a1a7a07bc005047503ce002876881db001449e40e9800a2522072c00517e5036e0028b08819f001459d40cb800a2bfa061c005174502fe0028a4e8167001458140b1800a29d2056c005153502a60028a9e814f001460f40a5800a312a050c005174d025e0028b4c811f00145fb408d800a2ca2045c005165d021e0028a6880ff00145a4407b800a2bd2038c005166901be0028aec80db00145924061800a294a02ec00514f5012685191de806b001459083c11649) (q (ReplayFast.packedGroup 6 0x12bc07c402d80be012431f8021005a00d498e40558246002200ec69102d218042768135075249ac37286f3000e0072027c35100932624004402d86a2001c0c98009005a03e409b84d722be3d140d6403982560ef4007802103264fec01ac125004e1d7c96e818b09ce13ec03f850f029221c447886330eb623dc031869d053a02ca017c12501d202a404b931b0642139c8538147004209644c4806f0316143c5f8887110f6093c12682490c6621f43bf881b0a5e14b48ef813d036e070c0b8812728ca17da005c3451032021c1d2400980421cd40a380330016004401a802f001200ec02a8077077600e403d805d249e081c027819d0092017a02ec735028e002c0088035005e002401d805500ee0eec01c807b03261fcc01980210082204440c86330fa621e403c8071123e01740c881a1062200fa01cc7f30066154463a80af007203fc35b80871cd101ee03b83bb00aa1cd401d8035005e00440a38033004201ec02088190fa6362c85f8085039901ee1dd924f040e017c01080b523bd01de02a8735001200ec3f98035005e00440a38077033e020c03d8735001200ec01a802f0022002c01088190fa6021c1f4804e810701ec0a18487102e21b404384a880f7289402f407780f6015401d8009006a00bc0088735001600840c98077010a013c51c81370001013e0c9804f035d01de0b487f3028e00cc415831b16be1334408819d054218cc0ca803f016206449ad807700b901ee02a8735006a00bc0a380330132204431980d1025500ee39a825925ba002c2d7873500121fcc01a802f04b200440a38033004200ec02f91df06322044319808b0c7e020c259807b00221cd40a3803500121fcc0058033004200ec02f91df102e22ec31f802f0b5e022c0498695000a17b405594192216030434e829d014a1d4c7f1407b80221cd40a3803500121fcc0058033004200ec02f91df0c7e00bc2d7808b10321f4c408831908fe024c34a80050bda02ac06080a50e161dfc27281a109d601ea049c7f304b200cc010805f23be18fc40886330632020e03480830256134c5518bcd28ca01c41fc81bb10b5022e01091df10221fcc0a285f126d2139440c87d3102e22ec07f867308fe06846cb807b89d2161c0138e91263900ee2d7873500121fcc01a802f04b2004400581470066008401c80ff0d6e3b7c695813102fa01da01cc289033e008431f8099025620441508633099a44441dd819d0346202401f400984b21cd496e803b00ea16bc0ba83a7006a004439a800b028e00cc010804102ee205c40888191152207443e878500be00e40928009028a1804013935b027621d40388095154606e40028187006218fc09583bd014a063492d861503825332004c009004d00e601980210b5e05d41d38039229a024a01cc1ab00710026004881d02ee4d6c43a8071012a06e403d81ab038901ee2758164807701d439a805f0e6a004401a922700aa00bc0a380330042477c40c87d3010e073410382590e6a00d40058983006d00d600588dc805f1cd41c1401180221cd4463838280231cd40a38033002202dc96a4011805e128c39a801114321fcc2d6825925ba231c1d8800b028e00cc01088171022206445d881d0fa600ec095873b0302001403c8487019250641dd83c7006a232418c807a80f316b4005825900420654003819d03423a3c736851e807720643e988110c66031c0ca819d16be48bc0e4402f8e6a096496e802f04b21cd496e81470066008441591df0076022c35281548023096439a92dd118e051c019802102620044062882b23be033c01dc0790076032a067c0210116323c0aa40c584b24b74017c8190fa6204431983b10042050c0aa807902d2031c09540118e6a051c00588c704b204c496e83b10066008496a8a0d191e081c01780b7103200443e98193039206040ce8005007e139406640b784b202dc96e402f84b24b7440880b6802322e431983b110321f4c063812b0022001406280cc8023217c0178011053a1fcc07f9042819b206443c879f263903261d883d7040e07340e48089033a358467783a3000a054c3f940c781a248bc85f40ab849e47940bd405d81b601740478063019d01ee01980ab10ea023a02cc00500b220f403d40c589d24c72060c4d3036502ae019875f25ba0334072409b8ebe0392005c00b015501060bb833e8017096439a809b0016030496e400b8b5e05540208bfb0015030604d8735118e051c0198021018203141d385e307b503161dd83cf02ee0c1c17f833f102218cc095863f0706519406887f30d2206ac34440c1877600840cf80750fe618fc267812a81371cd40a382590066008404d80c5044a3a5450683d9074e0eec96e863f02560f3c266807505421fca04dc73504b24b7404d85e3141902de01091df01320f1c02f409b8e6a051c01980ab118e02bc31f838302860244728809b01ae081c1048ca907b639a41d382ef0d8a026418a80ed102e201c43690ff0951026e463863f0706231c05780211c12026c1238345016b20643e98087039902ae2f183d881470e0c043c63f0122050a042c085010d0266010882b0255024e1c18b610255020e002808325ba1fcc31f80d302550216048808a80e71d7c04b405f80da1d7c04640558e6a0152010c73504b2008496e405584b24b72010cf3f004204241c1405180de) (ReplayFast.packedGroup 6 0x1cd49898e9700024c4c005804100020014003931300060034004807522be231c02480f9095e0072005c009001a0362002c001262616b40068009044600da001d31300060004006800f0012005c07c8729033e00a2001c001000636bc00993128007005400b8001001a004422a8513000200342ec8003028a0004006800b038e0014814400b8356002a00bc00112fa004a00ac001001a00c4989807501f1004601880110c0e000427c802b002a103c47983f70e9203d200ac0110c0e000427c800d002a115c1fb401580021cdc12c800d262601d402c871f074e058a008c00109f20f9c8af93128017001c0534005828206dc04d400184b2000496d800a80030004089812a8003002c3af80311c9e0cdc989931d07060044007863f002a000400b80050026093c0c48160802f068c274831b003e1f3440888711bde446c1a185110142022412383f90b5e1a5400b4001802a002c98980010ebe003c31f8e4f066e00441c1931d00460c6c047804906122fc4859824f10e2007c002401580164c4c000875f001e18fc0188023011a393c19b801107064c7418d801b009e023c092830909ce2fc42878247049e21dc438800510da526c2f480150c460282000c00b0ebe00c4727833700824c749898383002218fca4388190fa621e400c8143010e37bc02a80011862006c01384e7006a03341fc818f000a262403e833b008d006e0c98042803316bc00d808f26aa16e460481a880174c4c0058019118e1a54034807f004a02b412c92d70b5e008498e80bf005a008c019814709a600bc0d1801f0f9a2044438911b0f4e51bc044824707f2005e262801704fa019a017c22300da02b498e80a5008600e2016c69500d201fc01280ad0b5e008441588110c66006c072801f005a06440d487f319f200fa00fc63309d2068c06e805c80370084415881910f2139c05c850e8033002c12c92d70b5e4c740028019118e02fc00f807f00d205b4348811f0fe6006c9b5401f918e039400292d70636007c011803d001e26240c58148803f139c010882b103221e426980bb0a21006646380188037134c05d40198b5e044c0098019034a06a401d4019817e4c742d7811300fe096496b84e9034600642dc9355007a02943ab817e803302fc0d192d70042162c73f889100462054007806080170964989800f25ae007c9898021263a030c056800b0da200640a3803326b60cfc07288111032044c85787d300fe00bc6f783830712013446e4019a626088c00586d10d9e4b5c00f8021263a030c00d82470686206443c8511031e50244638c310031006e00d81450be24b143f9401b82f249aa005c01f2626002c1238009015a4b5c061931d118e048c05f8057012247dc0c7897304fa4f0c14880ff1cdd002e96b93130042011418d831900fe01b400d8023268a02fc0ce800a808b030c98e80ad25ae007c9898021014a0d0c4088819215e1f4c02280e5022600bc03f84e91bde526c1c187510712012a022c4e70e121dfa017c19303524d5446e9227005d007e9898021263a030c00281110082096496b811f003e1b4c21b4041801e4c4a01ac109006900ee0c8803f0342437464f402d8bf61cdc0d58ca507521fb4120819100b5007e20283430da6206443c8064802b063c256401180a24c6a006c72f26260034007cd0f0021003665f8009197e16b46038015001a018c492800f0ff50056031801f002a00b449684da805b0034031872f003e136c75a813300250056007872f00764c4a007c5b30e5e4c4c9aa84d71a1e00b4746400d8e5e017c09f806f001a1cbc03881470066011430f801508450036397807100c6003c006806a801f0114039935700e232e439781470066014c0808063003e301c0078243025a03bc55a8081008101ae03584da80e7099402240718252011408a9071082e3cf2022c13f0e5e01c40318045028e4c4c1118331033101160ad8009197d010699b87f31ac201140208817150a0e74436809102ba12a2038c01f00e22fb4651407180e61d2c0a5874100c613d40388b7b197e22d4735853d013a209a039c72f00e245949894071803e328a037c12920e1018e3978cbf1376004c27a801f02be0d9c08a8d6b197e0614547844d0e3216b49f78bf880c3001408f92d7269201b202fd1dd2625007e12c872f021e1cbc89d80610232017c38e801f07664c4c60380e7043a06a467e81b103d9018689d8061017a41c2030d07118de0f941458f4c80bf393c89d90710f3a02f202ec3930fe501668b2800880af030c05f811d1ab602b201bc09f0bcd00d6273851080630024989402f814600da009c25925ba004c00484d30006343c0028145005e00c42f58021107a01cc00483a702de376a017c0091a1e096401080348027051400285eb004209640048d0f005e045c009805702723b2c08f806d06321c3c1a18817102222a43bf837f09ca0fe48af8110805f00246878259028a008401780359166053a017c259028a4b7401080050012343c2f5802f015618fa017c0091a1e00142f58021004600bc4598058805f0024687802106321d7c48d824f015100b60758e3509022c441dd85b9005a06a496e805f070604ac0d180d1071e20cc247931c805b16e41dd8b11013e017c0168061011e00bc00380fb22be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33959 : (runProg 6 (evenMask 217) (s33959,get4 s33959 0) p33959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h64 h69 h79 h84 h88 h92 h96 h103 h104 h108 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s33959 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,(R (R Z7750 u92 92) u108 108),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),Z4940,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R Z5827 u127 127),Z1726,Z1726⟩,⟨(R u121 Z2544 121),Z6917,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3722,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z945 84),(R Z5289 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1873,Z6078,Z1873,Z1873⟩,⟨Z2761,Z7037,Z2761,Z2761⟩⟩,⟨⟨Z440,Z4115,Z440,Z440⟩,⟨(R u71 Z1171 71),(R Z5470 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),(R Z6488 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),(R Z7184 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z565,(R Z4798 u127 127),Z565,Z565⟩,⟨(R (R Z1416 u20 20) u32 32),(R Z5701 u127 127),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨Z2295,(R Z6762 u116 116),Z2295,Z2295⟩,⟨Z3328,(R Z7438 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3581,(R Z7821 u116 116),(R u65 Z25 65)⟩,⟨Z802,(R Z5001 u127 127),Z802,Z802⟩,⟨Z1753,(R (R Z5851 u120 120) u127 127),Z1753,Z1753⟩,⟨(R Z2607 u116 116),Z6938,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z289,Z3773,Z289,Z289⟩,⟨Z1032,Z5321,Z1032,Z1032⟩,⟨(R (R Z1923 u69 69) u103 103),Z6180,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2827,Z7069,Z2827,Z2827⟩⟩,⟨⟨Z481,Z4583,Z481,Z481⟩,⟨(R u57 Z1248 57),Z5504,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2188 u108 108),(R (R Z6556 u92 92) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3071,(R (R Z7253 u92 92) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z605,Z4842,Z605,Z605⟩,⟨Z1496,Z5748,Z1496,Z1496⟩,⟨Z2345,Z6799,Z2345,Z2345⟩,⟨Z3385,(R Z7502 u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),Z5045,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R (R Z5867 u120 120) u127 127),Z1788,Z1788⟩,⟨Z2655,(R Z6960 u88 88),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z317 7),Z3808,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1075 u69 69),Z5380,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u104 Z1966 104),Z6268,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z7107 u88 88),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨Z515,(R Z4723 u120 120),Z515,Z515⟩,⟨(R Z1312 u58 58),Z5577,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2236 u108 108),(R Z6648 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3199 126),(R Z7322 u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z653,Z4868,Z653,Z653⟩,⟨(R Z1574 u32 32),Z5774,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2411,Z6856,Z2411,Z2411⟩,⟨Z3437,(R Z7588 u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),(R Z5221 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1822,(R Z6022 u116 116),Z1822,Z1822⟩,⟨Z2674,(R Z6994 u92 92),Z2674,Z2674⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3858,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1126 u88 88),(R Z5409 u120 120),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z6404,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u121 Z2954 121),(R Z7148 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z549,(R Z4748 u120 120),Z549,Z549⟩,⟨Z1379,Z5676,Z1379,Z1379⟩,⟨Z2253,(R Z6720 u88 88),Z2253,Z2253⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7398,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z693,Z4889,Z693,Z693⟩,⟨(R u1 Z1666 1),(R Z5799 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2482 104),(R Z6891 u92 92),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3488,(R (R Z7648 u92 92) u108 108),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3546,(R Z7756 u92 92),(R u1 Z9 1)⟩,⟨Z759,(R Z4949 u120 120),Z759,Z759⟩,⟨Z1735,(R Z5834 u127 127),Z1735,Z1735⟩,⟨(R u121 Z2551 121),(R Z6921 u88 88),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z247,Z3730,Z247,Z247⟩,⟨(R u84 Z952 84),Z5301,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1888,Z6100,Z1888,Z1888⟩,⟨Z2769,Z7047,Z2769,Z2769⟩⟩,⟨⟨Z459,Z4247,Z459,Z459⟩,⟨(R Z1177 u88 88),Z5479,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2138,(R Z6502 u88 88),Z2138,Z2138⟩,⟨(R u57 Z3030 57),(R Z7192 u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z573,(R Z4810 u120 120),Z573,Z573⟩,⟨Z1461,(R Z5705 u120 120),Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6769 u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3352,(R (R Z7449 u92 92) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3586,(R Z7830 u116 116),(R u65 Z32 65)⟩,⟨Z811,Z5014,Z811,Z811⟩,⟨Z1757,Z5855,Z1757,Z1757⟩,⟨(R Z2612 u116 116),(R Z6944 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R Z294 u69 69),Z3780,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1046,Z5330,Z1046,Z1046⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6204,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2838,Z7075,Z2838,Z2838⟩⟩,⟨⟨Z485,Z4643,Z485,Z485⟩,⟨(R u121 Z1271 121),(R Z5508 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,(R Z6566 u92 92),Z2198,Z2198⟩,⟨(R u64 Z3090 64),(R (R Z7288 u108 108) u116 116),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z621,Z4847,Z621,Z621⟩,⟨(R u126 Z1533 126),Z5753,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2382 126),Z6805,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3412,(R (R Z7512 u88 88) u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z869,Z5049,Z869,Z869⟩,⟨Z1793,(R Z5871 u127 127),Z1793,Z1793⟩,⟨Z2659,Z6976,Z2659,Z2659⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u103 103),Z3822,(R (R (R u71 (R Z333 u69 69) 71) u79 79) u103 103),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u103 103)⟩,⟨Z1082,(R Z5387 u120 120),Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z6292,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z7117,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z522,(R Z4729 u127 127),Z522,Z522⟩,⟨(R Z1336 u92 92),(R Z5584 u120 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2240 u108 108),Z6672,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 Z3207 126),(R Z7339 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4873 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u96 Z1581 96),(R Z5780 u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2418,(R Z6867 u116 116),Z2418,Z2418⟩,⟨Z3446,(R (R Z7593 u92 92) u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z141,Z3672,Z141,Z141⟩,⟨(R u84 Z905 84),Z5233,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1832,Z6032,Z1832,Z1832⟩,⟨Z2683,(R Z7000 u92 92),Z2683,Z2683⟩⟩,⟨⟨(R u1 Z392 1),Z3864,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),(R Z5415 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z6424,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2958 121),(R Z7154 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z553,Z4772,Z553,Z553⟩,⟨Z1386,Z5689,Z1386,Z1386⟩,⟨Z2257,Z6733,Z2257,Z2257⟩,⟨(R u64 (R Z3289 u32 32) 64),Z7405,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨Z700,(R Z4895 u120 120),Z700,Z700⟩,⟨(R u65 Z1694 65),Z5805,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6895,Z2507,Z2507⟩,⟨Z3500,Z7672,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,(R (R Z7765 u92 92) u108 108),(R u1 Z14 1)⟩,⟨(R Z783 u32 32),(R Z4963 u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1741,Z5839,Z1741,Z1741⟩,⟨Z2576,Z6926,Z2576,Z2576⟩⟩,⟨⟨Z267,Z3737,Z267,Z267⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z5305,(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨Z1902,Z6142,Z1902,Z1902⟩,⟨(R u126 Z2806 126),(R Z7057 u88 88),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z467,(R Z4303 u120 120),Z467,Z467⟩,⟨(R Z1205 u20 20),(R Z5493 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6528 u88 88) u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z7203,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z593 u92 92),Z4816,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5723,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2323,(R Z6777 u116 116),Z2323,Z2323⟩,⟨Z3359,Z7467,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3594,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z825 1),Z5022,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1761,(R Z5859 u127 127),Z1761,Z1761⟩,⟨Z2623,(R Z6949 u92 92),Z2623,Z2623⟩⟩,⟨⟨(R Z298 u69 69),Z3786,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1062,Z5357,Z1062,Z1062⟩,⟨(R u104 Z1952 104),Z6224,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2850,Z7083,Z2850,Z2850⟩⟩,⟨⟨Z489,(R Z4691 u127 127),Z489,Z489⟩,⟨(R u121 Z1279 121),Z5542,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2213,Z6620,Z2213,Z2213⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),(R Z7297 u92 92),(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z635,Z4859,Z635,Z635⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5759,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u126 Z2390 126),Z6822,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3420,(R (R Z7527 u92 92) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z884,(R (R Z5055 u120 120) u127 127),Z884,Z884⟩,⟨(R Z1813 u103 103),Z5972,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2663 u116 116),(R (R Z6982 u88 88) u92 92),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3830,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5394 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z6344 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),(R (R Z7124 u88 88) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4735,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1341,Z5663,Z1341,Z1341⟩,⟨Z2245,(R Z6698 u108 108),Z2245,Z2245⟩,⟨(R u64 Z3217 64),(R Z7353 u92 92),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z680,Z4879,Z680,Z680⟩,⟨(R u96 Z1635 96),(R Z5786 u120 120),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2428,(R (R Z6879 u108 108) u116 116),Z2428,Z2428⟩,⟨Z3455,Z7612,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3707,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z910,Z5264,Z910,Z910⟩,⟨(R Z1839 u40 40),Z6052,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2735,Z7016,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z421 65),Z3880,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),Z5426,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),(R Z6444 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2962 121),(R (R Z7168 u108 108) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z557,(R Z4783 u127 127),Z557,Z557⟩,⟨(R Z1390 u92 92),Z5693,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2261,Z6748,Z2261,Z2261⟩,⟨Z3320,(R Z7413 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z704,(R Z4901 u120 120),Z704,Z704⟩,⟨(R u65 Z1701 65),(R Z5810 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z6900,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3506,(R (R (R Z7693 u88 88) u92 92) u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,(R (R Z7792 u108 108) u116 116),(R u1 Z18 1)⟩,⟨Z797,(R Z4978 u127 127),Z797,Z797⟩,⟨Z1749,Z5843,Z1749,Z1749⟩,⟨(R (R Z2586 u54 54) u58 58),Z6933,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z271,Z3752,Z271,Z271⟩,⟨(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R Z5309 u127 127),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6164 u116 116),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 Z2818 126),(R Z7064 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z473,Z4473,Z473,Z473⟩,⟨(R u57 Z1239 57),Z5499,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u108 108),(R Z6544 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u121 Z3058 121),(R Z7223 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4825 u127 127),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1484,(R Z5740 u120 120),Z1484,Z1484⟩,⟨Z2334,(R Z6791 u116 116),Z2334,Z2334⟩,⟨Z3376,(R Z7477 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3608,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),Z5040,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R Z5863 u120 120),Z1765,Z1765⟩,⟨Z2632,(R Z6955 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),Z3800,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1071,Z5371,Z1071,Z1071⟩,⟨Z1957,Z6240,Z1957,Z1957⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7096 u88 88),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z493,(R Z4711 u120 120),Z493,Z493⟩,⟨Z1296,(R Z5556 u120 120),Z1296,Z1296⟩,⟨Z2232,Z6628,Z2232,Z2232⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7308,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4864,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u126 Z1546 126),(R Z5767 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,(R Z6833 u88 88),Z2401,Z2401⟩,⟨Z3427,(R (R Z7562 u108 108) u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),Z5206,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1817 u103 103),Z6002,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2668,(R (R Z6988 u88 88) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z361 71),Z3839,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1121,Z5403,Z1121,Z1121⟩,⟨(R u104 Z2074 104),(R Z6386 u108 108),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2950 121),(R (R Z7133 u92 92) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4742,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1358,(R Z5669 u120 120),Z1358,Z1358⟩,⟨Z2249,(R Z6712 u116 116),Z2249,Z2249⟩,⟨Z3231,(R Z7361 u92 92),Z3231,Z3231⟩⟩,⟨⟨Z689,Z4883,Z689,Z689⟩,⟨(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),Z5792,(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6887,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3470,(R (R Z7633 u88 88) u92 92),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3713,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z940 u20 20),Z5281,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1851 104),(R Z6062 u92 92),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7025 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4025,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1148 7),(R Z5451 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6468,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7176,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z561,Z4791,Z561,Z561⟩,⟨Z1398,(R Z5697 u127 127),Z1398,Z1398⟩,⟨Z2265,(R Z6754 u92 92),Z2265,Z2265⟩,⟨Z3324,Z7426,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z714 7),Z4927,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,Z5817,Z1712,Z1712⟩,⟨(R u121 Z2535 121),(R Z6906 u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3522,(R (R Z7737 u92 92) u108 108),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3533,(R Z7751 u92 92),(R u1 Z5 1)⟩,⟨(R u7 Z723 7),Z4942,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1728,Z5828,Z1728,Z1728⟩,⟨(R u121 Z2547 121),Z6918,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3725,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z947 84),Z5290,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1874,Z6080,Z1874,Z1874⟩,⟨Z2764,Z7038,Z2764,Z2764⟩⟩,⟨⟨Z452,Z4221,Z452,Z452⟩,⟨(R u71 Z1172 71),Z5471,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z6492,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),(R Z7186 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z566,Z4801,Z566,Z566⟩,⟨(R (R Z1419 u20 20) u32 32),(R Z5702 u120 120),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2308,Z6765,Z2308,Z2308⟩,⟨Z3333,(R Z7443 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3582,Z7822,(R u65 Z26 65)⟩,⟨(R u96 Z803 96),Z5010,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1754,(R Z5852 u127 127),Z1754,Z1754⟩,⟨(R Z2608 u116 116),Z6939,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z290,Z3775,Z290,Z290⟩,⟨Z1038,(R Z5324 u120 120),Z1038,Z1038⟩,⟨Z1924,Z6184,Z1924,Z1924⟩,⟨Z2830,(R Z7071 u88 88),Z2830,Z2830⟩⟩,⟨⟨Z482,Z4615,Z482,Z482⟩,⟨(R u121 Z1265 121),(R Z5505 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,(R Z6560 u92 92),Z2189,Z2189⟩,⟨(R u64 Z3076 64),(R (R Z7255 u92 92) u116 116),(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨Z609,Z4843,Z609,Z609⟩,⟨Z1497,(R Z5750 u120 120),Z1497,Z1497⟩,⟨Z2346,Z6800,Z2346,Z2346⟩,⟨Z3386,Z7506,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),(R Z5046 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1789,(R Z5868 u127 127),Z1789,Z1789⟩,⟨Z2656,(R Z6961 u92 92),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z319 71),Z3809,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1076,(R Z5381 u127 127),Z1076,Z1076⟩,⟨Z1968,Z6272,Z1968,Z1968⟩,⟨Z2885,Z7110,Z2885,Z2885⟩⟩,⟨⟨Z517,(R (R Z4725 u120 120) u127 127),Z517,Z517⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5578 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2237 u108 108),Z6652,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 Z3204 126),Z7326,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z654,Z4869,Z654,Z654⟩,⟨(R Z1577 u32 32),(R Z5776 u120 120),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2412,(R Z6859 u108 108),Z2412,Z2412⟩,⟨Z3441,(R Z7589 u92 92),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3666,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),Z5226,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1826,Z6026,Z1826,Z1826⟩,⟨Z2677,(R Z6995 u92 92),Z2677,Z2677⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z3859,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1127,Z5410,Z1127,Z1127⟩,⟨(R (R u104 (R Z2081 u103 103) 104) u120 120),(R Z6408 u88 88),(R (R u104 (R Z2081 u103 103) 104) u120 120),(R (R u104 (R Z2081 u103 103) 104) u120 120)⟩,⟨(R u121 Z2955 121),(R Z7150 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z550,Z4749,Z550,Z550⟩,⟨Z1381,(R Z5677 u120 120),Z1381,Z1381⟩,⟨Z2254,(R Z6729 u116 116),Z2254,Z2254⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7399,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z695,(R Z4891 u120 120),Z695,Z695⟩,⟨(R u1 Z1672 1),Z5800,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2489 104),Z6892,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3489,(R Z7649 u92 92),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3547,(R (R Z7757 u92 92) u116 116),(R u1 Z10 1)⟩,⟨(R Z779 u32 32),Z4950,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1736,(R Z5835 u120 120),Z1736,Z1736⟩,⟨Z2556,(R Z6922 u92 92),Z2556,Z2556⟩⟩,⟨⟨Z262,Z3732,Z262,Z262⟩,⟨Z958,(R Z5302 u127 127),Z958,Z958⟩,⟨Z1893,Z6122,Z1893,Z1893⟩,⟨Z2770,(R Z7049 u108 108),Z2770,Z2770⟩⟩,⟨⟨Z461,(R Z4249 u127 127),Z461,Z461⟩,⟨Z1198,(R Z5480 u127 127),Z1198,Z1198⟩,⟨Z2151,(R Z6506 u88 88),Z2151,Z2151⟩,⟨(R u57 Z3031 57),Z7196,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z574,Z4811,Z574,Z574⟩,⟨Z1464,(R (R Z5706 u120 120) u127 127),Z1464,Z1464⟩,⟨(R (R Z2318 u46 46) u61 61),Z6770,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3353,(R (R Z7451 u92 92) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R Z7842 u116 116),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R Z5018 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R Z5856 u127 127),Z1758,Z1758⟩,⟨Z2613,Z6945,Z2613,Z2613⟩⟩,⟨⟨(R Z295 u69 69),Z3782,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1049,(R Z5339 u127 127),Z1049,Z1049⟩,⟨(R (R Z1949 u46 46) u54 54),Z6208,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2839,(R Z7078 u108 108),Z2839,Z2839⟩⟩,⟨⟨Z486,Z4667,Z486,Z486⟩,⟨(R u121 Z1274 121),(R Z5529 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,(R Z6568 u92 92),Z2207,Z2207⟩,⟨Z3091,Z7293,Z3091,Z3091⟩⟩,⟨⟨Z625,(R Z4848 u127 127),Z625,Z625⟩,⟨(R u126 Z1535 126),Z5754,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2384 126),(R Z6807 u88 88),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3413,(R Z7516 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z873,(R Z5051 u120 120),Z873,Z873⟩,⟨Z1794,(R (R Z5872 u120 120) u127 127),Z1794,Z1794⟩,⟨(R Z2660 u116 116),(R Z6978 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z334,Z3823,Z334,Z334⟩,⟨Z1088,(R Z5389 u127 127),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z6304,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),(R Z7120 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z523,(R Z4730 u127 127),Z523,Z523⟩,⟨(R Z1337 u92 92),(R (R Z5585 u120 120) u127 127),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2241,(R Z6692 u108 108),Z2241,Z2241⟩,⟨(R u126 Z3208 126),Z7342,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4874,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1584 96),Z5781,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2423,(R Z6870 u108 108),Z2423,Z2423⟩,⟨Z3447,(R Z7594 u92 92),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3674,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z906 84),(R Z5234 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1833,Z6036,Z1833,Z1833⟩,⟨(R Z2689 u20 20),(R Z7012 u108 108),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u1 Z398 1),Z3866,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),(R (R Z5416 u120 120) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z6428,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2959 121),(R Z7156 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z554,Z4774,Z554,Z554⟩,⟨Z1387,(R Z5690 u120 120),Z1387,Z1387⟩,⟨Z2258,(R Z6738 u92 92),Z2258,Z2258⟩,⟨Z3317,(R Z7407 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z701,Z4896,Z701,Z701⟩,⟨(R u65 Z1695 65),(R Z5806 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),(R Z6897 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,(R (R Z7683 u108 108) u116 116),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R (R Z7766 u92 92) u116 116),(R u1 Z15 1)⟩,⟨(R Z784 u32 32),Z4964,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1743,(R Z5840 u120 120),Z1743,Z1743⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6928 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z268,Z3739,Z268,Z268⟩,⟨(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R Z5306 u127 127),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116)⟩,⟨Z1903,Z6148,Z1903,Z1903⟩,⟨(R u126 Z2807 126),(R Z7058 u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z469,Z4307,Z469,Z469⟩,⟨(R Z1206 u32 32),Z5494,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6532 u88 88),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R Z7204 u88 88),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z594 u108 108),Z4817,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5736,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2325,Z6779,Z2325,Z2325⟩,⟨Z3372,(R Z7470 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R Z5026 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,(R Z5860 u120 120),Z1762,Z1762⟩,⟨Z2626,Z6951,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z303 7),Z3789,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1064,(R Z5360 u120 120),Z1064,Z1064⟩,⟨(R u104 Z1953 104),(R Z6228 u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2851,(R Z7084 u88 88),Z2851,Z2851⟩⟩,⟨⟨Z490,Z4703,Z490,Z490⟩,⟨(R u121 Z1280 121),Z5547,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,(R Z6622 u116 116),Z2226,Z2226⟩,⟨(R (R (R Z3120 u92 92) u108 108) u128 128),Z7299,(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z644,Z4860,Z644,Z644⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5760 u127 127),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u126 Z2391 126),(R Z6825 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3422,(R (R Z7529 u92 92) u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z885 u20 20),(R Z5056 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1814 u103 103),Z5984,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2664 u116 116),(R Z6984 u88 88),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3833,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1107,(R Z5396 u127 127),Z1107,Z1107⟩,⟨(R u104 Z2067 104),Z6348,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z2947 57),(R Z7127 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4737,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1346,Z5665,Z1346,Z1346⟩,⟨Z2246,(R Z6700 u108 108),Z2246,Z2246⟩,⟨(R u64 Z3219 64),(R Z7356 u92 92),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z683,(R Z4880 u120 120),Z683,Z683⟩,⟨(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128),(R (R Z5787 u120 120) u127 127),(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6884,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3456,(R Z7621 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3708,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z915,Z5266,Z915,Z915⟩,⟨(R Z1844 u40 40),Z6054,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7018 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z3881,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),(R Z5428 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),Z6448,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2963 121),(R Z7169 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z558,Z4785,Z558,Z558⟩,⟨(R Z1391 u92 92),Z5694,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2262,Z6749,Z2262,Z2262⟩,⟨Z3321,Z7415,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4902 u120 120) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R Z5814 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2521 57),Z6901,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3517,(R (R (R Z7695 u88 88) u92 92) u116 116),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R Z7799 u108 108),(R u65 Z21 65)⟩,⟨(R u96 Z798 96),Z4992,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1750,(R Z5847 u120 120),Z1750,Z1750⟩,⟨Z2592,Z6934,Z2592,Z2592⟩⟩,⟨⟨Z285,Z3754,Z285,Z285⟩,⟨(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R Z5310 u120 120),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6166,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R Z2821 u120 120),(R Z7066 u116 116),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z476,(R Z4543 u120 120),Z476,Z476⟩,⟨(R u57 Z1242 57),(R Z5500 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2185 u108 108),(R Z6546 u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u121 Z3059 121),(R Z7227 u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4838,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1485,Z5741,Z1485,Z1485⟩,⟨Z2336,Z6793,Z2336,Z2336⟩,⟨Z3378,(R (R Z7484 u108 108) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3609,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R Z5041 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1767,Z5864,Z1767,Z1767⟩,⟨Z2634,(R Z6957 u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z314 7),Z3801,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1072 u69 69),Z5374,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u104 Z1962 104),Z6244,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2874 u103 103) u120 120),(R Z7097 u92 92),(R (R Z2874 u103 103) u120 120),(R (R Z2874 u103 103) u120 120)⟩⟩,⟨⟨Z503,Z4715,Z503,Z503⟩,⟨Z1302,Z5557,Z1302,Z1302⟩,⟨Z2233,Z6632,Z2233,Z2233⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7309 u88 88),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4865 u120 120),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1553,Z5770,Z1553,Z1553⟩,⟨Z2402,(R Z6841 u92 92),Z2402,Z2402⟩,⟨Z3428,(R Z7568 u92 92),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3653,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z894 84),Z5214,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1818,Z6008,Z1818,Z1818⟩,⟨Z2669,(R (R Z6990 u88 88) u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z362 71),Z3840,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1123 u88 88),(R Z5405 u120 120),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u120 120),(R Z6388 u108 108),(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R u104 (R Z2077 u103 103) 104) u120 120)⟩,⟨(R u121 Z2951 121),(R Z7134 u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z546,Z4743,Z546,Z546⟩,⟨Z1364,Z5670,Z1364,Z1364⟩,⟨Z2250,Z6713,Z2250,Z2250⟩,⟨(R Z3237 u61 61),(R Z7366 u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z690,(R Z4886 u120 120),Z690,Z690⟩,⟨(R (R u96 (R (R Z1658 u88 88) u92 92) 96) u128 128),Z5794,(R (R u96 (R (R Z1658 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1658 u88 88) u92 92) 96) u128 128)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6888,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3471,(R Z7635 u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3715,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z942 u20 20),Z5283,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1857 104),(R Z6064 u92 92),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2746,Z7026,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z430 65),Z4026,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1149 7),(R Z5453 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6472,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7177 u88 88),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z562,Z4793,Z562,Z562⟩,⟨Z1404,Z5698,Z1404,Z1404⟩,⟨Z2266,Z6757,Z2266,Z2266⟩,⟨Z3325,(R Z7430 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z716 7),Z4929,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1715,Z5819,Z1715,Z1715⟩,⟨(R u121 Z2538 121),(R Z6907 u92 92),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3524,(R (R Z7739 u92 92) u116 116),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3534,(R (R Z7752 u92 92) u116 116),(R u1 Z6 1)⟩,⟨(R u7 Z725 7),Z4943,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R Z5829 u120 120),Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z6919,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3727,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z948 84),Z5296,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1876,Z6092,Z1876,Z1876⟩,⟨Z2766,(R Z7043 u92 92),Z2766,Z2766⟩⟩,⟨⟨Z453,Z4222,Z453,Z453⟩,⟨(R u71 Z1174 71),(R Z5472 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R (R Z6494 u88 88) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z7187,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z569,Z4807,Z569,Z569⟩,⟨(R (R Z1420 u20 20) u32 32),Z5703,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨Z2310,Z6767,Z2310,Z2310⟩,⟨Z3337,(R Z7445 u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3583,(R Z7827 u108 108),(R u65 Z27 65)⟩,⟨(R u96 Z804 96),Z5012,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1755,Z5853,Z1755,Z1755⟩,⟨(R Z2610 u116 116),Z6940,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z292,Z3776,Z292,Z292⟩,⟨Z1041,Z5325,Z1041,Z1041⟩,⟨Z1931,Z6188,Z1931,Z1931⟩,⟨Z2833,(R Z7072 u92 92),Z2833,Z2833⟩⟩,⟨⟨Z483,(R Z4619 u127 127),Z483,Z483⟩,⟨(R u121 Z1268 121),(R Z5506 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,(R (R Z6562 u92 92) u116 116),Z2194,Z2194⟩,⟨(R u64 Z3088 64),(R Z7274 u108 108),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z615,Z4845,Z615,Z615⟩,⟨Z1498,(R (R Z5751 u120 120) u127 127),Z1498,Z1498⟩,⟨(R u126 Z2377 126),(R Z6802 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R Z7508 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,Z5047,Z859,Z859⟩,⟨Z1790,(R Z5869 u120 120),Z1790,Z1790⟩,⟨Z2657,(R Z6971 u88 88),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z321 71),Z3818,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,Z5382,Z1077,Z1077⟩,⟨Z1975,Z6284,Z1975,Z1975⟩,⟨(R u64 Z2887 64),Z7111,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z518,(R (R Z4726 u120 120) u127 127),Z518,Z518⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5580 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2238 u108 108),Z6664,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3205 126),Z7331,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z657,Z4870,Z657,Z657⟩,⟨(R Z1578 u32 32),Z5777,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2413,(R Z6861 u116 116),Z2413,Z2413⟩,⟨Z3443,(R Z7590 u92 92),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3670,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z903 84),Z5227,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1827,Z6028,Z1827,Z1827⟩,⟨Z2678,(R (R Z6997 u92 92) u108 108),Z2678,Z2678⟩⟩,⟨⟨Z387,Z3861,Z387,Z387⟩,⟨(R Z1128 u88 88),Z5413,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2083,(R Z6410 u92 92),Z2083,Z2083⟩,⟨(R u121 Z2956 121),Z7151,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z551,(R Z4750 u127 127),Z551,Z551⟩,⟨Z1384,Z5678,Z1384,Z1384⟩,⟨Z2255,Z6731,Z2255,Z2255⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7403,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z696,Z4892,Z696,Z696⟩,⟨(R u65 Z1689 65),Z5802,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2495 104),Z6893,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3491,(R (R Z7650 u92 92) u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3548,(R (R Z7763 u92 92) u108 108),(R u1 Z12 1)⟩,⟨Z780,(R Z4951 u127 127),Z780,Z780⟩,⟨Z1739,(R (R Z5836 u120 120) u127 127),Z1739,Z1739⟩,⟨Z2560,Z6924,Z2560,Z2560⟩⟩,⟨⟨Z264,Z3733,Z264,Z264⟩,⟨Z969,Z5303,Z969,Z969⟩,⟨Z1894,(R Z6130 u92 92),Z1894,Z1894⟩,⟨Z2771,Z7054,Z2771,Z2771⟩⟩,⟨⟨Z462,(R Z4250 u127 127),Z462,Z462⟩,⟨(R (R Z1203 u20 20) u32 32),Z5484,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6518 u88 88) u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),(R Z7198 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z577,(R Z4812 u127 127),Z577,Z577⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5707 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6772,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3355,(R Z7464 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3591,(R (R Z7849 u108 108) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z817 1),Z5019,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,(R Z5857 u120 120),Z1759,Z1759⟩,⟨Z2619,Z6946,Z2619,Z2619⟩⟩,⟨⟨(R Z296 u69 69),Z3783,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1053,Z5353,Z1053,Z1053⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6212,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2848,(R Z7080 u116 116),Z2848,Z2848⟩⟩,⟨⟨Z487,(R Z4683 u120 120),Z487,Z487⟩,⟨(R u121 Z1276 121),Z5530,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,(R Z6614 u108 108),Z2210,Z2210⟩,⟨(R Z3095 u58 58),Z7295,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z631,Z4849,Z631,Z631⟩,⟨(R u126 Z1536 126),Z5757,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2386 126),(R Z6808 u92 92),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3415,(R (R Z7518 u88 88) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z881,(R Z5053 u127 127),Z881,Z881⟩,⟨Z1799,Z5956,Z1799,Z1799⟩,⟨(R Z2661 u116 116),(R Z6980 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3824,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5390,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6322,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),(R Z7121 u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z529,(R Z4731 u127 127),Z529,Z529⟩,⟨Z1339,(R Z5586 u127 127),Z1339,Z1339⟩,⟨Z2243,(R (R Z6694 u108 108) u116 116),Z2243,Z2243⟩,⟨(R u126 Z3209 126),(R Z7346 u88 88),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4875 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1590,Z5784,Z1590,Z1590⟩,⟨Z2426,(R Z6872 u116 116),Z2426,Z2426⟩,⟨Z3451,(R (R Z7595 u92 92) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z163,Z3675,Z163,Z163⟩,⟨Z908,Z5253,Z908,Z908⟩,⟨Z1834,Z6040,Z1834,Z1834⟩,⟨(R Z2691 u20 20),(R Z7014 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u65 Z415 65),Z3868,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),(R Z5417 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2097 57),(R Z6436 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2960 121),(R Z7159 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z555,(R Z4781 u120 120),Z555,Z555⟩,⟨(R Z1388 u92 92),Z5691,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2259,Z6741,Z2259,Z2259⟩,⟨Z3318,Z7410,Z3318,Z3318⟩⟩,⟨⟨Z702,(R Z4898 u120 120),Z702,Z702⟩,⟨(R u65 Z1698 65),(R Z5808 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),Z6898,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,(R (R Z7689 u88 88) u92 92),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R Z7767 u92 92),(R u1 Z16 1)⟩,⟨Z795,(R Z4965 u127 127),Z795,Z795⟩,⟨Z1744,Z5841,Z1744,Z1744⟩,⟨(R (R Z2582 u54 54) u58 58),Z6931,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z269,Z3741,Z269,Z269⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z5307 u120 120),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z1905,Z6160,Z1905,Z1905⟩,⟨(R u126 Z2815 126),Z7060,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z470,(R Z4311 u127 127),Z470,Z470⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5496 u120 120),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2171,(R Z6538 u92 92),Z2171,Z2171⟩,⟨(R u121 Z3047 121),(R Z7211 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z4823 u120 120),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨Z1475,(R Z5737 u127 127),Z1475,Z1475⟩,⟨Z2330,(R Z6783 u92 92),Z2330,Z2330⟩,⟨Z3373,(R Z7472 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),Z5027,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,(R (R Z5861 u120 120) u127 127),Z1763,Z1763⟩,⟨Z2629,Z6952,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z304 7),Z3793,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1067,Z5361,Z1067,Z1067⟩,⟨(R u104 Z1954 104),Z6232,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2864,Z7087,Z2864,Z2864⟩⟩,⟨⟨Z491,(R Z4707 u127 127),Z491,Z491⟩,⟨Z1282,Z5549,Z1282,Z1282⟩,⟨Z2228,(R Z6624 u116 116),Z2228,Z2228⟩,⟨(R (R (R (R Z3123 u92 92) u108 108) u116 116) u128 128),Z7300,(R (R (R (R Z3123 u92 92) u108 108) u116 116) u128 128),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4861,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u126 Z1544 126),Z5761,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2393 126),(R Z6827 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3424,Z7546,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z887 u20 20),Z5198,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1815,(R Z5990 u92 92),Z1815,Z1815⟩,⟨Z2665,(R Z6985 u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z340 7),Z3835,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,Z5401,Z1108,Z1108⟩,⟨(R u104 Z2069 104),Z6352,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7128 u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z543,Z4739,Z543,Z543⟩,⟨Z1347,Z5666,Z1347,Z1347⟩,⟨Z2247,(R Z6704 u116 116),Z2247,Z2247⟩,⟨(R u64 Z3220 64),(R (R Z7358 u92 92) u108 108),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z684,Z4881,Z684,Z684⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),(R Z5788 u127 127),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6885,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3458,Z7622,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3710,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z917,Z5275,Z917,Z917⟩,⟨(R u104 Z1845 104),Z6056,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7020 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z3890,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1145 7),Z5429,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),(R Z6456 u92 92),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2964 121),Z7174,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z559,Z4787,Z559,Z559⟩,⟨(R Z1392 u92 92),(R Z5695 u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2263,Z6750,Z2263,Z2263⟩,⟨Z3322,(R Z7419 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),(R Z4903 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R (R Z5815 u120 120) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2524 57),Z6903,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3519,(R (R Z7696 u88 88) u92 92),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R Z7801 u116 116),(R u65 Z22 65)⟩,⟨(R u96 Z800 96),Z4996,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1751,Z5848,Z1751,Z1751⟩,⟨Z2596,(R Z6935 u88 88),Z2596,Z2596⟩⟩,⟨⟨Z287,Z3756,Z287,Z287⟩,⟨Z1023,(R (R Z5311 u120 120) u127 127),Z1023,Z1023⟩,⟨(R (R Z1921 u69 69) u103 103),Z6168,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2825,Z7067,Z2825,Z2825⟩⟩,⟨⟨Z478,Z4547,Z478,Z478⟩,⟨(R u57 Z1244 57),(R Z5502 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2186 u108 108),(R Z6548 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u121 Z3060 121),(R Z7241 u88 88),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z599,Z4839,Z599,Z599⟩,⟨Z1487,(R Z5744 u120 120),Z1487,Z1487⟩,⟨Z2342,Z6794,Z2342,Z2342⟩,⟨Z3382,(R Z7485 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3610,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),Z5042,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,(R Z5865 u127 127),Z1773,Z1773⟩,⟨Z2651,Z6958,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z315 7),Z3805,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1073 u69 69),Z5375,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u104 Z1963 104),Z6248,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z2875 u103 103) u120 120) u127 127),(R Z7103 u108 108),(R (R (R Z2875 u103 103) u120 120) u127 127),(R (R (R Z2875 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z509,(R Z4721 u120 120),Z509,Z509⟩,⟨(R (R Z1310 u30 30) u58 58),Z5570,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2234,(R Z6640 u108 108),Z2234,Z2234⟩,⟨(R u126 Z3197 126),Z7313,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4866,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1566,Z5772,Z1566,Z1566⟩,⟨Z2404,(R (R Z6844 u92 92) u108 108),Z2404,Z2404⟩,⟨Z3430,(R (R Z7578 u88 88) u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3656,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,(R Z5219 u120 120),Z897,Z897⟩,⟨Z1820,(R Z6014 u108 108),Z1820,Z1820⟩,⟨Z2671,(R Z6991 u88 88),Z2671,Z2671⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3841,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1124 u88 88),Z5406,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u104 (R Z2078 u103 103) 104),Z6392,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u121 Z2952 121),(R (R Z7135 u92 92) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z547,Z4745,Z547,Z547⟩,⟨Z1365,(R Z5671 u127 127),Z1365,Z1365⟩,⟨Z2251,Z6717,Z2251,Z2251⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7368 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z691,Z4887,Z691,Z691⟩,⟨Z1659,Z5796,Z1659,Z1659⟩,⟨Z2454,Z6889,Z2454,Z2454⟩,⟨Z3472,(R (R Z7639 u88 88) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3716,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z943,Z5287,Z943,Z943⟩,⟨(R (R Z1868 u108 108) u116 116),Z6074,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2757,(R (R Z7032 u108 108) u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z431 65),(R Z4037 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1167 71),(R Z5461 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),(R Z6480 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7178 u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z563,(R Z4796 u120 120),Z563,Z563⟩,⟨Z1410,(R Z5699 u120 120),Z1410,Z1410⟩,⟨Z2267,Z6758,Z2267,Z2267⟩,⟨Z3326,(R Z7436 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z719 7),Z4933,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,Z5821,Z1723,Z1723⟩,⟨(R u121 Z2541 121),(R Z6913 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3527,(R (R Z7744 u92 92) u108 108),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3545,(R Z7753 u92 92),(R u1 Z7 1)⟩,⟨Z758,Z4944,Z758,Z758⟩,⟨Z1734,(R Z5832 u120 120),Z1734,Z1734⟩,⟨(R u121 Z2550 121),Z6920,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3729,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z950 84),(R Z5297 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1879,(R Z6094 u116 116),Z1879,Z1879⟩,⟨Z2767,Z7046,Z2767,Z2767⟩⟩,⟨⟨Z456,(R Z4243 u120 120),Z456,Z456⟩,⟨(R u71 Z1175 71),Z5475,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R (R Z6496 u88 88) u92 92),Z2136,Z2136⟩,⟨(R u57 Z3029 57),Z7188,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z570,Z4809,Z570,Z570⟩,⟨Z1447,(R Z5704 u127 127),Z1447,Z1447⟩,⟨Z2313,(R Z6768 u88 88),Z2313,Z2313⟩,⟨Z3351,(R Z7446 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,(R (R Z7828 u108 108) u116 116),(R u65 Z31 65)⟩,⟨(R Z806 u79 79),Z5013,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1756,(R Z5854 u120 120),Z1756,Z1756⟩,⟨Z2611,(R Z6942 u108 108),Z2611,Z2611⟩⟩,⟨⟨Z293,Z3778,Z293,Z293⟩,⟨Z1044,(R Z5326 u127 127),Z1044,Z1044⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6196 u92 92),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2836,Z7074,Z2836,Z2836⟩⟩,⟨⟨Z484,Z4633,Z484,Z484⟩,⟨(R u121 Z1270 121),(R (R Z5507 u120 120) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,(R (R Z6564 u92 92) u116 116),Z2196,Z2196⟩,⟨(R u64 Z3089 64),(R Z7281 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z620,(R Z4846 u120 120),Z620,Z620⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5752 u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u126 Z2380 126),(R Z6804 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,(R Z7510 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,(R Z5048 u120 120),Z864,Z864⟩,⟨Z1791,(R (R Z5870 u120 120) u127 127),Z1791,Z1791⟩,⟨Z2658,(R Z6972 u92 92),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z328 71),Z3821,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1079,Z5383,Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R Z6288 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z2896 64),(R Z7114 u108 108),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z519,(R (R Z4727 u120 120) u127 127),Z519,Z519⟩,⟨Z1322,(R Z5583 u127 127),Z1322,Z1322⟩,⟨(R Z2239 u108 108),(R Z6668 u116 116),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u126 Z3206 126),Z7336,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z663,Z4872,Z663,Z663⟩,⟨(R u96 Z1580 96),(R Z5778 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2417,(R Z6865 u108 108),Z2417,Z2417⟩,⟨Z3445,(R Z7591 u92 92),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3671,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),Z5231,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1828,Z6030,Z1828,Z1828⟩,⟨Z2680,(R (R Z6999 u92 92) u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z389 1),Z3862,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,(R Z5414 u127 127),Z1129,Z1129⟩,⟨(R u57 Z2086 57),(R Z6412 u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),Z7152,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z552,Z4768,Z552,Z552⟩,⟨Z1385,(R Z5679 u127 127),Z1385,Z1385⟩,⟨Z2256,Z6732,Z2256,Z2256⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7404,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z699,(R Z4893 u127 127),Z699,Z699⟩,⟨(R u65 Z1692 65),(R Z5804 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6894,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3498,(R Z7651 u92 92),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R (R (R Z7764 u92 92) u108 108) u116 116),(R u1 Z13 1)⟩,⟨(R Z782 u32 32),Z4957,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1740,(R Z5837 u127 127),Z1740,Z1740⟩,⟨Z2563,Z6925,Z2563,Z2563⟩⟩,⟨⟨Z265,Z3735,Z265,Z265⟩,⟨(R u84 Z999 84),(R Z5304 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1897,(R Z6132 u92 92),Z1897,Z1897⟩,⟨(R u126 Z2803 126),Z7055,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z464,(R Z4251 u127 127),Z464,Z464⟩,⟨(R (R Z1204 u20 20) u32 32),Z5486,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6520 u88 88) u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),(R Z7200 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z583,Z4814,Z583,Z583⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5714 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6775 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,(R Z7466 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z35,Z35⟩,⟨(R u1 Z823 1),(R Z5020 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,Z5858,Z1760,Z1760⟩,⟨Z2620,Z6947,Z2620,Z2620⟩⟩,⟨⟨(R Z297 u69 69),Z3784,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1058,Z5356,Z1058,Z1058⟩,⟨(R u104 Z1951 104),(R Z6220 u108 108),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2849,Z7081,Z2849,Z2849⟩⟩,⟨⟨Z488,Z4687,Z488,Z488⟩,⟨(R u121 Z1277 121),Z5540,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,(R Z6616 u108 108),Z2212,Z2212⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7296 u88 88),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z632,Z4857,Z632,Z632⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5758 u120 120),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u126 Z2388 126),(R Z6818 u88 88),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3417,(R (R Z7520 u88 88) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z882,(R Z5054 u120 120),Z882,Z882⟩,⟨Z1805,Z5968,Z1805,Z1805⟩,⟨(R Z2662 u116 116),Z6981,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3825,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5393,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6328,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R Z7122 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z535,Z4734,Z535,Z535⟩,⟨(R Z1340 u92 92),(R Z5660 u120 120),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2244,(R (R Z6696 u108 108) u116 116),Z2244,Z2244⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z7349 u88 88) u108 108),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z679,Z4876,Z679,Z679⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5785 u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2427,(R Z6878 u108 108),Z2427,Z2427⟩,⟨Z3454,(R Z7596 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3677,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z909,Z5256,Z909,Z909⟩,⟨Z1838,Z6044,Z1838,Z1838⟩,⟨Z2719,Z7015,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z418 65),Z3875,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),Z5424,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2099 57),Z6440,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2961 121),(R Z7167 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z556,Z4782,Z556,Z556⟩,⟨(R Z1389 u92 92),(R Z5692 u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2260,(R Z6744 u108 108),Z2260,Z2260⟩,⟨Z3319,(R Z7412 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z703,Z4899,Z703,Z703⟩,⟨(R u65 Z1700 65),Z5809,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2515 57),(R Z6899 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3505,(R (R Z7690 u88 88) u92 92),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R (R Z7768 u92 92) u116 116),(R u1 Z17 1)⟩,⟨(R u96 Z796 96),Z4969,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1746,(R Z5842 u127 127),Z1746,Z1746⟩,⟨(R (R Z2585 u54 54) u58 58),Z6932,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z270,Z3750,Z270,Z270⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5308,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1914,(R Z6162 u116 116),Z1914,Z1914⟩,⟨(R u126 Z2816 126),Z7061,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z472,Z4415,Z472,Z472⟩,⟨Z1235,Z5497,Z1235,Z1235⟩,⟨Z2180,(R Z6542 u92 92),Z2180,Z2180⟩,⟨(R u121 Z3048 121),(R Z7217 u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4824,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1481,Z5738,Z1481,Z1481⟩,⟨Z2332,(R Z6789 u108 108),Z2332,Z2332⟩,⟨Z3375,Z7473,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3606,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R Z5028 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,(R Z5862 u127 127),Z1764,Z1764⟩,⟨Z2631,Z6953,Z2631,Z2631⟩⟩,⟨⟨(R u7 Z305 7),Z3799,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1070 u69 69),(R Z5370 u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1955,Z6236,Z1955,Z1955⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),(R Z7091 u108 108),(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z492,(R Z4709 u120 120),Z492,Z492⟩,⟨Z1288,(R Z5550 u127 127),Z1288,Z1288⟩,⟨Z2230,Z6626,Z2230,Z2230⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7303 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4862,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u126 Z1545 126),Z5766,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2394 126),(R Z6832 u88 88),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3425,(R Z7550 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z891 84),(R Z5205 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1816 u103 103),Z5998,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2667,(R Z6986 u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z342 7),Z3837,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1119,(R Z5402 u127 127),Z1119,Z1119⟩,⟨(R u104 Z2071 104),Z6380,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2949 121),(R Z7129 u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4741,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1349,Z5668,Z1349,Z1349⟩,⟨Z2248,Z6708,Z2248,Z2248⟩,⟨(R u64 Z3221 64),(R (R Z7360 u92 92) u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z686,(R Z4882 u127 127),Z686,Z686⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),Z5790,(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6886,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3469,(R (R Z7628 u108 108) u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3712,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z938 u20 20),Z5280,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1848,(R Z6058 u88 88),Z1848,Z1848⟩,⟨(R (R Z2743 u54 54) u61 61),Z7021,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z4002,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1146 7),(R Z5430 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z6464,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7175,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z560,Z4789,Z560,Z560⟩,⟨Z1397,Z5696,Z1397,Z1397⟩,⟨Z2264,(R Z6753 u88 88),Z2264,Z2264⟩,⟨Z3323,(R Z7423 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z713 7),Z4921,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,(R Z5816 u127 127),Z1706,Z1706⟩,⟨Z2530,Z6905,Z2530,Z2530⟩,⟨Z3521,(R (R (R Z7728 u88 88) u108 108) u116 116),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R (R Z7813 u108 108) u116 116),(R u65 Z23 65)⟩,⟨(R u96 Z801 96),(R Z4999 u120 120),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1752,(R Z5850 u120 120),Z1752,Z1752⟩,⟨Z2605,(R Z6936 u92 92),Z2605,Z2605⟩⟩,⟨⟨Z288,Z3763,Z288,Z288⟩,⟨Z1024,(R Z5312 u127 127),Z1024,Z1024⟩,⟨(R Z1922 u69 69),Z6172,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2826,Z7068,Z2826,Z2826⟩⟩,⟨⟨Z479,(R Z4551 u127 127),Z479,Z479⟩,⟨(R u57 Z1245 57),(R Z5503 u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2187,(R (R Z6554 u92 92) u108 108),Z2187,Z2187⟩,⟨(R Z3069 u127 127),(R (R Z7244 u88 88) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z602,Z4840,Z602,Z602⟩,⟨Z1495,Z5745,Z1495,Z1495⟩,⟨Z2344,(R Z6795 u88 88),Z2344,Z2344⟩,⟨Z3384,(R Z7491 u92 92),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3611,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R Z5044 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1787,(R Z5866 u120 120),Z1787,Z1787⟩,⟨Z2652,Z6959,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z316 7),Z3806,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1074 u69 69),(R Z5379 u120 120),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u104 Z1965 104),(R Z6256 u92 92),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),(R Z7105 u116 116),(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z514,(R Z4722 u120 120),Z514,Z514⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5571 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2235,Z6644,Z2235,Z2235⟩,⟨(R u126 Z3198 126),(R Z7316 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z652,(R Z4867 u127 127),Z652,Z652⟩,⟨Z1569,(R Z5773 u127 127),Z1569,Z1569⟩,⟨Z2407,(R (R Z6846 u92 92) u116 116),Z2407,Z2407⟩,⟨Z3433,(R Z7587 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,Z5220,Z899,Z899⟩,⟨Z1821,Z6020,Z1821,Z1821⟩,⟨Z2672,(R Z6993 u92 92),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z365 71),Z3854,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1125 u88 88),(R Z5407 u127 127),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R (R u104 (R Z2079 u103 103) 104) u120 120),Z6400,(R (R u104 (R Z2079 u103 103) 104) u120 120),(R (R u104 (R Z2079 u103 103) 104) u120 120)⟩,⟨(R u121 Z2953 121),(R Z7136 u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z548,Z4747,Z548,Z548⟩,⟨Z1378,Z5673,Z1378,Z1378⟩,⟨Z2252,Z6719,Z2252,Z2252⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R Z7393 u108 108) u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z692,(R Z4888 u127 127),Z692,Z692⟩,⟨(R u1 Z1663 1),Z5798,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,(R Z6890 u88 88),Z2461,Z2461⟩,⟨Z3473,(R (R Z7641 u88 88) u116 116),Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z189,Z3719,Z189,Z189⟩,⟨(R u84 Z944 84),Z5288,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1871,Z6076,Z1871,Z1871⟩,⟨Z2758,(R Z7033 u108 108),Z2758,Z2758⟩⟩,⟨⟨Z436,(R Z4038 u120 120),Z436,Z436⟩,⟨(R u71 Z1169 71),Z5462,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),Z6484,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3019 57),Z7182,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z564,Z4797,Z564,Z564⟩,⟨(R (R Z1415 u20 20) u32 32),Z5700,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2268,(R Z6760 u108 108),Z2268,Z2268⟩,⟨Z3327,(R Z7437 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z720 7),(R Z4934 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,Z5826,Z1724,Z1724⟩,⟨(R u121 Z2542 121),(R Z6915 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3530,(R (R Z7746 u92 92) u116 116),Z3530,Z3530⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33959 ok33959)
