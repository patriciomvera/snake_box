import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s39903 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 100059182235659) (lf 15973810286) (lf 548871)) (node (lf 88859811120685952352403462) (lf 1035947767908483100) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123709085573325) (lf 9150566961834990714964) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007715) (lf 6125039689778361270292) (lf 1007715) (lf 1007715))) (node (node (lf 1663115) (lf 136348502523976) (lf 1663115) (lf 1663115)) (node (lf 1466517) (lf 8265105215404137693238) (lf 1466517) (lf 1466517)) (node (lf 122610245066955) (lf 9150666047623862812768) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 828750302701420570) (lf 3211529) (lf 3211529))) (node (node (lf 14295408787) (lf 8043600154838469885976) (lf 14295408787) (lf 14295408787)) (node (lf 13624713411) (lf 1080981565829988410) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 7305586267904576503816) (lf 7181492323) (lf 7181492323)) (node (lf 3473729) (lf 855780697230000164) (lf 3473729) (lf 3473729))) (node (node (lf 10478164980977407000588) (lf 9150638986443679940632) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 129206509478091) (lf 1026943867054456904) (lf 129206509478091) (lf 129206509478091)) (node (lf 13355992209000575352874) (lf 6125012663782550487052) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3309935) (lf 936856486444400708) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597603) (lf 131950724382748) (lf 1597603) (lf 1597603)) (node (lf 58827831861283) (lf 1144040757645852700) (lf 58827831861283) (lf 58827831861283)) (node (lf 5839151123) (lf 9371981933915436531796) (lf 5839151123) (lf 5839151123)) (node (lf 8121147447) (lf 11812372500) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 1008923973335646294) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 9150593966940080570422) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820749) (lf 720652914447876108) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 7305766421785276301338) (lf 3277079) (lf 3277079))) (node (node (lf 6715326495144419672198) (lf 1053925882802421784) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97926090784102505085681668) (lf 1053967664244621370) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603345245797105700) (lf 1044926382142177288) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3391821) (lf 93469628776486) (lf 3391821) (lf 3391821))) (node (node (lf 12819095707) (lf 1144014369366392860) (lf 12819095707) (lf 12819095707)) (node (lf 42336231399437) (lf 1117021358502264904) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 7674566187574735667212) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424633) (lf 891820490707484740) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074117765) (lf 1144014370239397942) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 1080963973643714614) (lf 7449468971) (lf 7449468971)) (node (lf 12544308434414017740820) (lf 9371972927815693402198) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1040507) (lf 114359142055956) (lf 1040507) (lf 1040507))) (node (node (lf 10805715085) (lf 1035953265466703883) (lf 10805715085) (lf 10805715085)) (node (lf 34638576115755) (lf 9372062982216054931510) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025162911) (lf 855774097408770084) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211553) (lf 828755800662294560) (lf 3211553) (lf 3211553))) (node (node (lf 101715094462601) (lf 9150503878454858579992) (lf 101715094462601) (lf 101715094462601)) (node (lf 47833655337027) (lf 981896874993221704) (lf 47833655337027) (lf 47833655337027)) (node (lf 13208400242012121219110) (lf 104462731952136) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473751) (lf 114360350015526) (lf 3473751) (lf 3473751))) (node (node (lf 123705863954585) (lf 119852807815196) (lf 123705863954585) (lf 123705863954585)) (node (lf 114362968211596) (lf 8265123241897275113548) (lf 114362968211596) (lf 114362968211596)) (node (lf 131407411994799) (lf 882806691430170636) (lf 131407411994799) (lf 131407411994799)) (node (lf 3408255) (lf 127558248497246) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4899086345) (lf 136348770959418) (lf 4899086345) (lf 4899086345)) (node (lf 131953275027600) (lf 8043699250522946633782) (lf 131953275027600) (lf 131953275027600)) (node (lf 118211661586583) (lf 9371972930014716657754) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114579134) (lf 792727002972241942) (lf 17114579134) (lf 17114579134))) (node (node (lf 12013707411) (lf 83567715778584) (lf 12013707411) (lf 12013707411)) (node (lf 140200551833775) (lf 1053954470104891450) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690051105) (lf 15570763893) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522861) (lf 8191210140623480274976) (lf 3522861) (lf 3522861))) (node (node (lf 120407194820755) (lf 8412697165899917639704) (lf 120407194820755) (lf 120407194820755)) (node (lf 44535120453701) (lf 1144030862041055304) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071984270166769830) (lf 6272559594774731063308) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3424613) (lf 104465954111550) (lf 3424613) (lf 3424613))) (node (node (lf 15235080355) (lf 1117004865827602460) (lf 15235080355) (lf 15235080355)) (node (lf 14966972615) (lf 8634112166567665778764) (lf 14966972615) (lf 14966972615)) (node (lf 132507192074449) (lf 15570403340) (lf 132507192074449) (lf 132507192074449)) (node (lf 918817896196046872) (lf 114362363281476) (lf 918817896196046872) (lf 918817896196046872))))) (node (node (node (node (lf 1138821) (lf 4832067591) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 1144034160575987740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709085556881) (lf 8634085149367948017748) (lf 123709085556881) (lf 123709085556881)) (node (lf 679987) (lf 7010483405318030360596) (lf 679987) (lf 679987))) (node (node (lf 79174300680324) (lf 981896878281670732) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416491669) (lf 8855401025763917086774) (lf 12416491669) (lf 12416491669)) (node (lf 122060489244874) (lf 9150639028225121796196) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244301) (lf 7674566195271317061658) (lf 3244301) (lf 3244301))) (node (node (lf 14295408773) (lf 8633895965198249279512) (lf 14295408773) (lf 14295408773)) (node (lf 14161600707) (lf 1026940568519524410) (lf 14161600707) (lf 14161600707)) (node (lf 15772459235) (lf 84671522357256) (lf 15772459235) (lf 15772459235)) (node (lf 3178821) (lf 855785095276511268) (lf 3178821) (lf 3178821))) (node (node (lf 4228128799) (lf 100059450884124) (lf 4228128799) (lf 4228128799)) (node (lf 129206509461699) (lf 1117015860944044104) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411765419) (lf 7231817308207136849932) (lf 131407411765419) (lf 131407411765419)) (node (lf 3441009) (lf 127556637818950) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1409359877) (lf 100064886734902) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981793255562) (lf 1117024657037197340) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916691) (lf 9150666041026793046100) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 12349243412) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433759) (lf 1144031961552699403) (lf 1433759) (lf 1433759)) (node (lf 100617327796375) (lf 8855464076158700388406) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 96766419492876) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 107762474844186) (lf 3522841) (lf 3522841))) (node (node (lf 7896026205551422750854) (lf 918817891968155672) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125908377182403) (lf 1053968763756265530) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425509) (lf 855780695350951944) (lf 128108474425509) (lf 128108474425509)) (node (lf 3539277) (lf 909823892892762150) (lf 3539277) (lf 3539277))) (node (node (lf 14966841503) (lf 117653516009500) (lf 14966841503) (lf 14966841503)) (node (lf 12249052440094493458500) (lf 1144050653250650184) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 110621361574202983892762670) (lf 7453232280287582666764) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3539321) (lf 999906881764573252) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221798021) (lf 9328721978) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 954863182198407222) (lf 11879702695) (lf 11879702695)) (node (lf 14295908548) (lf 8855491115348650704982) (lf 14295908548) (lf 14295908548)) (node (lf 1007709) (lf 6051225692985136201750) (lf 1007709) (lf 1007709))) (node (node (lf 11879456905) (lf 1080990363466727526) (lf 11879456905) (lf 11879456905)) (node (lf 11585104751532957909018) (lf 119852807815226) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699612367) (lf 12349472891) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408169) (lf 909823892490108960) (lf 3408169) (lf 3408169))) (node (node (lf 6789122479188201341064) (lf 8412670144302153367576) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 56630687883331) (lf 1053954470104891464) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608643271) (lf 107761266884616) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440987) (lf 101166882308138) (lf 3440987) (lf 3440987))) (node (node (lf 123156108132504) (lf 128649974579228) (lf 123156108132504) (lf 123156108132504)) (node (lf 7449747535) (lf 8855419052257054507084) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452463) (lf 127555697999884) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539327) (lf 8191246185913173721150) (lf 3539327) (lf 3539327)))) (node (node (node (lf 684626317392527492) (lf 112159514787912) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3959873587) (lf 9150503894947532996662) (lf 3959873587) (lf 3959873587)) (node (lf 118211594469526) (lf 9371981937213971415130) (lf 118211594469526) (lf 118211594469526)) (node (lf 3195139) (lf 855785094336987158) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 981868287690506264) (lf 14161207443) (lf 14161207443)) (node (lf 139650796011678) (lf 963886874261880890) (lf 139650796011678) (lf 139650796011678)) (node (lf 1585320401457348640) (lf 5460866824533992112136) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522871) (lf 108862389141536) (lf 3522871) (lf 3522871))) (node (node (lf 119857170497674) (lf 8486511163792654336024) (lf 119857170497674) (lf 119857170497674)) (node (lf 1477224663142154308) (lf 1035945568885194824) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 136905372803303) (lf 7305577262904345001996) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359079) (lf 114361558761552) (lf 3359079) (lf 3359079))) (node (node (lf 1351717) (lf 1008922871206674460) (lf 1351717) (lf 1351717)) (node (lf 62128917192783) (lf 9150666036628746534988) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124957392) (lf 82473304375316) (lf 132507124957392) (lf 132507124957392)) (node (lf 1008889888475185176) (lf 130855037943876) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 1204359) (lf 112159514787868) (lf 1204359) (lf 1204359)) (node (lf 2617548809) (lf 1080987063388209180) (lf 2617548809) (lf 2617548809)) (node (lf 1008921229322190992) (lf 8486529211176512684116) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1728691) (lf 87970862596116) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 1144026464867303500) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 8412697182392592056374) (lf 34638307581975) (lf 34638307581975)) (node (lf 999919527894007962) (lf 9150666050922397696102) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260687) (lf 101166882177050) (lf 3260687) (lf 3260687))) (node (node (lf 84022336846697872777953286) (lf 83567716024344) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1613893) (lf 1117012562409111610) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 7010483398720960593928) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 7231979450987862016036) (lf 3293511) (lf 3293511))) (node (node (lf 4228112407) (lf 963870381587218460) (lf 4228112407) (lf 4228112407)) (node (lf 8634004080183119200394) (lf 1080989262411497544) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207784521898) (lf 8191048000041778364428) (lf 129207784521898) (lf 129207784521898)) (node (lf 3539313) (lf 1900720) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4630618117) (lf 1008906381149601846) (lf 4630618117) (lf 4630618117)) (node (lf 164929563033612) (lf 918834384642457654) (lf 164929563033612) (lf 164929563033612)) (node (lf 14698569923) (lf 8412697199984778100822) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161204) (lf 104463537258516) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187857) (lf 1053962168632688730) (lf 1187857) (lf 1187857)) (node (lf 828762948696850582) (lf 8855473083357955145782) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 69825498701855) (lf 101165137043478) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293467) (lf 90170691190816) (lf 3293467) (lf 3293467))) (node (node (lf 18143619768329) (lf 1008889885857742872) (lf 18143619768329) (lf 18143619768329)) (node (lf 125908377182341) (lf 1080992560946430010) (lf 125908377182341) (lf 125908377182341)) (node (lf 127558718603428) (lf 11812274184) (lf 127558718603428) (lf 127558718603428)) (node (lf 3391829) (lf 909828290939273254) (lf 3391829) (lf 3391829))) (node (node (lf 6509830175) (lf 126450682773532) (lf 6509830175) (lf 6509830175)) (node (lf 114912724082885) (lf 8486457149184428113996) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090799) (lf 7453250294686092181516) (lf 132507192090799) (lf 132507192090799)) (node (lf 3391869) (lf 13289062470) (lf 3391869) (lf 3391869)))) (node (node (node (lf 188423) (lf 125351036928011) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 1026920777310076982) (lf 12819226795) (lf 12819226795)) (node (lf 14295793812) (lf 9372062999808240975958) (lf 14295793812) (lf 14295793812)) (node (lf 69826438225983) (lf 828750302432985110) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14027202705) (lf 1117021359777448042) (lf 14027202705) (lf 14027202705)) (node (lf 4228341815) (lf 128649974579258) (lf 4228341815) (lf 4228341815)) (node (lf 9371954918371161194702) (lf 1441909) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3162411) (lf 855785095008075808) (lf 3162411) (lf 3162411))) (node (node (lf 828750302635278472) (lf 9150539907251877609496) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 118211393151171) (lf 963886874261880904) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608413863) (lf 114358336749576) (lf 128108608413863) (lf 128108608413863)) (node (lf 3318163) (lf 909828291207708714) (lf 3318163) (lf 3318163))) (node (node (lf 2617548835) (lf 954875276826345500) (lf 2617548835) (lf 2617548835)) (node (lf 7449862223) (lf 8486511192379956658252) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762097385646) (lf 8191210129628363997196) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 819738704125280280) (lf 8191291221909447508030) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 1138699) (lf 117656804573256) (lf 1138699) (lf 1138699)) (node (lf 1466531) (lf 8265096208204882935862) (lf 1466531) (lf 1466531)) (node (lf 52233044189211) (lf 9150666044325327929434) (lf 52233044189211) (lf 52233044189211)) (node (lf 3318163) (lf 7674728322658879438870) (lf 3318163) (lf 3318163))) (node (node (lf 1220629) (lf 1053925882802176024) (lf 1220629) (lf 1220629)) (node (lf 21475344416) (lf 1035944469373550650) (lf 21475344416) (lf 21475344416)) (node (lf 15101313232) (lf 5682263782215928414216) (lf 15101313232) (lf 15101313232)) (node (lf 3473723) (lf 114359947362336) (lf 3473723) (lf 3473723))) (node (node (lf 51129505521691) (lf 9371954879332323426328) (lf 51129505521691) (lf 51129505521691)) (node (lf 1663051) (lf 1144031961552699464) (lf 1663051) (lf 1663051)) (node (lf 131957033582820) (lf 5682272791614206427148) (lf 131957033582820) (lf 131957033582820)) (node (lf 3539303) (lf 882809992380973118) (lf 3539303) (lf 3539303))) (node (node (lf 15369281699) (lf 1080980466318344220) (lf 15369281699) (lf 15369281699)) (node (lf 62127843418129) (lf 8634040113371674230868) (lf 62127843418129) (lf 62127843418129)) (node (lf 974965) (lf 6272586620770541846548) (lf 974965) (lf 974965)) (node (lf 1035911486239457304) (lf 1044949476047454278) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 1335435) (lf 123154631229468) (lf 1335435) (lf 1335435)) (node (lf 19864518664) (lf 1117018059967332380) (lf 19864518664) (lf 19864518664)) (node (lf 1728595) (lf 9371972926716181774420) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 1044926382947483668) (lf 958549) (lf 958549))) (node (node (lf 1433745) (lf 1008922874092453972) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503480342) (lf 9371927874227233570870) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241869853) (lf 9372063014101892137072) (lf 6241869853) (lf 6241869853)) (node (lf 3277077) (lf 855785094605422618) (lf 3277077) (lf 3277077))) (node (node (lf 100615985504407) (lf 981868287690752024) (lf 100615985504407) (lf 100615985504407)) (node (lf 55531042054213) (lf 1053965465221333050) (lf 55531042054213) (lf 55531042054213)) (node (lf 8634112179769926238370) (lf 1044925282630533128) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490121) (lf 122056797306916) (lf 3490121) (lf 3490121))) (node (node (lf 10805829783) (lf 1035927976698888220) (lf 10805829783) (lf 10805829783)) (node (lf 1679437) (lf 1080990361923141704) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 828750301761896460) (lf 69826572574827) (lf 69826572574827)) (node (lf 3539315) (lf 891817192172601406) (lf 3539315) (lf 3539315)))) (node (node (node (lf 10000343173) (lf 1053942377691824182) (lf 10000343173) (lf 10000343173)) (node (lf 20132954124) (lf 1008906378532044854) (lf 20132954124) (lf 20132954124)) (node (lf 51132995625029) (lf 9150566962934502342742) (lf 51132995625029) (lf 51132995625029)) (node (lf 2040040) (lf 7674728321559367811092) (lf 2040040) (lf 2040040))) (node (node (lf 2214731785) (lf 1144034161448697946) (lf 2214731785) (lf 2214731785)) (node (lf 16711622839) (lf 9150639002936354357302) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862875) (lf 101165808132128) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473693) (lf 7010510433512864399392) (lf 3473693) (lf 3473693))) (node (node (lf 84122774184073) (lf 1080947480969412632) (lf 84122774184073) (lf 84122774184073)) (node (lf 1026937276495052932) (lf 1144046255204073530) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 891813890416492552) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 104464745218086) (lf 3539285) (lf 3539285))) (node (node (lf 6509830173) (lf 139646432919580) (lf 6509830173) (lf 6509830173)) (node (lf 114362968260804) (lf 9371900864724097204300) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203907735759) (lf 11812306956) (lf 140203907735759) (lf 140203907735759)) (node (lf 3506557) (lf 13960151120) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1237127) (lf 131950455947322) (lf 1237127) (lf 1237127)) (node (lf 16040583343) (lf 1116992771199664182) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672278) (lf 9150593986731289870426) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14093884496544365527102) (lf 792723704437309462) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1812127763) (lf 1144050653250650123) (lf 1812127763) (lf 1812127763)) (node (lf 8523341879) (lf 954875276826345530) (lf 8523341879) (lf 8523341879)) (node (lf 9371954918370892693662) (lf 104465953628222) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3391789) (lf 7231979448788838760480) (lf 3391789) (lf 3391789))) (node (node (lf 50031738740763) (lf 8412679151501408124952) (lf 50031738740763) (lf 50031738740763)) (node (lf 1035941177349128326) (lf 1035944469373550664) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143297191) (lf 130851011411976) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 7231979454286396899370) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 1026932871938015260) (lf 12013838499) (lf 12013838499)) (node (lf 16040730831) (lf 9371954907919625748556) (lf 16040730831) (lf 16040730831)) (node (lf 24696987758) (lf 108861046964236) (lf 24696987758) (lf 24696987758)) (node (lf 83566776221707) (lf 108864805060676) (lf 83566776221707) (lf 83566776221707)))) (node (node (node (lf 614411) (lf 126452897726536) (lf 614411) (lf 614411)) (node (lf 1515699) (lf 8855392018564662329398) (lf 1515699) (lf 1515699)) (node (lf 104576584825608357357961242) (lf 9371972933313251541088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 15570485270) (lf 3514795) (lf 3514795))) (node (node (lf 10182981044251920580612) (lf 819738698957897752) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5033730115) (lf 1144030862041055290) (lf 5033730115) (lf 5033730115)) (node (lf 15101198496) (lf 81372987424776) (lf 15101198496) (lf 15101198496)) (node (lf 3350935) (lf 15570567200) (lf 3350935) (lf 3350935))) (node (node (lf 51129505521677) (lf 9371972893730832941080) (lf 51129505521677) (lf 51129505521677)) (node (lf 99740291179273090748661770) (lf 1053962166686400584) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 7453160222693544607756) (lf 1925227) (lf 1925227)) (node (lf 3457387) (lf 999903582692819006) (lf 3457387) (lf 3457387))) (node (node (lf 6912532515) (lf 1117010363385823260) (lf 6912532515) (lf 6912532515)) (node (lf 62128917192721) (lf 8265123246295321624660) (lf 62128917192721) (lf 62128917192721)) (node (lf 1007735) (lf 7305604288900155785236) (lf 1007735) (lf 1007735)) (node (lf 1116976279532273688) (lf 122059750096976) (lf 1116976279532273688) (lf 1116976279532273688)))))) (node (node (node (node (node (lf 548899) (lf 100064886702108) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 1053962166686400540) (lf 127005875298467) (lf 127005875298467)) (node (lf 132505178595533) (lf 9371927890719907987540) (lf 132505178595533) (lf 132505178595533)) (node (lf 1007699) (lf 6272613642368306118676) (lf 1007699) (lf 1007699))) (node (node (lf 1155085) (lf 136348770959432) (lf 1155085) (lf 1155085)) (node (lf 12013838485) (lf 8412679167994082541622) (lf 12013838485) (lf 12013838485)) (node (lf 122610245066907) (lf 9372063005305799114848) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 7010483408616565243930) (lf 3227913) (lf 3227913))) (node (node (lf 10268876933) (lf 8264961083723387158552) (lf 10268876933) (lf 10268876933)) (node (lf 14161584323) (lf 1117010363385823290) (lf 14161584323) (lf 14161584323)) (node (lf 6913024067) (lf 82472499068936) (lf 6913024067) (lf 6913024067)) (node (lf 3506497) (lf 891809494249029668) (lf 3506497) (lf 3506497))) (node (node (lf 10478164982626875768844) (lf 9150666008041444212760) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 120410282221763) (lf 1035951066443415624) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355992207350703931434) (lf 6272586616372495335436) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3342703) (lf 13154779204) (lf 3342703) (lf 3342703)))) (node (node (node (lf 7158066364012550996100) (lf 136347495137287) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 1080992560946429980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 8855491114249139077204) (lf 14430150867) (lf 14430150867)) (node (lf 8523800679) (lf 127555161194516) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302663) (lf 1035945568885194763) (lf 1302663) (lf 1302663)) (node (lf 101717107859607) (lf 9371954895824997842998) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 738667312957390860) (lf 6241820701) (lf 6241820701)) (node (lf 3293463) (lf 104463939911706) (lf 3293463) (lf 3293463))) (node (node (lf 7895918115861830975622) (lf 1080947480969297944) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97926681079912863791333380) (lf 1080989262411497530) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604253569890156580) (lf 93467615510536) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440973) (lf 1044928583178731558) (lf 3440973) (lf 3440973))) (node (node (lf 14966579355) (lf 4832313372) (lf 14966579355) (lf 14966579355)) (node (lf 51132458688525) (lf 1144042956669141064) (lf 51132458688525) (lf 51132458688525)) (node (lf 61030076833871) (lf 87970325725196) (lf 61030076833871) (lf 61030076833871)) (node (lf 3449251) (lf 909834889216999492) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 4832313351) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 1116992771199549494) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726246480931749908) (lf 8855473100950141190230) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007723) (lf 122055723565076) (lf 1007723) (lf 1007723))) (node (node (lf 11879456909) (lf 1117018061242564708) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 112155286896698) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862863) (lf 127554355683364) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244321) (lf 93469226123296) (lf 3244321) (lf 3244321))) (node (node (lf 88520954912905) (lf 9371864807339775852568) (lf 88520954912905) (lf 88520954912905)) (node (lf 56629748359235) (lf 1008918473160097864) (lf 56629748359235) (lf 56629748359235)) (node (lf 13208400238163494748198) (lf 8191210127429340741640) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490135) (lf 122056931524646) (lf 3490135) (lf 3490135))) (node (node (lf 123705863905425) (lf 123151745351708) (lf 123705863905425) (lf 123705863905425)) (node (lf 5436465227) (lf 8412697194487219961932) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485263) (lf 909828289194442764) (lf 140203773485263) (lf 140203773485263)) (node (lf 3441023) (lf 107764890763326) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4899151881) (lf 139647305891898) (lf 4899151881) (lf 4899151881)) (node (lf 131953275027600) (lf 8265060179407863906358) (lf 131953275027600) (lf 131953275027600)) (node (lf 122609976533143) (lf 8634112174264247173210) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203706269886) (lf 93468555034646) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14161191059) (lf 918817891967795224) (lf 14161191059) (lf 14161191059)) (node (lf 140200551833759) (lf 1080976068271767610) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332689952801) (lf 15570763899) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359031) (lf 1044939577892519968) (lf 3359031) (lf 3359031))) (node (node (lf 86871821664394) (lf 9150566928849641881624) (lf 86871821664394) (lf 86871821664394)) (node (lf 40136939708425) (lf 981902372551442504) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071983720075411622) (lf 828743704692031500) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457381) (lf 107764488994884) (lf 3457381) (lf 3457381))) (node (node (lf 12013887651) (lf 1144026463994478620) (lf 12013887651) (lf 12013887651)) (node (lf 16040714439) (lf 9150621000632472748108) (lf 16040714439) (lf 16040714439)) (node (lf 132507192074417) (lf 5682272796012252938260) (lf 132507192074417) (lf 132507192074417)) (node (lf 954846693215076376) (lf 1044949475913236548) (lf 954846693215076376) (lf 954846693215076376))))) (node (node (node (node (lf 1204357) (lf 9060286492) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 1026943867054456860) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 132505178579089) (lf 8855446078252865290324) (lf 132505178579089) (lf 132505178579089)) (node (lf 111830139851395718072385586) (lf 7231844334202947633172) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 918813498284261508) (lf 1008918476045942860) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1351829) (lf 9150548930943806783542) (lf 1351829) (lf 1351829)) (node (lf 122060489244826) (lf 9150666049822886068324) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162383) (lf 87971265249306) (lf 3162383) (lf 3162383))) (node (node (lf 954846693886673028) (lf 8855256894083166552088) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 15235342531) (lf 1035947767908483130) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 1044919785072312328) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 936849888569327652) (lf 3195205) (lf 3195205))) (node (node (lf 6375612447) (lf 100060390408220) (lf 6375612447) (lf 6375612447)) (node (lf 129207314800843) (lf 1144037459110920264) (lf 129207314800843) (lf 129207314800843)) (node (lf 130857656139978) (lf 7305604284502109274124) (lf 130857656139978) (lf 130857656139978)) (node (lf 3457393) (lf 13960085584) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630585349) (lf 100064618414134) (lf 4630585349) (lf 4630585349)) (node (lf 128654538793098) (lf 1144046255204073500) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698602707) (lf 9372026969911710318676) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 127555698065428) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695903) (lf 1008926172627337306) (lf 1695903) (lf 1695903)) (node (lf 105015642742935) (lf 9150611981338590085174) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 855760902866583564) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 1044942876024799258) (lf 3162395) (lf 3162395))) (node (node (lf 1253401) (lf 954846689523990552) (lf 1253401) (lf 1253401)) (node (lf 125908377247941) (lf 1080990361923141690) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 882802293115224072) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178833) (lf 11812519974) (lf 3178833) (lf 3178833))) (node (node (lf 8191210140627843104918) (lf 119852807700508) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12249052440094493458444) (lf 8043735291414593568844) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507192090855) (lf 91268860657676) (lf 132507192090855) (lf 132507192090855)) (node (lf 3187075) (lf 127556503666756) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 119855827861562) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819243183) (lf 963870381587365942) (lf 12819243183) (lf 12819243183)) (node (lf 14295908500) (lf 9150639020528540401750) (lf 14295908500) (lf 14295908500)) (node (lf 958557) (lf 7010456384819777716246) (lf 958557) (lf 958557))) (node (node (lf 14026940553) (lf 1117019159478976523) (lf 14026940553) (lf 14026940553)) (node (lf 11585104751532957843482) (lf 123151745351738) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202699612319) (lf 104465416757310) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424553) (lf 11812470816) (lf 3424553) (lf 3424553))) (node (node (lf 720660063086346376) (lf 8486457120597125791768) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 56630687948871) (lf 1080976068271767624) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608643239) (lf 1044942874816839688) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473755) (lf 855780697632653354) (lf 3473755) (lf 3473755))) (node (node (lf 123156108132496) (lf 131948912115740) (lf 123156108132496) (lf 123156108132496)) (node (lf 5302214727) (lf 9150566957436944203852) (lf 5302214727) (lf 5302214727)) (node (lf 9372026984762366017742) (lf 7231979437793722482700) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 126452897726475) (lf 1044943977952362558) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 79174032212100) (lf 116553870278663) (lf 79174032212100) (lf 79174032212100)) (node (lf 3691405347) (lf 9371864823832450269238) (lf 3691405347) (lf 3691405347)) (node (lf 122060220711062) (lf 8855491117547673960538) (lf 122060220711062) (lf 122060220711062)) (node (lf 3227907) (lf 12349259798) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 1008889885857382424) (lf 12013756563) (lf 12013756563)) (node (lf 139650795946142) (lf 981901273039798330) (lf 139650795946142) (lf 139650795946142)) (node (lf 1585320401457250336) (lf 5682227753418909384712) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359035) (lf 8191246169420499304480) (lf 3359035) (lf 3359035))) (node (node (lf 981871590588432522) (lf 8634085116382599184408) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1477220814650114056) (lf 1053959967663112264) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 136905372803301) (lf 7453151215494289850380) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408231) (lf 1507504) (lf 3408231) (lf 3408231))) (node (node (lf 6778298403) (lf 1026937269984591900) (lf 6778298403) (lf 6778298403)) (node (lf 53331750395977) (lf 9372062994310682837068) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507124957360) (lf 1044917586854330388) (lf 132507124957360) (lf 132507124957360)) (node (lf 1008889888743620632) (lf 1044957172494745668) (lf 1008889888743620632) (lf 1008889888743620632))))) (node (node (node (node (lf 1335431) (lf 116557561364508) (lf 1335431) (lf 1335431)) (node (lf 19864535076) (lf 1117015860944044060) (lf 19864535076) (lf 19864535076)) (node (lf 1080978823360118928) (lf 8634103163766457532500) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 15168323762) (lf 1044923084412551188) (lf 15168323762) (lf 15168323762))) (node (node (lf 1187979) (lf 963886877818667092) (lf 1187979) (lf 1187979)) (node (lf 11437260579116744491030) (lf 8634058111277509328950) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510321755) (lf 9372063008604333998182) (lf 6510321755) (lf 6510321755)) (node (lf 3326223) (lf 855780696558911514) (lf 3326223) (lf 3326223))) (node (node (lf 84023517438318590189256710) (lf 918817891968040984) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 55530505150531) (lf 1144034160575987770) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007331) (lf 87970057289736) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 104464611000356) (lf 3342663) (lf 3342663))) (node (node (lf 6375596055) (lf 981884780365135900) (lf 6375596055) (lf 6375596055)) (node (lf 8634058124478226456714) (lf 1117018059967332424) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1071985919098699946) (lf 6051252709085342334988) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3359091) (lf 15973351534) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630683653) (lf 1008906381418037302) (lf 4630683653) (lf 4630683653)) (node (lf 20133003300) (lf 954863182198292534) (lf 20133003300) (lf 20133003300)) (node (lf 14698569875) (lf 8486484176279750525014) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161204) (lf 8191210134026410508308) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1140957193) (lf 1053962168901124186) (lf 1140957193) (lf 1140957193)) (node (lf 855785096552431766) (lf 9150620988537844842550) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 69825364451415) (lf 891797396467007514) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375389) (lf 1044925284241145888) (lf 3375389) (lf 3375389))) (node (node (lf 18143619751945) (lf 1026904284635660312) (lf 18143619751945) (lf 18143619751945)) (node (lf 1026937276964839618) (lf 1117021358502264890) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1044961022799544484) (lf 127555161096200) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3424597) (lf 936849888703545382) (lf 3424597) (lf 3424597))) (node (node (lf 2214830105) (lf 128649974464540) (lf 2214830105) (lf 2214830105)) (node (lf 114912724082829) (lf 8634031101774372962380) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735783) (lf 101166882062348) (lf 140203907735783) (lf 140203907735783)) (node (lf 3416479) (lf 127556637884486) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 126450682773515) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 1035927976699035702) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 8486511200076538052698) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529118) (lf 7010483406417541988374) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7674638256168252833928) (lf 1144042956669141003) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341807) (lf 131948912115770) (lf 4228341807) (lf 4228341807)) (node (lf 8265145767599913156766) (lf 1441915) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195179) (lf 909828290536620064) (lf 3195179) (lf 3195179))) (node (node (lf 828750302635262088) (lf 9371900836136794882072) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 127008023044291) (lf 981901273039798344) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 1044949471886704648) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408225) (lf 12349423658) (lf 3408225) (lf 3408225))) (node (node (lf 2886000675) (lf 963882476215304220) (lf 2886000675) (lf 2886000675)) (node (lf 14027448523) (lf 8634085144969901506636) (lf 14027448523) (lf 14027448523)) (node (lf 9372022478413690945710) (lf 1044939576550342668) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 819738698689216523) (lf 122058542137406) (lf 819738698689216523) (lf 819738698689216523)))) (node (node (node (lf 106507) (lf 119856096297032) (lf 106507) (lf 106507)) (node (lf 1466515) (lf 8412670160794827784246) (lf 1466515) (lf 1466515)) (node (lf 51133398212635) (lf 9372026973210245202010) (lf 51133398212635) (lf 51133398212635)) (node (lf 3350935) (lf 108861718052886) (lf 3350935) (lf 3350935))) (node (node (lf 46731190542357) (lf 1080947480969052184) (lf 46731190542357) (lf 46731190542357)) (node (lf 21475344416) (lf 1053958868151468090) (lf 21475344416) (lf 21475344416)) (node (lf 15101313184) (lf 5903624711100845686792) (lf 15101313184) (lf 15101313184)) (node (lf 3506491) (lf 8191291205416773091360) (lf 3506491) (lf 3506491))) (node (node (lf 15944730714125) (lf 8486529178191163850776) (lf 15944730714125) (lf 15944730714125)) (node (lf 50033081294923) (lf 1008926169741606984) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355080093924) (lf 6051207673089068548108) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359083) (lf 891817191635730494) (lf 3359083) (lf 3359083))) (node (node (lf 15369281669) (lf 1117009263874179100) (lf 15369281669) (lf 15369281669)) (node (lf 62128917192777) (lf 8855401042256591503444) (lf 62128917192777) (lf 62128917192777)) (node (lf 958563) (lf 828747003763834900) (lf 958563) (lf 958563)) (node (lf 1035911484024225803) (lf 15570878534) (lf 1035911484024225803) (lf 1035911484024225803))))) (node (node (node (node (lf 1597579) (lf 125353654517788) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1144039658134208540) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 8634112170965712289876) (lf 5839167571) (lf 5839167571)) (node (lf 8523817079) (lf 792727002838024212) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695889) (lf 1035944469373550603) (lf 1695889) (lf 1695889)) (node (lf 101717107957927) (lf 8412724203990356328502) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 630578722877046792) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 909828290133966874) (lf 3162391) (lf 3162391))) (node (node (lf 118209782161559) (lf 1008889885857628184) (lf 118209782161559) (lf 118209782161559)) (node (lf 55531042086981) (lf 1080987063388209210) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 828753600028393480) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 15570599972) (lf 3162443) (lf 3162443))) (node (node (lf 12819112095) (lf 1053942375476805660) (lf 12819112095) (lf 12819112095)) (node (lf 44535388921925) (lf 1117019159478976584) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929871) (lf 7010483400919983849484) (lf 62129856929871) (lf 62129856929871)) (node (lf 3252619) (lf 936853188446388286) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 1080963975187660854) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 1026920777309962294) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 9371927891819419615318) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712007864) (lf 107762072190996) (lf 16712007864) (lf 16712007864))) (node (node (lf 5435957257) (lf 1035951068658057312) (lf 5435957257) (lf 5435957257)) (node (lf 136901614297241) (lf 9371999931821271629878) (lf 136901614297241) (lf 136901614297241)) (node (lf 123710025195679) (lf 10738425888) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490077) (lf 91270202834976) (lf 3490077) (lf 3490077))) (node (node (lf 101715094462613) (lf 1116976278525247512) (lf 101715094462613) (lf 101715094462613)) (node (lf 8412670172895966150788) (lf 1144050653250650170) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 65428391780423) (lf 936849886690279432) (lf 65428391780423) (lf 65428391780423)) (node (lf 3359063) (lf 1044939578295173158) (lf 3359063) (lf 3359063))) (node (node (lf 2214797329) (lf 112155286896668) (lf 2214797329) (lf 2214797329)) (node (lf 936861435992506508) (lf 8634040108973627719756) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203907735727) (lf 127555161128972) (lf 140203907735727) (lf 140203907735727)) (node (lf 3539325) (lf 127557308973136) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1368199) (lf 131948912001035) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715651750) (lf 1144014369366540342) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104419007622332438) (lf 9371954915616207143002) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140203773386943) (lf 90170020102166) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5570224147) (lf 1144050654123114616) (lf 5570224147) (lf 5570224147)) (node (lf 8523341871) (lf 981896874993221690) (lf 8523341871) (lf 8523341871)) (node (lf 9371950412022486253726) (lf 104465953677374) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3440941) (lf 7305766425083811184672) (lf 3440941) (lf 3440941))) (node (node (lf 50031738707987) (lf 9150548914451132366872) (lf 50031738707987) (lf 50031738707987)) (node (lf 1035945575395639430) (lf 1053958868151468104) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1071984270166999238) (lf 1071984263790706696) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3309923) (lf 104465013653546) (lf 3309923) (lf 3309923))) (node (node (lf 15235063971) (lf 1035940071326973980) (lf 15235063971) (lf 15235063971)) (node (lf 13893198023) (lf 8486529206778466173004) (lf 13893198023) (lf 13893198023)) (node (lf 202317723713616) (lf 8781541968785162420236) (lf 202317723713616) (lf 202317723713616)) (node (lf 83572212318232) (lf 1044943978355015748) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 1155211) (lf 126450682888203) (lf 1155211) (lf 1155211)) (node (lf 12416606373) (lf 9150539923744552026166) (lf 12416606373) (lf 12416606373)) (node (lf 104576584825608357357895706) (lf 9150621011627589025888) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3547567) (lf 6051252716781923729434) (lf 3547567) (lf 3547567))) (node (node (lf 10182981046451145187332) (lf 819738699897421848) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 6644342851) (lf 981902372551442490) (lf 6644342851) (lf 6644342851)) (node (lf 1859683) (lf 1044916486537379848) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 91270471270436) (lf 3375425) (lf 3375425))) (node (node (lf 51129237020685) (lf 8855473066865280729112) (lf 51129237020685) (lf 51129237020685)) (node (lf 99740291233317385855918090) (lf 1080983764853276744) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 7674521151578461880332) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539307) (lf 127556100948030) (lf 3539307) (lf 3539307))) (node (node (lf 3691372583) (lf 1144031961552699420) (lf 3691372583) (lf 3691372583)) (node (lf 101553310987325458780586000) (lf 8412697198885266473044) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 7674539170375017906196) (lf 974947) (lf 974947)) (node (lf 1116976279800709144) (lf 15570960464) (lf 1116976279800709144) (lf 1116976279800709144)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3892543499) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1080983764853276700) (lf 127005875364007) (lf 127005875364007)) (node (lf 132506252353743) (lf 8412724220483030745172) (lf 132506252353743) (lf 132506252353743)) (node (lf 811091) (lf 792721505279803412) (lf 811091) (lf 811091))) (node (node (lf 5167620109) (lf 139647305891912) (lf 5167620109) (lf 5167620109)) (node (lf 1515685) (lf 8486466144289054965814) (lf 1515685) (lf 1515685)) (node (lf 122610245001371) (lf 9150621013826612281444) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 7231844337501482516506) (lf 3178765) (lf 3178765))) (node (node (lf 117108257235077) (lf 8412535036313332006936) (lf 117108257235077) (lf 117108257235077)) (node (lf 15235326147) (lf 1144031961552699450) (lf 15235326147) (lf 15235326147)) (node (lf 106993846205060452603936802) (lf 1044917586049024008) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3522881) (lf 11812503588) (lf 3522881) (lf 3522881))) (node (node (lf 2214846491) (lf 9372026936926361485336) (lf 2214846491) (lf 2214846491)) (node (lf 129206375243971) (lf 1053965465221333064) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 828747003226963980) (lf 131407411962059) (lf 131407411962059)) (node (lf 3375473) (lf 936857585956028486) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1089541) (lf 136348770959388) (lf 1089541) (lf 1089541)) (node (lf 129204361715875) (lf 1117021358502264860) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698586323) (lf 9150639019429028773972) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 855785094202769428) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433735) (lf 1117010364392734806) (lf 1433735) (lf 1433735)) (node (lf 105015642841255) (lf 8486529194683838267446) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241755165) (lf 747674512212148236) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 8191210137324945391642) (lf 3424537) (lf 3424537))) (node (node (lf 7896026202252887867526) (lf 1116976278525132824) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 117111747289283) (lf 1117018059967332410) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603345245796859940) (lf 1044928581165465608) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3457357) (lf 101166882275366) (lf 3457357) (lf 3457357))) (node (node (lf 12819095703) (lf 112155286781980) (lf 12819095703) (lf 12819095703)) (node (lf 44535388872717) (lf 1117024657037197384) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291503) (lf 7010501415318493364236) (lf 69826438291503) (lf 69826438291503)) (node (lf 3473785) (lf 936856486981271620) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074183301) (lf 9060286522) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 1144014369366425654) (lf 7449600047) (lf 7449600047)) (node (lf 12544308438262509764628) (lf 9150621006130030886998) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007707) (lf 15570468884) (lf 1007707) (lf 1007707))) (node (node (lf 14026940557) (lf 1144039658134208523) (lf 14026940557) (lf 14026940557)) (node (lf 32439015923739) (lf 116553870278714) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202833862815) (lf 101166210834470) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227943) (lf 101166882226208) (lf 3227943) (lf 3227943))) (node (node (lf 101715094446217) (lf 8043735262827291246616) (lf 101715094446217) (lf 101715094446217)) (node (lf 47834058006599) (lf 1026932871938015304) (lf 47834058006599) (lf 47834058006599)) (node (lf 13208400242012120989734) (lf 1044939576281907208) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3359067) (lf 15570616358) (lf 3359067) (lf 3359067))) (node (node (lf 88521290481808) (lf 125351037042716) (lf 88521290481808) (lf 88521290481808)) (node (lf 5436465223) (lf 8486484170782192386124) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485231) (lf 936849886958714892) (lf 140203773485231) (lf 140203773485231)) (node (lf 3473791) (lf 1044942878440718398) (lf 3473791) (lf 3473791)))) (node (node (node (lf 79791760533807327459983364) (lf 112155286896647) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16107577488) (lf 8486421108292781178934) (lf 16107577488) (lf 16107577488)) (node (lf 122060220809414) (lf 8855473103149164445786) (lf 122060220809414) (lf 122060220809414)) (node (lf 140203706269886) (lf 11812388886) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10403111059) (lf 954846689523630104) (lf 10403111059) (lf 10403111059)) (node (lf 105015575691422) (lf 1117004865827602490) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332555735073) (lf 130854232744046) (lf 53332555735073) (lf 53332555735073)) (node (lf 3408183) (lf 107762877497376) (lf 3408183) (lf 3408183))) (node (node (lf 981871590588432522) (lf 9371927857734559154200) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 44535120453641) (lf 1008923970718318664) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404901) (lf 7010429357724455305228) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506533) (lf 108864000622662) (lf 3506533) (lf 3506533))) (node (node (lf 15235113123) (lf 963886874261880860) (lf 15235113123) (lf 15235113123)) (node (lf 16040845519) (lf 9371981929517390020684) (lf 16040845519) (lf 16040845519)) (node (lf 132507191877809) (lf 792716007721582612) (lf 132507191877809) (lf 132507191877809)) (node (lf 963853892201398296) (lf 122058944790596) (lf 963853892201398296) (lf 963853892201398296))))) (node (node (node (node (lf 1335429) (lf 4832067595) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 1035951066443415580) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132506252353681) (lf 9150593983432754987092) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859795) (lf 7305631310497920057364) (lf 1859795) (lf 1859795))) (node (node (lf 112159850864778) (lf 1035940071326973963) (lf 112159850864778) (lf 112159850864778)) (node (lf 101167016476820) (lf 9371909859828724056118) (lf 101167016476820) (lf 101167016476820)) (node (lf 122060489179290) (lf 9372063007504822370404) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211535) (lf 792727003240677402) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 9150404799263056248856) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 1053962166686400570) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 792721504474497032) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 12349374500) (lf 3227973) (lf 3227973))) (node (node (lf 2080595991) (lf 918834384642424860) (lf 2080595991) (lf 2080595991)) (node (lf 129207314768067) (lf 1035953265466703944) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857656139946) (lf 7674539165976971395084) (lf 130857656139946) (lf 130857656139946)) (node (lf 3482023) (lf 127557308907600) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 954863185889493046) (lf 1409392645) (lf 1409392645)) (node (lf 128654337392778) (lf 1144050653250650140) (lf 128654337392778) (lf 128654337392778)) (node (lf 14430134467) (lf 9372062998708729348180) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 7231979442191768993812) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695919) (lf 1026940571136852058) (lf 1695919) (lf 1695919)) (node (lf 855785096552530086) (lf 9371972910223507357750) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 69825498701915) (lf 855760903269236748) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 15570518042) (lf 3244315) (lf 3244315))) (node (node (lf 18143619768341) (lf 963853888912949272) (lf 18143619768341) (lf 18143619768341)) (node (lf 117111747289221) (lf 1117019159478976570) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474179749) (lf 891809492369981448) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342673) (lf 127555161341990) (lf 3342673) (lf 3342673))) (node (node (lf 1318945) (lf 123151745237020) (lf 1318945) (lf 1318945)) (node (lf 12249052438445024641036) (lf 8265096220299510841420) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 140203907735787) (lf 828755799320117260) (lf 140203907735787) (lf 140203907735787)) (node (lf 3219847) (lf 1071964475802632260) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 119856096297018) (lf 1105927) (lf 1105927)) (node (lf 16040468655) (lf 981884780365283382) (lf 16040468655) (lf 16040468655)) (node (lf 117112082825364) (lf 9371999949413457674326) (lf 117112082825364) (lf 117112082825364)) (node (lf 208915397509212) (lf 6051252714582900473878) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 11879587985) (lf 1117019160754192486) (lf 11879587985) (lf 11879587985)) (node (lf 11585104749883086422042) (lf 125351037042746) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202699579599) (lf 114361021407312) (lf 140202699579599) (lf 140202699579599)) (node (lf 3457321) (lf 127555161292832) (lf 3457321) (lf 3457321))) (node (node (lf 828750302635278484) (lf 8634031073187070640152) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 98531217785703672605851654) (lf 1117004865827602504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 108860778528776) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490139) (lf 11812552746) (lf 3490139) (lf 3490139))) (node (node (lf 1008894837821472912) (lf 136347495497756) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7449731147) (lf 9371927886321861476428) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762366017710) (lf 7305766414088694906892) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 83571943637016) (lf 111063425695806) (lf 83571943637016) (lf 83571943637016)))) (node (node (node (lf 83572078723204) (lf 116553870278667) (lf 83572078723204) (lf 83572078723204)) (node (lf 3691405331) (lf 7896161326730020814902) (lf 3691405331) (lf 3691405331)) (node (lf 999917328870719638) (lf 9150639022727563657306) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260675) (lf 104463671476246) (lf 3260675) (lf 3260675))) (node (node (lf 14161240211) (lf 1026904284635299864) (lf 14161240211) (lf 14161240211)) (node (lf 1144019320927797406) (lf 1008922871206674490) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1585320401323032608) (lf 5903588682303826657288) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3391803) (lf 8781541979780278698016) (lf 3391803) (lf 3391803))) (node (node (lf 18143888236565) (lf 8855446045267516456984) (lf 18143888236565) (lf 18143888236565)) (node (lf 1477224663142154248) (lf 1080981565829988424) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1117024664621465828) (lf 7674512144379207122956) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424615) (lf 15570763952) (lf 3424615) (lf 3424615))) (node (node (lf 303109) (lf 1035944469373550620) (lf 303109) (lf 303109)) (node (lf 62127843418185) (lf 8043744303011894837332) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124760752) (lf 6051225691885624573972) (lf 132507124760752) (lf 132507124760752)) (node (lf 1026904284635267083) (lf 1071984267817238596) (lf 1026904284635267083) (lf 1026904284635267083))))) (node (node (node (node (lf 1597575) (lf 117656804573212) (lf 1597575) (lf 1597575)) (node (lf 162730271342600) (lf 1144037459110920220) (lf 162730271342600) (lf 162730271342600)) (node (lf 1080987069898670224) (lf 8855464092651374805076) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 991349) (lf 792723704303091732) (lf 991349) (lf 991349))) (node (node (lf 1187975) (lf 1008922871206674439) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 8855419040162426601526) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869909) (lf 9150666053121420951658) (lf 6241869909) (lf 6241869909)) (node (lf 3195157) (lf 11812421658) (lf 3195157) (lf 3195157))) (node (node (lf 84023517546408279781031942) (lf 954846689523875864) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 46734412161093) (lf 1026943867054456890) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442819) (lf 1044923083607244808) (lf 15772442819) (lf 15772442819)) (node (lf 3408201) (lf 108862657576996) (lf 3408201) (lf 3408201))) (node (node (lf 6375858207) (lf 1008906378532012060) (lf 6375858207) (lf 6375858207)) (node (lf 8634058123378647646346) (lf 1144039658134208584) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 6125039685380314759180) (lf 1957999) (lf 1957999)) (node (lf 3391859) (lf 130857454403694) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630814725) (lf 1035927976698888203) (lf 4630814725) (lf 4630814725)) (node (lf 20133003276) (lf 963870381587251254) (lf 20133003276) (lf 20133003276)) (node (lf 8043744303020015894674) (lf 8634058128869695373398) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 206716307161204) (lf 1044939577087213588) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2214731789) (lf 1117012563684425818) (lf 2214731789) (lf 2214731789)) (node (lf 855784546461073558) (lf 9371981917422762115126) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025195735) (lf 96767761621024) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391773) (lf 792724804620042272) (lf 3391773) (lf 3391773))) (node (node (lf 1261025489527668744) (lf 1035911484024619032) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 954875284410613892) (lf 1144042956669141050) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 125909249589412) (lf 855785093397463048) (lf 125909249589412) (lf 125909249589412)) (node (lf 3473749) (lf 12349390886) (lf 3473749) (lf 3473749))) (node (node (lf 53328528777241) (lf 131948912001052) (lf 53328528777241) (lf 53328528777241)) (node (lf 112713566560397) (lf 8855392030659290234956) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058063) (lf 855780695619387404) (lf 132507192058063) (lf 132507192058063)) (node (lf 3441021) (lf 936859785516154954) (lf 3441021) (lf 3441021)))) (node (node (node (lf 581639) (lf 128649974464523) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 1053942375476953142) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 8634085152666482901082) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902529086) (lf 87970996813846) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1543675923) (lf 1117024658312331376) (lf 1543675923) (lf 1543675923)) (node (lf 4228341791) (lf 136347495497786) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161194654) (lf 15570698357) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3260715) (lf 12349341728) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 8043744270026546003992) (lf 1269787) (lf 1269787)) (node (lf 127008023109831) (lf 1008922871206674504) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143526567) (lf 122054918258696) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440993) (lf 999900283755282474) (lf 3440993) (lf 3440993))) (node (node (lf 11208532131) (lf 981896874993221660) (lf 11208532131) (lf 11208532131)) (node (lf 14027448519) (lf 8855446073854818779212) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 107761535320076) (lf 1974385) (lf 1974385)) (node (lf 819738704393715736) (lf 15570812990) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 221195) (lf 123154362794056) (lf 221195) (lf 221195)) (node (lf 12282388643) (lf 8486457137089800208438) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 9372063002007264231514) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 7674755344256643710998) (lf 3449251) (lf 3449251))) (node (node (lf 10182728842672787832836) (lf 1116976278524887064) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 2621472) (lf 1080980466318344250) (lf 2621472) (lf 2621472)) (node (lf 123709957996704) (lf 792714907404632072) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522875) (lf 8781587015776552484896) (lf 3522875) (lf 3522875))) (node (node (lf 18143888187405) (lf 8855464059666025971736) (lf 18143888187405) (lf 18143888187405)) (node (lf 58829979623499) (lf 1026940568519524424) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355549880550) (lf 6272568601973985820684) (lf 136355549880550) (lf 136355549880550)) (node (lf 3391851) (lf 909831590145245246) (lf 3391851) (lf 3391851))) (node (node (lf 125355399856260) (lf 1144030862041055260) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750363153) (lf 9150548947436481200212) (lf 53331750363153) (lf 53331750363153)) (node (lf 958547) (lf 7010456383720266088468) (lf 958547) (lf 958547)) (node (lf 1053925885017407512) (lf 1071984267951456326) (lf 1053925885017407512) (lf 1053925885017407512))))) (node (node (node (node (lf 1335443) (lf 126450682527755) (lf 1335443) (lf 1335443)) (node (lf 7181131819) (lf 1080990361923141660) (lf 7181131819) (lf 7181131819)) (node (lf 6107603027) (lf 8855473099850629562452) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 101166882127892) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302667) (lf 1080980468130512980) (lf 1302667) (lf 1302667)) (node (lf 101717107957911) (lf 8486511180285328752694) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321741) (lf 855758703843328008) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 936849887898239002) (lf 3211543) (lf 3211543))) (node (node (lf 118209782145171) (lf 1026904284635545624) (lf 118209782145171) (lf 118209782145171)) (node (lf 55530505150469) (lf 1117015860944044090) (lf 55530505150469) (lf 55530505150469)) (node (lf 55531981545509) (lf 7231871349203642138632) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244363) (lf 130852890460196) (lf 3244363) (lf 3244363))) (node (node (lf 14966595743) (lf 1080963973643681820) (lf 14966595743) (lf 14966595743)) (node (lf 44535388921869) (lf 1144040757645852744) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929839) (lf 7231844329804901122060) (lf 62129856929839) (lf 62129856929839)) (node (lf 3375481) (lf 12752191550) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221568645) (lf 1116992772475125814) (lf 13221568645) (lf 13221568645)) (node (lf 3154468903) (lf 1035927976698921014) (lf 3154468903) (lf 3154468903)) (node (lf 12544308438262509879364) (lf 9150593984532266614870) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039992) (lf 108861583835156) (lf 2039992) (lf 2039992))) (node (node (lf 5436088337) (lf 1035951066443415563) (lf 5436088337) (lf 5436088337)) (node (lf 16711622809) (lf 9150666024534118629430) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162959) (lf 127554087198752) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522845) (lf 1044926383752790048) (lf 3522845) (lf 3522845))) (node (node (lf 88520954929289) (lf 1143997876692123672) (lf 88520954929289) (lf 88520954929289)) (node (lf 1026937276964839556) (lf 954875276826345544) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61029808136231) (lf 12349145096) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408215) (lf 108862791794726) (lf 3408215) (lf 3408215))) (node (node (lf 6509830169) (lf 116553870278684) (lf 6509830169) (lf 6509830169)) (node (lf 114362968260748) (lf 9150548943038434689100) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203773485287) (lf 1071953477733564428) (lf 140203773485287) (lf 140203773485287)) (node (lf 3359103) (lf 14899675230) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1630343) (lf 131950724382778) (lf 1630343) (lf 1630343)) (node (lf 11879694480) (lf 7822338321638029361206) (lf 11879694480) (lf 11879694480)) (node (lf 122609976631495) (lf 8855464095949909688410) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114710238) (lf 828753600967917590) (lf 17114710238) (lf 17114710238))) (node (node (lf 10134659219) (lf 819738698689249304) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705591) (lf 1008918473160097850) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 108864000188486) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 7674701306558673305632) (lf 3457325) (lf 3457325))) (node (node (lf 85231410240267290920763402) (lf 9371909843336049639448) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1035945575865442438) (lf 1080980466318344264) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1071984270166999206) (lf 6051198665889813790732) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3375461) (lf 1044942877098541098) (lf 3375461) (lf 3375461))) (node (node (lf 11476983971) (lf 1053954470104891420) (lf 11476983971) (lf 11476983971)) (node (lf 14966972619) (lf 9150611993433217990732) (lf 14966972619) (lf 14966972619)) (node (lf 202317723713616) (lf 1044946173620207628) (lf 202317723713616) (lf 202317723713616)) (node (lf 83571943997464) (lf 8781541999571487998020) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 1269899) (lf 128652189450312) (lf 1269899) (lf 1269899)) (node (lf 12416606357) (lf 9371900852629469298742) (lf 12416606357) (lf 12416606357)) (node (lf 104576584816600607743361050) (lf 9371981940512506298464) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3383707) (lf 6125039693076896153626) (lf 3383707) (lf 3383707))) (node (node (lf 10268876947) (lf 7527091320773662916632) (lf 10268876947) (lf 10268876947)) (node (lf 5033746499) (lf 1008923970718318650) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 792716006916276232) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 7010528450110397169700) (lf 3408193) (lf 3408193))) (node (node (lf 10478164982626875818004) (lf 9150620972045170425880) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 113813212455107) (lf 1117012562409111624) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355992209000575549514) (lf 82472767504396) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3162479) (lf 1071961176730878014) (lf 3162479) (lf 3162479))) (node (node (lf 6912663591) (lf 1008926169741606940) (lf 6912663591) (lf 6912663591)) (node (lf 101553901350691461298487312) (lf 8486484175180238897236) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974931) (lf 84672327663636) (lf 974931) (lf 974931)) (node (lf 1143997876691730443) (lf 130855843250256) (lf 1143997876691730443) (lf 1143997876691730443)))))) (node (node (node (node (node (lf 1106053) (lf 9328607260) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 1117012562409111580) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 132506252353741) (lf 8486511196778003169364) (lf 132506252353741) (lf 132506252353741)) (node (lf 811059) (lf 828750302298767380) (lf 811059) (lf 811059))) (node (node (lf 81000833945388945089052676) (lf 954875280517398604) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515669) (lf 8634040096878999814198) (lf 1515669) (lf 1515669)) (node (lf 120410684874907) (lf 8855491123045232099428) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 7305631313796454940698) (lf 3195149) (lf 3195149))) (node (node (lf 14295441557) (lf 8486322012608304431128) (lf 14295441557) (lf 14295441557)) (node (lf 13624729795) (lf 1008926169741606970) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 5903651732698609958920) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 127555161325604) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 9372062965723380514840) (lf 2214846487) (lf 2214846487)) (node (lf 129207314784459) (lf 1080987063388209224) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962027) (lf 7010456379322219577356) (lf 131407411962027) (lf 131407411962027)) (node (lf 3408241) (lf 13288996934) (lf 3408241) (lf 3408241)))) (node (node (node (lf 872488965) (lf 139647305891868) (lf 872488965) (lf 872488965)) (node (lf 95668988559498) (lf 1144042956669141020) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916739) (lf 9371999948313946046548) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 936849887495585812) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695879) (lf 1117010364661170262) (lf 1695879) (lf 1695879)) (node (lf 105015642841239) (lf 8634103147273783115830) (lf 105015642841239) (lf 105015642841239)) (node (lf 105180088500219139439820828) (lf 96766419443724) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3490073) (lf 1044939577489866778) (lf 3490073) (lf 3490073))) (node (node (lf 7896026205551489900678) (lf 1143997876692008984) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 125907840311491) (lf 1144039658134208570) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474425541) (lf 101166882029576) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490125) (lf 891809494383247398) (lf 3490125) (lf 3490125))) (node (node (lf 14966579351) (lf 116553870163996) (lf 14966579351) (lf 14966579351)) (node (lf 51132458639373) (lf 1144046255204073544) (lf 51132458639373) (lf 51132458639373)) (node (lf 110620845065368920025317422) (lf 792724803277864972) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3506553) (lf 13154844740) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221666949) (lf 4832313355) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 918834384642572342) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 9371981935014948159574) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007675) (lf 5903651740395191353366) (lf 1007675) (lf 1007675))) (node (node (lf 10805715081) (lf 1053968763756265483) (lf 10805715081) (lf 10805715081)) (node (lf 11585104751532957909034) (lf 117653516124218) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202699612375) (lf 12349472885) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309863) (lf 855780696961564704) (lf 3309863) (lf 3309863))) (node (node (lf 101715631349897) (lf 8265096191712208519192) (lf 101715631349897) (lf 101715631349897)) (node (lf 56630687899719) (lf 1035940071326974024) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777123) (lf 7305793433487435923464) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391835) (lf 1071984265803972646) (lf 3391835) (lf 3391835))) (node (node (lf 1008894837821472912) (lf 126450682888220) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 6376005711) (lf 8634058123372137234508) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452495) (lf 12349177868) (lf 140203773452495) (lf 140203773452495)) (node (lf 3506559) (lf 108864402407486) (lf 3506559) (lf 3506559)))) (node (node (node (lf 684626317392527492) (lf 112155286896651) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1466419) (lf 8633995060882726027318) (lf 1466419) (lf 1466419)) (node (lf 122060220809366) (lf 9150621008329054142554) (lf 122060220809366) (lf 122060220809366)) (node (lf 3162371) (lf 127555161210902) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 963853888912588824) (lf 12013723795) (lf 12013723795)) (node (lf 139650796011694) (lf 1144026463994478650) (lf 139650796011694) (lf 139650796011694)) (node (lf 1585320401457348688) (lf 999903578733396030) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424567) (lf 1044942876427452448) (lf 3424567) (lf 3424567))) (node (node (lf 119857371897994) (lf 8412724187497681911832) (lf 119857371897994) (lf 119857371897994)) (node (lf 44535120437257) (lf 1026938369496236104) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835916005) (lf 7231790286609372577804) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539301) (lf 111063023878218) (lf 3539301) (lf 3539301))) (node (node (lf 8338730055520019054755) (lf 981901273039798300) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712209) (lf 9150639015030982262860) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 828744804740546580) (lf 132506789224625) (lf 132506789224625)) (node (lf 981868290979348504) (lf 15570862148) (lf 981868290979348504) (lf 981868290979348504))))) (node (node (node (node (lf 1597573) (lf 9328721948) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1053965465221333020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1080987069898670284) (lf 9371954912317672259668) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1859763) (lf 7674566191972782178324) (lf 1859763) (lf 1859763))) (node (node (lf 112159649513604) (lf 1117004867103031372) (lf 112159649513604) (lf 112159649513604)) (node (lf 1499191) (lf 8265123229802647207990) (lf 1499191) (lf 1499191)) (node (lf 120410617757850) (lf 9150639029324633423974) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244303) (lf 828755800259641370) (lf 3244303) (lf 3244303))) (node (node (lf 47832447000599) (lf 9371765728147973521432) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235375299) (lf 1080983764853276730) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 828750301493461000) (lf 15772475619) (lf 15772475619)) (node (lf 3227975) (lf 127555698196516) (lf 3227975) (lf 3227975))) (node (node (lf 4228112411) (lf 954863182198259740) (lf 4228112411) (lf 4228112411)) (node (lf 8043708269824413548682) (lf 1053967664244621384) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857655943338) (lf 84671790792716) (lf 130857655943338) (lf 130857655943338)) (node (lf 3506545) (lf 14899609694) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2483134469) (lf 981884783653765174) (lf 2483134469) (lf 2483134469)) (node (lf 2885984269) (lf 100060390441014) (lf 2885984269) (lf 2885984269)) (node (lf 14430134419) (lf 8265123247394833252438) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 7305766418486741418004) (lf 2039929) (lf 2039929))) (node (node (lf 7600842271574581133446) (lf 1035947767908483083) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 855785096552530070) (lf 8634112154473037873206) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 69825498701911) (lf 720658411603361814) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 792723705108398112) (lf 3277083) (lf 3277083))) (node (node (lf 13745439023113) (lf 981868287690866712) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907840311429) (lf 1144040757645852730) (lf 125907840311429) (lf 125907840311429)) (node (lf 127558718603460) (lf 936845488643768328) (lf 127558718603460) (lf 127558718603460)) (node (lf 3375445) (lf 855785095410728998) (lf 3375445) (lf 3375445))) (node (node (lf 2214846489) (lf 125351036928028) (lf 2214846489) (lf 2214846489)) (node (lf 12249052440094493409292) (lf 8412670172889455689804) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132507192090831) (lf 7305676342096147333132) (lf 132507192090831) (lf 132507192090831)) (node (lf 3375485) (lf 936857586492899398) (lf 3375485) (lf 3375485)))) (node (node (node (lf 73735) (lf 123154631229498) (lf 73735) (lf 73735)) (node (lf 11745452199) (lf 1008906378532159542) (lf 11745452199) (lf 11745452199)) (node (lf 117112082825364) (lf 9150666042126304673878) (lf 117112082825364) (lf 117112082825364)) (node (lf 2089087) (lf 792721505414021142) (lf 2089087) (lf 2089087))) (node (node (lf 14027071633) (lf 1144040757645852683) (lf 14027071633) (lf 14027071633)) (node (lf 1564735) (lf 126450682888250) (lf 1564735) (lf 1564735)) (node (lf 140202699579551) (lf 114361021456464) (lf 140202699579551) (lf 140202699579551)) (node (lf 3522857) (lf 1071953479075741728) (lf 3522857) (lf 3522857))) (node (node (lf 828746454143238280) (lf 8855392002071987912728) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 98531217821735768159698950) (lf 1144026463994478664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777063) (lf 1044943974328483848) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178845) (lf 127555161374762) (lf 3178845) (lf 3178845))) (node (node (lf 123156108083344) (lf 139646433034268) (lf 123156108083344) (lf 123156108083344)) (node (lf 7449731143) (lf 8412724216084984234060) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 104463000387596) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 83572212072472) (lf 114361960628286) (lf 83572212072472) (lf 83572212072472)))) (node (node (node (lf 83572548509830) (lf 116557561364552) (lf 83572548509830) (lf 83572548509830)) (node (lf 1499315) (lf 8043735279319965663286) (lf 1499315) (lf 1499315)) (node (lf 1794139) (lf 9371999951612480929882) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 7453367393773962166294) (lf 3293443) (lf 3293443))) (node (node (lf 7748434236364146507923) (lf 1035911484024258584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2621502) (lf 1026937269984591930) (lf 2621502) (lf 2621502)) (node (lf 123710025113761) (lf 76974940848136) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440955) (lf 111061412429856) (lf 3440955) (lf 3440955))) (node (node (lf 18143888236557) (lf 9150593950447406153752) (lf 18143888236557) (lf 18143888236557)) (node (lf 1477224663142137864) (lf 1117010363385823304) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1117024664621465828) (lf 81373255860236) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457383) (lf 130854233178222) (lf 3457383) (lf 3457383))) (node (node (lf 827429) (lf 1053958868151468060) (lf 827429) (lf 827429)) (node (lf 62128917192781) (lf 8265105231896812109908) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506722107568) (lf 6125012668180596998164) (lf 132506722107568) (lf 132506722107568)) (node (lf 1026904287253135384) (lf 114362497499206) (lf 1026904287253135384) (lf 1026904287253135384))))) (node (node (node (node (lf 1204363) (lf 119856096296988) (lf 1204363) (lf 1204363)) (node (lf 19864535048) (lf 1080989262411497500) (lf 19864535048) (lf 19864535048)) (node (lf 1080987069898653840) (lf 9150611997831264501844) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 958565) (lf 1044925283435839508) (lf 958565) (lf 958565))) (node (node (lf 1302673) (lf 1008922871206674443) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 9150566945342316298294) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869901) (lf 9372063010803357253738) (lf 6241869901) (lf 6241869901)) (node (lf 3227925) (lf 127555161243674) (lf 3227925) (lf 3227925))) (node (node (lf 100615582834835) (lf 963853888912834584) (lf 100615582834835) (lf 100615582834835)) (node (lf 55530505183301) (lf 1035951066443415610) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442787) (lf 90169080578056) (lf 15772442787) (lf 15772442787)) (node (lf 3457353) (lf 114360215797796) (lf 3457353) (lf 3457353))) (node (node (lf 10805829787) (lf 1026920777309929500) (lf 10805829787) (lf 10805829787)) (node (lf 8634058124478159274122) (lf 1053968763756265544) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 6272613637970259607564) (lf 62129856929895) (lf 62129856929895)) (node (lf 3424627) (lf 882809992917844030) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9463472261) (lf 1053942377423388726) (lf 9463472261) (lf 9463472261)) (node (lf 164929563033612) (lf 981884780365168694) (lf 164929563033612) (lf 164929563033612)) (node (lf 1744981) (lf 8855419057754612645974) (lf 1744981) (lf 1744981)) (node (lf 25233924212) (lf 7453367392674450538516) (lf 25233924212) (lf 25233924212))) (node (node (lf 5435957261) (lf 1144034161180262490) (lf 5435957261) (lf 5435957261)) (node (lf 12416639129) (lf 8855491097756464660534) (lf 12416639129) (lf 12416639129)) (node (lf 123710025195727) (lf 96767761670176) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440925) (lf 828753601639006240) (lf 3440925) (lf 3440925))) (node (node (lf 88520954929301) (lf 1053925882802536472) (lf 88520954929301) (lf 88520954929301)) (node (lf 1026932878448541828) (lf 1117024657037197370) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 127558718357668) (lf 882806691161735176) (lf 127558718357668) (lf 127558718357668)) (node (lf 3490133) (lf 127555698212902) (lf 3490133) (lf 3490133))) (node (node (lf 2214830097) (lf 136347495383068) (lf 2214830097) (lf 2214830097)) (node (lf 114912724033677) (lf 9150539935839179931724) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192058031) (lf 891809492638416908) (lf 132507192058031) (lf 132507192058031)) (node (lf 3473789) (lf 127556906319946) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1122439) (lf 128652189450298) (lf 1122439) (lf 1122439)) (node (lf 16040452263) (lf 1080963973643829302) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672326) (lf 8855446081551400173658) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14093884496544902398014) (lf 1044923084546768918) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1812111379) (lf 1144046255204073483) (lf 1812111379) (lf 1812111379)) (node (lf 8523341883) (lf 139646433034298) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161129118) (lf 15570698363) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375405) (lf 127555698163744) (lf 3375405) (lf 3375405))) (node (node (lf 50031738724379) (lf 8265105198911463276568) (lf 50031738724379) (lf 50031738724379)) (node (lf 963883583311200390) (lf 1026937269984591944) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 127008828350631) (lf 15570370568) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490145) (lf 127555698245674) (lf 3490145) (lf 3490145))) (node (node (lf 11476967587) (lf 1008918473160097820) (lf 11476967587) (lf 11476967587)) (node (lf 14966989007) (lf 9150593979034708475980) (lf 14966989007) (lf 14966989007)) (node (lf 202317723713616) (lf 1044942875085275148) (lf 202317723713616) (lf 202317723713616)) (node (lf 83566776221703) (lf 130854635290686) (lf 83566776221703) (lf 83566776221703)))) (node (node (node (lf 352267) (lf 123154631229512) (lf 352267) (lf 352267)) (node (lf 12282388627) (lf 8634031089679745056822) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961290) (lf 9150612004428334268512) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3482023) (lf 114359276273686) (lf 3482023) (lf 3482023))) (node (node (lf 83418980732527781374738436) (lf 1143997876691763224) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4765294659) (lf 1117009263874179130) (lf 4765294659) (lf 4765294659)) (node (lf 123709957996704) (lf 828743704423596040) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309887) (lf 122056528871456) (lf 3309887) (lf 3309887))) (node (node (lf 51129505521685) (lf 9150611964845915668504) (lf 51129505521685) (lf 51129505521685)) (node (lf 99739700883462732043010058) (lf 1035947767908483144) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355549880548) (lf 7231799293808627335180) (lf 136355549880548) (lf 136355549880548)) (node (lf 3441003) (lf 12752126014) (lf 3441003) (lf 3441003))) (node (node (lf 1368103) (lf 1080981565829988380) (lf 1368103) (lf 1368103)) (node (lf 62127843385361) (lf 9371909876321398472788) (lf 62127843385361) (lf 62127843385361)) (node (lf 958515) (lf 7231817312605183361044) (lf 958515) (lf 958515)) (node (lf 1080947482513244184) (lf 15570911306) (lf 1080947482513244184) (lf 1080947482513244184))))) (node (node (node (node (lf 1597587) (lf 126453166161948) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 1117019159478976540) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107619411) (lf 9150621005030519259220) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 891809493175287828) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433739) (lf 1117009265149542484) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 8634085132875273601078) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321693) (lf 720652914045222924) (lf 6510321693) (lf 6510321693)) (node (lf 3227927) (lf 127555698114586) (lf 3227927) (lf 3227927))) (node (node (lf 118209782210711) (lf 1035911484024504344) (lf 118209782210711) (lf 118209782210711)) (node (lf 55531042021381) (lf 1144037459110920250) (lf 55531042021381) (lf 55531042021381)) (node (lf 1603345245797105732) (lf 91268592222216) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3293515) (lf 1071984265669754916) (lf 3293515) (lf 3293515))) (node (node (lf 10671579287) (lf 1116992771199516700) (lf 10671579287) (lf 10671579287)) (node (lf 51132458688581) (lf 1080992560946430024) (lf 51132458688581) (lf 51132458688581)) (node (lf 69826572574823) (lf 7305631306099873546252) (lf 69826572574823) (lf 69826572574823)) (node (lf 3408249) (lf 127556101013566) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000375941) (lf 1144014369366392843) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 1053942375476838454) (lf 4228243499) (lf 4228243499)) (node (lf 12544308438262509879316) (lf 9150611998930776129622) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712007864) (lf 7674755343157132083220) (lf 16712007864) (lf 16712007864))) (node (node (lf 9731940489) (lf 1117015862219309152) (lf 9731940489) (lf 9731940489)) (node (lf 136351858475160) (lf 9372026953419035902006) (lf 136351858475160) (lf 136351858475160)) (node (lf 140202833862871) (lf 96768030105636) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178785) (lf 792727003643330592) (lf 3178785) (lf 3178785))) (node (node (lf 101715631349911) (lf 8265060162915189489688) (lf 101715631349911) (lf 101715631349911)) (node (lf 1630279) (lf 963882476215304264) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 127555697967112) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424599) (lf 1044943976341749798) (lf 3424599) (lf 3424599))) (node (node (lf 87046200935750735069642768) (lf 117653516124188) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 112713499443340) (lf 9371909871923351961676) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407411994831) (lf 855785093665898508) (lf 131407411994831) (lf 131407411994831)) (node (lf 3383707) (lf 1900728) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 136347495383051) (lf 1122313) (lf 1122313)) (node (lf 16107577518) (lf 7896125297933001785398) (lf 16107577518) (lf 16107577518)) (node (lf 122609976631447) (lf 9150612001129799385178) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114710206) (lf 91269531746326) (lf 17114710206) (lf 17114710206))) (node (node (lf 10403094675) (lf 83566776254488) (lf 10403094675) (lf 10403094675)) (node (lf 96114251522628260181950494) (lf 1026932871938015290) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690051153) (lf 1507445) (lf 53332690051153) (lf 53332690051153)) (node (lf 3506477) (lf 104464342564896) (lf 3506477) (lf 3506477))) (node (node (lf 85232590831888008332066826) (lf 8265123213309972791320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8486466157489704943750) (lf 1117009263874179144) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1044962122311188646) (lf 6124985642184786214924) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3391845) (lf 15570649130) (lf 3391845) (lf 3391845))) (node (node (lf 12013854883) (lf 1080976068271767580) (lf 12013854883) (lf 12013854883)) (node (lf 16040714443) (lf 9371972922318135263308) (lf 16040714443) (lf 16040714443)) (node (lf 24696987728) (lf 122055186694156) (lf 24696987728) (lf 24696987728)) (node (lf 83572212432920) (lf 1044946177378304068) (lf 83572212432920) (lf 83572212432920)))) (node (node (node (lf 1400971) (lf 131950724382792) (lf 1400971) (lf 1400971)) (node (lf 1466533) (lf 8043744286519220420662) (lf 1466533) (lf 1466533)) (node (lf 104576584825607806998102042) (lf 9150639026026098540640) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178761) (lf 6272613645666841002010) (lf 3178761) (lf 3178761))) (node (node (lf 117108257235091) (lf 7822239225953552613400) (lf 117108257235091) (lf 117108257235091)) (node (lf 13356277955) (lf 1053959967663112250) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 828744803935240200) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 101166882258980) (lf 3440961) (lf 3440961))) (node (node (lf 10478164982626875817996) (lf 9371981900930087698456) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 120410416455883) (lf 1144034160575987784) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355992209000575549482) (lf 6051225687487578062860) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3285391) (lf 891820490170613828) (lf 3285391) (lf 3285391))) (node (node (lf 30239724199971) (lf 1026940568519524380) (lf 30239724199971) (lf 30239724199971)) (node (lf 101553901350691461298454544) (lf 8855419056655101018196) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974899) (lf 6051252713483388846100) (lf 974899) (lf 974899)) (node (lf 100059182235655) (lf 15571075166) (lf 100059182235655) (lf 100059182235655)))))))
set_option maxRecDepth 524288 in
private def p39903 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a603f8228845701fc115502580fe4092116c07f04590d6602e835882430164090412780b2049a094c059025101be02b806e811701ec045408d80f60232092c0590249048e02c812282cb01f40b2416380fa058a0b4c07d02d10d6e02e835a86bb01741ae435780ba0d5a82cc30720b101ae01d806aa283032c870513f84b243d289ec059033204fc09050d58332016409b90d4a277145401146dd8f1a1b72044c07b01111abe03b818f05861abc0ae406d80ae05140365139808244de03d80c101110d7e02e835ea26b067426d46af8d5e088a899c42b091d1b562d686628d5f1b5435746ab8f561aaa898c0d5025a0442897c01f0675409e0ea81f48da71b4c111469180fe409a048c69101211dfe06883d7015d1a6616c898881eb03d43bf8698a25b1e44383870505e944ae03f8247015d0e4e0408392838f03340e350df8122437c08951298186449a1cbc081072d449e02d8249015d44961eb84daa247026c13146938d260242890c289055d0ffe27183fe8d171a2c04847958f661e54305511f856e0aba863c0a90146431a88ec2d7146d446e2f38260a1b31a7c356472b800a024486c86688e1b09342e946f78f361c32358c6f70ea21ac2346c68d01210fee048872b07f50ffe04883ff0e571cac3454695849a17a205cc029009e02e40b680650d2a03d288cc72d05e9436e0ea90da8d071a0c34451178926107c2558478a207016c881511584960baa889d1012223084c887c6cd0f49440630a9100a21b0b5c177510b8f821bb63d986ec8dab1dfc36a510981860972873c07b0186439a396c7a10dfd19ce339872ca20f092410346338c664416326879f0f661ec2366c78d0d9919e633c8736a207092486351018c3618ca87fc7c10e8f1ecc3a350b98b2a1572375c6eb0f7e42e23d0c7a30f411cc63d98730a1fb0bbc33ec67d0dd543ee20385ec8caf1894257865685db068417650f984d20b7416450f78182432a3dec7bf0f7a42c234ac6950f5a1a0287ac3d9015d1c4e05f8712a1e701640d282a102411b4e04890d90da51b463d586d0a1e300ec83246c58f361b12341c79b0d0543be3df86ea80d300e403446878f5a1a1a814c60b0c9a40a43c950ed8cae43ae32690290f7943a680a875ca19b182c866875ca1cf010404450e5830a05bc04880870d161eac342471380f600dc044470f8e2619ce04886730d251a3e048834d0d1e1e6c38750e387ba136a870c03b2089437686e80908d3f1e6c34f50df8d3e1e6c34750dd8d221a8408850cb80f6432a34dc7ab0d35436e12a805b053e081a033c05700cd43663d6868c8d7f1afc0df416780fa059a86bc09704b9435606e8120a1a71b04868c7ad0d2943363df8792a0af01fc86646c78102415a338c6710d8d433e3e087758f661dd2866c251045505ae03e80e502d5432e01f8088a193025c04c82eca18f075410350c580b609540ea82088f17176433bc6770f15430e30d8655202f405c31850c1807a40ea85fc07d02d50ba61f084f085cf0ba405482e6a17b02ac17546e98b66197a33dc67b0dd142ee0ef81e10c2519e633c87a6a1731bec17850b782360ac285ac61d0c6142ce0ab817ca163186c84c508ba1161baa33ac7a10cea1bfc17750af819e072a856c629068e115a855c1a905d602b426c50a9857218f2853c7570cf2429638182f0a1470764011467d8cfa1bea850c04103e9427e3138656a13b0bc414b909b8df61b8e3df86e2a133190432b509788564256083844aa127043c14b47978f2e182a35bc6b70e671e8c39947458e8a1efc35946a78cf21a9a848c74d0eb21bca847c72f211b1efc3a2508b8f7e1e72844c5690c71421e066825ca10b19d43738296a107115c840c72f0e771efc39d507f8c2641f600e801f0a3141ee0f28253045141e61288226a0ef06ec17a5075849e08a2839c32b077141c61c383b8a0df190432985d70f7a1efc3c247558c62139c20bc7a10f461d52207c40f0136105a836c62705b20a52835c619083610f2834c00b003e0cd2833c1d7044d419602b806ca07f0c1c81f506381020f6c183839680d3015c063814300d11a863bf86a0a0c30d6482fc5490c25417605080a70045416e30b852503b719343b087a30f6907660ec81db0c25416602e83db06ad415e1ee8396827b031c0cc813d038941562f485ef049a414e1f280aea0a3038c21a504f8c1a119a826c0c700ae051c03341cf812a028c0e541c9839e025c0e4504b89de41261eb8414a08f02a40e5406b80ae0324035504580ae01aa821c0cd04c51cae3d5872aa08309342e8503f81020f6c1c7503581020c0481a503d87aa135602e82ff06b1134626a80ab09a140ee02b80cb00d540e61eb84d6a06f015c1ea8358a06b0ec41e9838ea0670f541ab50318c9a0bbc3d887b30df940be0f981f1004540b624b864506ea40ae23b864d0e8a40a63df87aea04f094c115502583ba089a811c6150c661484810c79f0ebf1ecc3af501f8466407632686dd0f1a1eda80dc645092e0dd423e5019892611e280bc79d202b1efc3de46358c2a187c31a5013857618f20b2c0ed02c94046306855f0ab6095c10346378c2a18da807c6150c4218d2806c4270852008a805c64704d20b44163500989261914255841f08ed400e1f59002a00f07f410946318c2a18c2802c3ed07e62f5a801c34706d1) (ReplayFast.packedGroup 6 0x2bc6c88d8b038611540918d70a41f10cc33081a102c5478e24a91e2a41b16ec05751f9a3de22f442991f909e1482e30f863124131cb417851f9903a0eac8f788bd10a619742dc85bb0cc21f2c038840d080e02bc44681a1094a122c8fc88aea40f101c27851fb87ce16060d684f4875747bc45e8853075616043bd88af240e47ec4465207870e47f2429c07500f212a425c84bf115e228c20f847e8ef7126440e4581918e01d403c80770cc2197416785950b021dec37a82cb10a5480612c85cea3f7129440e43aba3de22f48fc88af097247ec44d8619240222348f788bd0756191c42943ab80ea01e403987af0d761c9c1d583e7103a13d40d6817ea40b1ca43708236a40709643305201a3de22f425c86610cba0964900838706fe173a900d1ef117a12e48fed1fd091947fe18883b8a3fb19840d091bea3f747bc45e84b9084a122c24486610cba068412c83df0b9e16148e88612a3f347bc45e807500f2478c23d847d113612a420c841f11461194278903d089147de87786b2a3df47bc24f881ca3df47bc42951f58c9a17e431851f38a1214c28f7c07500ee47cc2fb82cd0de61aec8f751f38c8e193435e91efa3de2072392c7250e9547c603c807723c947be03a807323db06e40bf51eb8e9247a63d08630a3cf0f5c20680aea3cb13fc2c151e3883a11f2176c25105d91ae639286b8a3c301e41e6868aa3bf01ec06080aea3bb0bfc1ab42df85860b7a8edc393072e0c041e05147819e451a34dc69b0d094766287858aa3af3e1c8eac3631f05474e1259198806f00dc0454483833e03940b14165890605928e8c0eb02c5473e06491cd807a41128e5c13b0241472621584b50911471e0a98120a38b037c8e1c19702c5470617f846322c946fe0b1816701da12228dec0c900dd46ee0688262a277145c89d51b1849a46c28dcc5530c2546de28c8612a36b03340e251b3815207128d8c5e504c546be25f84f0a35b03340e280a904b946ae18583090c251b4e03b823f05861b4a8d4d0190669469e1ea8358a34b108c22451a38ef21d2423b51a1828e01ba8cfc5b90cb9467620e8476a1af02a486b519b819209728ccc0d12235465e1f0835ea32b030c865519380b20694057519189de07328c7c4bf0cc11a0e3418086a2c306648b0518d834e04828c5d09b05dd46262e1865ca2ab03248aa51878a1214ba8c2c5ad0b1d455601c9154a307093412e51818496421a8bfc0ad082145f60d482e4a2f70b0c0c7815ca2f3092c0d4877ea0a706a482951778a1e16428bac5af015d45ce125825ca2e30374094513f834a016489f46c1837e021c34386c0a2df406419c516d894219328b5c2a70c25414e12c9052a2d314242c85167a1a203da8b2c3e106ad01b601c806ca2c700e483246a184f6184a336c1130d4219b28b0c13f0389457e8778792a2bb008419b515b83b207d235fc68b0d7d456637a860aa2af09642e85155828a019a8a9c4a5213d45461629028a29f0f8c26a514d8076019a8a5c2e722930b9412c865ca28f13bc0e551458e0a1932898c1db0a4543e62968338a1db423423b50e58cf6182a861c0c5076e022a84fc64d20c31c141785019860a0c0c30947bf833607123ddc4bf0cb91ee624b87588f6305cc3d847b78f5e1d5c27347b5862a10f23d9c0c501111ec606b86ae8f5b03040e247ab8c8243b23d1c0b521c91e6e02e90608d5f08fc35740b981ae02e23ccc18722611e5e32390f88f1b190486147838c82427a032c04f00c9160632185808b07190c2c1457f8c8615fa2bec6430af911fe322847e88f7191423d44778c8a11da291c6170a45057603a815c82bf01d40af434d80aa0d321bcc07906f10d3e02a834e8403014c100411580a20452089c05102250446028811086ef01e41bb437b80f20dea043c073010d110630c8440888b186422244438c32110a21fc619087d088e03b82228ca7190432942c78c8e0b1a23ec64508f911e632284788efb191480c42cd8c8e0b32165c64705950b2632382c8887b186421e46558c82195232cc6410cb1149630b85248a3f185c28f45218c2e14823bcc7a30f2d1db63d1876c8e7f1e8c39f46e78f461b9a365c7a30d951a963d186a48ec31e8c3b047598f661e62390c7b30e411b663d986d88d6b1ecc35a466b8f3619aa34bc79b0d2d1a2e3d5868a8ccf1eac333471b8f561df2383c7ab0e351c1638387048deb1c1c37a46e18e0e1b82367c7070d9d1af638386bc8d531c1c35447578eb21d5a3a6c7590e991d0e3ac87428e6f1d6439b47278eb21c9a38cc7590e311aee3ac86ba8ee71e343bc476f8f1a1dba392c78d0e491c5e3c687168ec71e343b1466f8f7e19ba3b4c7bf0ee51d463df87688df31be43c145058ea214123c0c7510f0119a63d686688e171eb4385464d8f7619323d7c7b90c991e663d8864c8f271ebc326475b8f6e19323a7c7b50c99182e3cc860a8cdf1e4c30545058eb61412253c74f094d001633780048cdb19b4002466b8cd60012334c6690009199e3338004a28702fc01b8066a20f016c88351178c8a445a32bc6410cad41ee03f907aa0eb01fc83a507980fe41e2833c07f20cd40ce02e9032a097033c825438f81020e3a047c07b011d081e02d8206872302041c8439581020e52107c05b041d082e02d820a8413016c104420d80b60832113c07f044d)) (q (ReplayFast.packedGroup 6 0x18f409dc13f02762102954c17d100e005c04e81210e924aa2955c07b00fa39f46f781751b014aa6168883ca54f0874166857f254b1dcc378478b8f161d6a951c75b1cff1d8c28f4df180f601fc03e8d831cfe05d46f852958ee615fa875d0eb0ca9176e3ad86770bb54a46040807d0856131c248528d810201fc8c24e258c8e4a0a704d2911d31210603d807d105f359494a417d813a005c094929f02fa21044174df58c424a8a6cdce3102e6373a6b2cd651c1205cc6cd482f900e205c417862104d2043404f809d00f60b941688e25052e35941648d878dda1b92420c09d002e04a40be8807013e01ec03e82e5254a200c0ab928d231e210416b8df51b0e05d4741913d1d314a3604e809303964a32952c62104d2043416892a2a10b42143e15295a52a3a0a946c80302ae01ec03e928d1bf94a8e14b8631254319ec3d4528d9d1605d46c7417d813a027c172817ca2bf055c8af82c8906712fc279417d813a005c0be8120905b10541de417d820e027400b8129253e4a8486a8121027603c430a88070c8e4a34401882d0932055c20e87af0d761d340be8479037212a42798832a51b1854323810d04d218849468813092a0b44842874ea543435400b809d024204ec094882f251a205a94fc08100fa44ca712c62104d20b4484e48298cf210fa403c807105238926c6c17502da363290bd2170e9d4a7641a843ca53716b42f652998c2a18c43cf92978ebe1d643008520a51f1ea43184829802e0274090813b027e20a4094809f00f601f4172928f0372213c8c7886305b2359494acdf502ea361a6b2c16d02de3592947c07b251e3844949c1731b454a3e03e8e8a9c4b20a400b809d0252027c172928d1052027400b8129013e0b94049807b00fa43540e5918f10c60b6474c8dbf02e63892946c07b251a4a44168928ea52336fc0b78ed0a51f0b64431918f109e06e476a528d80fa3a0474c81b905a20b64427918f10c54a2e12781dd04114a26124927ea50f0f843cd52858c8216843ac87c124f54a0e10e879321de0b1a940c1e303ca184a93fc1d5041149f644d8396a4f7188c32a5279819a49de0cd80aea4eb179c12f5273819a49c60ce80aea4df0f8c1ae526d87aa104a935c24720cd49a600f88cf201a042a933c49520611ef63de879ca4cb40843185263885a0c2c309437b80b20dea930c4ff0a45497e024916e9acf0e741cd8d66a3c31854882900ea1ff1764553c6770f491c1e27e8501154d1b4687f847886f70174235429987c61972149c2930bfe0a62111c39d010d000e0c680d902b900061e6857b048202dc1ce80870d0a1b44383837906f6000400191e102b2088a92ec25505c9496e3ab87aea4b31634831525784aa081a92ac24b05c942fe07590bea4a7066c172525181320b9286fc05121bd493e02480229b230b9417382590f75233e2888612919702b404d8209001a411235cc19f01ca04a223fc3e106b90ebe1ed847e84cb129404283af0d720602045c0c30115097e132809904bd231e27e85209183106c21f48bd8ea21d72457c1331a81228e2b5863a913710ac245488d8b32195243dc42508911dee129906688ff0c1c1ac4237846e1dec46583ab850e18f219ec51f0ec21dda199c333001e0cf211bc47f113608dc1d588bc90a71d6c33b85de903b031404547f380860ed43e3c30106690eae24d83ab119e1864320807300ee1d6c36e82348e470a14298423790f611fc44d807900ea36448f188af118e18641d588cf0c821c8c44687c71146106c429843d087e0c4418c88c10eb61dec465807300ee1b7440e80f3046e1fcc0f482bd249b0a34307853490a70eac4678641106b1cdc3d747c7885612d48e4846507060dfc1ac4723918e01d403c8073062a0eb439187290e661af483588a3103a12d44294749857a18f223fd249115e0eac467844b0832108c23f88a30e921d3431284b30e7e1f1c22c90990ef6232c31e877b119649343f9810f057220d2926c77b11960eac467901305b220d2924c4250895484e1c391c88ef71dec3cf92128ef70eac46786150c821d643a3877b103a128c924524b8e621d7c28f86050879492644d844b08ff0eac467807500f210642128423115e228c259847ea48f1094227524585ae0b2a91dc61b0a120e1c244923b0b15490e21292418656113a91fc11b08d948f6211844ca477165491cc4a90ca548de3ad87730b0548d630685310a5e01241818334a467108c225522f8656114290ac26f051947c63b486d68ef748543bd889b118f128c40e477b8756233c30d8631242a2074252888d0ef622bc212807900e601dc3cf86d90eea08dc0f4922f070e231c8f88583118213ec918c32b0a6948be90a881d093e22f43bd88af0912123c25d922d81be058a3bdc77b242948ae20384f8a453046c15752278e661bba912c5090b15488e1c38488a4431aec3d7521f8236119a90ec09702c5486e2868022a4331e9c31852178e6610fa90ac0f100ea01cc909879f0d6a060440e521387564404467521184a20baa907c79f0c6147e6286850b004547be212848887570eac6c8c74b0dba01cc03b823490a705fc3e5c1ad09e50eae03a807923f210641d588af0ef611f21d5c3ab23de22f442991f90cba16b42dc85bb0cc21f2c038807500e610c4215843306be228c907848d0722101c27a819b23be) (q (ReplayFast.packedGroup 6 0x1746a64ce980ae355a464c2d7216122ee143924890f321e46798ce902de33c243cc87919da05cc683487982ea05b4675483b8fe234e240ac41b210242b23fbc49b09d11c2e32d82b48d0300ac03283230e161a023f8c36506ce3e823e8c83b01461d2404a81cd0fe21f4402c863d0fba4bf472f8e5510f204bc1448e108fe31f443a480a3012a015c0e692fd1a251f463a488bb0c7a18e415c80a3012a073402e805b00b2015c00a80070fee340c6a68d1f1a260d846a487d125fe1fc40878339261220540dc88a08fef017402d836511923cf43e8c7f721121f42464c05d00b20d9473981311dd11fde3f483f30fed21e6052809504223c1443c826290770ae494147f18ace15ac97187f107e620ec0fe88c89e4f017402d8f2690f3422443c52e38ace21e245dc63d057a22ea8e9c2111a6122ee31e91d30fd2028c04a81cd00b60ae445d92e31d7522ee05280950fa2422413188bb1f15474e0518095039a18f402c80570572397c9858d031aa2344c97f82911a8234c48e98d56a617028c04a81cd1cbe01649868131026608446f4828926154c3672f80591caa04bc708828904224c2e02c80571cb6345c0988eb09cbf016c02c80571a3e397c0988ebaa613017402c842308d122ee053809521121052418cfff23323e3a3f8c83103fa22ea3e8c7f10fa133fe0968cfe9bcf4c2409881331bcd4c26703812f1ca14c1e05280a300b6016417582b2a60b0b643c1930385de4c0638287c8a5ff06f441852fd90ea06f43ee4deb826204cc6f552fb80ba016c2d985608fe307f43f852e383721f32840d08108794ae602d8f24a54f084477f4879905607f443c528380b6016413782b0a327141c2af509d800e004c0fa4c6b801a081a632c057208a01bc00481c1015d2cae0c6818f21392c0684d82f08e3b183430881e68def00f483243c3801e005400d802106ef4034226432187860e6c1bb83210dee1c72571c3e306b12ac6287859290bb154493f471f86020e3a2d3d0bb040d0de61bc85a70f021c7a08ac18d01b2045242cc42d047b0c3c3094201847a0802378c1bd0b03482431b42a78c3a18842fe86151602463c3dd84bf059e09641538c371656217442c8a4115ea171c17180af15a61bc4571840909ea06b40e189b51246128c2c046f18bfa17e425092b88b0303cc178843f0e661bfa153c61d0de22874580918f0c3a1bc41538c650b020b3c2ff85f90c2a457a378cb01231e1eec37882a70b020b3c2ff85f90c2a16f4635915f14451bc62c08b01231e0b3c94142a79602463c16784bf0bfe226c0aa82c90dda1bf4580918f097e226c0d082cf054e36422c0cb01231e0b3c25f861d0c4217fc2fd8c3717e611bc44d815505921bc437687730dfa2ac4153c2a70b020bc2153cb011b2e10ac25f889b0f7647241ef918f03420964153846d25c6017418385bd015e10241c842a796021eec1ef918f04b20a9c8c984090c2631261ef8585061e0e42621c48308cd30de25f87bb231e48cc41992b509e24354153842308ca11248dc903c97e72fcc24a849913e12fce5ff84a314092c0630e861f18864a9c61b84b90cc2197416785950b7a2c04624928325ee10945f984a313ed4bde2ff85fb091612240aa837105924a942be52838bfe17e430a9282a54f187430f8c430bfe17f42fd92f7254e2c0297ac50f0bfe17f48ec858d06e2086c23b9091058d4a9e97a865d0b2a16f495352f98eb61dcc2be52f5859e12a497a82c90de61d3423c849913ed4bde30f85fb0bfe1874621865f0b2a16f49538b008e971dcc3a552a798924a9c97ac15713ed4bce09182b4a5e308742bf4ab18f7616545588a950b7a472455b83710af94bbe02d8209003202ba3a2c79f0ebe147a0bfc4790e8a05fa976c5b30cb94bae2118612a5d315c431c52e786324b9627f851ea5c710ac24483af08d94b8618b851ea5bf1094277848b238a492296ec57d219e194a96dc319249510ee302843b0a451dee28491690ef6162a96cc387077d1f1e298852f00921f1a96bc599067b13fc19e857ca5ab124c2568476a25f002c89752d383de08e2968c2d905e14b3e021808ea2ef020403f9176a59b1d9c3678212a5971d843c452c989f6408a963c6410c86218c9468856a58b185424f8632a587020403d83bca58318ac2809028a57f0b3c37452bd859e197a95dc1ef0a4939c61f685d69af713f430b90289aef39c46bd839b1aed39c61ce83a11ce14ae618a929ca56f496c27452b5884612fc2334d61810201fc8b4807b003600246b052b38e6e10f2958c37520114ab62ca86549be716ac2f54d639c0e37cc0b78d629ac30ce41df4841894a126444448079ac2210416188069abb37fc0b78d5c900f01ec03e880710814aae1178db4a553020403d84070779380e30a86329be313fc2904d97810201f425c848c9ac301fc6f88d6102de05cc7014d619be201ec03f8d6102da365a849c37508ed35c6040807d1ae13a6631690929bc713fc10e83750b0535c6212848e900f4aac1488de31c8e05d46b8417d821a0a5a09dd2a902fa201c00b809d024204a404f82e5255a3a6409d82bd10494abe2b58638a267151c3094e998c7a2094134808100fa3a6437a82c902ae44cc45a4e9980fa1f2495788b502ae3a62957c08100fa10ac948849111b612a43c152ad802e02740908803107a) (ReplayFast.packedGroup 6 0x4dce311859f0ca54dc6611859f18354dbe2cc85a1173130762cc85a118392fb625684af17d94b5620e92d4a6db4144309536b885e184a847c41d23c6423c21e53698b421e329b3cc7f095a31b29b2c72d0c6142ce8598150a6c7165c61053618a0245629afc3470a7d4d763bc87770b054d6e16b8b24a6b30c64835535786ae158a72fce5f173d4d563b987c50ca94d4e0dc9209a412403a9a8c7a122014d3e2cf927aa69b065c05752378c8648da014c1b900514d2e320875926931e7c88053478c36408a405c01310150f3630b83cca68b094c2f5534385ba1e5c9a0d10b0ca90f3632184ff246d05fe24c817e86f30f341bc51c7834e471a369c18f0da54c56311931498cb031c632432185f20c82955d2ab1e010b7e11f82dea67f03340e54f338c3e3cca781c3e71e054cc606b9330a66b014c99a531fa63e3fca93cc24b24f102e609980b88e8b068c3a25333805a4cca99ec2d90f054cee24d88c0a28f06748a3479980a21e62342c54b0d094ce61289066a58f191c96341658346059283dc58720f540961279024a66f0e4c1c884250602113a997c60508f94c7612980aea6330fbc27346798cf218d2988c5670c714c260ea8206a5fb1b6411a529383de231a92dc249041948660f78215118e47563af86c8a3970374005801f24660ce28b3c1d50415446e2ef8aa70c6d434630882b0a167049c8b88152a0eb0314046420183a6080280bc42b098e11927d0c4c711353a2e24a8e8a9e870c6c9304f338836116a745c4a3094227526cdcd9b1d45013602692931d153c2e314861f0c4a324a4a2c94509322392781c3651e0539de72f8b9d0b2e2e8a72fc59f0b322e5a720c5070ab537a66ab931d1fe5377e23182b0817f4b2c2ec4037817e00da6cfc03901ba04e40854d8f83ae07d2675c063130d33a6212848a914b068c91648a1893242ca418c61320321fe62898022839f186c0e747e98a9a2b8a3f2c1dd20e91f46063806e8f9b1974175474587ba121426b469f857a18ea344c515070a162a2e6c08100b20aa485d8613061e008a14ec0dd053a472a2e5c5cb015a1732342c60d2176092410444eb808602221bdc06f20ca026c007835684c7187427e87450c61004e02c8ceb00260dec1b28e771cf2098c732437b80b2015c6814113850a14d207cc1130d3a434407c41fb892a107421e41cfa02e194a088c6750c6d00a692d84ec802b10d43094013802a33ac34283650026029427c90871f15004e3428ceb06c600a472086850026029490c81111df246647654111825e4cbc02b80f100b2052c3e6804d82ea05b46c74013802a33ac3428e41025e13bc1bd80130fca11540264029a6324752009c01509de0dec0d68ceb0d0a004c0268029014f446431b404d99d60d940528830805311543444015802a1a14720812f01e2016402b87d1039e1fe200ac6851c8204bc07880a3012a016402b80150fd2072c0a54015814e025434f8411073233ac3428e41025e0d9406a80f100b6013431b87a70eae00a498f8f45002a48647fb8de107960bf4059811109d613b40c9849f03f500a605380950d3e10543428ceb0bce475467586850c6e1e9c3ab80a7012a1a7c2088399082a3904097836501e2028c02d804d24322284924923309a600a41a08455068a3d0c6ef811109d5228602d8e5f21391a7e3428ceb06ca0d8c6748fe111424c2402d869f1e812286675868506ca0d8c7f0805b1e8233a472080f1014e028c01484551ff2134c924869f9cbe4c42014ce410d0a04bc675836500520354078805900ae22843f2863702961e9c0d6875709d613b499b849b093e459c34e4689857a2292342c05725fa34c2335c2f509da1d5c38141ff8c220ad2088c02d00e603540c39333016a1a24342869f0cd61a2c0ff81108027015c69e8ceb06ca017402d80070026367c7d08f331f7608446c58f0a9b3f33ac1b180a5012a01746cf908122363d8a6cfd33904c6367c6f45339a5fa3db299bc19308aa044a675c05d19d63ec200ac015000e0ec481a92490669486600390c29e4f064c0884f039fb60d9c7f847438c3e115c3a1921899d733ac14292fd00ba3c9c1088f02a66705d4999533580ee074c3345333816a021a998c02d02e603da997c0a30022058a996c52f26571834227532986564c92971d2e306d5098e2f38262a64f101c95c53258a0e14ba339c7a50c6d0ff633983fca647087480553158b3e14fa987c6790c6d3906720930f050e3882987cf6b1c834c5472080a523323912720c05d261e38f41b28e40a62b4c8c1439314a647029414391991f7d4c5602e93151f624c861b28fb899d34c74674531f86c63f9a98ec3651ff54c6e1088f44a63302948cc8fe6a62f086c805483190623fe23dec7bd22014c5602b8d3c84c7029404a8262a6271624114531184223c5a987c05719f14c3613c8612a617141c29852ff8c1a11a297ec0a5012a0972971c7190f4d4ae62bb85752507141c29a47a380ea1e8a87cc4fd0a3d427684e82111e82179c795509d9e2e179c78250819f560d8c7d94fa19f5e3cf61b18fa49cbf005400390f89bd34a9c95c4d9f8a5a42726c5c52d03e907ee0398027010e1a24342869f0d1607ec0884d399a723a1c0b98d9e9a7305d40b68d8a9a0f04c46f441cf839e052a679c423248133c630d865299db0e1c2c54ceb80ae)))) (q (q (ReplayFast.packedGroup 6 0x185c3218f42aa0b18c4810d0211be1534e39d879ca4c3534c930550386360c645a5550186360c645a154ff8ece1b3c80347258e4a0ea2876d0ed0eb94fce16c859927e553f605f8df0a9f71d9c3af87050f0e53e617794bb0bb11b46312841f09661b4484c54f78c2e40c2a7ac761118d0dbe031836f25751c6638c87648e730ae439c54f3808a409a4aac4ad095e25529aad35529e313fc2bf54ef8c86076c97254ed8dc21d9a896d12d0bbd53ae2ef94e9a9920bbaa73d0310eb20b3c3c394e5a89a197a94ac75b09fe4a52a71c5010c56165ca70c1fd0a81537e264837f091953761ee84d2a9b70f7c11e8396a9b3478ca6bc74b0af9535601084349e873d0c3a7436f8eca1c641b754d3a11a1d72a68d1ab06bd533e30b93bea99b0c6ca0b54cb87da0ea22d3c2570b4d532633b8700a98f02ac20854c58b2a12a432e54c3885a40baa60c0e9024952fe30c94b8a97b176c81894bb8b2a4af2553caa70bbd52e60de9450a96f0f741c954b5885a184aa59c59928bd52c61b891e2a95f0dc48ff54ada11a11e2a49d08d29251e3e3ab878ea95712a416786608ccf0dd480d847b0c0a12a4333857ca9530c440fd54a78b324e4aa52c62316d1528e3a88784a94307542af549f8eb21f04329549d8c82190c64b549b87ba0e42384c31520d5199e2ca865c8647199c3848322a933141c2995401837a0bd25d6d4011759525e2548476a92b12a4976508f86ea423aa49c41d2035524600680210669523e22f8612975b2eb424e849317552eb65d6849717f152362fe929ca917141c3095489967a12745aa54558c865152a43c4a9281129d6310861d14e9418e8318464a90b14042a0530fa61e110286ad0d508cd520e24d849518b120b603d808101260284416548188364a723eec0130fb9423e24a908e89c73fec77c84e31ffd51fe2498c00a71715d49c5547da1820ef2a3dc61b0c42187455a547987ba0f7c32e54778a02165c2bf54758136134aa39cedf1f9e138c7e954718a1a079a891c0ad224551be3228643152547d63d491f4a7574eac1df546d877e031420a546b848e08a2a34c0ad09a503de07b90d3a1a606faa33c793211a406aa32c301072133c62cc8cf08c7f159c31f5463a6061952a30c4b319e1517e87f9100a8bb157c2ae945b87c60d5aa2cc4af039d515e2598652a8ab19043228c6ea8a71914a0354518eb2513e37e82f4a89b16542ec544b861e14baa24c49f093a2772a23c301072951162b985eea887107c23b5441952e0b6463a543f8a26184aa1ec4b3095a30f2a1dd43b18b21264509543b8926127c50354358c1a50d2a1cc2d90f5550de1f584e6a86b080c2b154338622507aa18c42508924924180942f808e0cdaa16c5070aca14ba5f2c61b0c3a2f929fdc50127f5429635d90a4a85750ac4f0849d142550ae252849f17ad50a616c900f273a1e7427090150f052f3e5e7849d093e27625e7cbcf094a282a5ecd42917b2129450a5429893a127c4f15427884a0124022844ea84b0b6481850cf8b424f8c867927aa847300c24b8bb893d3508c249849913d1508e5fc849f13cd508633a8630a83f4994972541d8ec64a4aa0dc6452061506618c9417a5ca4ace9598764a82b1074a08c41b1871402625194108f03402431847118f021c429edd3db0725504e18d929ca823125424d89fca7ff0f4c9ff540f892a12845e6540d8ec21bfaa05c049067150262d086230ca5501e20e929ca80b0c6c925540383de408aa00c4950942126c5e053ff880e0e4a9e0c6952781441e0069106a7f70d1c9fd53fd893626529fdc6310f4a1dbc29f53f989fa187481153f78a0216849af521b8a6e14c4197921aa7eb0b3c17746958d2a17ba9f9d30327251c3638685ee8d4b1bfc3528134a53b186494e53f1880e13d239cc5690c751aa639c86a902694fbe20385e8a7db06cc17a52f98b2a4be29f5d3db07214fa6020808e847b0c3411e53e78eb61dcc9f153e58ad617a29edc0ad01364f6a9f1c5010b4215f21d6c08507594f862f485eb27bf09249eec0d104b93d0e3b08f42a7b709749e54727810a1ebc39383aca7b30cd429a53d7a7ae4f644e8849d13d14f6624f84a517594f5e250849b0946275a9eac9f3094a2eda9e9c1b9213d4f4616c909ea79f141c2b28530a79b06e49ca53cb87a60f7c2f653c987a60e4241ac83508894f1e18383db07214f167e78fc706c23f0a9e1c5a124f54f061ef85d2a0c341843e44875802621d29dfc64309fe4ef60ed8520a77709642f653b98c8613fc97c50098f3e1d1c80453b787a610529dac09b072d4ece0dc81b312cd4ec60ab89c4a75f12ac95b53ad8c4a12cc3d553ab872e0f4c1e053a9837223c220bc4e9082e18c29d3c7770ec24b929d2d1c509e54e8e1689208a743004c440539f83724e7616c9208a7374ae429b5399a1220b329cbc61f0c654e5688c8630a727189c16c8654a7230c3c1cb53898a0e158a997c7370ec917d61ef8253271117ce99785f30bea160c3a5847ca65f1e4c91b908d265d4e3e1cb938d861e0c04297538b83ca075c2985389845200841cb5351a6a21f0a9c3c60d08c94e162cf878c82d7067c0b55383819e10529c0c75926ff1e7c31b485990b20e5a9bec5671c81060e0dc8182a44348840c1537b89fa4a8a992c56726494de63ba93778f0e175a9bac501246d) (q (ReplayFast.packedGroup 6 0xd1c20f8ee91ce6115c09887410e2e0db2b24c7b9059e18d43d4870505e206cc4cd5647881a1eec095865d098a049c31e828700de33e2b22c65d0f720e64b148839106e197c8bc8a550826032cb1bc0631a611be637c85a8ac53130c1ec865c8f7358dc48487b9057a2ae2a69c5c90cbd1ee6b1887b92c5212a48c78a8709722a4c20f94d3156e187c1f38aa7954e18c2a69d18f150e1ba452a8aaf215a534c85a5629ac5613ca3dcc7b9156e0b3cb18946f87ce53aa3dcd62915721854b18962b0c6e1e7c279840714ce12e4549946f0f7158a6b149636ac87179c2ba5637ac6258dcb20cfbf2c7f179c7b5563d8e0a0bbab1dd2ed0b661ba42b291790bd558e6a8486e8ac6f18f455c962b2c6e1e243d086310c3e20cc5435637ac6258d61f385df156d1c262508708ac67011c19a5631ac5613e2b17c39b1de143d606790f4ac5758ac929562d83364522b15c4bf150e12e4549841f095206b44cd849905ea1bf43a3847902ae28fab14c2bd1211494e32e866104b2494a906c5b924191ade24c841d01e610fc35b88a0ac4f09349395625897213d2274c1b9093e13a2386c70d0bd1588e7148d3d025e39aab10c58d204a158ab0fc07b01020efab0ec07d0102123a98fd31f1aad586e1d791a70771586608e92feac2f047423495b708cd585608e82b0ac2756149b55611822e0ac2b07c2d105dd487e08d921f2c1b184415745b586aa16d42ad560b8a160ca429756098a6e14c42858334a8a71254a294cfd826604b467e554b8c36552ab03c4a909e523e616b88f89a0f14243e38d06a913558c0a44f1da912126c2508b429e333c4c78c8f1c97df50f45f78c58ac0b3cbc1088d349a0714346814c479e16311a98dcf1b2636355ab01d5890bd958060ea90b6abff09bc46755fd8b62578c2f64de7843a08ca67fc4b5113533de6f38d0f19fe33da1b5c06306d557ee1ba90ceabf30d1c62855f78436055416555f58c8e190c59a55f38c8a191c58943c386520f0aaf8c5ab0b19341ead58d069fcb3f94606849d176d3f9624d84a117ad3eb67f28fc29f533e5c7d486511f5957be9558f4aab970204ae555ed9e9a36e41178f04abd70b5c1644f198ca23c62af4c49b09d93fa6049809f04b93f967f286511fd1579e123822aabcb10ac30955d5815a5752af1c247049a1632af0c509279e16ac935858cabbf091c11355dd843a0b1aaedc2bf1f39531e04b94c6833f067c09155d9809214ba6f9c5651be5575eac99172a30756248c155d581360972ae9c1d7045957460cf80e50241573e20885ecaa8730e4aa18c4aab9b0c3421a55cb8602008aae4c4a90f79571e1ca850b060214d2683cd0724491e8e1ce87a29a0f1424ac68d03801a00849ec4cf99a0638446838cf8ab8b07f46034d03ab8a340c0998e54ab8b04b40978d12ab870c341c755c185620ab40d28122ab7f183429a55bdab52530e9b594c2aa67025ca9955bb8b2a1632aa5cf0b2a9556e608d90b7055e45ee12a82088d6309642e942df81ae45ec35882deab6f0f841ac55b596760b4456055b3815a0baaad8c615270156be16b82f0ab5b0d9c10c55ab8a1248942c881d72b1956a61378612ab4f0e0c1dc4f85871a4892697cd2f1f020d8c7c25411aa52504460052a7a54e38c2ad2d5850c25568eac58612ab430b5c517559f85a22cd2acec6192b21471e8e38148ab3708b4ac69224ab330b5c57b5597856256560748612ab27026404b82eaab230b5c942558f992e087459d558d8b2216c4113558b84e209cc011558584ea5612861c0432185562604c809b0ba5561e8008fd50ca23ffaac2c2770045560e1eb8410ab03095c104557f9ebe3f541618eacaafb06f4abdc49d07d613b25f7c4af18712fb65f68beeaaf32ccc2d08b2caaef10bc13b8612aaeb12a40e746598cb249ec63384ad18f555ce30882acaae30b5c16c8a34aadf402c57b556d9622402c54b52a7a54e39b2ab5c2d7058d2fe6168892697df2fbc2598bf8a54f04bc6a0495592aa257c259895692bb2594255895c9e4b3c949538d26aad30b6416b8a42aacf29f48058af8aacb047c23640e181c2038c30955378c3654daab1c19b05d555860fe906caabf2afc1688b38aabb039c234555b85ae4d3aa11c1fd18f533366668852988f1874623540fa81e508aaacc43107210df61de91db06fa1b1aaabc5992aab0b643c65553863253baaa8c41d092a52b2aa7c6b902955536234918d08c9498627f92e0a037498480d554b8c463112aa4c5770ab5551e17f835aaa8b13fc2be554386ea2ef2aa0c2d905dd54fe30b9380aa7b0c44131552f863654baa9dc4bf25d94d7e2cb935ea6ef1d7c9bb54fd83de53f2a56d4ad0f2554e6a768238aa6f18943138a8aaa6b4c0432a506185b241849c955338136136aa98d531092a125c5db5531980212845e5552f86322d32a96c317257554ae18d8319168154a620e841f17e9549e2cb9506aa4b102420080aeaa47097c2bb8f908e971d2c80d55218c2a4e5aa33c643092e519aa8fc6130ff314443fc551da87e008aa8dc62128055466192844eaa2f108c227951580920cdca89c02103e9500e27f9402aa2319cc2905351a6a2195aa87c049089d5436024915aaa171b6437e55098b664bb42f591790bd119ce3b18672a927524c3ae55078c2e1e2a9d3d3a729e1408681086369e87) (ReplayFast.packedGroup 6 0x1da4b67439f862242e44b384ff10ea25b4318879f0f4a1dd433b858306e20e7c49f83b907ce177ab66d0b912ce185cb6694eead9f0874166858302aa11cc7d0895ead9b42e44b392e50eba1da427f891b043a160c1b888eb0932128c4af89472d97109422596c9891e2294244524ba496483ab63c6130ac60a9685d82a4ad8b16f42ad515d801a4572152c255054a081ab22c03f011d21d6b22831110ea183485c896712620c642248946ac8b21d4287896b0dd242e44b392e50ece1c149fa48758fd621d4b22896f2c7315a4b1c5645a172259cb5f896b0dd258c412896b30b664bb4b1082272c8a4162b5fc1ef204142e6b5f90b90c7225ba85cc8750fd658ec4b696bf0a0e4c2c0f486370f4a1b3433b82130bb207dc85c56bf8ace25bc43a87eb2c7625b431b87a50cee24c4b5f893f2d830fb42ef56bfad7e106428388750fd658ec2b396c1128e109c214902f24615b064b7896d0c6e1e9433b86cd0f3e1cc449896c103d214b410c825f0bbe5b0e1b38f82ad834ae4188843d094623aab5fc56712de141c31b87a90e0a184c13789032c1e246ab5ec32b0891584eb098022ac7716cc2b2963b0bd1589e1f29626ac5316f432e5331899e1982950c2dd0c4234049509100a1a70f941ee91d89c9716f42ae4d0183fa58a21e5cd331e5a0844783404f809e014402a8d00837f19748bc865e81f7187c255875481ef10dc0ba84dd005a03ec0d680f10c9e137486980b5005a05d407b923309f2492427983cb07ae136c0d381a91c9503de06a818701ed03ee05a818901f606fa869c175016a4cc40c290d2903b010440e50ed892a107427f831b0a3e0dd487656bba4665ae60238448a10741ac20d9082ad630b7413482c6a127107c84956a98b3215faaf8c50f2be13616b5896a91b09038e06f80e309155ade2cf862320dd5ad620383b8ad6716ac8ec56b182ea36126c0c17502da3602b57c1d50556495a349c189017a1a4ab56c5cb0b9e0f9433050fd84a608a2742c62b03fa4b02705c3d506b9380680582d121f937e698092d09bdf13c406784f29b3b186425187589b1336240b9816d1b3936266c481751d0935a66fc8d689abf37bc6af4dfd9ade37f40b78e109bef37dc0b78e0a9bf338340b78df89bdf37bc0b78e009b0b36640b68d84ad57007c09456a982e63a02aa8c1572aa15a9e69e81311cd55a9669881311cc95a8e85d82088d87006c19b4697a502089a07dc6c30d2e03eab50c3dd0e3d5a7e91981a7089610a4091569d860a0cdab4dd28120f10f2e279816508950d360c48e4a80cb0bf41e5834c804f009c03256998c42187c5255697812e02ac209569581d204a2a32c3d328c95a4e1b88488ad23058cb46c00b2d195a3e13482c89bcb068c0b14cfd834e049a67acde519fa33d2b46c01f066d5a2e86084f8ad13032c0375687941a06f44775685939e270c25689c0a073069c81c56838a0e159c29841dd83ba093c1035681a61200ec04c8066acff4ccc10680e9015204820cfc0e5033d0f6e1ed830706bd59f6981934eacf759ec50a81b312e159ee0de81b911ed14ceb2f848f091614ccb3cc301293559de1c3848eaceb12e4245567381ba0492b38c257041959be0d28126acdb046c0a8566b8b66156ab34c49f256d599e15c863aaccb141cade93ceac030adc13796012b714a6630b92990bf617e49de56638c36190470156618c3a1684329565f8c1a122c247830f29351aa63548444acbb1974263965b87ba0e3ab2cc61108cd595e287855cacab16543c65653a79616bc2c55651859e07dc156564f8ede1f12b26c38d0911592e24c8758a6971854252934a8d6709a424f91ed05a21acc87782c8ac9318542529380a6f34de42be50638d8e418ab23c0492b9556e615b95b8a123424423c52958c2e4a52842c627210a1e0ab22c45d25014cce85d820a8f33031c27c41e58456089c0f2858a8d374ccc34d87989bcb04cc0988de4ac6f14242c656358b5a17aab18c5ad0b191c560fe854488b31cc438a442181aa108422c562b86e2162a98cc49d2631445e0ab911681b7036c06a843eac5309a414a4fe386c63f8aafac6ed058d506e167941aabe704bc0968d14a7ff128c7014829905218c2960c26905a20a5295ad32b0a69476e9ff91daa0131564ac049e9a01227a22fac5890be94a5e32095f2a4d31904afa5203804249a286ec643258139ce30b92b69657014486e4aaf830a2caa53bc36700560192533c6170eb120e6323849b106b186441a48378c2e4a5a3dcc4970e9d0db61b696308f6b15842ae851106ad1d060d986b686db29543a08a870f6a1e243c8873f0e0a0db43dc84a909722a4c20f90ad155e17249fa865e8f73480c32e436d86da299c2038ab7106e20e4a9284c50cc20b3ca3747b586da299c20396348e8358ac419436d87ce1ee4095962906da463c25f87bb04b229543a08ab70b9e1ed455c863d0c7215342358465085e43ca3dac7bb0b2a175c3c387890e621e843188c370bfa29dc25087b48e8320e41b687bb231e10342f0913f256a29dc51f86190942191c31c938115710db6b148a870e8229541b685e10b662abc1ae83471fe51d06b1483990826034406587b92c6e29521b6d6452c560db426284f286db2954b1587b92c521eec54396471572187c1f3812b024e592433186e9095212e4557835d1526))) (q (ReplayFast.packedGroup 6 0x5372bc5d5810b195e261a38544a59735546ac86511a8148866a883671a99328664f8ca12441424e27e85d72596147a392c49706ea1c94849569da44a5a742c556d5ae965b54057577780b65ddab53d6a71da95e1eac5936b205d5e1621196bcaf071654b1b4533a3e614cabc0c21d2d613b3e20d831b094210f2764c3870b213afe0d98ec91d9e15ec75f56fb8112026406290710451520eb7d84a3093e3032a3fd48328fe303293bc3b90d171ecc1df43c78c1e0ab20cac3c7032a1a2a5fcc25924ed23e647c82d917f15dfe7a7822f1e0d5df62e585d107be1642bbdc38123b15de604c8206aeef0754927577584f6493abb9c3b108255dc6123825c91974114465974caedf0f7c1269754aedb142429a576b85fe1fa2989c25326255da607580ed2ec95d9e2458396aecb155c30957638aaa184a1ffc5870c25062e0c583fea86b09d4a1a943eaec309dcaca575f82ca5b1abaec00f00cd0c1e18387e8aeb71544104435f87c60d7a6c5c1d51b150aa602d82a90c264064074900d0869468606391a0aeb346ac1ac50d981ce56521ffc3c707fd40de86c9036aeaf15444658358aeab015c06480aeaea746ac819524fa032493aba8c1a70245519604d9044a20f441c822495787ba255a94ac119055d48361d89464a1b3003c81d434f8a7a0bdc1e7834e8007045486c80029c7302bc906919f07ae17b26a8cd511a920d947f04d5186c20d8c6a84d858c8638e232cc6550c3619626b1c21d25292cbe6c28d62956b2cbc1688ab4ab6b2ab41688b2694770b6416b8a3a947b0b6451e4bf997f223e647c890eaad355a4ada4e3f823e119a71cc6450c8e2c326b6cd851c39359e6b38e389ad735ac71f83a11ad935ae1d2839b1ad55d3e2b985e8ae9b003c1ac574b8986467aba4c049067519ae24f866aacaf16acb2b4f379e1e3cdc1088d3eae8f0704279574585ae0b6451c57438c4654d2ba0c28507955cfe10482b4ab430b64ad0573d94fa0b4457c573b960a0b445465739883e115ab9bd5e30b6217aab9ac6410c8e2b5ab99c17925a55cc6b988b43094a270ab98c49f093a26eaa52c62529495cbe21e972d9cfe1cd251ec2d71479352e1b283611a955cae3e38332ae5300340108338ae4f0a1c2255725894612945d8572385ae19fa455d0db11555c460dc88a0a1b7141c2d997110ab522ae28385b325da436c2ad481188de22ac24b8810ae431854818571f8e0a4432b8ec1e92e370adc90a571984d20b4471248578c8e190c42b566b80fa0204246807b20960ef2845c60d2cd537f620e80f3087d36c6807908b2015360e10e808100f601fc03e80851b62360c1ba815710ad01360268dfc913322644558817092e124cb8c48999ae2221eb8d84a3094a127c44392a911315c6e40984a109365c6640892a9103122ae24f849910824aa4455488b8656587a444d7191116124c4445719892e127445541cd8ff622fc6b8889f013a024c00b8009039a06f40858e1101e62092b8bc21d10c15c560839232ae27173c32e54d786ea535c23b50db8a0e157404e80930dd250b49e785eb21b6470403581cb02a138561178e14ae23028400d85b30f760d5a9dcc61727713a6e0ab8e9a9563020403f8ab0ae1f183c2ad4e7b843a38026ffd0ef201537b676881311cd135766ae8dec9b27364c73d81731bfd365624f8647037251426b4c1731b2934e669c8d688053127c014570d80f601fcaf7570b813e02741725709810201f424656c58a1e5b12b83c09f013a0baab82c3af234e0ef2aa8c5072aa14cae195932b24615c0e32184a50eb15c0630f941eadff5bfc4d6849b134d5bfe24f84a315d95bf600f84311bcb123c6f28488adf727cc24d8a12adf3127c24d89eaadef5bdc24c8495134d5bde4d584a315d55bd6b7a8b07093e26aab7ac499092626b2b79ca09093e316ab78c37f096e1222b77c49d094a26b2b76c07f010245a2b75c4c70cb954d616b95352b5d5ba630a878aadcf4a2c342858cadcb127c3ac56e386364b92a76c23929da148a8abc3df22ad5b861b89544adbf449c2ae47718cf61dc2b6ec0bb12d15b6e39690b4a19b433428f40878d0e021ab6cc1c1098213cab6bc4cd233d5b5620696d4ac4f589c2f456d5838613e24aec95512ba25c2b69c5770ab95b46313864105ba43aaa70c50f0b19434e31594e0837f15ac9f281bf0bd542e6b38925b0bd5228e15c88a2a043143c53bc5bd0b1921d60d484d2817742e44b396d101751c6e168867e817702ec85c89670cbe19740f7891b0e365b344b5471b8a1e476486996210b1a0c1c0ee969b08ba4d5a33fc647206119ceaae954c873f0fb442940bba172259c0f790b912ce0e7c15c896f204221d44b690b912ce14e432786730a4a14842fd86310f4a1b3433b8219042617642ef80bb14ee090c1e4867f0e3616a2b68c5bd12d6246c0f796cd843a37c4a768232873f0e7c31e896eaaa307742b153bf83de37c24afc2e30245255e1868481072d0e7e1cf896b12ae240c48d86470a1e09bc30985bd23b242e44b386170cbe197417184a921a612044af84d325d623acaa8894692af0e7c4b585bd0a1e1634310821b0c621e7c376900b123524fe15682b1034a565c9758122873f42e44b38617073e07bc9df439fad9a42e44b384ff123608741cf85ff0c3e255c49f875d2d9f07bc290493fa1de) (q (ReplayFast.packedGroup 6 0x19049e853978c324e5a333c4970ccd17ce32285f2aa1309dcacb54dd8c86541aa0cc49b283147d630a91f485bf063c16f531d8c86549a97dd2fb2a11311e30d8c4684eb09d4a1f522196c62dfc2578b7287c7162c2c883e32639428e24294dc9fb301148514249849249ca7d7c3d32ee535466a892211fb120ee41d8faeb05f34f48a08fb8b05b0954106572d89fa5cb2c15d2ed2f5a1ba29d4c1bd275160a6323909ea497127418d924ab04f56bc396c72d2201609630482c8a91b126c801d48d1c0519ae0dc866a8e331c64801532f89fa3b3c9978c54853b0a7431e582385a2601a708c0f31c2160863738294b03f12bcc07581d8c5a0d1c27e81fd0a85606e30b9450b0331d641f987530bb65314273538585ba4e12c0bc0f30d5160560ed9292b02713248cf572dae5a41aac08c6dd047103d60fe8216812303d4048580f837237e2c06d293281a0bd23fbc1bd0fed602e10181e6b013181c14a47158c5a0d1c38a580784d23a62c02c619242d4c0631282d7221a4c0484c5803ae5a4d628b8d69522e2112ac00c49902ae52b287fd0ff0c615ffe0d995aea80b1284a0252f18c324bc2bfec0f310515fee3829540aff321ec90691eeafef0f645fc515f84d2457abfac61709fa076c97057f3865650b2bf8c4fd0a7d3cfe0fe8f3e9bf337e499e5221a4423fbabf7c425284e456abf6c4b90cb95fae6f7841309e15fa627c90c102955f9e19997e58672010c1de57e3afc632442d08c94afc716642cf8c8eafc3324c64c8597192d37b66f68d348a8314042d08540afbf02bc26497dda37e123280ec085094a407411c57db8b7a47624afc2ad12be0ac2becc6170c322d5abebc3872d9210cc0858047007e4b629bbc59926ee4b92beac5910b16094c2e850938b3e424ab13d6270bdd435686a84f2aed711a406e954ca02f405cb75976b10f5397615782b104aa5a8a68dceb71cba04c468d51f782ae06cc16888a123ee5a3abe9c10f1cd15f4624182ae995f043c65757cf86ea1d2c2be57cd82ae5a3a14ec423246611240238337060a0bfc2328469034e0a7497555bd84de56f2be5c49b0c325f26323909f29564ada84dd09b05295f1e85d9580a28b32dc8a257c5859e1992896c1b922591e5632382690f295f0e26397c18856488a869c76d21a54ab627d85fb255a1632bdfcec90c1a59dabded3dd0bd1195e16b8656af7744ec2c85503aa062d7418b8bb4a86f1274a1b57b989fa18a430557b7884a0e1cb64844eadf71424764976d25b2075c02096faaf6b153cb3857b38986171e2e3865c9cdf35dc73757b1a3560d5abd7c00d003a042abd6c25522f946ce04c91b2af570074010949124360ce2bd4c04722dd5e9e060808caf4b010c8b750e9a1d24b92bd1c6470eb145268a48660a4bb069492e57a1837a2b2a928c19b24a2072abcfc093013a072abcec21d28ed34063a786010a3d1dc6680877121a55e6e2bf92a5058d5e6629791870a164eaaa8ec26f2bfe5472bcbd1ab06b51a86350863aaf2b10cc218902eaf270b44375900aaf1f2fbc641578d87da44b2bc3c021044e08b41298688adb30e1c8c24f699a4e3da41b38f629d6b3abc68682111d69599600e800b03e902fe2cf80bf252554e6a9c8520abeb191c7014f4789a206a43744f1f861e0e526adcf471e3e08446ad52298b5a197a8bac2d103664822811d1110c6116c62d8917498ab0c6c28f4c358c1a07cc198853498630cb42274afb8c02408a45bc26f056e040c146484b909622dc57d865e985f09bc15b922895f730bc57d8b07059e18544f4867e985f2bec3108a8f160e0b3c30e8c530c3e30bc2ff84232b52143c62a82ef043a57d437e4afb916e212c30f85ff0f76197c1678afb299230c417786fd0dda0b1c10d9637043a30d28a9c1b322a554460d98580a9d317f42fc84a3242d22de425861b18b6186c45b8c61299317ec971c1ef2a213d5e9738205152709bc15b92292db20baa45cc0450076053a45bc61b1172187463486211532187c61d88b70a0e2a4c0fb820504de3d5c08d82b724524b8c1a985510a6207ccbc352e388d613041754f5792ca2dfc0318637221e085a549c61b0c422a6430e8c690a0e187c61d85630aba0cfc1a98b7f15263d5c18892e712ca018c9718636a5cf09bc15b90b69eaf186c30e8c690aca18bc95c4a938c3622e43108a99116e09bc817861b0c3a31a4283861f26d630ea425c84b1525315e7cf8f5705863a7a549c6210c362a6413788b90c3a31a430f8c3b116e2a4c63985ab18de315c60186370f3e1d7ca648c6125ce2dfaa64c26f2cc9315e21192332d76112408088309527165487f863694030a1c91948b3a9d21762425d78d140216cc62b884b18aa16542fd85d90f0e1dd42bf821d160d22c61e083bd06020e5a425c5c70b92187c310884b116622c461a8a93097e463c1718def015d4bc6251978e9097172430f92f11096463c57d484b8c3e2bec32d884b09e143d6179884da9921762425c621146e212c42682e321ea20ca978c5950bf618dc3cf877525e12806bc6861d18a628046314c33835a1602500c61d0c3e30cc585918f059e30dc5fe85ff0c2a2804712579189462702bc7c0f3242d5e3630f861d0bf218542de8c53186630dc8c78bfd059e40c4500c4a31401315e1538c56a4e302041ee9270aeff5dfc6dd54dd8346) (ReplayFast.packedGroup 6 0x8c03f83cf80f65dfa154d233031b4c2c19c4187807a411417f803d00ae024c04d958506b20d5c10185571fa5015602b803b03aa4114bbc80930132026c93f80551196155c0c382ff2b0a3f4c1ab405583aa00ecbbc9045013249fc02a854f0aaa063401d904500ae024c1378e7521e2447c309900d0196026c38995932d8a061c45891a8830f00ec0c341919fce3fcc1b08ffa831b015c01d81d5208a01540499779013249fc2aa826f1fa639d42a782a9030f14bc0fa4055a1e201540c381451f61061e02a87131bb20f3c02a8f4d1cc200ec822809924fe43c40ea97791c82152c095828f016260fc03981871c1a3bb406a83c9165606340c881931d0e3b6cbaf8eea830f0f3c02a8f4d00761c4c0ea977921e201ac822809924fe39046c58e6102560a3c0588e1f030e01cc06a869b16560f246ed43cf80aa00ec82280cb1fdd015601d81d52ef243c415b803b208a026493f8e410e26032c6c580551b8a00ec822809924fe43c40ea97791c8260fc05880cb051e152c7308d8b1e9a0154b40812b00e6389c7078ef501aa0f3c595818d0326638c744975f1de5389e03990f10256075401d9779051e411406580b11c4e0f3c7fe4e27830e2cac06a8e26ad03017c0a2982e80ab3d34730803b208a026493f8539016201acc1f87131f263b2c6dc8f83030e01cc1b080549e9b01ac732806b2d023daa730cf4d204a01ac7308f929e9b00ec0ea90f12ef201ac086911f1e9a075483c4f4d9f2609047a64e6180d609141208e612d5e3d2ac71c18703223b727eec48107ba570a6edcfdd074a376ab09ca2d140e12cc4fc46d182ae1b42546c6170c32305a17bc61f1519015617b80549fa752d4b09468f9fa611547e3405580aa0f3c34755ffa2f6560432f511f84de447a73ac6131cdf10cc21880229af32af41688b36861b0c34aff4d779aee39bc6bc83a51ce95f8e32f84da93a727444f089d31d164e5a720ce41204d088e016817304455a060a082a32d0146ee8dd80ad2fc55dae31e9089234a48cc211971505721354bb558e1b10a119ac6fc4f9033a13c2c6ec44720a1535e24b85010b2e535ac6dc66109e65dcc278587b81560e3a741c40d0bd9394e32086471675391e1a38d38869b272c0dc8b86830b06140c6818703223a0a0c2c34d030a063c729434d869a391ababd02520ae0ab25ead87b13be127c5ea4bdb886603ba465d7570aa20084465809904112ec65a38bb106322f6a540ca4f153a0d1c5405875812e02ac20a46998d3261d44dc58d9895a12ac5b85887b10e413abbcd7792089635e2f6865d0196560ac6ac4a5094226f2c69cb45094a2712c68c56d1f7d4f569ea84a30942278270ace151add1c3e0c2870eafc7034420a57e1afc65f82c67c4070bde0ef406198ccaa7307bca9c58cd877a13ac1dc57cf883e055cbe744598bc658da1b4d06b08b20da2c65c3e72c49632616b8a2cb18f13f497058c589721982c61c4a9205963061c391d8b17f5ec42b158bdad7a183491856e18eea5b82c5dc57523e5426e84d82f0b1731b9c74258b7836a1adac5ac1b93167055c37558b182ae61e2c57c6172f4562b6168918b1d0962ae1688b011d0962a6c3c98a79b0e3a120b5c16902ce05ac076801f01560d6423658a5827e0722c51c61729dd1df63768747059218243be58a18346059a90bc41d0c8e485a375c2d10dd661e2c4fc2ff05320d62c4ec3ef0bbd626e4e1849916e5626617f95b6b0cb568456b50a5895213a2450d0a5114160fe06390e0aacb05a4076801f307e059c0b580ab034655940d0986506b1625eac280230a2e4baa361c0090d85625604191ec906712fc330962d1065624e0d982f0b1230b448484e3f898238fac47c0f124654eee175824b27750ba61ea82e8b11b1cb4178588b8c1e1834c44c11d01dd621eadb92feb10b13cc09f8199310517062e091d8a123128c0ab841d21225a3ab06d60d04aa434234cd8750d31620e6f781c509e562062a484d4ac0f06b4b035847b08e48ca9e9c49f27a561fe56e849f134961f658e849f136d61ee24e84a5142161e6168968eb0ef27d424f8c0eb0eb0b5c16889a0988710ac67f84b5188561ce0dc95ae9caf0b5cb7f4e139c2657cc72b507fa3a241fc0b15871837259a2c37c2d72cf961b68a186f730d75a241e05869837254d2c33c5352eda597ac32d7650569618e20385eeb0c306f40d989acb0bf12d4903585d8856131c6218fa0b0b75d941585859898e3e84c2bc661034245229d4d68d1bc925ae9d48a0f036625aa4b6c96d037223cac2acc81037228a2c29c8e130a306f44e1584f98921222c26c2d70f79612e0d091d0b08333fc25a9840b093142429887c70ef556d651d95b4b08f33fc25a93a4b08b16b4b754299899a0a62c21c8a53083470c27b583f81d605a2c1ec41f0966115ac1dc2dd0f052a36310861b151960e6a9b862d158160de16b8ac6b06b12ac1f58724b067187c30d8c3ab0632fbc63a57f781fe04140115773819e5fda6fec4951bf95dbe3118540adfb06f4c1348ab8aca22aa86dc56521b50e0e1c196fca32306748c852fba5f61ba28f6c49f23d94976155925ca20f032488356bb81025dba8d8c0d1236144a603d91289c97143c72540278166009aacbc24b2ac5552e327954a988f18bc623552788465aea901c01b2405530e13794c2a7a3))))) (q (q (q (ReplayFast.packedGroup 6 0x86c6a38609058d295681f83ff2d8d21b60ac847690d7001c2d685e92c6a4a3432e9179245111de24b847b00ca5f6465d8b571726107423b8b8f06ea519c81684a925da2e3430e850122a24dd223bcb93083a125c2d6886b171a4bb4b5986e909520dc4167847725ea47aa435c4970c67187465d863288f72b345648ac502b30c6ca29406580ca2d045618b4b2fb232ec59e841d02b20c7625498011375056659e849519761d6c33b944d0cb9019603297d9063a05645a9952b214e2de21f8c41b282d056618e97d902b208845ae822106ea125c65d87930eb64ee484686770b2a1974254944316a21eec189d89d16a9056624b806502b20c4cbec8cbb0c7a40c415c82d114a90c7603283132fb23f7c5ab431395a22b345628ac904430c6c1ba90ed298a0cf20acc15916822d3459e821f99761254ad8415980ca5f6465d8fdb16a62b144368b5b16ba21ac5ab8375092e1e4ca7783cd277242348778313063a088410f85950b360fc40ac946708f61824254815baf8a0b220acc15902b61caa1f8c3f110a542fe18d90a7894253ba7edd7d900ca3f6c7ef84a12fb232ec3ad874f0ec61e8418d92e518aa2e842fd86309fbf2e3c5ba841d2762519a7edc4a115a22b34564841d29990dce2ca87ba80cb01941b992e92c52143c0b281a3217e184a1b9d0d91fbe3f6c1b9831b094232ec883940716ed0dce25090a680cb01941ff97db06e54c1e1688a5286e74ba41b95189803a53521b9c37321b315dc7f6502ba80a4dfa7f6d6c5207e5f6a1b9c3731fbf2d045a68b3d0e232d1c30e871086e70dcc7edcb5316be2d6430e849703c50ffeae18fdd23110dce25080650ada0dcc19990a706363aac65d8d4f16ee055c4e3437386662b345628ac915aa2b3c18d84a10c3a5cb4983924b158e0ffc56595c30b861eea152ccbb26f50196bec8cbb00ca0dc481f9479071e0c3c152837316822d2c59e841d092a3d763c594c51a8d0a9630985bd0ac60a9432f4373a8f20e3c1878f5d06e62d4c5ae84972fb232ec2c685a98b2a1e2a1b9d7d9197612841b98b7516ee54ac9bd437386e60c6c25085a886e75f641b94f5da8f20e3c010858920f2197a388c49503c732ec701406583c6019412092e88b5332ec29dc1ef20b50dce5c88497197652f41f78b810eb21e1c3d78737083a17642ca865d0f7612a45b38d47073641aa032c1e3048232ec86c8241066632ec032902a8483143c2de859280cb125cbec8cbb0ada429c38884970af2193c65d841d06363d741ff8eab1fbe0dcc98382c3058a3f1432d85931fda13ec28a8241219a56dc7ed853b0b520192983c31b15aa2b3c30e924b2e5a2b2c25f8ac6a47f12fcc6d87ba83c7078c905c65f250244ee2e28226a20f32ec6a750d996822d3459e8b470c3a1254701502b96ea2d4c5bb952b0942353a388cb5f20562d622d4c7110b51429e65d8b93171a40ae30e8e029fd70c6c6a743ff9fd63f7c23a8eaa83c7094411381e503c60ffa7fec08f259e00fc2274ff1811e4b3c020976c9fdf48d424444ed837213b27f1c5750a613d362ba87c69e072d7ca978b929deb001c737964d00453bce003913a9ddb001c25c8d9731b65fb2775c1c32c493b6e1c597de909b213417a4eb38a2a596a743c21b2f0539fe9768ace9cc312e42794e51843608d265dc6470c8a2b24b9a8e51159612e43e58cba9ca3191c4d181b91977191c65d8ad50bf24e5265dc7490c8e244472897a1039232ea728c6470c8a2b24b9a84b92fda190c56885ad15a619841678e418b2a22ca3c7d7e520e113b632484ed0f1e177a70fc4c708cd37b685384ec9b771264a564d478c8a40aa68ec3250891346e06891269a2b03740914881a1b2048a438cd1d0a7a351a414c50126bd1f762fc86031051029620d9804814710749784095894a380a02cc21d274d015e18c84fd3005001e3ee80a5012a016402b825d2d4a3b2c04a800701460712422ceb31a2a084475e482b9d9a05d46dd480b856a184423447dd800e1f723dcc5970bb119e6308844e802715bc1e54007800e0adc00380130cf20af44404679802620ac00986210c621ea4382884505dd0a4632287b883971934300852280bb19e4251906a80b713f473f401185a237b2003c63d00b6016402b80132742017470f8007020e202c3ee81b31a3639440e5882b05224822003ce1f0022001c085805900ae054202ec0a3012a01740e241cb80b6016415982cf0b01017605180950396016402d8e4105660b3c0d6863d2742004c02e920b10e13906009882b035a18f49d08e278c424e5270fc05900ae052467b87dc908b0b44422405d80b2016c868805d247e12fc9834e0f89325e8a706cced0c1a488a347c68f1cd9354e08392489a9f185c9bd4d4b9a96354c7f18ff08b4f183c308855f0b4e5c3a34bc58b0b22094c34b4d4b9e06352c6a74ddb86564cb26ecd0592449368685c81fd1a41364ea718d8ba94617626bfc0c7239a11426aec0e1088e3f62595c50d03aa14c2465c2e326610aa61548d5c8d371a6c0b9816f1c1d1a6e6b7816d1b41155603e934c8553364c0ba816d1afd083e6e481751dad077e3708de6830f317c2568c7681ff00f417f88cb00aa015c0c380ff2a8e0d6405080ad041e077c0f092eb2f5503fe37b8187220e00f4465805500ae519417f818d06ae108c15480ff2176) (q (ReplayFast.packedGroup 6 0x126c37750d98972481a815c26f2f610c76250831b249617ec2fe972e82b32b4c56a8ac500ca5f6465d8159063a28bc8158acb09364e02815c007109212e4bf686610b2a096416782e321ea54946b0c1ad2c490c7656286210c620c743cf486f8936380a18eccbb1b3a268a0accacd15aa2b148158ac280cb0c740ac97d900ca2d4c5ab8007137a1264437963916b22de665d981480cb01944f4831d02b25f645bc90a921ca35844e08b7316ee29340dc98aa9b7707f484d4d619ac236ec86c50e5800e58e4b8586e8a1b32e0c52998b5138d36ee20e8cbb09fa36ec0ab90d9149e62dc3a488faa1b309a4315915930f136ee65d898b04d218ac8728e8496f3001c65d8849159a58e4c0a8ace80cb001c6dd8065063a056495496392e96101cbec90d921da27045bb84fd03be07bca9c8b79010616b4344863324520f0432e85ed03520ce4bd4927902ce012415450eda152001c9549639080e43f425490ed14a662444e350fd8cc258b49f850ed883a13f4876862b0f2a1b9474250ed89fa262c0ab92932a721d74041908d29620ef286ec157315143665ba89c5171a055cc5490bfa15229426ddc06502b20c745668007255258e456781ef25261d9c3679007215228ba6b1cfe90bd518ce3078271245241e4b18431d82b25f6465d831d16a62b145af89bd093216a43198b588b5312643c990ef02ae4bb437484a9059e60946dd44e799761d3c95b87a1095242d49768b58863b056403285a9217e27a4bec8cbb063a2df45b989c12dca06e43cf84e7256d0c76bec831c972f32ec976865d172e16546b146bd845243f4128865e89cf12a485a92ed16ed0c7620e8cbb09ce27345c481570052514c3c9864d07ce0c4484686bd08fa0c748f644e7883a32eca29874f0f5e0c443d08757216a43641f384e7300200a425492ed1705139e4e189c7292a139a86cccbb0c9a1af43828793211a43640ab980108fa12a41b892ed077662545c150d9938e4fd437450bf82b242fc032502db19a40b404450bf9fbe429e203920709f20df40609137319a40b600786c69fbf101c2d686890f7617a473f84c306ae15cc7aec50f2c4139fe2d6865c96931254bc845a982b25f645648ad5092a16a456586ef934606e437745a9959a01940ac8ac9092a107420385a91592125465d8a670f3e10748f0929d216a28bc1888acf07724bb418686c68b532b240ac80652fb232ec2d685a923c228ba377ccbb0e9e59a43d084a9216a39fa304d2272d1d11de10d858c82b305645ae8b532fb2182452a415982b20194bec8b49197611dc8548a4d05a227042edc4a3206111de65d841d092a40b42ed90a914ae09a41689719173e272c0ab909130f212a43779629173213f423b45db8bb6125420e8cbb0f2643bc7ef85db092a107465d879321de09a43c58f5d1256402c2ca83711392086c2c745db892a107465d875b0f261d8c84690ef214e055cc0091e309520dc432e86610b2a0b3c2ed82c907ce181c8ff851ea14f42a44c5502d892a32eca738b909fbf055cc0094ab2d1d3f6e65d8eb385a240c26b0c9c5170262dc3a4893296932b24569849514ab32eca73492ba9ba52ec712421f808644da0acc15916a62d7410f8609893226f210fcb57043e2d6c152c1ef299d087e65d8b572fb21d6c3c5859503de1b743b182330a42086c27d858c82b30194bec82a502b2087c5ba8b7b16f25e4465d875b29de1b7433b8311043a177c11a83cd07ce0c7604183710775087ebec8159043e2e9418e860890db12a4c00477999761e2a388ccbb2b622e4a0acd7d902b10a96bec82a516fa5e4433342a5afb20564152821f173616f430446f3997656c2333ccbb270116a600386891ac2197c32e82e105c612a4a928d4706e25f9c1dc42a582b210741528ba5063a16a2304c41d0b5332ec32e84a93002273218eccbb092a16a2152c4950c65056665d8ac915aa12549c0406582b20194bec82a516822b0c59e8b45083a125418e8b490c12077c39c8b4683bf4a4c0f781df0ecd18265618a470c1242245a3460984d24372163c47b04a207941ff969a854b056403297d9054a2d4c5ab831d16b60b1c8448b58858f2b14304841f16a20dd424b8cbb0de6404c49582c7097e2d540de875b0f264dd484f8773211a0b0c33346f3958a32ec52498b90e9d1826c618375092e0b1e436865c854b056403297d9058e0c7415290bf16f10a9618d84a104420a948448b96863b16b4914865d035211ec12890a905c90b1e5ba841d058e4bb438884a9205a2e3a163cb75083a12845c682c7171e140418e98c30cb90c761ba8cbb25f10b1e5c68acd16ea16b4914865d059e06a4254847b04360c7412885ff0c520b941638b670de6404c3dd875712661fdc5c0431d8b5a1974254922903521074854831c88f746147599630863b0b3c5668cbb14a20b94134825108f613ecb18415980ca5f640ac8b3d168210745618cbb0c120c7497647118dd216cc2878a552d6518263888b4c88f71de48d186ef06e20b1c10d918488ef18ac3bc415980ca5f6465d815916ea2d4c5be952b09421d3c3998ecf16c611dca778b7888ef54ac65d85ad0f7652345b9415988f65f6424b84770c1205645ad837509fe087491b486d8b2a4ee2304c49708f60194bec8cbb10da2d7c32686f50c662d6497696b30dd257c42548371059e) (ReplayFast.packedGroup 6 0x39ba8bcc00731b53f4e0038fd2a2b3001cc4b4fd9800e3f62124c0070491454600397f687c7001c1f1512b800e5dca883c0072c4d43f600397baa1db001cbca50e5800e49c286cc0072f551fe600387f8a14b001ca8f5055800e568a829c0072c7140be003951ca057001cb6a45b1800e16c2808c007249d403600397749e3b001cb234bf9800e2fe271cc0071c713b6e00395a49beb001c8fc4c33800e58ea0dfc007037d2ec600395ca972f001ca614b79800e56f25abc0072b152d4600395249697001cac24b45800e486a418c00710612d0e003912a955f001c9014a55800e49ca43fc00723bd211e00391e69087001c8294839800e45e23bfc0070efd1de600390548e23001c81740af800e02ba011c00700451bbe003900c8d57001c808449199764782236c7750ed50f360dc82f4863b001c91f415b8a2a52d2048c7bb097e46bc1ec97ea80cb0bd42ef81ad319500d625c9222805302444de8b57005200d403297d919763bb45aa849f0c721d3c2b4876125262d62048c06530ba0f34048803500ca00a4c0997d902b63bb4333846d09220e0c1ab831d0b6615a437490e50ac20a7c31d431d96f20c744e34491afb2019401a8029079a056c77686672112124459f8b6b063653ba248c41b2fb232ec3a7929d0ec20c6c9498bb088db001c43b8b852c72077c5c144178342058c219907e87f312e4b3a95590919056e00383cd006a0194014928d02b20d34b1c86672fb232ec0ad43cd80ca02447768b81138a0c760dc97ca82b71d3c3b0873325260fe2014c02900ca00d40ad89bd16be5f6486c8b55093e0c72014c06530ba019401a815b069a436433380912fb232ec236841716de2e245d089cd083600a494e83e706220ee41b8821d0799105e3338cbb0e9e1d643d087530922139c4df90a5082d139e65d952089232d945c2861f280511b6032803502b64364333842199762e4ca908b66869b16b41c396d903ca0c86128922882b700d403297d902b62cf45af89bd31aa3bb45aa831d8372139a11dd0590ac5056e01a809100ca5f640d8823b0642056c1a684c725da0c7220bd0b5172d0c7665d97d90e9e1e8418e97d91e0653bc5d0431da16a2d1c18e8b82869b06c465d87590ea61d3c39987a1082e42d41fc92ed095211b418d834d2a01056ebec8065012200d419081b1251a10840ad446d99761d3c94e87330bfa380c20b415bb08a16b465d815b0e9d108600380ad013602ac76d415b8e66056c20bcb4d1d9e2dba0adc7330f42403c85a815b20563d741fccb471d9e2da2190c1b117260c7cc2e8b66863f187cafa42a786365cb20adca471d9e292a0acc5ad2fd900d60ac8b5d16ae056c048806508de5f6465d823b16aa26f424f874f0ec20a9c5ad92e5299e00d4a5e821d06420f32153cb55137a127c65d83872fb62d646a7831120e20a9cc3a84c907f10a9e1c3946d20e105660ac97d904760a9c5c384170c790a9e0ac863d0476199c11d809102b20194bec831f054d105e20b82bd1271105e24d82bb997652e2153ccbb0eb20a9c3a982cf05a2198425484c716ca292c3fb82bb12590c7e52a849b060e0b4415c8a4e860f0bbc37f86e7057a0ae44989807149d0bce150966e82b7056404880652fb232ec0ad82f316ba2d2ca8184a11dda2e1c3a787610e663b3c5b6830710724a74078843b057207a490a4307898e1984b75842b229206840d2849108da0c1c31c42f385e60c4e0d898d516790bce03297d919760bcc25c87590f0e0c4c0ad806505e612e426384a92fb232ec3a787330eb21d4c18f8b43069b13a44dd431f9d9e4c645b2431386262cf2179d7d90cc20b3c153ccbb2061056e03297d916ae32ec5a284a117221d643c38eed313a2e020acc0652fb205645af8cbb1dda2e2424d87590ea6056c25484e91399056e65d8b5f1712126c3ac86fd0cc20b3c17981b9139905663558b5d00ca056425484b9098e2db430f8b8709360d3420b415981221aac5ae8065063e0564bec8cbb054e2e1c24d84210bfe187c5b6842b2f863e842448b9f02aa0dc49dc87930b2a43bc0ad44218d562d74bec80650122056418f82a7170e126c0f142a7800e21fc153842114ad0a9e153900f0f3e1bb4c3c900b02aa086cb3a97bf08322e7c27f87948d5708ec0328cbb0d56131c3888b5516a2187c3778e028e23199c37946ab84760194bec80910d562d5432e85950ef21bbe24f89bc8d571aac30e861f0cba19842ca82cf0de6126c5c18b652c5210ac97b8b848d5732ec70186678936128c4e1415f84d261e41688df5155e0bc406c817102be1aac2534421afda1984167825905c65494619962487f346fca6f431f80ca5f6465d831f16be3bb478e938087d31e8431b431f82b232ec11d8f1d063e2e94a819002863f5f6465d831f169a2e241f7802913990c7ebec8f1d0ccd08ee77680648363128c25089ba82b32d5c0ac8b8109361c420acc06516ae5f640ac84a3138905665c88cbb0eb619dca2697ec81232b3404881592fb201945628eed1596126c00388492c722de45674091959a2b4c0ac8ac500ca5f648548a2f19763bb4565849b0e9e1ccc3ac87870ea61cf437e8843108e177c3c583f907d2165432f865d2dd60b3c0d484a9158e0bcc17287f709d241ac99d862d036208ec18f84210121056603297d902b22b545628eed1596))) (q (ReplayFast.packedGroup 6 0xd4083861519761d643cf90b507f65c6cb8a84172a424f4c95f8b68882f00d40148cbb15962e0c2d497ef16e50fee01a861519761d643cf90b507f64f4c16786e9260e2b3a1fdc491149d0b2e15d81e3006a18540bf8cbb12625b943cf861519764f4c85a82cf0dd224d215dc9c5005205fc0f188e1020e00d415d971513865cc44df84930c3e2704212834d24f10aee01481071976548491989be83c70aec01a80290c2a0b2c08392490896114420c83111fb6078c85389bb04c6105c16780350052041cba58451186e185465d909f035a13cc27c84c5080e103436180af05c20fea20bccbb0dd21984567886d16ed078e01482bb0596041c9248c3703c50b2e0bf8029059612645a0892e859730dc273892c857700d40148c37138a26fc30f94031fb627220bfc2cb02fe105c5c4849f1726185c15d4417859604ac0bf81c90052105c24f849916e606cc45d8ed4882f0b2c0bf80350366185465d8759213e1e7c16790b50dd219845c184a9256d05fe165817f094a1264014812b006a105c5c98b7d169a056421284b9174259d48f793f106e246cc8e287cd089e165419ec3110679105e165817f094a12640148c37006a105c98c8b3f16c6101c21284b92c4a59d497691c516d254f42274417859605fc24c8029006a634c5ba84071fbe109425c96252cea4bb40cb907e82ff10842398029006a05fc0ac84252cea12e4976841682ff00a41658ad5101a06cc61b8b6f025600d45be841f0e962e846c386f114b22d34203974b1162020c37984a902fd1d2e7ed8034882f105c33046f38cc24fc417187ac88e700a461b82cb084211cc01a46f18e96378a239c61719761d643cf8635216a2b1c5b485a90b665fb45b14421805230dc21042cb806a00a437982cb139a27144e184931382109437882cf0dd2271c131831108910b2e0148c370de627344df86350f3e1bb43ba89c5006a268c7ed89c9043a53c48f285950cbe5fb416789c108e60b2a379c6f313993f6e2d681591fbe0b1e91482c70cb9212e27d821b1d9120360aa815726be2df22c0d6ad0cbd115e2de92bc87f732ecb4c8e02860f108c8524035806a18f415e80352152160431e84570c72212c40690f5093e0fec9398b6505a20c1a2c0c457006a18e4014923f202e1602406ccbb159a2034565484b8052268c4e289c31316212c30b8fdb202e41de24989c088af00d40148b41186e42a42c08617109641dc87a849922ea2d8c49782d108ad43d630b8cbb315e1bf481893ed05a223ea83bccbb1222411c441c1b328a1212e4d188e1131626fc168918b3045160656689c512662dd452881b331650f16377844a806b00d442583c50c2e160456a8b891b2a27322c0c3c5006a212c01485810de6127c24c8d5316e516064e185811106124cc2e89c09107185c65d8e0323c21d3c2fd898b0ec21484083971c878b00d41e2884b80522d0461b84dd20ee4464441849916fa212c87a48838c2e137465d91ed15aa220c5b78b7d083e60042549271a2f219728f6c61719761e4c8778e030bfa17fc30f884b158e055cc0094ab0591446661b89cd137e187c87ac6310f3e1d7c5bd507780522d0461b89c51726078e5b38b750c3e12640f14b7b820e114418892ba87f7127c24c985d16e500d601a83c507f62dec83b849f093224c45b981b330ba2e245b2861f272941de30b8cbb270239ce6ca8b8896f70724c2985771df12d0621292492cea12e49d24b018c2e32eca2849bb893212945a04929892e26ea406c1b9093e185c73994ab213d2026083971a8b030fec30b8cbb139a270c4df93810c3e124c4e084250b02041cb8d826f0c2607a49644581ae62262c08392f488af06cc58043fb8c2e32ec56a927127010f165c989c517020b5631b81b9223100d60148c37265a4cc430b8c37269a0b5424c84a5078a24ec494892f0c6e12e421280352fda1e7c8f789370b2a5b821e2c1b3078a0b3c330865f097216544268b7a878b06cc2c091ed16fa5fb42ca90f485ab30dc26e89cd1396203440488e1137e18dc30f87a50f3a1ea433b873b0e0a41dc08882cf05aa0b4c330865f095212e42ca89c10bae107c24b8457078a0fea9afc4252ce94d3665d95b10eb224ec5b789cd0dfa06cc17882cf0cc212a425c8b7d083e6002998c6171976268c56a89112702544482382cf31894cb65c989c516ce24cc98cc61f25f306cc9ca52f79386238491389bea5eb18dc3cf86ed05a261e42c0815502e2270c24989c1084a59dc93cc44f28662722939c98b093e293a938c9a3093e2b2a6e2c5bd1b8945d64c584991499411e4d1849915913ed65668b93138a24cc8ba8a509f4b06a4a3482e49f475a5c27a4dc58d120d5cb624dc38132411a49fc54f0a8e24fa3e6c66303361f326e0c5bd0cc9133604d80ab03890e96945859087431334057439d9dca58bc777439b87420e941ce839b1b810e967d183a51b850e866e28fb507423e92927c4c50cc1171e26685c6a4970b84a694d8785a261e46c39806a47f2b345c08a5116ce24cc913c2d1037a2c06580980681f7124c07d521b8d22415c33252039726482452851ff91020ad28fcc60d0c2262fa8f6c581174947ae05585cea3cf030c04651e389fa477e0429538a34707bca7f92929abb4a4c4e34007800e35721bbc00706ed155600385549ceb001c73a4e6f800e) (q (ReplayFast.packedGroup 6 0x4d36307934ca6f756049f05375a1e21bdc29b535f8e22142c5bc4b458a6e0c9c5a2414d829e60fc0a6534d85624d341574ddbac160cac6ed852f0a1a45429aec50b310d4d4e2058403015d4d36595917aa663141c5bc524f85c6493a996c41b28254c6625089daa60f0dd49f352f7a7de101c9e098cea5eb0dd40ab94d8a593008400781f4a57f12945d752bd99d20f7491f52b783ca163a940c14d02a200e481d5279a48e5a44674523f884a5b220d5c11f0355480e24b89e6a3db025c04d84d6a3170a1c1585175888e184a88cc5ab0bd13f6e2898fdaa1eb109430950d582ae519a85fc6ef1db5421615681410569411eaf890252cad406eb3284349fbf10c4219839123861232557c00f155d3f6e306851108962d8e0848b629f6b3ed42258449064a45427dac4270dde454419684509f4b13640d1848e9d3326a425989aa9ce70ee4bd283bc9cb3183422e855a9c9b15642354de3ae060a444f34dd3a36a13e26c3d6b90895328684384f897f3481c883922a971f03cca744b8da04e2d025b9c0df02d12d960e18bf896c704040114b5b8c1a15725aac2772c212d4e16b878c969339bc8174b41aa12570259fce4b159f409481049bbadf2128c5054667885a42920d8c667036226f2494c9bb12522702564c3ef168d1c1e04a8ad514b22e4c0148ba90e0e2e244e6861705ba22ee65d93d28e0f02545c9802917522b5430b8a5905ba189c65d89cd0e0e2df451784a3117528be84f96070f5522ee45d8b5e8c6b108c86a92328363199c24f8b54812b06c401484e7159228bc04a863522021ef459f879f0f3a1ea4376886d0e0a5a3cb42815730e62dca31aca2f0052139c31a47cb835a572427946358f7a12a43e5939c812b00a456b8acf139e188465d8635035a48ac04a8b4e8c6b0bc437586ff16821e8431a8b70945f00a427386151976296c517898b16924f4c5274b498c3618545a495af035a48ac2798a47095212943d54b498c2a1bf437d9015119212a49038a47094a5e8a5a0c15502ae33fc5bf4b3f93464e7c5654acf939e4d4c5c54ac9959e00a42738ac9167b19d48804ac98c4200a456b8b611592273a567c02914b628bc4c58a490c362b2625195f495870e342c549c3a44212b42598b648de35c7c3d441b1805232ec0d886f117522e4c52c8ad50c2e273438388bb16f91b96087826905ba1b9474c48bb94b21ed40d98d53127521b616e901521de21b43c146e58dca4214376886d89521d2cb4747b59bf21bac254874b82aa33a2383c157093221b2378c6f1117600a4273874b0e0e44043d487052c1d1c1e383879f0f691d2e01484e705ce06c44e28fb52406041c2bb874a8e0f1bb4b4789cf315e05c490446f1836200a44c584e70e0e041c47d81b30de11c1e30a924922ea48cc38348bb836200a456989a315ae28bc65d84e723c21e343de84a5208e16642548ac3084a488c568480d83ba15720d8d7d9005232ec40681b117522d7c5c98ba514b22b5431382dd11761bd43cb96b102aa086c4e684a32da216542cf859917362e8428797bf0b2654bc5a683710e4d22ee65d87c90c9a19549a7888d094216545cd8ba131822d320d8c80d2fb222ec4e1861b22021e7c3ce86ed202a06c45248b5d05ba5ac49c2888d2f46086c5ac8b5b31aa143c7648b3c836344043cf8cbb159206c46ce89ca83630b743c6859522021e7480a879f0c3632ec9c2888d2cc636744e389c9318206c2564ccbb1b3a262a4e1c0291976296c5b089cf0c424ffa45dc029158a268c56b84a32cc521b63c990ef0f2d203601484e7101a16a401497d9197644143da45a9969216a44de480dafb232ec5af8a5915aa2df44e68b4922bd1ed631891010c42296a3a5c1ad1c6a05d40b68dd31d4e1c4c241814a8e0f296c52693ad14951bc652d988d14b116a6251849916a5139ec3282d12b42296a098ce6d1a8204c476f423b8476476223dc21d03c511ce940822c838f06e40bfc085194100d68d5879a805305fc8548029006a05fc23d981330b21c1c3a584730e9216a4bf781c70c2e1bc41a684e71b2a2e0c0ef8b848e0f16cc2b4982b0f691bc601a8473005211ec2d486f1084a41fca18848e8de345242d6922905ca026412595830bd9071e0938acb145e244456381ef037a043c72681c71cb111ee0bf84730e9600d423d817f006a00a4b6b976a88f711ec3a486170de2139c6ca8b8316e64374527447b8c2e32ec5658a2f159207bc249864d20621b3c16790070dd22b3a239c17f215205fc01a847b0e9211cc2628eed080e429c27c85ad236a17b223dc17f0e921d2c01a9089101a18f4776847b050e05fc0148035211230dc22883110e0e07bc95d96cd0eba2dac49b86e330451c1e4c58a53148e1c1c8ef480d945e468c567474b806a05fc56686f3a17e0b441778e010dfe086c10e86e7171e3a14af88b8c8de34bb47d286e88b53132c33081a119d1139e97b898a8923134c8a4447b8b5a48a432e81a905ca094423d44738c721974210c5e109e1105e10e935c87f7055c20f86f083c70dd420f8157273211f20bfc17f03c62e4c4e686171ce62b520bfc1e3005230dc5b7817f12762d045be841f15aa00d44e681571726041c228874b062207bc5d090a720362d32165c3e12f610aee262974683c70b2c15d81e30052041c1fd849f093249245b943fb8052) (ReplayFast.packedGroup 6 0xbd417795b127da589c0dd81af059e1ffc401880113121a6410e8de705a630cc8c7823503da26644c88a850a020d2c2c1868d0746021aa5dc6370f521c14b5f93ed132d4be631b87a90e0a1e9433b899d2966176417794bb134103d607a825f0c5e0afc7b54e278a0e4baa508c1b3142103d631086310f521c143cf86ed0c861854b2c8e2701ea5c0c97c82f526464784aac81ad122612649f884b912314be631092f8acaf0a2c92340f58c4218c43cf86ed2cae1884318879f0dda1ea438287a50d9a4c8caa089b91346436c03180f51361389e71386210c621e7c30a81c90dda190cb4b93232dca246ab4bc62f057e06cc76a4e278c4218c43cf86ed2d26595c0de8e26ad274c8c4d6569186522d5ab42c1fd068e150ab2cc6212a3618c43cf87a90dda1c14b2c93ed295626ba75bc1fd1d6d5a0624f95b0a7870b5c9e14bd58c862f543dc89da887309a421c43a1899e0e82801c4a1062a400ab3bd1b310fd59a60148b6093af39146ab81331df10d2e28085a3069614fa4eac9d713a95966991891cacaf4c8c46f4a11837a2842a6cc35b061211229aec61129b1088e283935c816f02dc111564d8c3e60e2b23d89f2a8d58ee312983c95f717e457d50d980324362b1cc407078158be18198dc915722ac61950dba1b630ca8c8c0cf23212e560148b94a91b142ca464a8d8c2a2a32a8cc4272a31340630b8d008ee318ac3b84727894a1c9aa74c5f129d12e5e3068b96ac5b185cbdc50d9801a4362adcc26f2b71533625094cc9e8712847a148298c5220a2544d6c115114ece9d988ed037a282ab13c995037a2372b10c4db3105584682c83b8ac13463c25f8d91034a5962b03cfcb1a8a0d8c7e252bda47e0e44055922d25792eb66c28bad2b61280e50195b0964718445919674abeb4064ae5c047067549e60559278ab93104c6f44a87950e2ed2ae1c6132032111cb194bf9880e4aa45fc55bd884648cca9381012149569653584a51341556617a955905dd568eb9e82d92e8a5bf45195559aab223e2acfc31125c910e630a84ff283e10e4337558b982a367450b4c2394f2308ca558af48a231444a5a55859436126463049ef9812127c4f7557b93721264589555983661a62aa6d6f30926126450a553daa7a128c24a8992aa7b29bc24c898eaa5f265c24c8a90aa57109425c98572ce953e63d487050f4a19dca7c54d984e22d8c6188b56a8933ab47228ef90172355a929c2ef2a82567a5e9d5572a3d13962ef84e505e9289e6138d9d144d2f1e376951f1b3a26e2543ca5d13a6555ca7f4a838972494cb124a038c8e17e4301864313662bccbfe892093bb2a0c501849713b92a0e24c84a5178d28d6a2494d9094a2f4a495c6151c0617fc30f862105ee2a1c541892b14694ffe30a874f1c061d842fd861f0c42147c5414b8f8c2a2e3c9ff496792ce127c4765525935e127c58a4bdf97be129450d551f984e4c8c57c551d8202539e21387108d57008418486aaa9ab126454a54c3824a59cca09c42908954c6620f84b330014afe00f8390a4072674511932313692f0ea6a84a5178519267458649094a480624c8baa9cfb39f424d84a3141939f6603849f13d9275e24989d697675474b92931893a7274c4f784a113b9274e25184a5176519263248e8b2406274a5dad4c317692a6e54d849f132d36066c089f1093e302a6c0c49b094628426b4d18f24021eea5dacbb5094a27c26afc4cf0cb92ad6b1188f91f3928f651e8ab4954b357c6c08d691cf929965328e0294eb539c95f4a658bfa188430e8a7514ca504c5524a858c3a2a1295fd2bf13d55476b9289ecaa2328846ce8c20aa13430429b55038856226c2448483278e11aaa80ca6b05a22b9a5adc561278e2d6a216c01f085a5532339c6110ce553760d481a508d52d6e5ad848894c7537424f84a514c553fea7f89f50942278aa7fc4a3094a2ee2a77c8ff094623729fed3fd14e2127c4c754e7894612844ec508f82ae423aa6fc1b930515286a5086aaa9bb263424e8994a9b3512450754d38016379252ed4d314ba12944c754d3894612844c649bbadf226ec602441784d2105a542c61f0c422a12643c08529a5314e24b849d18a5078e13481e298bb273c2528b4e812b18bc04a4bc989323172502cbc913be125c5024bc9894a12645e44b2389725362554cc87155252ac59154d9b0961982530c4a509322982a6ac9ff092e27625e1c4991785534e0798d6ea98b191c3218b30a00752f480154c3894612844ef54bd8c0610f2a58c4a309362852a56c26908f54ff625193fca95708746d853b984de4ee2a51d407249e40aaa4ac60d0972613cbf6548d864e14ba94ac2e3252951e6b1b91690b860e3a070c0e1021551b607482aea8d3080c15654678a0e464c17f945ca8cb108c28395a8a867160432f82570569505e2179616a80f0b842dd865ea7630ca49d851518dde4542a02c4a92d254f9eb45815284c302a404b8260a733183c3068e5d01ba048c05481a527314f8608e935ea7830adc5aa8710a77307c40f986ef29154ec62838331217d4e9626684f4a2a345442254e3f884638fa9d0c2852c114e7e2849576a73b4a2cbc545af8b5e1c7a9ccc50d04120f1a9c2c64715f116de2db82050ab94e06b4381b3037225a29bfc1b92af5276e4ed8a0d094a2f424edd2c5093a276a857d4c7215d)))) (q (q (ReplayFast.packedGroup 6 0x11e646787f91db50b5630f93fa81eb53a47014087adba25c2032c08700ca03d41b68abb22021ea4382910d147d03d6032808713360b5454f408780ca11e4043889d01ea310ca9e492b8112002c0b1489d88f2021c03280f512562274a9e8a6d14f2187c88d939529660f9c0d69625132924ae07a808708f2019452e84072a7a24ac25189910c6e187c3d493950e0a06b417796250d3124ae536898f1466187c318821d272a1e7c0bc92fc913b128c97c4087913a190c03280870c2a2f1c6a9971511821d643c38e030c3e0bdc542969914be22ac54448c194c2263424b8992913b019404380f5113a24ac043806508f203d444e88c11066265430d9402932b29f425189a09183021c03280f5113a2304495ca730946265a460c08700ca11e407a889d11820bdca0148c19dda54f244ecd532e2a041c22883112a5e5c0453f8499132119e687b8089081213e223cc67901ea11e40328087178e4ff2346c99509322a3a33cc06501ea5afc54d447980ca298c07ac6432b61024633c828c80cb021c048892b00ca03d431086310f521c145e3868c81eb0194048808713a6354c4ee40658122188431887a90e0a494c4ed80f50c4218c43d487050f4a19dc3d086150e9e0194a6240f5810e24ac4f78bc70c4218c43d487050f3e1d1c39889db0122101c5439541113a03d417782f505a206b457f93f1083623042548b352c4a05b423c8b0c93df188431887a113b6024430a89ef0e9e598c3238b350c42185431887a10e9e191c3d487050f4a19dc598806580ca36124f7c0910c4218c43d086150e9e598c3238b350c02021c048892b13b627bc31086310f4a1dbc3cf87311156358465d8a0f20062eecb428be0941f2fc4b428c1a93df354c6c291e0893727bc24d84a3141d276e04886210c621ea438289db2c1e2c624edc6210c621ea438283cd113b188431887a90e0a2272495c0910c4218c43d487051256583c590492b8122188431887a90e0a1e7c3af808710422dec346c68d09462276b0789b2904318843cac6310f3e07bc41b468d8c4218c43d4870501e910e6318879f0f421d7c680415f8856387a048c6210c86057c04886310f3e1e943ce87a90cee4054382879508725e14346889d1042529c6ce91e10bbe0bd424a83e7035a46bc27b84b5141120860af879508720244bc2868d113a188431887a90e0a1e7c3218d9d10420c745e9489d8c4218c43d487050f3a40543cf86ed113a529ca7c951e913b227418e8aa88d1b057c04884392f0a24aa21cc7950c4218c43ce90150f3e057c32189db0d1a36745e494a723c220cc6bf843913712f2631086310f3e190c3ca868d1b3a1bb4901468d82be021c3ca97150c4218c45e494f90d192f2631086310f3e190ca8d958a93b7021c0af97150c864784a8d89ba8d1b188431887a90e0a1e7480a879f0dda1a344ed8bc930f205c46114d7f886e190c6ce958b294e286a611c2f125a25cf23cac09102be190c3108087150e5c543ca8e02950f48ac203985f240e070c816837c8123057c6118a8701221a32543cc2302be021cb8a86211ac22a1c31887a90e0a1a34aa0940e950f12d4a814091810e5c540488a869ac35d2ca9d918f097e452cb04975929b9308e0af86430c42021cb8a93d71c052f264f894a713e92f1e083922e93b72bd4a538af882bf1884318879f0dda190c0af868d13b62f2425192032aae308ca558bc698471884a7c863097a755045154bc993b6057c31086310f3e1bb461194f917a52aa6aa08c2a93b71a3455484dd02be188431887a90e0a1e7c32189db080e5504a5582f52dee35845e349db8c5e19242378bc9094612844ed4bc98dda188430a8d7f2956269a554c15f12571a343cad4ab2dfd1a36310868c8523141c73a415f8c861884043810702be354c2288311283e0a4419590a715522f244954291820e11446a987950c4218c43d0879f0c860a4470147958c4218c43ce86e304d20b449d18297035a0434bf442918c2a0a44b81849915b50a4630a89db052226aa0afc087020e1e54917815e97ab07c40f9837682bf021c3ca81070c864784444815f03e207cc142808f06ee14b47158dc902f6276ca5596ee93b752ac4d2415f8c86021c31086310f2a47844448107078610dc3d487050f4a19dc95a833116ae057c5ea850721ea583cb7a415f8c86478431086310f521c143cf86ed0c2a4f3c4ed90cd27ce5c0c24c815f15b94f9e31086310f3e1bb4b4950cda3c21884318879d0dc65a0424e8e85134922266b888888f2b021c08387950c864784a5595248f2b1884318879f0c86185427f941f23c20c44923844f2dea10643ca4d7fae06057c56c49e593ca27b41a389bc979318843189249142e555ca7c9584942f2f2450b49898b3239c2484c451121235fc9f349098896054c0a78429038204a23ffc64309fe4332346c6431c050e8e32196e4869752343888b448377128c46f41af911662f4b5e832b2a3a1142043c087035e242431b87a90e0a4fb44cd41af810e188431887a90e0a06bc17782d1124106be31086310f521c1404382ef05a24fb44d940f585de0b4457940878c2a190c07a80870c6e1e7c3d486d90e0a0bd4b5f95b1120a2374a77970302f223f411c81e93179021e07a86370f521c1404393ed25f1021e31b87a90e0a1e943b7879f0eea1b6407a86432976) (q (ReplayFast.packedGroup 6 0x2bdc9918a7aad271254504405d8d32540ca8e805d2ad15066a0c94fead230ebc8a7858a87cb0f9426d568587da53aab40caab05b23232b3cc01d1bc903de07b88f6aaf755ec34c5659aea64c7ab04c60d23f2158c1f084cd07aa13d2abdc4992be655ec1688a98abe70b6488e558d92ee305c62f8b250e8228629a5d34b1461507e628941f130d36c66d88996a83f043c5604e35882638ca6f5d41f11e934166f58d0519f535166a28ee3026638d29d4cee51de20d9c6895279a4f24ea26a1d26f1c1617a24e1c9c31a85547eaf385eaa53b0ebc9cc80212a3d4996808828c9dc356342734c2397a2308a02dc75b00b64a72752ca3d2ad256d487c947b24c938cec6f81c509f1350e7198ee11d4a02e46a140f581ea23e2ad1c1992d550ba6174835ca6434c847e1558dab6a28f4a81951b00ae5472ac5c3312d215616034920d09f1471e8e384f48b83143c2e090670b21511e0d9891294630b6416b8a30a76f08745925337a76e0efa7e4c69909ce54747238a3c92bb25747e45279a88e59e493c9336aaf304a40a45553aaa62b92ab8d1ab20ba5342aabcc25185a4a1460f4f599eb23c441178dcaaaa729a49918be6aa8b309460f85a118594dc6abc8b3aa53b628c64748bd89fa14fc45e8520984f309410e8af6983b309c60e937088771d6c41a929d0ec610eaa97c51523a75e1c8e95525963e0b4455145d18132026c2e8551f8a2a4dbaa8ed5712e754d8e313865530421f0a613cc2b26c6309aa4fc641293d3f466068c2907de2eda359c1570d653f266a18fc906ca3f42a62cc290b3230b2a5dd4bb298a305aa8dc6990946540a544ca89180212644f95513964a322c646955b1909540eb9e94ef85ae0b6451954e982ae27ca996cc2517ce4cb46254cad8c82191c65694dd937202145734d2d8b2234b42c554c5862a0c645ee54bb862e0c645db4f17a00a3c5aa57d76d17621a5a6e8c7ef09a2339c7528e331ba205cc4fc8a2d275a281aa55d53721d5336e66d8e02a943185c30c894881eb1a64ab495a3094603cc3ee80f4a83f06e44b7541985b229729f3d3e713c1503e7e78d4106ca3f1a9fdc1212d4d4f9e5728a6923ee2f2a910cb572f0e48829d1c61727794e661ac8ae3075e02b495b536fab1a162a995cbb12b1a5a72990cd4106c63f1a97cc54f0b194b964c088f512b6258c492897707f62502968d4153009494e1c6923e94ff29fc60b522f8c8a191c58852218c1e474c5ab4b098c8a191c5844b0f8c8a191c587520398fe12bc625520193e6300457b8bb72f9e2fd235bcc29130628a463886b7166d25164a284a3092a23a2431d57f2b0e218a8e9c3850b21028e50f897d183e028c63351af8c8e2c9a3f7cbef2f1e60c42558c508fd751ec31847e38fd61f8c3f794190fe943362808770a1230d9469e5073897a13da0dac915036a269a816c52d0ae5400e2ba8fbea0030d4c2d3487390e634c27ddc27d2f51384e1eb84128af73fdc2bd8f5e990f27345a68b5f190e24ea43cc08504710aa6154887897c301245f04deb9bd6384a1f1c50907c53aa60b98ea89eff143c333482b9056388a71bc1f10a0e199e9b58667004503e606a80f89ad70d9c1b28f7e9acf35ac6b38e369f67143c9754d4b87720ebc6a54fab803e0ce27d3cd311f160d947c34f3d8a0e4e62790cfe71ff60d9c6ab4f17974a2d341f78b889a0b57cc682480d8b562034af84f158b563d725e4c50d0a692a967f3931f1792355a154c2a904222a9277dc1dd2f6a58da775c95b12c612cc4c34a9b813e49fa51fca9b147d39de43d8bd30052270c2688ffe9cbf0c944168b628b274164a2d85929c3f5db45d891689bc757c4b1b85729b1f363c6934dab9f624c8469e4d7f809a3ffc47388e9096623da69dd77d0b1934de82c854d244934b612982269a5737a43834d278b1a163c0408ef29a473cac8e98f049a03011c0704cef9a2e3c5c1b28f1498a7314c1088cef045e348a629cefb1b5608bc7904c23808e0ce2439d6c31f1521a643e88691092203c6c1887298373d947b183631a4d2fc65128c25166642446364be1aa260ce25e9cfe71aae4c7c1b38e0b1ff515ee2bd900097a3007c007810a97930d9c8198ffa81f7239c07d88e897830d5c6a84bbb815a5f8a5bdd1ab20ba5ec24e1c9c3244263645c54b3186ba3542586cd2b06c234b254dce7715352b7e30694a090773eec69f83671f551fc641d87f11e7a34ea55dcd3f1f760d947d94aa9acde2a7e67e866094bf297c7d34a9ba6de2e9a544c4a3092a281a53fca19164a2aac8488c5e94db0fac5f447f18fe20d8469b4a6387c20d5c1c184d294c3185caa94a5f9a7a0d8c7d846058c321d6c3b183190a3e181494e4a3f9cbe2e8a1b4c31506d1283e1d5923293fb37d45a592ea93df5ad41cb86c7099a4fc2420c9db2655205e6298bc509262f42408c8111082205a4eac9d5093a125c25289fc93ab2754b4084991781276e19583c327560104044809b018a0e5c83949d19bc648044e849af93ea1264601489da40e101cb5a98df21c51eb69158407113a637c3d6499ba49e4aa4a03902a932f265c25284971355265e56d84991349265656f84a5135d264692784b92fda5f741ef839107f2007c0b149718ebe1dd497294af2a8922b692797b324962d4477580ae903735c440d849911592276203837d240d) (ReplayFast.packedGroup 6 0x2f8a916d6c90722526c055922d091522f61a388bcad5f2fd460f834716bd57ee5f584a5145952eeb5784f080b7185c02d4f03a9763c0aa29d35b2bf544c630b9130a6b74d6c646532d93e6514c5034f43a7aa46343c9932d21de554c7a196968e5f52ec9ea98253006505422187350e5e1d8c8779553318e3aaaa56d8670a6a01f46fa447b88f62cb2997cb2d143e31146338ab3295a2f8a686c5ad1a1a48a28afcb2d16062b94592932f15ed3b9e6228c1f1d9e2f8a0a1d3d5005252ec0a14eab965a287c63398b11565375e9178b2514322aac62f915f02df2c941688aaa828715b46eb80571d5605bc773814317a560ae6448c8b190a4edca3b45f397ba32245928a1918be4edc0ab83750be55c666448b252e322aaa9dbd3b7191160a6b4b8709189660a45455823b0462aaa93cc42524f2491ac14d323160560965ee8c89164a28645558c5f295a30fa23dca1f188a319c23d8be2b04732249918b24a403307c2809200aa6b2e6c5af8ba10b2e54d202bca1f13f227cc02b8a188d672f745928a19155631dc62f80850d6517162c8858b0b8a419ac10d2bd047a48fa0e3c1c9038d5d4615797510cc16056468882510c2223c6c188b49bff03c4b22817f25c9201e6ff87928fab1f543e788070fb5601e79080289fd725044be8feb12a137debdc86172fc536265db808513e535be6c48df71add489e53d8bf515ee489c6065803a45e29ec6008bf5183e305c57b96972a5258b613486f52c59535e705931ea75f260c4a0897d12b6258c4b78981083e12aca6b52bfadb227e450993af140d05fe9f3942b03926004b6c817e9fbf191c9e94e6182b2398425c84cd1fbe0fe424492bf238560064cf89f9136e489c50957f797ae2b94534922717794c760d997f6a3d7289450f931d1431049e0938663015247aa0e3d42b128223d40e3896eaffb28645558c5f23ee2c92bfbc99f13f2608c4db57e5992a2fa455e8c4f1452281463894ad166d5f8e9d997ca997b072430b93b319795f7ea5d8f82a5c3185c326875b0dea1d8caa992e1318e13fc647518d8c8e190c5995145adb24512879d18d21e55f3e34890570cbd5f2e62f8a19164a62cc5554ebf92de23d42e193d28b030b942c0490d924a243473d89808b9f027c05088250ff623442e78ebea29735a48c784bf0156452a7d1ccfd024e06647d1419782ce065c0d18fa2af8b2c741688aa0af735ee48184caf8392185c61f93b312ee32bc55557bf966e260c55e8c4f244e3202bddc22720f202a405685c52f755ee6bdc9450a0f7089c83c907b015202b4bddd7e30cc945f65148b3722fa260abdcd6d90b855e4613e95c2adc35b8463b517d957a47dc63850f3a1e6198254fc2f3153d393e0b381a103461982702d07904a20b94010987a8b872494168890c87130e242e1858a9a1b45f432e4cf599ea3814686812f1c9d274630a8e030c62274c745879f0f422742709d7912a66384c71957ab88261fc2bd2c32916c55e86ac592ea802b406400a57958c221a5c1808b23071e5a840559148af235fac0559882af1f3bb4853578b8112030cb6a5505a552101ca03924f2e9645bc1dc80af047a070cb128396902f56c45e18a352a0a205a515c6150f5e380c35d87370bfa18745155787a63e00a2bbec5e71aa15de6b8383c6aeeb16c42c65773862a0c644ec51d380360ce4b0f50fd9de6474c011438d80460e3487e4ac39a4e01fc7798ac300455dae2d68407080648a443a865caebf134c36a5253a4a62d8ab62c26f01fa5b141465711a49e12fcc4156c5822e2d5402a814e8ea31d443c9513b9de6008c11e858b22761642b57d5331c650c96192823d24ed53e650294f90c6d5a4e6b896c49bfb4a6458495b098431854b31874f1c061ccc30e8c6912fe30846fe8a20acf313ec69654d5a9aa18daa82c61d2a094f0eb3c8d2c96a752c4c3b4a2b93d210fc4f68bfd15e25c446034a23ad5e26be4d784a32d2526d65a984a31456288c4da93c314392d4e6158c1d16a62bd2a6ad4d529f22fcaba2c6370c5e185432494d58f421d3ca7c8b0e933b53544ce447d94de28cc4c7815708f95cd69eb8758adb70194b9a97c313d256c4585c6450c8e26acb6d8b0aae6b2a14b9a86310f3e5cee30a973b0eb15cf6c3c96dd20155ceeb7f971d27f95cd6317856d19c526ae323864513560f3458344ed8c8a191c5878adb13562c1c1f784ecae1f265cb8788c0858f16b4c2282c6ae5f191c53257258b5a0b1ab8ec6212e1f0b44a1057038d320194b31934b04c6546cabd970186225edab7cc4a923dd5bce3829892aa4b5d14a9256eb8c2e3acab70c97715562c949138c3eadbb086c0aa97beadb306cc0de8a12abf732245ee8c85191a57ec62f56d5ab123a0ab40ca8d00ca52746448bdd182e32145558c8d2d021684250862b21d55b460428c9ea2a72f744bb8c8d14325a043209152ad8f2e842d08b9aad8b3bcc87a56c391ea127c4b756b997422d341ba8b7caa6b18643c54e1f8a12079c70f5317ab5e54d437e85950dda4c5cb1b56af8c821d64b56d10d2ded544e60f84a3143d4d3eab48e53269e53dc646534fa69e185ca898b252e3e1f22b4ec2d705b229029a7d5691ca65a743ac86fd0f824d3c55e960f166d5aae25496a58b2a3832b4ec641284a2aca9fcd3f9102d45168a282f4a65b4f549965697984a))) (q (ReplayFast.packedGroup 6 0x27dea1d922f0d66185c32694510cf61bd40dc8eab136e3a144cf405789ca03bc2b78127133a2a24546922f0c9a1bd402b499d8896109c22882bb229245c48cb97e9028e451c69544e581de2c245428b0b00ca2c3ca9786310f4a1dbc3cf86ed0ade097c383939909ca380cb7a899d142e0b44c3c920902e227dcc0e8a1c89cb2a1431887a90e0a1e9433b8e032dea583c2728a811f112c3eb878e0296132a14093806501de15bc5848c552a6a2c3c5f98e02aa6b18c43d487050f4a19dc17a85df035a41ee1f384f898ab54bc22882bb0e0e4e648a491712fd2051c8a38de896130194077907b15d72a143248adb8c62380c3cf86450c02191c584875f15d6315456d507b889618341ff84510b224574bdd417593d205d438dc9f3136e267c30c871a82eb48bc4f48cbd0c321d343ad945102ea60427d1ca8513d218c43d487051356380a735c40f1e2e3e32077c28501dd363ebfb8b3299bf07f40428da6997b300453d8c1f21ba2bda077c12704be171465e8575273614c486c860d20f6082c7278cdf01de0f3c5a24cdf82820f2a65ed8bb00ca1714371d32d0c322a246c297e50c9a1ebc37a87372aa660a4a9a45c58896065e3068fe2824f621c0cb82bf051a049c77681c90b8a59940928cbd00ca463465792490dc532f68b3834d2c4d2f6eb328d8e8b8b0a3477681c903e207cc7d18cdf2b5616b473f8ac319fa428c5ed4127857e0a34c438197024e15bc7768cbd0b8a0194c1897be8b8b5994c4a83871bca18342e24e29aa2a491a093c2bf051a621c0cb989303926254c4b8065024e39ac4868e29025a3b52c4bc3870ef562568b39627a7d207246e38f351c523b540ba962703fa5a1ac49d8871dda065ac48c52d1ed9621e03e800900f6024c04e813b038a019c15f8cf7165e1f3ac39cde7136d48069008c249e472a5c6338b1118da07f410e8f22882f140420b566f810a2f8ab16c5ff08f618a43158a8a87f730f458e8c5918fe284c1fd8bd6824f59bc67e81269af748bc61e8c59083e35ea9fcd42b27f22f3a6bdcaa118f62c7463b862b04d235ea0cbc2bf051a065c0e4962d30e65dac66fc065231a337c371576b8b5a61ecb3297252ed6439e2f690e724d60f040248d26b0f71424c3d565ba2820f022fad4792cb64ce42fa8662ac5b0afc7d190818ae63efa1c4c3c32591065e15f828d032e4b241e18dd5032e0afc14692c90a1654bc1c4877b0e3e461c2ba963124d63daa0cbd887032e3756032932d0c3258b20cbd887057e0a340cb9891057e1c1c2b990f106b634fc6ea95152101624615f828d1f4707c40f983c4832f0afc146825f032e276e2b78f6c832f07c40f9871113b61bbc7d1819701dd621e15f828d310e142428b81f50076012402098912c725c92c48c56f311b2a943835887857e0a34c39987bae4a61debb596312bfa419ac39c2bf2005619e2ba9186b0cb1e64719585f80921142c2bc25f1ed9613e606831b17ad60ae08483069da70dd47695823a31e33fc0d08d90affb16f456157ed94324edc63b8b251c8e2aaa456cd972fda22b42de8990a2d7143c2de916b0ac60c2421a57f786da2894c588c6caf2746343d7873716064d64014562da31a2a242e155f996660db44c08a2523ee31b29f3d3e712810fe6bd983f8aadf05bc8185557afee25026b5c65f2f5a1572697c425249235c4a1f8b6287f312e4c2b83f8961b34bc6b58b0c9c8f06e4bc9495991da25cc7238958a9d319143238918a9bf2d441de547f984a128c5124835862220d49965361aaae30b2996caf714f6309c70052a5b0464a94c1552d1a45e51fc9684ea9abf22ea271dc9b709322c426eac5b9319d201e54694832e321f3491780290632016a3e6ca8d231a520c57b8a7b184e201a363ce3b1baa3aa499645b98d8e0e5c9f880ad0b721f32644d22f151a2c946428c171556608c64494150c5609a49b0533baffa25da3a6d22f29061d3c3a687ae88fb48bc3ad864d0ec61bd423e48a7914e029444f5217802a14d26a7c9b709462bda61cca8d0eb61d8c61c864d0dea353c4638a1f156631ec16894de9a9f2aacb9e971898732cb44638b248e9b1ccc3a68d4f1872445e4f989f92676284a61cd117242e30e499d8c58a22f2fd460091171819353e57b8b0326762c72221d22f1922313c59b8c2919162af4659841b2c59015e7558a89245e00a402b84431a9e0c6457b8a7b31623002659ca29166e35e455e97cd18e111f6755847d118e286253fc16f14fd11f675588c708872c9455598b118bd0e865b980f115120c44aa38609074248bc3a7864d0e661bd4b4b941508850e8618883a12a8e11f21d0ca89074111f65b9860901e211f2304c61915ee307c5fa8c0116be0d1ca748cb288fb2a24917874f0f5e19343c587330e9a1bd42ca92252c6e0dc410d956d2a52110cab7847c874328a46278b371af230a455e8c7120d6055c30441ab815e0e8417181aa8d6f28a44c181b30d6d53d65a8837c81472a349178a892b1a028ca7a874eb0970e5c36393a4b07b183c5ab832f0a694c765128b3318da30943a0898086435f3c1908d0ca44f1eec8c784bf0b760b940cd93f08dc73afc91396d91c2260022e1d45120621e4c2e186e3263960e69468517227560c6486918d2f725b64c00884d093e31fc2cb8c7ab05f00340445557ab32555ab64ca1f094a) (q (ReplayFast.packedGroup 6 0x11ecb6d948308fa338c61c447b8ade459c9f481e327ae2a146718e0288235994c6884110ae639ec21292471bca0ec42f7869521ae01ac8439578882338a43594175950a13b4587414d80ae00dc146812703e207cc0ba841108f60194272814d0276120c2fa8e6f0916242450b804d1a55285e7ef91470a5a0f02484c713226e054a2fac06517a9139601b828d00ae05d4208847b00ca459c0f4812709ca34ac9f4814d0906423c02695a327d51396032948327b6285c38d447b8b5a1424c3d8ced1e5110460ba8037051a07cc0f88057024e2f1c208924900ca6054272837688234a34284963106ee089c296973682eb015c01b828d03d2049c2088bc708f605d4c4b948304be1c6c2dcccc719bd11ee03298971f45078e12f93d703c61c6a208c411006e0a34093857508f661240a68483211e597c7a6447ba492104601b828d00ae097c2ba841100ca39acbf244118ef661241e185f480af00dc02b98d10822101c5418113214d104601b828d00ae63449648411097205649f591fc8823049c01b828d00ae63448b3811300ca4f6c4848a8d15120dfe23d841680af00dc146812703e6015c7a184072552428c8cb8411097243b4b12837f1d56122a208c4110b71465e203801f060258e43899137238d428eb5a852d319d3d0e7a18d97097243b40ac848b09121ae49f5801f2386058c0a4809721c13d0e48491672e4a01949ed8a8908f627cc30c84169d57070c89c8555078214b434a44118a1261da02bd003006f015c7768eab006e10441a6806524922a34742d4831cab5c64505cd2b0eab282c0dc8d95301a2cb2208c0371d56015c776841127ae2a343aa80652e3207bc7a14a0b963a3a1463f475580ae3bb475580370822132472a8e7f0952428c2d6915f27ae013438d85ad27ae2a14318879f14161d541f385ed2452092c6864a0b941662bc4d6515fa3ce41d42f64fd1841607740f096309cab16b49288dc3210e1b548a385ec89930c848c24411a4f239fc2b985ad099258d42f4814181a2104201bceab024e015c7768037178e0d34142900b22be0e0c1ad80651a56465c3898141009a05542428fd103723bdc7748e5508aa311454598a91605465ea41814b232e120c026519786e20ecc1da8d510a6a2b545d08b5f09f6087430c9236a2bf423c0a5871328fa0efa847c483091e12342659694a017051c6e190871e7f0834691403780ae3aac7768f3f24923ca401b8d2a9fbf451c8834037824e015c7768eab1e7e492479482851a06082c1168fdf006e051c02681551fa206e46d1cec31d6208bc6d14fdf9a46435c99f91e72a9e0132794c5ad0a1258dc9128ee707163ca27e8caa118f662a458e4f3f80ca16b42849637244a0e2c9248ee71e53026420895fc9dcf419c68182269d57015c7768eab19af3b9c2b7825f1e524924546948319ae55bc0f78c389e53492454286310f3e15bc12f8cd72e753b9e794942b24922a348af86470e9e55bc3b0873325263b9a794c56f150a18c43cf861504be492466b97349d57049c02b8eed01de01941f78bc71a9f4cb4a4186190e36337e032918d28a206e4be2903087df49242ba80652856463412f932d0c3239acc2a945083c7078c6148d79166e320430c8fde83c7078c0dc866b05ea3f441f786fd0c325e8c57241e3954231ec66f8bd680b70194952932d00b6544c6a781df28fd016e03292a50632463402d40ef850a62ea02bc05701de078c73dcda900ca1c1c2b990b91a8634ac1608e7b1d0a36540dc86172f953a1663d81df18ed39ee5968a4316060d1c79f4da98ae6363e2d696350bd2575486b80d122e65d7a359d72500ca3614a1d86b30c2e0fec3268d2b19131c141e641e381de015c08990a700ae03bc089806503c62a346448417058213fc0f796cd23be2b920f1c12701de15cc4ce41138ae621aa077c057024e03bc089806503c62f1c5eacbd51a5726dc4cf8e7b14492f566c28cbd0c322f546ca8c5918ab2a8486e8c7a97ab2c445818b1d095661c2160c2c11665078e077812700ae044c032943b27b62c241428d0304161c6c65e85bb0c320b046ca821d18b22a8461e81e317ad2c26032981509ca2f5495a4a1780ca16ec1608de7043a1b5c84690ef2aa6402cab68aa125622a2a272c0650622285c2728a07142627844fc89cd306a2892272c06509c9285e5888ae516062ccc58e983515a91396160821d1c022a8452c8a69151660d454b42c1942e2ae2089c5ad30f61424bb69637244a40d4afe85ed210e089c86b91cf003a04a40a540ef80ae03bc08990a682df285c5994113880e16b4284811281df049c02b816f01de60542728a8905812a0650e916708f5287668195c7041611ea20bd22f140e27844fc89b7143e267c512952906ea18a420b447b997a16ec50e8269142e4c8cc53847a943b29645348a9715720c548474a1798da437464745bb965a290c5888ae5166607f41ba80851e52479c6d442c18e3648bc65e8619282a1d6c32687af20621b7437a87371b1e3aacaa9962d0a0260a4042902915aa0b0411a44e58896183461a86ef050a0aec190902b03ce16ec12a865e82df01942d6850901de101c089d5fd0bda421c91540ef8b5a4894b1b85091c0a1b54b50811280af03bc272922f00ae50ec6bd802902de3244c2a980d191505be1f9816f0c2e214a0b7c16f29d5) (ReplayFast.packedGroup 6 0x15dc6b545c98b2a172405788d511a253f446146d384be0afc359c5771ed9170e01b97b30a0e170c32e865f2f5a158c1ab97b105020f0a2e1c0372a565ecc24884c90b2a17242e18bc7020e0aec22891712fd2070cc0a80ae8b871324248952b057e2aa4359890d0b86267c0d9884c8b871acc486918d0b860b4445946b3afca45f407881c68b872c0c71d810f1962170a319c577167d1326248806487bb0f74bed4491806e11f419095f088fb00dc2de8b3f082e15da221d629098a16f432f82e504a2538220bd22520b23d72153caf316422b8459482a715fd07ae0f58a43133e29a454b815729265b8a0f5d4cd15ca27845f190dd1795078e03286e2824f049c58e417583721baa093cc5918aa284a02bc057151618a455940578c5618b46224037806e015c093817503c6019430881eb070658749ae8d4e83d70194bf68617287607bc23e41e382ea049c01b8b23214e00dc1398b2302d205d402b806504e208b4308933304be15bc9528f230c2e078cc018443151247acbc981571d2d078e02b856f04be3db402b803704fa267415f4175806e015c319856f04be09e47b64127824e05d4032942b231a015cbf692e1005105d60938057006e18cc12f856f02ea3db413e8cd682eb049c01b863300ae05d4a1589f71af5049e02b80371646049c032841102de07bcb6686b2824f049c02b80370c666342093c057006e18cc2b7825f04e22c8cbdd857904e605a4308933304fa09ec15f899d151a2bac324922f0886375c81894510f163c1c4298f2d1e9e3a5c05e83c903d6014c3694057806e015c13f8126838f490c420412784e609c430786110a6214d4197832717622d5c82e857500fa0274954848f0921015e01b827f00ae00dc139860f0c22071c0f181270a6a17d46f283ef86024faa093c1e300ca05340788126829b0fbc0a641e380ca183c29a958b1ae260520a6c065029a05ba0e3c6333175015e02b827f006d015e01b8273164605a430781e300ca015cc0a974b06ba14d4ac59531143a182420b4057806e078c59181c700ad078e30797952ed9071e0ac8065302a562c0bfc5750a6d0566b76958b2ed9044e0428bbc80b7191c32187dd15e500de02d8807006e03c40ac817f03c62a3408984c92906071c1a68e54838f05fc0f1803701e2201c02d815902261324a418a8d1caa16b40e3810301fa0c84693486b981a27cc6ca8af6899301941a6806509920f6c9eb8fd10b5a2994b978ce5198a337429e87dd15e120d60f78b2483c705fc0ac805b100e00dc07881e309da019409346d5981a2bdc53d8c271c8d13b61a68f2883c713b40f18d4f0a121b520f1c0f109da59140e3810301fa13b4a4181e322ce1cbca56918d10691cbe1058efb165513b6032850909da1b561c38ec9271634b2276ca8527ae097c6648e0282ff056402d8807006e041cb39817f0daa1cbc65796e1038e0d3427641c7839203c4b229557038e6004b6c80851b311cbe01b880700b6056491f817f0daa01941a694308dab35c408481011bea43d20bfc25f13b6097c6b88101020e05fc032918d0daa0e0c38898bc8dab50ac272ccc72f7105fe6b8925303e262ea0acc05b022605fc272817f0226016c403803701e21b54397806502b105be0328ab902de2892397c5090b5a1324c3d976d2c620ec4afe85ed044e435c84391cf21665eba36ac05b02fe27a408980372e4a019414583a1943a1c6a0bfc11300b600dc083817f051662f473d417f81e25914b92806502fe071a0acd2d1142d050e14598bc8227201c801405b9dda016c01b8113020e056407887070ae6050c9f798cf0b5a536a0a1c86b00ca1cba02dc0370226041c0ac870700b600dc0ac8113020e050c383856f020645bc1d087130f66352a1d0c0370226040c0838159028654bc1ad916f0e0e15bc1e08409208a4c7a0a1cb732c8a0ccc575814285832f44611857322c66232089c159006e044c2b982c130c64fbcc6795d5232a16b48ed4113900e056401b80f12c8a0b040898a0a8583201cc688159806e1b54081810701fa05641458eed05824aa46fa921685830b0403280370daa0a2c776810707424e6a160c03702b21b5414580fd02065bb48f990fd1df615d470f84070b5a089465085ec82b300dc36a80fd020e040c0ac8057292a0a2cae194ac80af01949ea918d142e186420b82c100ae5f949ed8a8080af015c3ad4a17997a27ca36ac0370daa0a2cc5e97af142e3bb46ea4a178a125db48f98d2d076215d427c98df1c6616b48da8e828dab201c01b80f12c8a056436a8e61141701949f393db2bf2285c92d95e7141608742ddc5bb136d282e6d68a0b1ea1285e7b38db314170dd423d46d5ac8a03c4776825f00ca46349f38db3198e11ec24b85c282b300dc2848a0b02b21324b188e050daa5a84145976c941700dc14598ba900f0a1c01b4773a63645547c844e59b521392359cb2d136e478c57244cb98ee06e450c447b940e02145e54411978660920a6d42b2fca4cbc2cb85d90f0e1e243ba876d2f3a538c52140578cee015c2ec821d0b2e2cb2093d483265a463430c87af0e6e337c88b40578dba1dcc11a94772cdd00de0938037051a015c0a68411151a11ec26580651d0913b60328a0a89cb019440344cbacca16b4bb58e7f17b6132c01d81290292370c8a390870bd911ee54681e90ade)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x512241ec25f1f211c6e008924f242a620c261871b280e20f429b85b907961dfe7f491b50efe13e241ec7cd1a463194b4484f88f9b46646e94765af4e41d427c471b8022485412f85750a6e0f2c2dcc03d209a5a2a267c6492b6108ee12f83ca83cb5f3c812801104de133c30681e503ae419c83c80a923fd079600884cf0b7208ec0f2825f0b76170e2b78f908b7758a424097da83cb501c1a68e7f0b5a3f740f2423b899e1834812823b0b76363c2d693ef2e4916ee81284cf0c1a5eec11d8e4b001a419400945b9899e183481285310b723bb421284ed0aea16f440393888b731834298801104de5eec00e921724625c941ff97db0ae913963af9292847715cc2de823a899f5a6c905447d8aea11ee014931f234e601a1fcc1ef1431004e12f8012872715bc1c943f18466542c17743dd81fa040c01142c587b60b121c9c02906b60d7c8a0819086bf2f4c01442c586be163a141c1d9236d092e2078f171f15049e7f28c0d18ee31fc61e984f07e1022e020808a806f16f4b14865f07ba21d2008c03730b2004414180371ac2092c6c280652876049c97688ab09525c5453f87070c0a1f32093c24b006e0044b8a82831ac2019450b812728763614461825180ca34aa125c2831a1a48a427282512be1004601b985d006e0a0c00892ed099e1ba415f82e504963daa008c011050600dc2728065142e0e4c91381c9024e0fe40328a89057e393c19082c487f30afc49289b70b7206e4079820b2f5e381a1c9c4e500ca361415f8283006e393cb6b839308f60724093847d06420fe223dc4e5006e0a0cb6b839300ca0afc3dd918f097e3644b3880970b7601947278321011a05bc10e8f511d1e36b47aa847508f516ee5728b2d14862c4459981fd06ea3cc2272c2831a1a48a42d6824b04a258dc152c5732c6900461418037186e0044c2e82a480230024049809d013e04ec946979f00ce019415f82e510c220f400887fa854b0a0c01b8e4f186e139497686e91866133c16782bf05ca0944af88d8500ca50ecbf186170b760fe41528c7e8b7726dc9e98b1c89cb00dc21193330506393c61b82bf03920c8427280650e36049c2dc82c59a5607240dc8e811d8232e40ab82c3058a389463645b9965a290c4db81b91d6d139668692290b5a092c6f185ea88fb2b944db8b11166606e476943f99a5607240dc8e811d8232e416193d286a701942dd4283806e16e414183530c6601948c68d791452322c30b93d3106632021a9c283006e0d4c55e8b37145220cc2724353806e16e41fc850700ca16f4567963706a6158a1fcc2830b7200dc1fc863300ca463464a8d79166e28a45f48c8b0c2e13fc9e98c810f7630dcc11859518524bd463843f9850616e401b83f900ca2af459b8a2908fa1396640817502aa055c7d08c7088fb0a0c01b85b907f201943dd98231c9e097c34886d287f3141c2de8acf244a1d942b14283909a0a0c01b85b90c664634272847d0b862a34a4183f91d66132455545c3ae2a0afc0e4857719c23b5cb6c8ebe8507213442085b9006e170c46a8d4f0a0e48c4679828325d5235601b918f186e608c1678a8911a9170e4268841121a097ca15918d0b85243601b918f186e0b3c9ea88d5a31a40c430c932c908316e428380370b7a2b3cb1b92251082158a426c5b9006e019428785bd159e158cb699637244a21063b2835386a609446af82e486a70d4c2de8ab10a1e370422e861320aa07ccc1e476586a616f4b2e471bb0ba50ea2dcc0370e36452c032825f1a9e34acb8a985d057e50ec2dc471b89ca210401b884d2f8650ec3b288d50e351d962728841006e2134be1922f28765c543b28df6909b139442080372856213438d985d11ab049c50b922f118706e430c9450909b1394420803730ba1d944fb8126908300dcc2e84e504be00dc58595b113d25c543b282bf0ae63db23b2c5092dda5e84c3344e5906600da23ec9b7163a61f459281b930350fe67598ab886db0db4503849713c10db6252849917950aeea418c17143230fc4bb80f3014900de15d803707f21ba4190970b2be230cc032836d0f9a520c54680652e324634302870686db1ba497683212be20194b858c33059e12a425c8a7f06da2a2438381ef1be25b343b28b0315ee1cdc9ac436d97e20db21fcc2bb006e0fe4272847d1a9d201e69b857689cb01942de8acf00ca1236287823a888756c48fa870513550fe612f82bb006e5ecc22197cf09ca2c8c6cb84b915060fe4330914903425ec4b3a848d07620ecc3ee857715be5dfa3eec60d21da14d2272c25f08860194be78e4f0da62a2499684e50c32165432f82cf0dd7463481846d3966e28a464a8c71043a055c74644e580ca4cb430c8a89231a1e2a15dc03705764bb437481a905ca02b4bd685b309ca041c8fc844a89cb0aec01b92ed0dd206a4172824b015a0264bd6970b186616cc15f91f900de3c94964966503b23f64a878022899313fc248c1ef27450aee15d8491099213946a986d28dc735c4283958b21e91b4e12f82bf03922434b6c8ec489cb0aec24884c9231a50ec27297ed0c2e1e4c8778cb30052463430b875b0d9a1d8c0f792bb2b5a214a272c4e504be46345e397e50b9350ec2e1c40f1e2e3332272d43b04be463415f84e4857700dc24897b30992170c3698107057645c4225845122921834bf481c30b92) (q (ReplayFast.packedGroup 6 0x14d437b8d230a9e230a267c2a7024e076c0088425099e501c9768f4709a5133e0ed8c35011e10942148169084e0a9c0e481e50c1a073438883938126027403388810677013467c87ce854f076c093860d1dda436c153833b27d207a40f281272042097c7768d851c9e0e4c9ea931d1c4233446dc8e950c9a05cc37098728727079409390211dda133a19dc01104de28d2153c12721b65ecc0ed842708520a9c38880931c690a9e3b2812721b607940e6c25f2bd9049e19d81cd0726076c30681e5141658c49eb82a7231a049c54693d70eb221ac37e875305de0b3c33084a909d21fdc47a42a7ab62191c32182a6872700440ed860d04de0e4ca03877f08a24b3c0e681db0c1a07941c99631084a10a40b4833b039201342b98f1b102e0fe21ffc1e70ddd0e4e50581cd867600440ed860d04de0e4c87a93d707fe287487692c72b62073250ec3ff0022501c19d81db0c1a09bc1c990f5086210cc0e485311a064f6429a8209007a4b3c69190d70bc622040b1865f19f201341678a1c87ff0cec0ed860d002209bc1c990f527ae2b3c87681cd2dda280a1c9c1db0c1a0044137839307fe501c51a877fa4fe1c6e1428b4087ff07940ed83ff07260cec12f81c9175a4ebcb6c8eca87270cec0ed81e5084e10a461a9479011e0e4c3bf871b0e211dfe61a860d20ca004413785310efe079c6918fe90ddd1dfe46185b98bc657b21c9c1db085205a40ed8c350852109c00881c90c1a09bcbcb840f0aea419402685311bd2203c388433b83b61834008826f1dda0cecba594d10efe16e41c9857300522bacb448bd295d70ccc2b98ae1832200a251ad21720d214d23bfc5b908a20044927988304de0ceca0381db0c1a22043bf89f70cb60ad48ae82088b7300440ed860d249e220451a833b0022493cc418765280e07943bf95ec86773bb40ed8ae1067616e44edd2c9203516e657081e50eca276a19dc01103b61834927888103ca09bc21498831fba1644a19833b0022493cc4181db0c1a220413781e51fba1644a19865b08a22b8490a88c3002716e40094ae19562076a1ffc3ff22d12b3e0cb81da95630044306924f110215d451a8530899f36142674aa98b7a58da19dd0c506752a9647788df12b2077c4784a859b0a6054a7c95b0946b07c4142860d04de2d04b068208933b097c0e4899d285617cc9728617228926762218a352d7e2f3a467d14330d522669e992be902f361440b95b103de2f3a38dcd850a33226423ed5b130290e4e897801483b7004438d839304de50fc0ed81f500920a144ce41db802209bc1c9943f03b61c6c0f2851908fa548ca0392ed0dd216cc17184d30052298cc09961d015e4d4c2f697550186314c677447d802209bc1c9943f0a32485446786130a1e076c77690a704be11f41e591430b724eaa28cc01104de20ac461447d80223bb413786130726143c0ed90a70e3615da1c9c1db0e3600441378613150a076496481f50a3200ec020804908fa29fc1c9447dac7211f2542c71b0022282ca038a850ae6466c7c84a85802209bc309871b03b60bcc4d58a0b14fe41f4a0381c91a46435c12e907f0246030c67c804d150723c447688ef03be237a53fc34d1b5126ae0088eed249e620c5059407214e1dfc15242f3a176560446141db8e360044137861305e6143c0ed844b119e07a427d966514fe26aa540c0290aee2a9253fd65f1bca058c0558390933b09bca1f81f5007659944af899d24ba5d42532cbc1005126761378613050a0ac4c2d854b2f0d076e008826f05e6233c309850f0e360794225899d03b6501c97686e90b664fac171915f09a65874c098de525f6002c897802906ae41946a891992bd9134e46a84d304ba028471c41db8a1e097c0ed965f2bda290e047808d001648724cec01108964854137861305e6143c38d924f2496620c3bf870b0dd216cc14f8e8300de348a385ceed03b50bce38d82f30896004413792c92cca5d241c9940724fe0cee14295c085e7004413786130e36112c179833b133a1464007870a933b0bcc008826f0c261c6c225833b001a1c2e832857306bd0cee80c833b001a1462179c0110e361c2c90a844b1416501c0e481e5133a587491485ad230a604c73f82cf05c60bcc8af8485054a0134baa8cf9143b044447a4a0b8ade20f2385c71b002209bc3098eed08961c2c0ec92c903ea5d2428c803b2e4a11f2385c011249e3bb438d826f0c260794c41876513b6501cb92877f20fa048c4fb96a30e1527de2b985ea93b715bc12f977e935736143248a8d2b624ef4ac6499dae4a26720edcd850c922a34ba2958d263a076c9df499d8c922a34ba2922f2b1a028c7f5875907f21bf49f6490d8092409a46ac09728e9230e0089215053e197a415d7632b011c6e008826f0c26522c28695ff0e36004413786130896522c46185290a5607cc8789797263e06c465d883d280e20ac12e80c301a20f0446a482b839217bc76687b31056614a461c71b002209bc225948b03ca230c29b8875280e5e5c486914300de0324af6490d9a46466412e80c31aa20f040d88cbb11ab56c464348c38dee004413786130a4e4c6a43ac25f1a4621368a195ec8e37004413786130a1a522caff871a908345ec32f471b8a1200447768e4f249e09bc38d85290a5643c4bcb931f107a501cba587ad10d202bc2068def220e) (ReplayFast.packedGroup 6 0x4401b826f024e1ba455793cf0576080c14f8b6320ba024c033833700525ec452f412781da00441378037024e608408094070576082400c80212176111c5e4839307760b3c0ed43bb84de0a1cba84393a80e493cba591633106211c53242bb802209bc0768101050e57020edcd85102e50ac97285f307f6185c44c41cd87fe184a093c10902025a4cb92403781da0a2c00880ed006e076c09382a704de0e4c0e682bb2906126cb5f89ba8577097c501918d057607bc78241cd9dda03b4008812704de00dc0ed8393054e07345e890512ec6197c1afc2cf06bd0e4e5e8850f2fae4db21afca8d29aa2a243754127824e03b412f964505ab4094af642a78a0e340429a4127802203b401b97af04de097cb2295ed044e41e409341db81da0a2c07680372f5e57fc0e6c25f01da458c69141919a2a462a093c127056905fe2848d012ed9049e0548d14806f03b4084801104de049c0bf81cd006e064430681db05122e320edc01104de03b40e68aaf024e00dc69781db054e0644223860d3016587c5b141db82fe18cc0e64191802209bc224943f1cbd00de008826f01da0734557817f024e076c3068425006e0a9c0c8820330160a245a0419183222d8a153c6910456415c90d80a91775076e0e6817f024e00440768109020209bc30990a50a1e06420e6ca0b02ff004409381c901da040413781cd02fe2abca458507084a111c0f281db05121c445a0809d00aa048cb5387e10fea1f3c3f38d830fb5076e0768101002209bc0e6817f2916111c94141cdad7a62f444594e682ff03b40848101002209bc0bf9693304105fe0768101002209bc0bf8613084e0734144871115362d020e6c0ed002209bc0bf86132c5e14d20bfc12701da042408085091bea3614444847c824f004412f80ed021209bc776924f3106130c8b1812702fe073433c97b1005215dc6e2931f2f9e58bc8ad977e839b03b40938eed04be59140e68fed2f9e0a2cbbf41cd8aee05fe008826f01da049c5578eed02120404a45962f03ca05fc33c93aa82ff03b4b228011020209bc0938aaf1dda522cb1781e52f9e0a2c0e6412781da458c008924f0202048c776817f0ade049cb17842708f5049e093801082ff05fc55896bc82ff03b4008924f04de04040918eed0212076c306962f084e0794a19817f051243145a041e5adda1c44bb641db802209bc3098509150a37d20c8cd711339049e13782871cb903eea67931c81db049c0ed860d03ca004413780ed280e58c4bc780fb25da1ba42d982cb12ae0b8c10188c309a6298c87a8383211615940fa940b00820efa07dc12701da004413782a7077603ecbcb80290dee01bc205819081f700440ed860d01da049c15380fb09c6485416a83bb03ca58c4bc781c9083233e41c9835e89c7501c306826f0efd0eee153857287270c445418a8d07261d544bb40fb854e00440ed860d03ca03b4b1881272f1e0724137842508a2393c37b85732f2e00a477c8e451d5a355c7f9816d02660d9447580fb11e90a9e00881db0c1a03b4a03826f0efe0a9a16ac881034e0a8433042a783b618340f280ed2c62049c008978f038e0724a03841904de4854298853506220cbc37b82a70546230c14f8cf90b2a198425483bb072623bc47088f105aa239a1ddd48312fa24ec4a8881512b50e4e30a86370f3e1cc41c984a308790e4e4a383a312990a9e30681e71a463fa412e85e31cde235432e40edaa46076c0938393054e097c27486b707260a9c0f281db0c1a049c53b81c70022097c27481f321e2072413789e91b0a0eec07680e919f202ec38d804d01121ecc04d88d52f62138c878852d1aa21c2a38dc8f52a42239a1ddc1e503b61834093839314ee36140e382a713d2004412f84e903e607c487881c904de10d400a816916f60c341dd80890f66025c6a8888119f21c2ead8893a87770e4c15381db0c1a049c12f84e921e2072402683bb07ce61d44408cf911e6446c47a439384be170c153812703b618347f183930d6f20b4876439383b618340938fe303e60a9c1c986b70e16007c38d80890132026c46a97128e373f8c12f93ab0a5a3e42385c5c90aea0d2a35bc1db0c1a3f8c0f8801104de4e7438d439384be049c228832b0ae63e42153c12703b618340f280111dda493cc4184c3054e29dc92589570d6e076c09380111dda493cc4184c303ca18341538a772496255c385825f04de109c228832d0dee00a42bb97b11bd25174861902707251c2e0e386b7899e172600b801b0869133e5a894df10fe13e2153c1db156226ac093c1e503b6049c810860d002209bc15384cf25da1ba42d9816505c6220435b85c903924f5c16588c300aa07a49f48cf9009a23b4a6788f0859716cc97682cb0ac517260ed8eed13b6172235bc011024e133c37482e325da501c0ed842509a6049c26782a708a254542e4c5b303b6230cb0444cf854e133c2e492c92e9243c454045c98b920a9c0f281db024e40844ce8431039a4b3c3898a808b9307940939021099e0a9c38544cf83ca076c0939021054e10944ce81db054e1834008826f08a2133c14280491719133e3b2825f054e07941c9c5772efd0a9e09382a70b6630cc2b28d62854f0a9c0e4812703b6183412f84e927d207cc26790ed00fa0e4a267c1e5024e40846c282a7099e097c5d685c90d6d13a60ed860d2616))) (q (ReplayFast.packedGroup 6 0xadc137911f1cba46248bd415f83c237d404f820882b7004401b82b72005049e2ba83ca81a737d473a40bb8142024c82295c910d10056295801481475bb489d405b83ea0064228951524e22424a7a4037802200dc051815b01a6057ca7980a3002200dc0ad80bb204a57c4069815f0dd20a7c92e953b0392232c102826f064a152c2a895a925d6340401491630832354402d96a70fc64d4a069c011006e028c0ad80bb0b661ba414f820504de14444618055064a152c2b2885d25d600a4a058a5e817700dcc2e812716e6004412f80a302b6081401b85c707f6072405d8039007e05fc00480d3035505fe09380bb007e00dc008826f014614440ad90252042011c9d583fb081d02ee00880370146056c09380bb01c2042c2ab96188177004412f815b204a049c0518203006e09bc28892eb16c602ec2a583ce82bf09bc2838e2701c234040f98534824f548c093801102b6028c01b826f291610ac217902502d22aa46c2815f172e05fc4f4809d0126071403d804d2b6220920bfc7bb231e12fc2ac925d08d5057e461854f2615056e0ad80370022028c0af92ed0b660aec283860d22b6012401490f1280e09bc14283251bbe3dac8cc8d5082bf00dc051815b01760044c2e815f02fe09bc142835f0559057e01b80a302b602ec008826f03e6522c2838e370856038403e807b01260274b768857038a0fec4f4804d10261f3ca5f8818817700441378e270846456c08480ba82b7057c0ad80a305c6065c008803725da09bc014916318460a1c6ef8a5e85c700440518037242a065c97686e90b660c9415082bb0a924bfa15dd5a908ba158a0cbc83d02b615da0bfc50f0b7a5b4a0afc011006e028c13792eb0a261444093810916c6024c7f48067050e3c920adc0a3279e097c283853501f71bdc69140a3806e004407d815b02be07a40ea927f218a560404f80a9231e19942638167014609bc9af8b79023a4484c45415f8022056c07d928b006e09bc0af817f1196501cb6b92ef0412024c0f097af2bca58c4461921529b60a7c8c782e326a639ca0bfc15f02b603ec945825f0ade05fcbd782090132432cbbf417f82be00440ad80fb006e0bcc90a842b053e463c19b415f8022056c07d928b006e09bc0af88cb280e5b5c9778209012600840f097af1a062cac5e495e52c62230c90a93530fd2178c37b8d8505460a7c458918f10fe27a467c95b11f4e24ea0afc15b01f6057cbd795fe82bf065c179415b81f600dc008826f25d6108c0f0882b108103ee07d828b01f605fc0ad8011006e057cb6b9407119609bc15d985d10b209bc14382b1023a042c004804726a60ee21c9c5271a010aee0bf80fb02be056c1fd93d700222f4401b96d7280e232c078826f30ba0a1c6c282b1023a367c0858009008e02bc1ac8f6b01a2354451582ba858f2f3c0f793f882ff05fc07d828722c609762b98f3682ff004401b815b30ba361407d8109020209bc975815f317a14646fa415b802200dc0af80fb04de056c94692290b5a611416787bb032205fc54681110725064613792eb0a2e2d8a0afc0fb051603ec2ba825f22c60f2a07dc127006e057c12e81e930ba06441fd82c7077656344f480fa858f004401b96651196501c163928d0b5a4d4c87343fb80225c4401b4191806e00440af88cb30ba059c12e812703e6064404992c7038a019c1fd83ff0ff6218444f8825116a62dc45f43ff80f60134409881f1032187443743fbadda006cb6b826f0f7612fcbc784f723520d6443485e1263d0e4e91789e92061097601b8011024e617412e971107265f3c1dd958d13d236142b980291ebe181461343bb93d23614ad84393824e057c008803730ba0974b8882e31196501c94685ad26a65d3a171c037058e0ccc2b98fe7175a3c0a12ec0370022057c465985d02ce4854b8881c905c6097491485ad2eda489415086f7076a33e4026839311e90976008803730ba5b5ca03826f10b20eec45883bf0816430412e8d2287771c4c8848d22872748a4167811085c7004401b985d02be0b1cae38127280e3b9cb8882e3072625444b7892511ea18646ca4393a63a0724b6c8ec31dde08740ed42e3802200dc0af985d058e3614093971113d256c20afc011024e00dc17181e902be6174b8880a282bf0b8c00880370726057c94893e08727004401b82e303220284b768d690725028e05189e91bf90e4e00881c92f9e0b8c12f8127006e27a40c880810886173a0c8c26f26be06445bc42e385c600dc008985d024e5c4419bc337014607bcac6433793d2110a171cfe30a125f3c43a4191b11604740b382e30569049e919803681db5ef42f540bb9862545a01bc0ed0516004401b940701da09bc0938bd12f5e064410486e9279e0b8c92e829f044e57c4192854b0aa2184c0709163005241440048eed00b634049a98d5080b74f3c0148a8d25da12a45e880f12b9635441f385e7215e4f5cbef96a700b61edc05d43258b66358c97d4191802203b413791631a46435c0c842bb96fa2b544e68b5f0e8224ea0edcae506ea2c42093c011006e501c076826f0202042409398bd050e0c944af9751204a0b8c92e81db05764bb469784d2857700441378109064a0a1ca038e5d041229fc21284470032134c9d59353233e1c4c53241db802209bc19292a90046078487a9631214d049e07681090202) (q (ReplayFast.packedGroup 6 0x462411e936e832f059c28b85872bbe27da02dc28d057e112c228860d00b5059e34895e713ed016e03381292fd2070c02d85b1048e27da009c015002619249a782f715b5004e146801308a102ee05d815b8076054e681822c8177005414682bf00aa5e5c17392970786112c95a860d186a008c05d80652bce015c1b6956902de332c7b98a2f1d524cba05dc067044a016a033c1c12e8e069cbf4405b82525fa484381c32ca602ba02ac5c503c600ee2849216806f024c04f80a125de019c1e54015802200dc02a801500764b9c101826f0a2222aca9d96d702360adcb8a805b1172409a02dc5b311565c6c45b815b07b900ee01b8011002a0154b6b811b25ce0adcb8a940704de4a54adc960125164bbc72e81e12e3610acb1888590076016c2058e7280b7004401b82b700aa0054b8a92e72dae56e4b00940704de4a54977811b1cba5c6c00c928b03c258c4215831d007603c420c8a8d13d2361402d85f3300a1d6ca0e8c1e80b727a46c28a2a807710ac681840b032e22c200ac055002a16cc01b88ab0022501c13782b7252a02ec964805b3026059c014940b06ae50d40fa8009020600ec0578153019e354202dc055006e00549768011280e09bc15b929509a6015400a8037115602ec9648011280e419caf8826f056e4a54b32805b086a456c004902a80b7501c13782b7252a016a05dc055002a16cc01b88ab002209bcb8d88b7020e03f405d9813115a5ec4a1a8b4902b7024c7f491d32b9d02ee0088037056e09bc02a8015064a02ecbab88ab252a5c6c08388b725da501c2699505011e40ac7f495ec8177143c78a8551059500560ad8011002a09bc125803700aa02ec15b940724fe3bb415682cf2fde07a454681110355092e008803700aa02ec00a815b2cca09bc15b940704960a94145803b210e054a0d5d483231a1d6c3b181ab299e231c64741ab98ee132cbe48b2482b7004413780550176604ca688015280e00dc15b929503564bbc0ad8573052106ae0088037056e09bc02a80bb2e36604ca688015056204e40d5424b8b5a60e473f858b0902184a0bfc9710f3d02ee00a8055002200dc13780bb2cca4b240bf824b086a36a4141424b806e015400a80bb02fe004413782b7280e4a5408384d308a2467c02481f50032092c8609755288905fe96496650022501c13782b7252a266cb928283086a016ea5181070012016a05dc01500220154a03826f006e0adc94a971b02fe0ac409c80bb09a6467ca6881ab82b615ccbc3415b802209bc01b8015027b5c6c08397a88177041c008940704de0adc94a902b0ae65ea400d847a802b004401b8055280e0adc13780bb24fe0ab45aa815b002a0a2c008803704de07cc0f880d32f3e3fa40408055056e4a5409e961f2fba054c32d98d6827b07c4008826f0a5a028e1719010802b056c008826f00aa02ec0f881f3006e0adca03927f16aa028c158929509a619742ca94db03560054145816304961c4c09e83bf05c10b8e7f48f9085c31c4c0268bad0d8e2734900831513c1092e0a990871ed506ae0f881f3056e041c22586ef01265e7c870815282b702ec145801104de015405d81f103e600dc15b940724fe2d540519571252a056c8158eed1336024c2e480150c2614a4870931f10d1056e0088037056e02ec02a94a31fd2624422840bb80aa004401b940704de0adc94a815b01764a2c104817f00322cacc0981ab0e265d54af641ab806e004402a928b056e06ac92e865f0bc63daa0d5c03700225c6c02a9407056e054487b90872bd902ee008971b01fa041c45b82b704de0ac409c81ab09da5d5c05d8df503ce39d20d5c01104de485c05d8df482b700dc008815b1dda05fa0adc011006e0adc13792952e360154a0382b1027240ac05dcfe91a45015601b815b01760044973811b04060adc02a81ab117207d20d5c01104de056c01b80bb25ce0adc08d824b04061444b8d88b707ba024cbcf904502a10156008826f02b600dc05d92e70236092c15b948b035601545cb979f2cd9092e3dd84bf1c9906ae28392e7040609bc28897152e3622dc29883dd0a9e14d43dd882d235102ee0088037056e615c2bb8011006e056c0d580bb02ce22b415b826f291607c40f9841921da10ccbfe809310ae20b4bcf904527ae054c07882e282cf041cbf786e3248d02ee0d5828b05e606ac0b3805502b6004401b826f05c25d8c2ac85bd0176276c0b3815b002209bc01b81ab00aa0b84bb182b705e615642de80bb2d8a092a05dc429084e02ecc2f902681771c440f98bc701750bce0d5816700aa00440ad80370a9e0a2c170c2b70cbe49740a7416782ce0a2c0d54167802200dc15b816730ad092e28380150a5d059e0d5815b002209bc1798167003200242e4948b03e9059e2bb815b002209bc01b82b705620ab45aa82f322d606ac170906704be4a540b3871103e6005418691ab27120cdc48483bf175a092c36943378cb645e2179c011006e0adc13781ab02b60bcc00c8009012602848bb81f50a5a2f1cbd88869208a5eaa179c011006e06ac1c493c10aed0b8e45398051c06187c44942bb856e3daa148d78701962b820d5c01104de00dc15b815b116e5c6c08380fd0356097c35941aba916141c90b85350b7646a44569757105a602c14841978e2643dcb36417fae36041c0bf925d0cbe56048c490ba82ff) (ReplayFast.packedGroup 6 0x4e00980010c224252012c001004a005403280552ed903d60b1848a81df01741774057ac0a3c22012c15900c9004e00082710c1e019400a8013004a03d49b78057011f416478a405780260afc840402580ca004c0008025050209c4307936f057e024437b90591e2a082c12e402580ca004c00a82f7000209c402b92530049015e15f801505ce183c308869701220c442bb90591f3e169c7524013800209cc09282710c1e184400a82e700ca0afcbb691f302b252bc1c9803d1569000600a8001003a002c047801301de015c897956905ce3c0c7ac95df0581015e00a8001001603bc00993d51ca60b9cab48103003e00749e793d90c1a142411693eb002a55a417393d5011e0cd402b8beb185a2ea418a8f5880af015cab481ab091212a484c87ab0f8218643769696835755a47298a1702cf18648184129945a2faca0f958f010a35d2077c0130002002c047801d002a0b9c0328129225e03bc0b395f12d66086c11390590e0e026482281ab2a364c820b3c2f702cd03be0098129002a03ba094c00100ca004c834976c80770afc146401380020404a094001802a0004009803b052204a415242c186663c0c7b842a5ac8a0b9cab482a5151a55a41738e5327aa52ac2ca9537151a1eac25483331e063eb2152ca2d17d6078c0428da482530054ab482e71ca64f5409442918076004c00a82f7039a005407882910c820bdc70141ab83561c1a148d4ff05ee0a0e30a86310f3e1cc43ac86470c0610fc57c40f5857e0b9c12f80f52cc6546c7b040f585ce0bdca7f816f19b500ee009803b01e9092e5168beb283e078c1254251adde61fa125c0851ae5065e59d8a2d18ea507c0f181571c9103d6000801301ea041c078801505ce0afc0cb9569267607860f78f08832f019417b82bf032e57c410d82f7252e380c6d888c0832f0b9c94b85771c0655ec7cf40f580024f3c0098107057e097c7b540138002005400980f5032e07820f5c3331e063c420f1c1ef1919078654693d5028f394c0a3419785ee01940cb85ab2be2457c10d870703560736a8d942083570bdc17396630c621e7c376956725b656d46568e02832f0bdc199816782ce546c9eb94ff14ba2ed43de9209154e12a48fd416785ee059a0adc64702b633020b7d5b52a3a540c02e9397063619043238ae682cf4ae470196630c8e330c0adc1ef164d05362f5973727ba446207ac01505ce141c9e7853504be0c44967805d195a05349ea80f4829b0054283853500ab0c4402a4147aad240c205dd637244a089c056871e80270004924801505ce4a5c05d836d2ad204a4081801329ee1042094d3cf0207097c07acccb206102ee00a82f7004b5c3c17b92971c05004e78a903f2d6500060008013007602ecafa8025002a55a417382871e063e5a012c01505ee0b9cb228025195a0a1c7848e0303de29d2069d4ff176a52cc4e940bb8026000401d80bb1a06034c00780470fba48b205dc0010a12570cbb6403b821243d477998208003000400a82e7007655a405d403b802a004c146803b000203be1738025017715cc7ea4025ab6a28f4a8180252e060c6ca804025ab6a28f4a8e950328325cb2000c013051a00ec00a8001004a49a4032956904a20bbc37e8d9d0da9009600a82e70e5e1424bb68311203201749ec803d1e263ce41088d408003004c146803b002a0b9c15f80bb00ca55a40778d0301a608b4007802527d637943ee92cf007a019c0b181292fba052c8a395ef2306373c7eb8f5b1f9a3a8c6cd80011f9d03be12f85cb2fc23df205dc015051a1424bb68613062203bc681936f06e2120427884f307ce06b402a805727aa55a405d83a92c7a1ca205dcbeb14d24c5c572405580ba0bdca10403b9aa60afa009c1470076015400980f1002a0b9c50580bb00b6040c07a95da828f004c083803b00aa051c0328dfe828f041c0848ef30c2658bc2b991631ced02ee26882e700ca55a43f78ce70e99015601d8013002a015450582c10206016c0329681028e600a02dcef30355015600a82e70076004c0b4810702120afc02a805b2666184c7798f1f032e0d4c2b98c5680b7041c8b180152c5e52ec38385732cb1015608380151c2500ee00980550076019454483a080ab04246fa91750a69004e0b480150026016c0098055007617d202ac01300aa0f0c95a8331004651c43978b0880ab004c0b4801500aa016e02d845105ce15cc7708fd480b70b9c18892cf01764a5c16393fe80ab056c0098055002a0a3495a97970662016c04b90d7208a0774691405ba59e0b9c0b4812900b602eea1d95691ba1016e96784d105ce0afc17b86310f3a405402d814b239e43042f685951f9251cc32c882f1429016e80582be80ab62ec0a64013851a005402d80550026192454680bb00ca5a049b08147a82207ac0b740bb802a0b9c15f81690176145416287070ae60ccc77096071d4e3f2c7e28713028e3594bb989e48177184cae685908027016c02a8013002a0b9c14682bf252e112c228860d00ce04a4bf481c32eea0194a29805706da55a430b81ef145e563c77e4013802a004c105967103c21634032836d269d015602d816900aa5e5c05d8649242e00ec6818f1f00ca082c304837e81770054173844b0c1a30d43b28531039a5ed46f1925b00ca55a4af7405b83ba02ec009816700b6065c0d5c613086a)))) (q (q (ReplayFast.packedGroup 6 0x9401b805b024e186c12e815905820cbc193862f002a49a437b826f04960a44abb82c51a460a947f48022858318bc00a926920d20fbc4e8842b1bc9056601b805b024e09740ac862f22021ea438287a50ede005493486f702de0a4429882c1058b44043d2876f0c3607dcad88e7d0a82126a160cd2305ea435caeb95d50bc64e044b584d91e324b2c108976e854b348caf381e685231434293937b26350566188966302b22ecc9b489d284bb18bc12f85751f2106d6317801501a6598a093c025006e1bdc02d81270c5e0054934826f036a4064112824b039259ec7588d131df208442938ecb1d76579486b95d50bce44a4458424b865e4bdc203978b0a4e0ef4af2984a844b18bc00a926929fe56c20dac62f002a311c0da81eb83d605be203816e83d759ec9ca41b5a9fe380a093c62f002a49a4093863703ee280c3cf87a50f3a289ca88876f202a26d42cb861d2909016e12585092d2218bc8f985750dee0c4401b802504de4404148879f0f521cc4382822501de57f402d95e52b5210640da96ad087906d6012921522021ea4382803703d6435c3e6861b272a44340da8aec83d7348c2f682a30b2a55d4235405b8c5e47cc2ba85090dee07ac37b850923e618bc2ba802504de00dc1128281065e5bb400e805a844b47cc2ba85090dee0892125c509004a00dc137862f002a092c12e95e5252e26bcad84291a3e615d428497af03d509768f985750a121bdc140825d003a07aa140cced1d92178c133d28b1a4509768f98575065e5bb4137805a849718bc8f985750a121bdc01b8225a92207ae9ce81031a45057e286850b056e5c6c45b80fd07ba057cbbc416fa45638ccc6f91b52da90426278922b0cf2070c87283bc81df0ec42f09224806f00dc9418025006e4ad40848101101218bc00a8535234a03ba093c25f024d00de0128809006e1904c5e826f0c5e00540b78507279e1b8c97596631c2627520d5c4170a9e348a0acd1010f521c143d287170c820b5c0ac41978de244020b7c03722021ea4382816f317a0ca4b31815b257a49220b7c02504de14249758037101262f488087a90e0a598c0ad91010f521c143ce90150f4a1c5c3cf86ed062219040b7815985ea0564b24944682b326a446f89b102b2268a0adc15b05dd05be16b88c90f1a12a42ca8ce92bee58da0adc2d7132d00de01b9283006e46940128809006e4ad408481010c5e005429a80ef84de37d40af809d2e0e4bca01bc025101262f4317801501de49a413780370a0e4f3c37192eb1c2627542214037804a202419480ef317a09bc0ad84232c2e0cc419492eb13fa149c04e8fe9006d056e317801524d20c4462386310f4a1ea438b870502b656c2077d76d0dee0cc419480250a125bb407793cf217e097c1018d2281df18bcbb691f30aea1bdc0779249050e34f478682111e6a3dac2f196e682b731740ad84a5028e0bd20adc9fb11ee28840acc34706d5051e0d9894281df0094317976d23e615d42848129317a005413792eb01de52ec5ec41298bc240d491240ef8c5e005494b802504de14249758c471c050096317801300020194bb68311317a005401280ef22021ea438281290f3a40543cf873100ca14240fd81470f1a1654676910d146d051e0fd80652a3610f420c923b223904a68868a3281eb4404bfd87a8804b18bc0098001317a0194bb68311004a005407789a114fa18dc3cf87a90e621c140fd82f5153206e49098aa281df18bc009800100ca5db4188952f307a142400a86210c621e7c3d487310e0a03bc34c82ee81df0054c5e8055094610f420c861280ab540c17740258c5e005417b86310f521c14317801501dd004eb768064800300040098024807700ec323953e807720845224025802a00ec88080250ce900ee01d95a529fe188431887a90e0a5c54aac403b8076191c70185fb0c4229ac4d091df155900ee5938a4513722b9c8ef86210c02380a009c0130002005401d8065004a1e343de8595095258dcbb68d031dce02ec83480a9085603d201dc06523e63becbb6801505ce0004b8a82bf0dee015c012d34b0d31004e00a801329fe18540328ff12eda47cc1888efb004a191cb8e8a6b1342021439383710c9a45a43708e50804b29144dc8ae7010a47846518ca5195208448e78c9a80270004b8a806523e600540ac8efb2eda0cc419482e700760afc37b810116c6387c11280571e4a23e486b908727f5000600980550252000401293d5002a55a47298a8d2a6e43ac2ca87ab09520b9c9ea8a8d002a394c32686f504ce0ccc78181eb1f520fe413e8e2d106a0b240b9816d1b965e9c76c412980aa004c0008611002a4254ab482e7057e336478481ef22a5040eaef845880ab004c02a80250002005417395690c1e4f540818535259e04a413893cf041654dc729864d0f5e43ac37a8737028e554cc1496c6828f183c29a827304e21844a57803d04f2015a094c6191b1232aa081d56905ce394c08140558002183cac58534804b0054009800104e618445168beb010a009464681e300aa30b418d82e72ad236949678f1080ab005484a81250496591452192cf248e065a012c013002a009461686192bf6051a012c013000209c4308801502b2562c116844f2c8a041cb39812880270054012801300aa4404b3187a92a3658f202ad4ff05ce0bdc0b7815b1c05) (q (ReplayFast.packedGroup 6 0x18bc00a94ff0711051e00081e922021e7c3af852506360c5cc6a83531491000601281470c5e00540008bdf22021ea4b8f8994800300940a3862f002a0004b318c410c3e0b24701400180020dd4012814700ca0c7c5e19847179d00060a3802500020dd418f826f25d6145440d819086eb051c0128a7500020c7e31780152cc6034c50d831f02b64fb44bc40018c5e00541738025028e56d400083379fd25c3218fd66301a60f3463c42c98c8246ba152c5ad0f75056e61782c904aa4b9a0a3c31f06ea2024317801502b60a9419b814725c60bd42fd9364866f0c7c1ba880902b644043d487050f3e1b64b3183372e66609a19bd3ed122506460c8923281a7185437e86ff01a61d6218fc31f27ae0daa18fc15b06ea0c7c3178015066e2ee4a7f8ae70c8e380c9cb8b8f17ca2efc7ab8942866f4404b3187a909461c148868ad8863f056c152c9a50c5e00540cb89e282b70dd4152815b063e125c252862f002a09bc1d491010f3e1d7c0b789dd24c224a218fc62f002a0cdc18891a52cc61854934831f1c0621ec2fe861f30662c1486a8c4c82b70a941d08497094a0dd4317801504de056c1d4ca0906ff0dfc971415b86ea44043d487050f3e1d7c252815b25760c4418b8d71084a491c92982751ab90e86152862f002a0cdc188887b252e56c21c5c08525a50c7eb3189b9063e27ea1c4d66325320cdc28e831b23be27d2152c62f002a0a9425284a129fe065c4d342a5acc60a9419b437f89f643d21bac37507120e2c31086310f521c1431780112a820dfa1c5c62f002226345358a5d118244046a987a914625bcc47e43898c5e00541ba966306ff2244317800086eb18bc00a836b094a18bc1ba86210c621ea43829541104e00021bac62f100600021b5c1ef25310d7e10d956a86a7185419dc64128490cde30a84390bf617e4951432f810a0dd46ee4327ab3e491a164c2c915250a9628d82a4861b5bb41f142f384de19ca171c01f282d0b86229964c8597109c68e42c98e920052163c641145d072e321930683171d9c0e540bd817a062a162d7091de9037e06f9842858318bc00a42a78b3e39c2152c31b062e59a2148c00d04150a0e6b8842510f609d49d84281823a397212ec4b7071647ba124ce71299609162ca962a844b56fc2244171adda5db49cf8170844714242c885af2c6d013e398804e83cf133483941b1815a42f20d5c2030569061621183292c2e05c6198832913f905beb65924910f60c0495e415fa69a14c20acd48f055d049e26f85d682133e647cd83651a6903f6217955d0c2503be2f395e31941034e2fc91e8814f0e1c67697d50ba20f64c66404fa97a1d6201bc4a5075900963178015004a09bc0278507279e097c01b82b72e3614d4a45901900b60f7403d807f2bd9016e101980b056255cc08c9210806f18bc02793cf273600dc02782a7004a18bc00a804f279e18dc3d487050f3e00dc02d80a7065e0c9c37b825f04de185490a948b1406288c2198d2304060a8c011807d00f659ac19d40a78c5e00540698a0280b71bdc012804f279e097c31780150a0e00dc13780a72bca016a053c1ab23e5016e31b87a90e0a1e7c30a9297144656c2027c62f002a009402d815f0a6a14c415b971b006e029c077804f22021ea438280fd27ea30ba07ec62f062215d4078954701fa12a490396410c5e15d400a81091f623ee484881b08213473cb0191cc81fb44043d487050f3e1cc407e84450882128c20d910d135103f688087a50ede186cc268af315d22b149fb8af0809f18bc00a80ef004a016c15b971b116e03f40af85350a6215d4053831101e200dc137804f2b522a1c093404f862203c46238159188e551c934832707321754078812b09ba5e2c954840709e20ef401188a506fa12dc25d83712b0a255c9dd86310f3e1dd451395110a0215f42c1859500ee086c2f681e70492449c2e680b1009e061431887a90e0a1e7c3ba92690506289ca88811105ea14042be82450b460ff435f81711d3903be012805b056e5c6c45b862f002a057c29a85310aea029c07880ef2bfa05bc084822325ce30bc94582cf2caa58da111c62f0a6a15d40778311006e088c1c382810e260ef2111d1010f3e1cc4317801513d213442228bed1f7905be012805b0c5e00540af85310aea14d4b8d88b7014e03bcafe831101e200dc0b78a932b52049e20c8637261e1ea4382812682df03c43178015188e04240acc6310f3e1ea43988705024e52c4222412793ea0f3460740a7804a09bcae1405b8c5e016c29a850b0c1a00dc01281590a6e4e6c0939617014e042c01f82872c7e0f02053c1270c5e016c29a8037002a0094bb6850b02b24e6c1128223014e14dc90a82a30362586c467977d1a45049e02d8159119e00dc02d976d014e18bc00a8159273605bc0d885350a160d6c306926904ba35441488126836306c4b3142918766534c3d94127aeda4e6c29b85350c1a11cc09383c084bb18bc00a976d273600dc0b789e9184107aeaea85ec814f18bc02d815927365db429a850b002a07ac112967b014d0896b1c840713de5e2c005984083d718bc00a8c470c5e00540f541b5811a56248af415980b600dcbb6862f044a005493485350a1600dcbb681b50c1a4fac0ac424bad1261920acd1010f3a405430d966313a2274c5d994870911049e2f395ec80b7) (ReplayFast.packedGroup 6 0x46b40ce85cd0bda21fc1d685ad1dda0df2110c47f06661d942e48d51153e3bb42d797251c9e33e4026895911ca238c474822111e111fe23f835d1c164e9222ac2870b8a03ec01485bd0be60ccc2e1812505ce139caa386f7075a072467c8fc71cda24b422a85a2875b48ac2039207099a46cc10f91ad077a637c2f683ad070e174a2f9c0fb050e171415f85bd0c7200a417384e70dee4924225842902d217cc92480290dee52ec20385e722ba17422f9c1c909a2270a2e2c0fb050e17cc2e285bc8be700a417384e703923c4c76f81ef2765171622880290bea092c18985f30b8a0834b3f91b319f117d644e9207245658e40ce84b72ced171618985f30b8a13cc67e8cf88be732ec49988fb2dd624422e2d1b3210e348a2e1c00b1f5516f607d85710c720afa2ddd4d70b9903ee15f92af01f5168e49e930511f503ee142825f0b461cbc07d85c28b470a142e185a30dee551c14385bd04be16ec2e290c31a460774af645d18416348a2e2c2e70b8a503a2ded5470dee0cac92482e70896384c21481c9081e13440928cf911f225742de45cf813245fa2e1c2850b85172617385c88b9b5e5c6a845c3850e168c15f976d0a6e11442b582e704be170cb448e0b0b76172699085c58d3223e451e95032a3a0d1c0798e3c8b870afc29b856b04be5db413c85352f2e183423985bb109a35422ddc5cb05ce28fc2738f7c8b47168c15f82850b7516f649788e10ade055c48845bb8c7215ac2c0c57f2eda161c0378099012e16022d1c5a3057d16c62bf8d228b5f464493845a38afe18e429686f70ad6161e12f8d228aff60b4b38865e8afb06ccc28456f91f624c4488817511c115561ae835b01365d722a0cfe900fe236c430854105ae3d2a2a0d71711a10a062a0804503e20a045bc454184de0a340f881f305023f4a28ec5732efd14665a68517a03a273228ace0b06ba49bc0f54511abaa179c59844f78d16103a276cc8d26b61b445924439875609bc21c44e99ade34e41b0869b1d121a6c6c68dfa850318342858b4b0502008a18ac3152901138ea3686128653454437783290891137eb088b0c89b3435caea84da89a7142468193d90a6a007c995438984ee0e221d6d5330759132e23f83db06b60c2424444c78a1234ea236c46d0afd130e31294092c9e4fda1ecc50907b112866288c451606564462542838d22161c989959a830b21ec14181848927333c66644818b2a11f62848cec88f752a48c344598a1e409497c4445972a12b45ba43a5aae612041d2433790c2005446d970705ae0cda221c10130550e7e252839e888315dc783443f8b6217a221ec34d070e5f6c2b8443b93d24f5c73e8623118e1d7472b901524f642642ca85a10952383424d4439851a5994ae090c524fe0abc0548122886b13ecadd4433a66e103a1e7c61706320f3a20dce151c350f1e7818333078e103c7f0441784ee5852208c0af0b624f2c95b440189a21fbc20783c71ff10e0604d838108026332205c4fd2d6e50149bc43a186320e821ffc6470c8624821fec11d22b10fee18b8719318d0fe618b98a287df43a444643e38c824e121d0c3470c5241ac841873509521dbc1d0865c87b30e1c34b43cf8876180430192b30a450f1e78b8c8114da2e921e1cea919250efe5de834717c50eee9018c9687670e1c83892d91a5a00343d943ada1c663321d0c5952fe1023e04796b2871310bcc4443858e26596a1a9d7070a960f1a18dc0a90156174a164c0ad04b24d5a0e6c50f101906460668554828f0e1c3c74095870a008a02ec3872d9500ee241814e802318bc008805d028e02541a9803a828f18bc0088617252e051c31086310f3e1ea438283890eb1051e02e862f0022268454c849906d5025602e80650592143c3178011039a051c67692130b2a0bdc318879f0f4a1bb433b80952e7a176459c403b8c5e00440e686310f4a19dc3cf86ed0ebe051c03282c90a1e3b2410d8ced0b2a017418d9567012a5cf44dc84a3007502562ec8abe80bb017430d862f0022598cabd942080bb0194164850f0c5e00440a3851b19da06442ca842508561e34a77805d063202521c4d57b05dd0b260e6862f04be146c2e14263a6ba3eca0e6c26300ca051c164850f101a0e243178011039a0d4caa68794839b44043cf87a90e0a550432081cd14cd0e2628785ab080e03bc2f642c984c618bc008947b0c621e7c1d082c90c5e0044aa6929714cd0b261d083890c5e0044a3d82c887533f2c29e8f3a8743146c3178573028e019420393ef30c6633c04a929d21ae5aec6f442638c5e00440328147070e5acca3d83a1070e146c31796b30ae6633c31887a90e0a098c1d482c9079a31f21d4ca21141a50a4b314263870e098c188907125b21ecc006800b26de18346f243a180ca051c1c3851b0c5e5acc2b998cf071318bc008947b0c621ea4382879f0ebe4a4c17a899903722a721bad3932d564cf21a9c5fb0bf2188455189a1063f127c248431b884a0e1cbdb8de506220074b3c851e839b1a3424f84931325064667692230b2a55d20a3c51b000207a457d81470c5e005494c81cd13c6064424c97ef1799073600081e9253218bc00a861b039a5fbc46082c985b250820c8ca6b29fe47820a3c00127d218bc00a81e9028e0a14145923305ee0b9c94c8631094a1e7c34c875f1b7e0e9c2924147828e))) (q (ReplayFast.packedGroup 6 0xf7e15c8476871f42d45b7417b887e2d9c0148b7102f616540f7838f16de0f4c5b685d90f221c148868ac687a71ce42b483de871f10fc5b3817b0c5e0e3c1e985ab16d910fe0bd8595087e12345b78015004a2dc40f4945f22262db40fb856528ce50b2246c2b90c7d10fe246843f07be2dba23bc2bd01f510fe21f8b6d02f6165423b448d887e2db40bd85950ace2dbc23bd69921fd10fe525817b0b662dc431385ab16d61654563978105ba4d021e9cb6b0a3613fc014934716e105ee0bd8a4b087e11dc1e983de890f4c44014447782f610fc525850f0ab62d9c01481ef16e20b6423b83f0887f292c5b7801501ea2dc20bdc43f02f62dbc00a839516e2009430d848d03d207dc811417b887e0ae439c825f0ab62d9c0f78eff090e05ec0fa455b9bb24df20bdccc7008a07cc0208e1d137e00a46d98ac716e205ecb9144878a1e0084a1a81d70b2510fe5b5843f090e1ce42b38b6d16ce00a45b8859929f9121e5b7801516e2186ca59940316da15945b3443f96d6599c5b7801516e2186c21f940316cd10fe28380250aba07a40fb911287bf1a7c07d863a87a72dac2b3856900522db49f98b70872b2dbc5b3802916e244043cf875f0f4a1b349df81ef25262dac5b4848d03ee084a1c7c02916e22dbc2ea857722021e9433b85d90b2a167c2cc8b6916d6143c2ad905923b106ae30881aa871b031c8e641918c6244040c8430197520b5c56a41918c3a2e720b0c2a911e9039604083d3271a03941ca838f013602ac21f40e587a617bc9c680b9061e02040c88745090e0c04072942d0a0e012476d91032bc20e441ef8b5a81cb03949c68d072baa0e420a4c0d51e4d03961809289032202e4187874507a602042f4869507be31242e9852f229e01ac34a926b284e05540f8838d01c6058407280af050a0334159814919ee2aec2b7453396de12165c48ba915aa0f6e257930086030f4c2988c490bd10646180853101020644876848a86034e3430685092936122a0c8c4851fba14cc1e980810bd2312429783010092415205cc3d3010217bc2f4869507be312429785310e3e0c041c89119032233fc2d883db0976441cbaa828b050a38ac74f8abb1dae02e469f4191890a064427a45b1a10e13d21e9c3d30b4d076630981d901d63c722d3d3c9241a512a1e9c3d3230e1c7c284972b24920a2c8f9430fa4520c3a27bd14100d617b2187c4f706020c3c297856b002913de1c8949b07be198a274cb9b175216845d0429b84ae5a8cbb1854f0536169a234c12b237a3dda1cec46908d610ac8f6424185720a1c12088af1c610906095806f20ca458c04b800b024239b40968e30827704ec00a83252d0614e401482e5057a03ec919883330ba072412042e58c7a0052120c9e904be193ca7494a1010e60644b6897503de3aba09dc015064a5a0c2d785b109ee6174120813b0c79090672785c7005204ac8a1968920ca01bc37b83c1001a0024005800f0132025c17280c7063a0e3c11381210cbe27a412085950a9a361427485bb1ace35dc096839c8b772764a8389de89ef005409584f68b6304ac00a923309ef03ec31e43258ad20c9209dc27902560054b4185af01f600a491988330b8e61740e48cf9027643cc00e800b0b864dac7bf8549272213dc6a845af8c720052141c2b9242902ee14180ba8b17319c0fe8a968a2b11743cd45118c36380a22ccae3234e17a222ac21d1bce47c4a7844298c0e0d7c95643b9996a5e9c65341cb892e072a1d3c6170ebe1b643ac92bb074e08e21d6d0591c16551c1dc437d843a2492172c099012e0b92196c54d24dd049613d86a1024a2b7c98480ad2f61081eb2c8f2081f70a1415f863904f203ec15f828721120df4bda854b0c26081c21494c1065a01bc832809918d50cb612f81c919f20b9c1904207857e03ec1be854b0c260a1c22c85512f6a0774844825f0ace0cb4125820708a20eb4214c65f2f5a19721d6d2492976430caf6432191f23dda103c2071dda197c8c49256840f106417383ad07ce0c8422a88f92642170c8b790c3001a081c05491b302c610a222ad26905ce4a9c34c92f12a050c8617384e7254e0c821d6c2e709e212a44ab8e730666354427392a70b450df615f80fb2112097c1d6914300de419404c837c88534a9c41794eb11e50eb68448586865b33f4c424321a9d624e2092c6130d56517207dc0fb013a027c1728017024a002483280190416024c0e2828719f21f5207dc28501f508867728ee906c6344a07dc22101f6458c37b845081f714440e4822108aa0afc2de80fb0642382c14384512492430c81a844b0c1a18e421485e1024a05a42c58cf9009a2a92190c5110392088422a85bd01f60a1c22892492a8e37a41d6832d089610a437781250b5e1c741908cf909a20b9c28a45afa4b65ed42f643ad88a2551c6f481c92d1a4574092820b19f20eb228ac8f912b9144611082bf0b7a03ec28884070a2a457410586390b5b179c6914515850e1142288ce3309f202640668f3e844308848a1806f20ca0264064837d801a089caf64221850e115415f85bd01f608840e482790a2a0df42e1812519f2144431c85e722de00342e845119bd245bc006820b075b0eb4691847fa1ae178c92a865e875b0b9c47c940e86fb16ec28885b10b91088614384550b7a03ec13c82212456101c90384cd2366) (q (ReplayFast.packedGroup 6 0x10440e182bf00ad0dd6af08df28693075c114433183de2aaa114c22928d64d12191cc83037228b20c0c08510f2060435d86de84e709cc388983c83ff4eac04493b524ed057e10e8374829342a400a81ff06460d240a48507279e14d4bc8815e82930c8c8548349002a0a1c95a833102920f121e4d30115a9052637b801d0a1a14c40a4857482d327e41a389cc82934b3c924844b02d20524a5d81c90fde13440268ef71c86355409988f48293179c09481492bd90d2613792151e7a570c29a4323a1520a2c0f881f3078a0bee00a81ffadda5c1c2a0415fa4920a0c00a8e13080105263f2822b20ae02a409181fe80670a1c0af400580660bec33480050646141434e83470292116a169c3490a0614fa166c2b91ed900be0178a7115da0b440928647059a53dc60242cd805e29c457682d10c8e049416690311c020bbc2f8821b043a1bfc60486e72042571496042cd805e29c457682d1181e189ca318e010b2a086c10e96371811065e743901e805f2bb40178895112e0494323819718160b3460686151c06034cb3197210f16214c30e82f505a60f2437c8692859b065c6058647024a0ae412f8cc720621d6416782d70f0e539460741978c8e065c09288a30e72301460381df89fa12420cbcc0d002a065c607402f824a190c288802f15da228c39c8c0503be301a017caed112a0494605802f09023032017c21d0c861854b7487930c9a407c70180d310a6166c2ce90ef0ed21b842fd85ff05ea160c11a82cd005e1e8a288cc0d0a2200546074481843a15e412f84808c1f0b5c2cc86098c4a518a302c5971b250e9e16c94628473117cb4a40278f3e1e943d4875f0db20e9c3668705257608e410c82f5005605e4013460387965f1c7ca45f9aad23e7a2fad5691da117ce04c824d2dbd17467d284d0872f11bc1cb4247848e4f722e4c3d50f3502ce283936a804f009c05986828b1f15d42b985e70a5a3c9224dc947037223921d9c1d505464c248639167013e152c33396950c250b761c382dd07661654706858f0952086c3c1910b2d61120613782b92eae3d2221ec6912a3d10eea06929287b318ac16c859f28c50e969669292824f16640938cf086eb13fc9aa85ff2f3504961d293d713d204945a993fd05b20f641ba849b05de1bf437697812dfd0f663e48705024a2d4c1d2954127f90ece31382dd0caa1f0437696b12dba1e5a092c3a513d200541d989bb07b239f4c2e85072d06159c092863e876727a49eb81ef076636041d293fd2dfe53ecb668e010a42212c24d43b3876626ec4438c331cfa0f661d293fd315a5bfa1d9d3d713d20d3424d8887074a0044a4190531cfa077cb7f43a5a7ae27a41d98e7d2dfe172415c843b1b024ba424087870f0a1e443ba90150e0a5e74aad82ef09362d4c16783d90a120e94330443badfe172415c863b076639f49eb89e9114626ec0f781df0876126c21e8b5289034f5c4f487b90bb2120424d43b3a7ae27a4b7f83830b921ce415c825f0c7e26ec0f78eff2d9a502c24d850f07651726a418015032e2d4a108ce1719f6084470c45c7942225b2291c0e903fd10d65a582ac81072cb42e38a1f221a1bec80a86fd0db210d4b648be301060b5c0f78085190a5e8c11a85f10436087432a9783191d10d604181e90c8e44340f786fd190a62f46ce8c1e81070b5c50f8435221a1bf437d86d90dda40546f38c8f0852172463d86d910f22f8c3af86471b3a08e460f80832c720c4419585231909172650f910d0dfa1b6443c8be31bce323c37d901505ae127c2e88657315e319c62285c91909174625681570ef910d688686fd0db2379c64786fb202a0b5c32788cd04be08cc10d8239010610d4284963722d216548ab946327264aacaa58b79156510d688686fd0db23244119821b1bce323c38086770ebe32142ec84350a411736665867e8b9314241c3842b2785091625692d5048a527a2e3c0151925171616b83f087fb108c1fe84668b7b18942cc94568b771194235842f227916ce30a8565220a064212bc54f04ae49fa2c9cee91a260d94778456f803640043334439ac6e489481f9550848309045d28015174e44043d487050add09064e58439170e164c1208b910c2e22ea21cc4392152295a21cc9cb0b2610e45d3828f0e9224e40d98df9095216cc31a84f3310605ec23b94c303365f4a2d9c9cb0b261d2449c81b305e21bf465d8d9d16b9164e569843905ae2e9a2b7d10d15a50906854843905ce097c21c8ba72152295c16c8f610c7210e45d382b914ae0b642b38b9904821cbc5cf8a3f219a2b4a120c2b9057a159c2b78a57173207f421c8ba705b224e42c3806f018e43241208eb88adf295c5cc81fd22ce097c795443995a642a452b98ad090e2e621cac2b905c9078682288b700dd05ee1c785930b2a0e542ad817b03c20b9c1c7856f0871164e2ad8b7102f6078416794a528c5078656381e102f60e3c2b7855b16e20b5c7cf85730873404c21c41e1871e2d9c2b7855b16e205ec5b48a4b03fa0b64797916703c10e3e0bd8b69071e292cc568ac6871f164c2ad8b7102f62da4b3e82ef16da1bfc45187a1071d164e2ad983716e115be2b782b916de164c2d8c2850049164e0bd855b16e252942b782b916de18c43cf875f16d24a4c5b3456f8ab62dc40bd8b69149611dc5b792a1158d156e00a843f85ca) (ReplayFast.packedGroup 6 0x19c04f80190b2a00f495784bf1fd217ac2b282090252009413f82852e0e0ab40094129919a236c2d088d080cf019c05ec03309f1019e2ca806701724abc2f3883921ae10142068b43224e02f4069803b097e479c01e8033050a0a1cc5093cf0a6e020c9b88137239e0aa4c6483a881a700ec01e94b7314204fa05ec4050177005426d40b9804a00f431795d500ca435c05c8529002a2de426d40b9807a019405d90d7004a17a405c912505c64d7a05dc5650a0e16dcbde40a993c228944fc8725140d019e2ca85ed07ce17ac2b2856b1d0600ec01e84a900660054c50808d01a602a40d481a70982382c0a7808309d202f41a3815302524a0414380671a72089405d414f82a60092069c5950bda17ac2b58015080a00f426d80d3004a01942948b7881a716542f688470bd615ac00a840509b63a0c01d8565011a00f4019808309d20db40a780d304aa054c0b0904503c20a420b0c56b002a51542b28161050e48cc68195450416186461782a319f225044c3819b1301058600a8a5f1f3a149cab4826f02b1054e2b584f70115053e2b2856b206e022c09b40d38b2a17ac2b585650106034c081c5eb0ad600ec2f68847002a101426d8e830aca0234c50803d0066040c97382e32d12053c150935f050e33e40b0414f84b6202c22f8472820717ac01d856b002a00f417382bf04b65c54142815281a73cd429e8f64817b0da462540b9898a501c423403ba45600ce01980b90a5a040c01d4057843a171201dc03b0172015c019983f255e00f4045c5e70a5a14a42b281e9002a0a1413f828b24d2114405e8a5f1c1652d48d34057903a00ca01dd2af002a00cc05c92af227200ec2b285ed00ae00f40a481e903e207cc1949269017a02e42f68033307e14b4142827f01161fc205ec0bd06e9022e19692630fd100ee27892af002a00ec05c8033307e1594aea90d70a52136c8d6828504fe0a2cb00814f0472184a01dc08b006660fc7f491ad21da0a14145803b091d022e05c8033007a14b4c1f808b2baa460486b92af278e0e4418791db003e10c48d68d533082058c934848b1aa212a411180bd862616ca05cc0b909de441c7f485ee817300f490384f10b4e02f405c81c122560b3c0199139255e06b401e88110386034c17841c3904a2344447832f1169070605c8def22e617aa09fcc571f6e076c59940b9806613c40e78661038604fc90f81c1007a481c05e913901720a2cae991bf18ae37247e08e2b1d3e53740b98e98839f04fc01e92af039e198c174438d82b6020a174c0650bf1073e278813f0bca3db20e1c0331bde453409f92af038a066400a827f0516588c15788f91f3d04fe1428032817b5fe40e54033a55e00ca01cc63b2cce11da019c033279e00940418015017a07040d6803d007213c49dd815b027e0f841e4413fa78a0e34a074039817a07049e7803d080e13bc0e797dd007204de8d3903d071d00e601e8407004a02f42778033279e020c00a8039027e0adc23582e70d1e312c6289543219d00e601280bd05f600f40d693cf002a020c0ad8033038604dc82291cd007249320adc4e917525d0c56a4137880a070c0e080af002a297c7ce8b652b2e09542c785ea8067009400a80bd279e55a40ad82b7242a04dc03482e900660c04b1f8daa88db1404236853e8823188ca3143c9ab6e13541c7c30b0a690da628082d318a2550c2d092dc85a7188c3148c5084470e3c1e48ba8839f4f24906850b0a69072e2d38fee8337168431181cb21d60b5c58840bda35a02f20a4c09f0142174a05ec0bd0bda3a0c8d981c503360664094c407004a5a249e78129057e052468182091a45052671f8148825304a413782ae8253083479240bda79e005402bc03d2daa0c6c0e2403d807a101c02b80bd30c617b4094821f0a5a0ef42c495ec8253015c01e85090a6a040e89c9638817b015c01e8509080e57f48434057a45600f602b81f3007902ee9ea89f313f227840b48368807b142429a8057007a02ec6f9800d273a348a02bc05720761e648224057820615ac05d8df300ae1424b29835d025200547f880bd0bc258dc94581cf004a07a40c8879f0db2086c11941cf81062d344e680851b6e36f429e8da6817b02ec081856b025237cc00a8057071e3c2c7f88cbb0bda165405e802504462d345d489cd059e12940428ca721d502f6081852d03d202ec2f685950ad637cc02b8129071e00547858ff10a3617541ba81910f521c1405e89cf036f44344d140bd83221ea438287a50ede1b343d08615197610444328b4f10ce2d1c17782f5039e0b4c10c93ed05b606dc05e86811f011046252874e86eb32ec5a689cd010a329c28b4223804a2d344e68085060236d2094c0bb1be6040c24084f10bc2104402b85092ca60d741ba812904450dd61ae8f8525be0cd41ba44818822040c05d8df300ae1424b29835d09de067494d8d5109b614b46d582872492134a208c0bb1be6040c27c85e12c6e4a2c02b85092ca60d741ba852d1a450dd628482238a6a0a1452f4103a3e602e43bd40ef9282021447a40bb8176142407740bb817214242c892250bc649ac8f9405780ae56ac05c81f102060a147b540578176142429a853100ae310c09440bb8a1214d413795e525d6088c68180ba80af14241ba8535255e009429882a52dda1cbcab482e72bfa13e4c6f80ef071a))))) (q (q (q (ReplayFast.packedGroup 6 0x34141508d448173399c699812f1c4502a617792fd0df9022e0f78932804f1e7c0138a6680cf019c58e808b024a0054b318b1e80cf02e4054806715962c6c05e8b170176246c03182190d921b3c36c879104661ee42ec821b2f062c6205dc0bd162e2c6c054808b005e1864092806701a6097c15e80bb19921e2c0cb8b1881a7097c15e8f6c817b019c2b3869f00ce159c0548acb1236018c05e94990dee346205ecacb1236018c033856721e2097c69940a983d226b40548b1d011604940178acb017a0c4406982bd123603cc03198610d51034e054863d163902f60339683162e5db429b8b190177190c045802f0c320494033856b1636165c3c540a9804a019a045c0a9163a2b2c0458b170c3a18c43d286cd00ce009400a81e9163e190410c806312362f1c56e96491359022e04580a9163a019c42793b90049022e04580a9815202e603388a3017902a68548067017202ecbc2832b08a2041c05440bb9472019c05c8b1703fa2c6c5658add081e0fb42ef87890eda538c58c872f1e8102a6565891b00c62bf458b834701523e1c2aa8d308153448c8de835d1a99019e05d8b150152019c58e8015163e44043cf864101a62024bf796f514cd034e58f91010f3e190407b40bb8116019e0338b1481532c54078806781a602a403380ba81e32b2c48d8063162a2c7400a86370f3e1e9c08186a702260c4422880f130c204d2089cb1d0c6e1e7c3af92ba82072c7c3208b1501ef049453340d395960ae43a4891b039261840318d0f21e2458c14140bda55e2c54054cacb00222c740f790890151019e05c8067162902e62b392af0d3e246c12f8acb26ea018c6994067947202e458e801500cd02e605e87490c7a02e423b40bd94722c6c30b812506762c7ca7d96cf0c2e180427f903108ae2c6205dca3923462c5a05cc91b14720724c3080b9162e07f405d8b151596018c90c40bbaf0a4abc5658add2f1a2c6a05cd08916360bd4380867701722c542b3932915ba5b0456540b996360bd438086770c2e17642ca80b90c72405c32f8b072dea506a05cd52505ce097c76340a994722c5c27281fd0d921e7c10a90b500c62c743a4891a8117005451c8b1d00cf03d458f4059822627e201ec4ff226100ee13790f48067166402c4007815215ac00a8007006602e4054856b00ce159401d812927aa022cb578619007a019c054856b0aca020c05d8ea909420d1c180928481772e841a38c4a811702a42b5803b00ce4f5401e80070aca020c05d82d30996527405e81b501a603dc0458c25062a312a07bd58f010a36bcaf38db681171404169949d0b42022c29f8c270ed618643ac40d397ce2edc5f5959d15c902f6054856b0076019c9ea803d293a15940418ba116be13a428086190ea214fa05dc2d313c228944e68a2d13f24fdc3b587310eea1c249f189f306e25be426140a981a6001c01d80a9091212e4003803b0152034c05d801f1bc902ee019800701a6472401d80a9091202ec05e840d027e12dc1f38357091e1ae40aa80670252040c07b931e820702a424484a9020603c467c814b0b45040e18980a902060c4429b81e90c722d340c089cc827f4384a84413799f20a1cb534103891212a408141298076001c01e816e8207040c982898b04ca291a081c9cf04ca2d3a069d38d01a502ee01d8007015202ec9e7827f291503de8348de48177001c01d803d01ee05bc05d40f7800e00cc01e84f5096e1c3205dc03b007a001c05485a70396123c25d91d11bca120c72e800b274102a6212923480cf00cc279803b007a001c0328991017650b403380a90c86185425484b5188e18c43cf879d202a1d64a7f96611765034e01d8033007a526c9e484f4817700ec012852b0a5a019c0039069246a1f1c6f24067807600943178007084a00546a9828b21e23ff4923852d00cd02a601e803b015205bc00340a9800e00ec01e80a91322019205cc4b509e502a601d803d13a649a4ad8408b8c461684236406780660a141458d3f1dae3724715820f026603da01cd5d90a61001e003803309e5001e033856b000e00e2033c015007a001c03384d901161594054831b1f2502a61f291250bd9022e003953300761364046808b017612a4019803d0bd602e42f781a306360f9c9e7942d062202a4142828b165d02e6a9991250ef1022e3178015004a022c00384d9050a3db2045c007007a159416084d9011602e42f6408b807600f431782c1000e54cc046802521c2022a05cc31b07c9001e01984f9007600f4206808d017217840a98067017217842f38f6f017600ec0128007026e02e42f0840d0bce023426088470206093caf640b9881a00ec05d92af097e023401e8007097a019c094850b0a1a0d649bd80b90bd61ac406990e1239a14da069c50b0c1a180c0f4852b050a07cc98f843500ca0dd205cc129255e00f405d80070a1a4dec11484c1108e1034033824d017245cc06982850a6e43046ad4129881a02ec95784bf007a001c25e8531069204a42f580b922e60a1406941298a621ac45bc828505d1001ea168507279e159401d81292466582c00341298092141c19a9235292256a42b740bb807a00eca5b80bb255e12fc7f48129029217ac2f6807b029e0bea094c07b003600242b2942d03860cd4a3280648177028404e84db013f4abc00a4067a55e019c050809d0176) (q (ReplayFast.packedGroup 6 0x1c4918027014a00ec00289270c82082c46f96bd073e244a052c03b0c2e186448e891504165af410740058076038c03380050c32036a002c0e300ce00ec0028923014a036e0758914814b038c033803b004e001c48e8eed123212545308921064a0a9448f83a1122d001601380e300ce3bb448c94e9024e245424a874f0eb61ccc39f876d0cee001448987091ce20dcc48b400581c6019c7768919083a1254a74803b0fb61f643eb8399063a245c9ac906b014a24741889325123e20a41a390ad0c52116c25480db0cba1654bc4853f0e2a07e4002412781c6019c01d80eb986e10fa071c0e31246009c1f9912d11bd038e46f849f0076038c48980eb0c720c942b58027123e2474bfa83fb29d2611448b40eb9242038c48988df093e00ec075856b123a0fe401340eb8c7200ea071c8df0fb600ec829891f01c6248428083ff093e4abc248891c81c71f6c01d9053123e0d3431c94e90ad6247427e831f11bd00ee0938923002a249c0d181bf0b3e247c28781d701c62454075803b123103ae0758917002a076449340e38346049c4918015124e06fc2cf891f0a1e1654071891d043a1e7c3a3873101d6245c767891319da476448c83710966066a0ecc4b3124a005449380e30346049c49181bf0b3e247c287859501d6245c20f8743067e55220ebc92501c6004448e41a3824e248c00a8927124a52cc49040e3843a1e9433b81271246038c4908015124e16642ec40e3804e08743d286770f3e1d1c093892301d6245c00a89270346244c7388595244a0dc407189190966125ca2140e3924a00940938923043a1e9433b89131ce21654b1b81d701d6245c3cf87310e12245400a89270a121e7480a87210fb63e14a1390bf01c612a447c90b081c7244c73885951586038c46f9247094a0c4412441a3843a1e9433b81271246068c48c944d08f906fe10e87a50cee049c2ec8922834724940758917043a1e7480a879f0e8e005449384b328c2165491283712886126446f412781d6245c00a8927124a08743d38757037e001c03384af024e51644908595244a0dc40d1891908fa244ca1b8026837f247410e879f0ebe06fc9df8920837f03ac047891d043a1e7c3af9293123d03ae0df891d124a08540128913002a249c3ed821d0f4a19dc01382231246262473882a71242165448f850901d62de421c40eb924a0054493821512260874013822312461e9433b8989124206fc48e8e710b2a48941128067054e247c284802508563e14a458cff03b203ac0f24225893a598a111c21d0f3e06fc48e8015124e19044928615000e019cb7288de843b005449391011249085610a8921037e24744928015124e049c03380072966248a10ac1bf123a142449287db004a07c4a9781f3004609cc9b541bf91be0054493892522021e7c32081bf122a128c53341bf924a237c00a89270c36190470192c50932019cc238918824f4d240df84dd22021e7480a8127119106fe30a83a311bd049e2568615024e06fc9a441278c36483c2548775042a186c32191010f4a1e7433b90151c064b14092849d024e23cc46f88ef23de238c10e83712fe647944b342158952186c32193e31c060dc48f78124837f0e8c474417983de0e92078c43b05dd022e48198ad00cd009e10a82230482009c9578134804f088c12081ef004e24ec0df8937197603c449a84fd301a4e8ca9c817911c1009e28d808b0a3600a449e91011976009a111c2150baa097c488822311f6583cc5682d10dfa24d4376968f090e055448888fb05a2168c17384a91ec217341ef8471113624ba111c911044624d41ca986f1279088e11184871279088e15c8911037e24dc88682d70dfa1bec3af86ed202a10a431f8135011614820dfc22511f6088c0df82410bb21e1c3769323122108961128223837e09042cc8223005224f2112c1bf048208542ec87870ebe4efc09a8225126a159c12f82cc844b06fc12085d90f0e1dd4bce8910844706fc12082150b2e088a0dfc225042a06fc014893d0b42422449a41bf844a165410a87df0ad606fc9f285eb127a168449a93dd21ae575428385f2844b0894045813508aa2442112d2af0429088e9888934842b24ec00a893d22021ea4382910d1221083e105844b089218e431e83df2f22149c14e420b8846076e1ef863c839f283c1ef41cb86560eac228419da45646cc2668407033a136c52a8e33099e0e1cb6a41c1a6620a020dac6170ffd03c62d580f08353189c1d341a38c3e1e020cdc4952339065e30e82d28317222c6ed41818b7e5dea02dc61100b505be03e8862809f1864027416b900e15d20b0c6452631054e30b818a829f62840b5414d85720a2491984768297097c7b0413f8dda0d7a09acacd172a0b5c09f86f3172a2b3416b8135027f2cf45c94135827e04d4566413f82962b345ca82d7005204fc15c901303923b4476282612229052e5668a51138a052c09a8b8082972e5416b8cbb301e4f4c0dc84450f6a5f6209fcb810372271209acb95221a1bfc3d091011726097c8548b95221a1bec80a86fd0dda0b5c0148a5105ce5a3cc1d85cd1ec20554238847719fe2dd2094d4231541044e2b281cc820713f42cf87c10f861f143af876d0cee43e498a83610bad03de12f8f8881e3143c2b4814c81a718c43cf87a50db219dc1198e870bb102f61c385c08177) (ReplayFast.packedGroup 6 0x20603b8005002a261c88686fd05ae23d404089770c2e07bc0788e0f0153015c1f8808312c6260410d850f1d91020603b8005002a261c3fd98bd065607a40f981f106ee015c93b81010102260203bc005002a261c88686fd05ae250403b897711ea03bc25297a3015217c410d837d28c65e0c4c040fd8c3245b203cc98712b6189400282d72602518c25496a51dd501de0f78015130e250430b88f500eb190480e4073a1c20782038c01500e601d407e80770f3e01e4318861d046e143c30f910100e222a45bc802480e703f403b879f0c6217ec8808073002a54e4462407980f201dc3cf80fd201e005441f407980ee1e7c88080fc80ef01dc00a813b00f101de36c80fd00e601dc01281e9046101e636c807300ee08c203ac0fd00f201d403b801511a644043cf86ed020901e607e807907d21dda03cc0fd00f201cc03b85830bf618c497e879e81fb01cc03b80fd025e08d207ec0fd022a04b40d9814900e601dc0a780150ffa0b64054414f8e9203f20a4c7490fa504be36e870105e9045607e807500e601dc08a85d5046a097c36e870105de0b3c15c826f2fa23a4208ac12f01fa005408a88a3027701d403b81ef118a214409d9244822b235c42d8115027719f4886412f81fa0ae4137807300ee08c436d86dd0d961c04109965105dd04b607e8077215220047008804824f185c326411580ea01dc922885a820b491442a40fd80e601dc11a86d721de217c03a8077248a005446c40eb86820de2073c01101ce03ac00a826f03de4a641bf954c81cf186c3208e0322021ea4382879f0ebe186c07580e7221a500c95d96f504a25c044d940eb824a0daa073c1ef01ce532431840e78f3e1ea4382803b80760bd2071c9e103722f5a06dd1c9096a4f1c232409585ce17d2040c08101290366b6c8dea81ab10bc13b9765082d02fea9b82e118a102de296925e816301bc832809b2e99029689e80e726d5027e1f98ac8811730fc2768c5e810f15dc2b985ab1bc5014eb5c8ad51d362df2026c007048100d616581c70656041443d81fe80532374c5688ee802b156c00a82e5057220cc00a8749002a42a431e80fb0c7201340e480290afe15c401a8053011609ec87885290162021a045c015009a072401480350116027c31c857121521602045c04d002a42a42bf863d01f60294211808b089a0a242c3409f809a005431c8571215218f407d9647002a42a431e86390dee149c1c9808799f203f48794035802a42a4014864f004e00d405b809f010d02de02681c904be3b2a058c2992eb100d602680150c7215c4854863d01f602942119785081e022c91e8d5104fa0a6401a408b809a005431c8571215218f407d96470a4e0bcc97540878116021a04fc02709361864092804d0b8e097c669981880a7005431e804d0512458c2c34029802a18f48548639009a159c0148053016e072407d828904f643c4919925f013e4ea48dd8eca813f4ecc0f48125079e126a029c0150c72159c014863d039242a407d8453009a018c143813b04f643c404f8cf90b8e43ccae8801d002e002c21791cb26d63dfc1d9905f22664e1c4b58d1f1aa235346ac90491a923424029834f0b3a166c05880750e1d02de143813a813f005431c8567215218f407d828904f643c467c90f3085e472c82f8220809b005417282bd057216bc07d804d097e10843dd404d802a16bc17282b908fe005417282b90b5e15a42bf80b7057a072404f8d23002a0b9415c82bd0b5e03ec2b4871322c661740a7804c813f005417282bd03920ae42d785690afe02dc04f80bf1d6a5a2438990652536003435e8da2817f00542d782e5057211fa04fc01505ca0ae415e85af0ad2027c9d99687017e468c46e40bf802a0b9415e82b90b5e15a42bf80b7017e04b423f8d232d121c4c832929b001a002c35e90f31cc635f41178e5a817f005417282b90b5e02fc23f8e20817f0a1c17240b7850a0b92052c6f722c648f2015c63d0c7221cc69891d71f060f541ef845305720af40158f05051209ec0528e2123563cac2e491a70a2a1fa423085671f1e3e4c73283d10486064c09780d501f2018418c87ed21bd02962a8916680771b64b998836805b07bc37e86ff0ebe1b2cad692ba80073efc229828f00fa01fc03d80811d5a3d7c6f080031cf20a8c1508f451faa55fc0e9818f005a391406b81730f62057416f85790af61ab432786c5029214e4100402d9f7e114c0018e79054600b2001c07b1bc201fc7af8fbf0006391411782891e3500b6144877280070a3c03e8ead022a1a8c338869d0d0e03640408ff700f6378403f8f5f1f7e05cc01680b700063fecabf829f1e8a4cd410082fd05f214e47f9903d1fcd00160528067000a00ec46f849f039206e406d80bf124615ac844891d301a247a05fc005124e190417a86fd0e02299c33b80bf1239036eb3388f905ce3b8a05fc0a500ce0014493803b0ace009c48f83f30b3e1772052c027014a247405f8913062e0014493864111be129429d40bf814a247401d81ef004e001449386410fb602fc49180e301b62452071c407141e13c4844819c817f029448e803b03de009c00289270fb602fc48f80e3122a3f6c10582cb0c26361c5ab40e3800a249c32080db863206ec82d40a5814a00ec00289270c82001c49180db122a06ec3c590310b3e23e4246891e81b7))) (q (ReplayFast.packedGroup 6 0xabc064855720120814bb295e525d6396401c900d00fe05ba01cc2ff06b206340218039044e0ccc2c688b127ba5dfa00bc00b05fe09bc00a91dd20b2516c8b2903316f602b405581b10092010c02382b505061334bad85e909ea5f741de80010801002e17f826f002a005c00580d523ba551c82c945b22ca02b404d80ab03620ad42ab975b2ed242fc19c818d061a574c08240d584de005406a80ff815a06c41aa973e81ab10bc17f803f2aee002c00b826f002a0d64c409765056a564c8b9814f0795012e00d800304de012c07f959501aa1184ad440ff84de03fa025c01b000609bc02580ff8236045c5bd8049116d012e00182ff00964774aa390592066035404d8507319a5a32025c60d0036000c17f826f002a0474025835901fe5c1c1508831008e499207fc00300360474025988105fe0d6428785532382005430684832ece08b4082404b807e09bc05080ad06aa404410495d51a45006e00182ff001a006400e801b0a2637d41d78359234e457404d98cc8037007401f826f0036012c06a84610c2503568ee80ab0245012e1378015056e046c8ee9547036251a201fc26f002a1bdc03980ff2b26421200dc01b0256006417f826f007e012c26683592b7a0d5a025c2ff292209bc00a821f0c2646ccb829563035500fe09b801b8032003417f803f00363b6a01fc01d0032003417f826f002a06c415a911f055e5ddc10182b906b601dc97580250671006e00e8019001a0bfc137835906ae080c18392e705620ce415c8077172e0092001c003003e0c2c007826f003600847e9830908f20d7404d80731c16575443940038006035401f809700e60054aeb8872807f00fc001804b01aa0a84137811102ba4a1c233415d822200fc001804b002a0354b8382b9085e05742bb87112735057600180d5002a4eea088c0d5002a56cc1ab40d5807e0adc13780d506ae0d6c1bd80ab040e15442a491fe81ab000c01f82b9056e012c06a80c901420d542b9857505c6001c26693a90e22009406c40d580e6026c064c00906b1012e15c82b71e4243c43e880730192458c9ba84510bde61b427c8001078d000e1379033234e012c08880090006081415a84612b5246e4287847304b50026137905f0aa2118415a40038222012c06a91a720660f541378009082a000c05785eb023e156415a4009a066469c06a801507aa012c088826f0012310c0579565023e130415a904f0ab2409492c858d0209002600c807f001201ec94f977f03ea001cbcc84128223012c1ea91a72066035413793dd04be5dc48d882050bce411c15a8463090649f400a81058af6561cabf8b3480970054aeb803f01aa0adc06587bf00960a24088404b81aa0054b83803f056e1efc025829f234e032c819826f0222110c07085490795012e01f80d5020a032c0258285007d044615082cf05720adc67c811100ed041608281a11255053e333850703e9041686580cb002a40cc14f982f2e0e0e2401180411a450356819826f002a0354082811d2b260ad2082c093234e40cc1378015020a008c23c84612b2606aa082c03f050a0314065804b007d035606280930196469c819803f04de080c2ab8667050a012e143804a807f00540a79033234e0414ac98015234e40cc082970701aa09bc0bc82b102ba11848178041007e48520bcd1a70aa23efa0aed1a72066041400a970704de0ac46ef90b7227e069423091150b9217ac0e284f30865032e0658072829f00540a7807301360d641ab9593020b09bc15781050559053e13780151076053c0ae905f0a921544ab990d1034a118416482ea82bb1fa40f58358829f097c7b4410da9c2020a05ac01505cd00c600a8aa280572dfc0868c61005631d431b87a90e0a1e94366879f0db21d7c0f7952d01ce4b4c17782f500764aec26e8219016a00c40c480630d8104360a781e9005631d40868621051e18dc3d286cd00ca401c0698c69022631ca0a7c02b004a31d2086c14f18d22a640158c750c6e1ea4382879d0e761e94366879f0db200940f482ef0432084c167806303ee259497382b718760acc5048347021a21e47998bcd178e300a0a7c02b18ea18dc3d286cd029e2594031802503d208620a7ca99025e15946398a99005631d431b87a50d9a009415b81e90a5a097c10c8f6306ce446a097c2b71f7d00ae0979089005504be0a7806312ca04bc8098a98825f31a40fe812f02f231820a7c12f18c231a40f792930ece1b3c10c4149875e4892097c02b025e25940318c690ad64dd40a4828f1b4105262b59667153104be09792af18e504be6349013153207f43028c6f0e5e0af479a402b802a097c0158c5b025e0af46648cc7141204ee0dc96e5289d04be00a825f0056316c4b281bd2a9a072465a8cb7297104b60e48ec4805718f400a874905722a64096801512ca18e45bf856700c631840f782190d921d7c1258525062200aa096cc69315a2c4a08ac0cf22c104162309764820306f401740ef80023c0a054c6272685020612f8cb480f328a45128599145901de0028015130e0b5c320910d0dfa1bb43ba808112a21864054897700ee26041be95dd2062181cb6196a9000e260a03bc08112a218640028015130e0b5c3209031002a01dc03c808112a25b0c24a921312c502a6040895100ee001400a8987221a1bf416b864114ce07bc07884950151) (q (ReplayFast.packedGroup 6 0x7a40018015026a016c01d96bf174500ee0019101268e1e7c3d484ff0e0a00ec4e4405b802a005a023c003026a185c0f48cbb008e4a6428c404780060c4cbf789288087599c001812f004e0054021804704be016c1e5807330da564c000830108d1016e1438003025e009c00a82a3053e016c1808f7a80b70004c3680b8808f010c1438003025e009c00a80472616411c09a843d007e0004c36805b054634140e491ad30c5016e0008287079608448d688451a0a02ec01c81330906101c9f78d211a32342c69286370b2a074406b816d02fe1aba023c043050e000c0978027002a011c9bd805b139a020c18081b302b603c48f9813480b7000c0978cbb002a00940008191026a61b43cf83cb04221d7c8d68d5d108a05dc5334047825e010c1438003004e00348328047079646b442282110266355a023c12f20ca010c1438003004e0a8c81280471a0a46b489b851c8087000c097921530ae458c79b8043008f14c49e7850d26f5010e09a81ef1e1d00fe0f7801797522e8402b8ad48017009c0e4857d1dad000e01f8017056e092c00580431a92000c00b82b9056e011c000806300ed011e14280168007002c001931f1aa200fc00b82b9050a4c9a021c017050e002c001931f1aa200fc00b82b908a20a1495c8007080e03ba01fc017050a005c15c82b7039200e4005800304423b9477480cb06c23bc201cc0d9004a010a00bc00b0006005c52f401b8ae6001c2ba4017802e01ac7b5401784de005490a801700e6458c09c9593055d005e005800314bd002e1378017003604f400d801704de0124005810722dd002e00d8be1002e0adc005801b007e046400a844b2ae6445415d401b802e0adc00d91cf1ed5006e00d826f2031006e0058017056e006c08b800300725c6c40480252c6642a46d58337168a590c15d401b856e045c13780150a0e522c80c863f00725c6c012805b066e0f7200bc01b002e000c00586f7008e0a8c8c9852d004a141c137948b0aca0ae412f80a3034e6214c3a8fa68147028c440845f3106036476540a3b14a066444080a188be6212023c50704de522c80c80e9008e0a3401cc52d00721c42023c4471a0100e67f48f6c8037005c005800304de005400d80390142485402380dd2f52111c309835308f102860058017003609bc15c85770146151c05680a101560324aea85ed08065a341999233024502b6001801700360ae42bb826f2032028c2a3850f0dee02b41c8920d0bda46b491580430b2502b6001800b002e006c01c82b90aee09bc15190190dee02b42d697e6815b028c30697268147005c001800b0546006c15c857700721bdc2b185e31a4500e6142804904de02dc49f943503e9006e7df80170006002c151856100361bdc6f485e52e81006e00b800300161bdc7df82a30abe1834151825f2a1a0f2a00bc017003615c4b338017003615c437b800b007200fc11d8285002e006cc68403f84de0a8c486828c8073005c00d828731a1006e00b86f70036002c01c82a304be00fc29583ca807f005c00d87230073005c7df801ba15215d200bc0170072006c296856b000e00940e480d9050e3b5201cc0170dee0054001800b007209bc6f4803f080e1b0c8ae80ac807f0054001800b0dee00e413781c91846111c37b8de9002a4064309942f07625b2c81c93871df2355c7ff967b00c6255201cc0dd008e001c0858de9088e0caca63812308ca0f5cac184d70126061200bc6f70016005cb338039000e00fc0f8852b04de5d84051403f839209bc1468025054603644224039802e599c37b800b000600e401f833301aa101c6f440d5b14a010c77c403f801600e400b80032466067c37b80151bd2492408a90c3007e40e44eb8d7e807f5a7cc4240399f7e005e00b801ba15215ca00bc6f70016000c137852d004a15ac003828d314a036415185931a260f9c84e400b80161bdc00b82b9003600e401f85730aea0094003807703920a1c67c40ada03202b2064c513060a02b65b197a8807f005c1438039002e0ae400586f7000609bc00a803f235a575caea8fe921ae097c15a8d1b0aca164c27c80438086036201fc01b0072005c15c800b0dee005401f829f2b261efc0568cf500ed02b600a95930f7e5c1c01280010aee012c0218eb480974fc442190fa8087039c9d9403f807e006c13782d5056900fe00d826f0072005c15c800b0dee000c00a807b0086087c27590c3012e026cac980c3056a080c2a7854b0bda3f4c73a85772c42009406c85928073006c00b800b0dee000c1378015007e0ad481280392efe430c6998f8906ca3e3201cc00b0dee006c13780170072000c00a803f056a08149ee8de8807f0a7c01f40398036005c0058039053e005437b803fab2645cc1e540398006002c37b8de9003609bc86182b525164f7cbbf401b850a005e005826f002a005c15882af04065c1c00d9019051a011c5b180e10046141c2e1401b840609bcbbb801b016e3efa00dd3b12cc9005e13782af00161bdc00a8fbf215215cc816802500ee564c3df96a68017447c15b826f0562095400a95932ac601cc0a8400384de005400182ff007e006c025800b056e447c158970704aa0f74a44400b8096006c001803f05fe09bc00a800b002e5c1c8088023008e499414f95d71a45005e00182ff002a09bc00d804b002e03fc1ac800b056a) (ReplayFast.packedGroup 6 0x1762029c053002a000452d98ad15ad01ce507812480cb626c24f907680a7014c12080012b4259f2029c04b255e04d407880012b410136000806480970004025806500a60132038c01b0bd101ae89a920680a7012c01281e9002a00040298241000e002c2b281910f521c14177804705ea0b6452781b91315002e00081cd0015014e029802503d200540008a5b0c42034a029c02503d2186c069404d80021c1a025c01500022ea452c81a92a82165437e86ed15aa1c1c7009781043658dc5d040498c8a592a021c0010baa097c22083310086011600a81e28087175412f85770002005416c82e71ef500fe0228619279e07a42b2800700864ca401f805715ed010e9e781f10aca1864a1680490a0e0a3c0038043066a00bc2b79305095e2fd2021c565000e010c327828f0096013417380e523de12a4982404d97de4c12025c1070aca582c9e793e9285a012428385b5084649249c7861303862d5a022c565000e0cec0929329285500fea46864f11a24c141a5827301660eea005c045007e1424b9b80ed0b2a012caaa800b002a51ec003804d13324f3454e404d8016001c3c682d700ce42d43d48705002a0f3434c404b802a011401f91f303d2002c0038047a8f6012c85a80470f5226846448aa2809731f49e68a20808f401c88790b4808b00fc284973701da165400590b9255e00540038083008a0c8c56081fd1d7a421c796404580164abc00a9569082100fe957800b002a019404190b905ce55a401f8411167662b4560403f8b2a0ea42f485eb048e00fa021c00b002a072415f80d90129000e0c98002808300043f5403f800e350c1d7845906a245a4a4681410e1900ee0008010807350c48e4402380e219b200bc07103290026038872a800701c486f400180060004011800901ce16c409a40098006005c0bd80230c3e002400082b9001609bc00a801b007209042bb90ff004a141c2ca81f303e2010c2b197b116f6417c0d885228073000c00381350012008c00180152d7e07bc01d8ba28047000415c800300122e8400a8ba9002e05ec01f8ad50a6604d4307804c802f000415c800300120adc0138015002e2e8c5d08ad12dfa0b5c5c287cb304d005e0118003002e04d427f8001057200549718ba88047000c00082b7004e008c9f681b68047000415c8003002e04d400480150dfe1e84880803e802f005c00480010572002c00180150aca0904011802517520c045d085991165008e00b85070012000c00a81e916f22124442805710f9005e004800300020adc01382b9001600542b9801b0afa0e3401280030016000415c801b056e009c2b98009197609bc00a81e90a52005c9758b790c2a0494a5c88768013000414280010572002c0018015001205ec01c80230ae500e6004800300020ae40058015011e09042bb816b004a3d741808e408013000c00082b9001632ec13780150072143c7d995e5001215dc012830116be2df430c9266801300e4020800b002a3c5400495932bae01cc69140398006000415b80270572002c2b9801b004a5db40b885090072072468089cd1c222d7a020c0010572002c0208047204a021c8b480452eda05c42a787f30b7215d2020c0010572002c020804784ae4094022d637010d0106001817b00020ae40058015204a021c012963717520c042ca86088047006c012848480033dac000804b204a48548ca8f0d1ea608bc6e34001809642a40058003002a07a40008049008207cc2b985770aa23c5402380172c7201aa000c04b001607a4001800102f607dc85480150046006c24291110321008e001800b0096095c0ea807b000205ec854826f002a152c022802309c6409c99c9637008707a40fb8042808b09bc025823d0006002c12b81e9000205ec0fb90a9002a409c91280438426005c367861f251d0006025800104aa0aac00180152b26558c03981512d4e009a000c00300f601d402590a9001609bc1578c2f023e04740138163204a0114021825f2baa46543428d1b0bc65794975858d11622164680800100a60e6c4f04045808a4d7c8134043809640948548003002a3d84021830113462b5c39693ec80f7005403e807f2e0e21247f4804280eb000c00a80752e0e30bc03d407584de0a340e0966500e901ee03e807b012602747f4880f038a35b203ac26f0096409414681d52152002cbbb935f0ae64b2485080870a96011caf293aa809742a4005800304de005403a92e7082e0ab4b8380ab051a4d7c99c95d72b2604d42bb80870f7e011c01f804b01cd02ae1378075055a4b9c8b180150516575c792407584de002c854807500360ac415681a5002a575c0d8959305d601cc12c8f2523f2522c2bb90fb008d01d6001817b21520054242861f0c621ea43828075139e0f345c540758c3e18c43d4870500ea028e886806680eb09bc9a882cf055901ae00180a280873a447a482c31ec1002e0059857050a010a02dc6171105002e0218003025e016c03580750015028e073813480eb618c8d6826f002a4fbcc6793f1050a0e1c2c295d702b21362035d667008607a4001812f004e00549f48075139a0dd40d991ad00d501d6001804303d204bc03a8007026a545494c83132cae24a203ac027039215f477c406b975227345a696d100e9016e001812f00b6001c021800b839243c4013800b0512275a02dd6670086)))) (q (q (ReplayFast.packedGroup 6 0x2a347074031802a0094001807703662c949ad803100fa2282018c015004a000c24c8b2526b6022cc4788a0804b32345928025187e2864320910d0dfa4c042548031084a367460b4031a21a1bf4376848b02aa00c2012cb25191a009463b8cff02aa443437e86ed00631e5c020402585ae137417783db0dfa1bec61f86ed202a00945ee80311b2a2862020c001155500c616b85f10bee2a3484c956b084612a40c39223276d009637d90150dfa1bb438282d70c82137424e80fd0eb2305c2f885f7213257ac254874b030d004e6a88026801700040054011933e18b44fc400b802200940f881f3009a004c31780270016010429680310226001c94e80470bc2179c81d963700aa0afc60d4055978e173c113404783e607c41bb80270512041c8b187f080830044026800b230e004c01281f303e25e941e2400b801600c612f807b1ed5002e0268011002a044c02087a90e0a002caa08011009a044c003804680170054008804d022601043d38757004e001c0058055134200c49bf8a6a80ab004400381252cc5002e03d800b00220134009807b004a07cc910801503e201cc318879f0e62029c31887a90e0a0152053c62f009a00940f9922104be07c42848015004e029c0a780bd000607ec188852f1a6e0e1460d40a78a12029c2ba847b0005002e008804d004a009c3178113001640b494e838514bd01ee2d8801080e751ec0a782f6808f0054008802503d2011a008c011002a01ec55691010f521c1403940a182064dca04fc317004d027600080fa807716542cf810c805b0fb4013402b8632009a001c003007600540138001005a317c5039441005601dc03181b305e21bfc365809383de0862015c03b005a000c62f80150002510454b8a070056024c600810708a20c44aa0940d2575024e00a802b00ff190425194f6805b1d240488001004e000c00a802b01260244000801500561904016894512020b64a7b402d804e02440318001005a264ca9e8a6f03660c64c0b402d802a00ac048802705b201fc0d989e706320bbc016836e80ff005401582d91bf212a4013809100c60274092807f09e25a242048d410f7e13ca04ec01500560b6404ac64129ed024e4ff8a9112c22fec16c81b301e6018c35282f08123073c31e4087a1e2458c37b809080ff3a2c5d584a513cd000e001803b00fe024c1b680871409024e03f8001004e000c01d80150126021ca2096851795024e12f80150056190454a82d920620b9c665408fa0ea329a043c015005601fc0008027262257cc177967d0e0219dcb608bc480ff00ec001807f04be00040138015010e31c4a208a8929d62f1c195978507ce61b426f4087800601fc04381cb17e5021e03f8001002a00ac98881cb2a7a5bdc9f981a907b238047438c6280ff000c12f8001007600540158641010e023c03f8c01198e2f1c15f408f84be023c04981af17fd024e00a802b0c8240c4b3e8cd50ace06bc5fe408f80020054af9802a810f005401580012be60054015864102cd01fea209030800700ec00a802b0c824abc0038a0718b250ec0138001152e510431381a9260a5504c0f81b907a212c45f786fd0dfe1c0c38286cb0dce1d5c03f978518021864af483a307ea31b408980830b1655842d28293042e09b4031800280ff1b6435a8bcb010a5b9407e957d10f2060c2fb81ed01f20a5a01dc001002200ec03d8a90807700ec2ea808e807700ec026800100fe0054015861b0002021c548802503d2034a047c00100fe001c00a802b22021ea4382808713260f345474087802a03d401540818a8a150c328980880ff005401580f5152901f60798c1680f7188414780110c621ea4382801500e756d41774065a98a3092029c2d7213d012e1738d34804f012c3a4804b0c7a005400084e700a601cc032804b07be009c0008015050e0b9c05092a680e7092c0324053802a000401382e709ce11a402583df1402009c02984fb2619014e0328c43197616a4029861900f6268c0d9909e80a7000400a805316b22d844de8a4900e606ccbec93d080f701fc000801505ce01946218cbb0c3201ec20e826900fa03cc4e78627205101fe0328c4300a632ec5bb89c100e606ccc0d813480fb09a430c8cbb083a01fc313807d0c1606b433d817d026101fe00a91f7139d01f61348cbb0c4e19bc37d95ae80f700044c58a4d036603cc4504073a622012a032c001002a01945c5804b1976273c0dc8073026a4abc12f813b196a331c15e81c880e706e424f8b0080cb0194039862705b201ec03f824105de4fcc1d386fd170a165437694e104365ac4033406580e601f401381bd05b201ec17886fb202a01fc12094a7272616540e480810a1e47640438065070e5cc2043c2d905e21bec80a93930b2a1bfc37386fd009632ec84f8a670bee04d4836856703ee1572040c1bd1392127c04093d080ff4224025407d8e92012a039c04b0e9201cc12f8a4f004e06f4a0086fd025a01ec939804b19761d645338619026a29240a6968280e7293c025807b19764abc2b481350c2e0f4c34f80732972009a03dc01500a62e745298b8300f604d416c861700a632ec9e989c680f700540298b9d170601ec0bd84af14a6603c4e3407b80964abc120805314a600545ce8b8305b201ecbc2809f29d501ee00a8053173a294c16c8cbb024a059c5ac40758b3e) (q (ReplayFast.packedGroup 6 0x147c96b875d06e2405491c91ee802f189427f851f26ee4e9c1f7875d07ee08fc80a85bd0ca6005c253401f8016038461b8033308e000c24c80ab003e009400d80ad0072017401882d702be01e4b8a87ac80bb108c28786968073002c0708033308e000c24c811b0596006c211826320c500ce00f800b01c200e40ae401f801603848d2832b1886057200dc00b01c2006c0ae8d71084a00cca9384b501b6007c1fe86348067006c02b808301c200cc00380890b3e009c02e816300e2362c98a407180360174070800b02ba00cc01381630996020c02b80070112167c7768501006209742ba8ff520823e2202ec01b01c200cc003808900160574013808300ae167c31184a501160fb4153906f0f1212a43b6882900620974bf540338036003c012805701064a4cb8f876680370054005808301c200ccbc291a5308e00941888003093202ac03a80fd00362fe2019c00b004e020c070819701ca0094019840700ba028406980710b2a011445e40a1880e020c06184a90142194c3e0875f12e203bc87c40c3884a101c27a91ef19d2488c1b891c50062113c2d0833c80bb0384019840701060394012819700061264055816f02d20174050c59500e10176bf8964f0ca500ce013808301ca0094076803300061264055816f014100ce076800b004e020c0728025084a132c02e80310272030c1a3816b022a102c1b0803281db039400580270106192c05c80fd023203740b083470006132c02e80c38272172c06140e580160384325800701ca03b405c80fd0232037403b8161000603d63728001016501d687c875f0f0e01d2061c56d1fe9022607e84a50205015e070815d1dda02ac25280d6801f02ec25280ac801703840078025000e04ec00580ff00ae128c039c0010352039a02bc0e1001e0094003813b001603fc00081a900f9003e007803103de015a007c13b01c20e0428d810500e6053c90980ff004e15dc06183e7081203d496c87130112003c1ab931e81eb0e1c28d831117c2424c86c80830a1e34b2061c381070e484c83883bd319a03d40a38be10e26030c7df83030d120a6c1e541058276053c1c380e12d6615ccc67405781fe04142518057016d041602b80ac81ff03840a78eed0192128c05540f985ce04dca0740f586ae4774ad3407380e6128c07e400b81c2053c776859508fa01e4251800a81db006c0c540e580025e142ea8015178e03ec17381370295038607680e101c903b607a812d0256049419596fb0062109492080ed2fe6056491f808306e20b5c86740e181ea0494095812d01da0cacb7d80310b3203d4076800101c6418407040f5804a03b40958125025a056400080e10f6a0b7443680d900621d74083832681df5c0401840ed802a032c24f80aa81c303b407040e581fa127c07240ed893e01f2071c0ed027a00540b680d90002038c32081b900fa4c14aa084af095a138437e808b00061d6430c909700f5038e00a816d0c82036407080ff0c4e0b64aa086fd0dfe1b646ce86e7005e2f1c09580e30eb221e42fb81e9052a4f3c09440ed802a05b432080d90002009c07680e101fe0b6417794eb0dfa047c6ce8bc7005d03b601383f3002a05b40dc94eb05b201f2075cf751d2611d47bc40a787d6009a032c01501964f4c055403180ca041401880ef002a029c01383ed000203b4074c2d929d502f61738f6080cb019401881af2a4500c607c8031020a129407480eb037202f2074c4a5002a04c40038025024e1b841c5403180ca03d491581ad006203a4c238a870f5903d607c817701d60054053980f026603d40b340bd804e005405383eb1bda0b640bb4031800e009430b802701f217540328015014e04c41cc8031000602f43da81768063189424c804909661e4c9d6873d293e423416d803081eb0054053980f0952226c05e815502e9019607a861902b601920bbc00101d9019600a80a702621d6437e910d0179002e0058064804b002c01240118016004201dc00b007500fe005803e808b002c02240438016010a0b8c00b1b1101e6005807880ef002c03b40bf801602fa071c00b01c504a6005812880b3002c02c40d9801603620b4c00b02d105be005961282db002c19140838016020a0b5c00b0785059e00583ba82c7002c1df415d80160db20adc00b28fd0566005987c82a3002ca62414f80162a220a6c00b2a8905060058e52827b002cc2a413b80164f5209cc00b2fc104de0059568826b002cacc413380164d9a098c00b293904be005943c825b002ca1d412b801650aa091c00b19d5047e0059004823b002c411411b8016209208cc00b189d045e0058a8a822b002c5814111801629a2086c00b177904160058be68207002c5f440ff8016284a07ec00b145103e60058a2481eb002c61240ef80163252076c00b157103ae0058c7e81d3002c62540e7801629ea072c00b190103860058aa081bb002c64c40d780162faa06ac00b1675034e0058c508197002c64140c9801630b205ec00b166502ee0058ae48173002c59b40b780162bda059c00b157902b600589b68157002c51640a78016325a045c00b13f101f6005899e80f7002c4f94073801630a202ac4250005007e010801f05890136be08002808f1224001404199d2000a018c41f2c7642b40759442804b28640188015004a000c24c8c8d164a022c88697150dfa) (ReplayFast.packedGroup 6 0xca01bc02504be002c00a80d701ba02ac01680850067124c0478852804b097c00a80030c8201e40704003800600540a0800f00ce009430b8064800700fc0018015010e000400782e7006601dc04e8f9906f60282019c033002a00fc00082e70016021c05f800f004a185c84a9747058e13c4308917101a65d4c3474033802a00cc01f800105ce002c04380bf001e000c0128617006e109c0b291651d423e6404e81070eca0b1c7178dcd02e602aa01bc001007e021c7fe909500ee027467e8dbf1cd2012402c40338002005401f8087017e00cc01b80710c8a002c00180250c2e1d64044873d2e7100de012800b002a050401b84c9006100de00a803f001e00cc0018087008e015485583ad0ae63f2a019c03f002a021c000803300ee0274c36800f05ce0282019c00b007e00940838451062200ccc518030806700fc0839519002a021c1c08357006e00cc2b98bf8806f000c2bb80f68007000c0308037002a002c012861704be00f403480d7008a02e2034c617011500f600a8069015500de01b8061007a01a616b80ac807b00dc0308003007a0b640008110807b009404f80370c82002c012861700d100de001800b002a009406b80ab008a0214035803d006e020c27e94ec80d7005406b809f004900de04296b32be20dc410d9205006d019e320800b29ee0092030c003004a0184320800b29ed018600a80d701560bbc37e86d9008a21e2001c00b00ce000c00a80250c2e01ac06e94eb05de0184382804502a501ae32090308007019c0018031002a01ac01284ff00161242001c01500d6002c012807300064a4c0414003804a005430b803f010e5acc0198371000601c45338d470f8217f420f909901a501ce3b0801500d6002c01286170e9d00ce203803f010e16acb59850f030257f487d800321ae421c01984f480d700fc04386410c8a04c406d816a80cf005400740558302021c02a80030ba2011e0018046809f040c04280fc8093043c03e403f807e002c0248015019202dc0399723221a16542fb8a8d0dfa04fcb1b40498016186402780150091013e00a81411b3a1bf4000813705dd00fe00a803e809302acb9180ac807f00fc01886430c32002c0079030807f00fc01880c902a201ca01fc03f000e2a3400a80010016050409b9030807f00540248131009e04940338619151a00fc00080e6807f00540d4803f0299013e09280c90c321d6437e80c28093049403d801500d6032430c80492d6657c4001821b0c8a407c0f493cf0089012600a806b024a01ec041804901760092024c0150192186409280d501561bf4027804906220392035c12500d6028c2f885f7151a0004071811301ce020c16c8dba8147190409a903080d71904092807b0c321d6437e80ed2d66143c001806b014503b60418641024a18643ac86fd01aa0094320812503bd035607182f480d307bc00a81df0e4e01a401e407b80f62a3406a864100161d6437e80ed221a02b2076c00b01aa01ec54680250117190432686e10eb21bf4886808b25a501ee06a800701de01ec0b8802f01da06e41dc91e721ae4cfc64f40ef81aa001c30c80ed8c82002c033c7590dfa443417a80ad0372019a06ac0150156005406b80c90c32050406a8d950196001c022901c81cb000c91285090b22094c8338534809b12a4256804c81c3190c6548ff1006102e680e80b927d232fa06cc1c901b23b5206fc01f0046119a06dc0032d6500f601881310079021e00a8a0f000204dc173971500ee0afc04380a1807234d203ec0a100f9030e0b682f4817705040ef40b9810a097c654901c8113022408b40a1810a0442045c08501750226a1c80d280f3035c04280aa80eb01542254071825e032c25580d280d719043c9908d048a4b54311806986e25acc041404780aa011a013c343004d018e1a2802680c30d84013405d86c6009a02bc365004d012e1b3802680870184013403980c6009a01ac3f3004d00ce23784da80070e1c0014023896a000a00fc42b0005006e9318514802f005460c401180a2008a007c001026d002e008801f002e1294086815d0016015c6a9800100ee0444372800e802f004402b815d003e002c0458d5300ee000403e86e50159004600f8027002201dc00b801530da018c00080fb0d32012a00bc0390016005c0128143038d005e005849900060e0c00f80e1084a5bc41ab8eed0022009c00b8407000203ecc3682e7026e042200bc0e10932000c776800b002201dc00f80170172046407a80dc802f146c070849900063bb4008800b004e007c00b800101f615dc09180871a7d005e00080390062166400580e10932000c776801f017e00cc188887a8023002c013801f003603841658011000635c42128eed2de2492443d96cb1f6a09d41ab83b50762037c07c82e7026e05140348e0901c2002c0088003249235c47da801b084a09d4b65887b07623bb4165801f2de20d5c01380f900d248ac1888039006a00940188399086e137408e808b015603f403c80168023002c01c8035003e126404580ad083e000403e82690062009400f8011001606d4188810708a100e600d8181003e002c07080150086354c01c806b2455010e00a8001026e0b9c013801f00ee61b407d80631a6900e600580010036060400f8bc71aa6041c165844b0aee000c1ab8adf0932010c07e403389fe))) (q (ReplayFast.packedGroup 6 0x3c0018015001600044bf80170066002c0008907000a23bc054862730d2055c00f8968800f00540058001000e0024010800f009d002600180150016000400480110056004c0018009002200540058001001e468c487400f801e0072008c00f005a005400580012b6a00444bc4009800600b4000802700320054005800100560024009c8f900720092004c0090821001e00a8001009600bc001803b002600d40038009004500be00a8001005e009c018404f930a009c485403d802a000451e800f005a002c008897a806b00d401e403b806a00ea01fc035007d013601a8124809700d4a814007806a001a023c0351295010e01a894c808300d44a94037806a23fa018c03514f100be01a8c2a804f00240fe82d927264d8c3e1860721a5009695d91d50125004e01a8012804713f43b84021ad3a557a00bc0490016005c004864f0042008c01b8087147a007c02784950129008e004801700920084005864f006e021c51e812501290086005897305b202d400e4017802e0024024864f05ce28f40058907003b00b400840178c9e002c0168017006e021c12f82e7003623e447f802b03de0074780401b807234c200bc25f05ce2414ada80391a51002600b805f000200242cf801b0012000400b800b00be193c01c801911f203c200bc5950a72167c2d080090002005c010800b005e00ec0588019016a00ac6a49899259500860018149156d005e01680010012167c00b801b8006002c05a890b14820b5c00840178002002400b8019801602d44828a3b0021005e0f78017000214e402391670012167c327802d001600dc05a8087085a0064001852d14820b5c0184019a81621c40268030802f00b468b4007800e269a004c5a505b2188c982954103fa1bfc36586e70eda5584149826b04da01440c99007042e02040f680390086009c004401180723502006c0350019003e00080b4801b003c0238045001a0ccc7c180470082097a007c00f008e468402080110096097c6984011808e010400b825f1f1500360078035002e011c8d08041002a00040058033016a0724266802323664b0c27898df015e21fc0068227050a0a1c13c80250036004200bc035001e033c02380412096006493680168033011c93a8041209600642a6865d008a008400080b5009a3dda010c00f008e49d402080cf00320f549c1904b0a9a19742a480450002002c01980b5014a037c233842f003a3e0c7d78fbb2e520edc8ec822d23860094075401d97c23e0a00cc00f008e01048258017806600042dd4013800e27d2008cfcf1a82015c7e3400d8026004404c820d013600841ac8017012e007400c800d002a002c0198b5703e20484a38839d09f200cc043809900420074204949103ca08aa009c09b004200441ac8017012e00742b880150026002c01981210739004e20684f8802300040238049002e026c010805500220d5c230845d0fd2021c32e90c90016097c00e800d021633e41904011808e01140298013018a034404c80590022348a02cc1dd261257b202ac019003a00343fc802120a9005e02380170016072200bc0cf0042026c00b8357010e0d64022972901820f0402497eb04e2006a00bc0470066005c00a801d073a003c000913c802f015400a809b0132033c0638013006a5ca4001852d292203040668021077a005c1cb8267098d015606780c700260114029c0352e51013e00389ec809b540c01595b480074abc0014049a112000a023c639000501162b38002808315a4001403f800e27c201ec00713d500ee003898e80230a1400740098012018c0084037813a003a01ac091000500be043954729b1001e003800308a6076a011d1b32085001e00381250932005e00f8032800f008c0198007002e00045394017806a305400b82d905de1c0433b86fd0dda4fcc6099305006e00bc00f97cd15dd00de00b804d313a2eba01ac001000629cc31e9089182207f415e801714e6189c16c89490366426c1348aee800f00040018033255e0054007802d016a0af4a81803705de1bf43a38007262200d4284946f0006007c00782bd002a079cbea8371075e0bcc3098419292e13c201acc1d0b963f5a003c02f000e072401a8edd23763b1a01bc0032a060f8c9578c2b15ea253cbff80390dfa32743ac403383b6000a011c003001e0af415c86170046190419d805b11fd008e0018033005e003c15e801517ee254c00f864500b5007e001863d003e008cc704033806606e426e8003002a003c15c82bd0392254c01680b50072540c6884033800219040dc861727a2014c51940319f863f1c02e8d40805b003c00182bd20ca01bc04c800d013a021c8de806d21e21c4c000801505ce089caf7802591f2540c34c80f30835003e31e800280171d2400140078202126a001c003002a002c0038025001e035c05580cb014e19aa007c03f005a041c001800b000e0054043800f00e201d2007c015001e005401f8087000202fc9819098805b000c005800700020afc06c4025800606bc01f400b802a00fc001800104be002c5e382bf001e02f2005c03704be0054005803f0002021c012810d0222040c98293f305b206a419d84a9096600c4665804105da00ea012c03700020094027807d005a03a2012c025006e097c00a800b000202cc16c833b1996329c864808c804b009412f800b005a) (q (ReplayFast.packedGroup 2 0x16004800b001e001400386190c8e00042ed802880130034005800f000a000c00386190c8e40c4a75907b0099001e005800f000a00540018001008200dcb3e86271c024fcca3180470436010c2ca94e08007000400a80030092008441e8045001600fc0078975130a01fc4794003802a00040038a3d007a) (ReplayFast.packedGroup 0 0x10016005401680030baa001447c825f0035)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39903 : (runProg 6 (evenMask 217) (s39903,get4 s39903 0) p39903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h32 h44 h52 h54 h64 h84 h90 h94 h100 h108 h123
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u24 := (R u32 (R u22 (R u20 Z1193 20) 22) 32)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s39903 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4063 u78 78),(R (R (R Z7851 u44 44) u52 52) u108 108),(R u1 Z11 1)⟩,⟨Z943,(R Z5031 u78 78),Z943,Z943⟩,⟨Z2058,Z5766,Z2058,Z2058⟩,⟨(R u57 Z2942 57),Z7069,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4506 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5474,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2332,Z5850,Z2332,Z2332⟩,⟨Z3352,(R Z7297 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u90 Z476 90),Z4805,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1692 65),(R Z5556 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z6757,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3617,(R Z7513 u24 24),Z3617,Z3617⟩⟩,⟨⟨(R Z677 u30 30),Z4899,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1900,(R Z5687 u100 100),Z1900,Z1900⟩,⟨(R Z2743 u54 54),Z6919,(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3824,(R Z7707 u24 24),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4112 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1041,(R Z5050 u78 78),Z1041,Z1041⟩,⟨(R u57 Z2099 57),Z5782,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3022 57),(R (R (R Z7124 u24 24) u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4594,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,Z5492,Z1373,Z1373⟩,⟨(R u62 Z2365 62),Z6043,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3427,Z7363,Z3427,Z3427⟩⟩,⟨⟨Z540,(R Z4822 u93 93),Z540,Z540⟩,⟨Z1734,(R Z5573 u93 93),Z1734,Z1734⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6816 u52 52),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3672,(R (R Z7574 u44 44) u108 108),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z745 71),(R Z4965 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1931,(R Z5703 u100 100),Z1931,Z1931⟩,⟨Z2836,Z6941,Z2836,Z2836⟩,⟨Z3860,(R Z7741 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4368,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),(R Z5428 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2160 u44 44),Z5806,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7163 u44 44) u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4675,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1458,Z5508,Z1458,Z1458⟩,⟨Z2434,Z6367,Z2434,Z2434⟩,⟨Z3470,(R Z7424 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z580,Z4857,Z580,Z580⟩,⟨Z1767,(R Z5655 u100 100),Z1767,Z1767⟩,⟨(R Z2635 u52 52),(R (R Z6852 u44 44) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3721,(R (R Z7623 u44 44) u108 108),Z3721,Z3721⟩⟩,⟨⟨Z791,(R (R Z4994 u78 78) u100 100),Z791,Z791⟩,⟨(R (R Z1976 u110 110) u118 118),Z5725,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2864,(R Z6993 u28 28),Z2864,Z2864⟩,⟨Z3882,(R (R Z7766 u28 28) u52 52),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4416 u93 93),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1231 u84 84) u86 86),Z5456,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2230,Z5827,Z2230,Z2230⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z7227 u24 24),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4739 u78 78) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1597,(R Z5538 u93 93),Z1597,Z1597⟩,⟨Z2458,(R (R Z6561 u28 28) u52 52),Z2458,Z2458⟩,⟨Z3534,Z7458,Z3534,Z3534⟩⟩,⟨⟨Z638,Z4877,Z638,Z638⟩,⟨Z1819,(R Z5671 u100 100),Z1819,Z1819⟩,⟨(R Z2664 u123 123),Z6889,(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3778,(R (R Z7688 u24 24) u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z853 65),(R Z5010 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2021 71),Z5743,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2910,(R (R (R Z7032 u44 44) u52 52) u108 108),Z2910,Z2910⟩,⟨Z4008,(R (R Z7808 u44 44) u108 108),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4073 u78 78) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R Z5035 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2071,Z5770,Z2071,Z2071⟩,⟨(R u57 Z2947 57),Z7073,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4524,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u90 Z1328 90),Z5478,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5858,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3375,Z7302,Z3375,Z3375⟩⟩,⟨⟨(R u90 Z486 90),Z4809,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1700 65),(R Z5560 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2538 121),(R (R Z6775 u44 44) u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3632,(R Z7522 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4952 u78 78) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1909,(R Z5691 u100 100),Z1909,Z1909⟩,⟨Z2761,Z6924,Z2761,Z2761⟩,⟨Z3828,(R (R Z7716 u24 24) u52 52),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4316 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1072 u86 86),(R Z5054 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2119 121),Z5786,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4619,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1381,Z5496,Z1381,Z1381⟩,⟨Z2401,(R Z6059 u24 24),Z2401,Z2401⟩,⟨Z3439,(R (R Z7373 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨Z545,(R Z4838 u100 100),Z545,Z545⟩,⟨Z1746,(R Z5577 u93 93),Z1746,Z1746⟩,⟨Z2590,(R Z6830 u24 24),Z2590,Z2590⟩,⟨Z3679,(R Z7582 u24 24),Z3679,Z3679⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4970 u78 78) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1945 u54 54),(R Z5707 u100 100),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2851,Z6965,Z2851,Z2851⟩,⟨Z3864,(R Z7745 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4376 u93 93) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),(R Z5444 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5811,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u62 Z3182 62),Z7174,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4698,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1470 u30 30),(R (R Z5524 u93 93) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2441,(R (R Z6495 u24 24) u28 28),Z2441,Z2441⟩,⟨Z3509,(R Z7438 u24 24),Z3509,Z3509⟩⟩,⟨⟨Z593,Z4862,Z593,Z593⟩,⟨Z1779,(R Z5659 u100 100),Z1779,Z1779⟩,⟨Z2642,(R (R Z6859 u44 44) u108 108),Z2642,Z2642⟩,⟨Z3737,(R (R Z7633 u24 24) u28 28),Z3737,Z3737⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z4998 u78 78) u100 100),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u7 Z1987 7),Z5729,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2869,(R (R Z6999 u28 28) u52 52),Z2869,Z2869⟩,⟨Z3886,Z7779,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4472 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u57 Z1248 57),Z5462,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2239 u108 108) u123 123),Z5831,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3319,(R Z7248 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),(R Z4743 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5542 u93 93),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6713,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3579,(R (R Z7470 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4884,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5675 u100 100),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2697,Z6894,Z2697,Z2697⟩,⟨Z3784,(R (R Z7692 u24 24) u28 28),Z3784,Z3784⟩⟩,⟨⟨Z864,(R Z5014 u78 78),Z864,Z864⟩,⟨Z2038,Z5750,Z2038,Z2038⟩,⟨(R (R Z2925 u118 118) u128 128),(R (R Z7049 u44 44) u108 108),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,⟨Z4022,(R (R Z7814 u44 44) u108 108),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4080 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z973 20),(R Z5039 u78 78),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2078 u100 100),Z5774,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2963 121),(R (R Z7078 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4552,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,Z5482,Z1358,Z1358⟩,⟨(R Z2347 u125 125),Z5866,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3386,(R (R Z7343 u24 24) u28 28),Z3386,Z3386⟩⟩,⟨⟨Z514,(R (R Z4814 u93 93) u100 100),Z514,Z514⟩,⟨Z1712,(R Z5564 u93 93),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6784,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,Z7531,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z722 7),(R Z4957 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1920,(R Z5695 u100 100),Z1920,Z1920⟩,⟨(R (R Z2770 u118 118) u125 125),Z6929,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3832,(R (R (R (R Z7728 u24 24) u44 44) u52 52) u108 108),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4342,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),(R Z5420 u93 93),(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨(R u121 Z2126 121),Z5790,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z7141 u44 44) u108 108),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z334,Z4634,Z334,Z334⟩,⟨(R Z1391 u123 123),Z5500,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2411,(R Z6193 u28 28),Z2411,Z2411⟩,⟨Z3447,(R (R Z7407 u44 44) u108 108),Z3447,Z3447⟩⟩,⟨⟨Z551,(R Z4842 u100 100),Z551,Z551⟩,⟨Z1758,(R Z5581 u93 93),Z1758,Z1758⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R (R Z6835 u24 24) u44 44) u108 108),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3708,(R Z7591 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u32 Z768 32),(R (R Z4974 u78 78) u93 93),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1951,Z5712,Z1951,Z1951⟩,⟨Z2855,Z6976,Z2855,Z2855⟩,⟨Z3874,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4399 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5448 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5816,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3231,(R Z7192 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z370 71),Z4716,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u32 Z1554 32),(R (R Z5528 u93 93) u100 100),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2448,(R (R (R Z6517 u24 24) u44 44) u108 108),Z2448,Z2448⟩,⟨Z3517,(R Z7444 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z597 u108 108),Z4866,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1802,(R Z5663 u100 100),Z1802,Z1802⟩,⟨Z2649,(R (R Z6874 u44 44) u108 108),Z2649,Z2649⟩,⟨Z3756,(R Z7646 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z814 1),(R Z5002 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1997 7),Z5733,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2876,Z7006,Z2876,Z2876⟩,⟨Z3990,Z7788,Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z194,(R Z4478 u100 100),Z194,Z194⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5466,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2299,Z5835,Z2299,Z2299⟩,⟨Z3326,Z7267,Z3326,Z3326⟩⟩,⟨⟨Z440,(R Z4747 u78 78),Z440,Z440⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z5546 u93 93),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6732,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3594,(R (R Z7479 u44 44) u108 108),Z3594,Z3594⟩⟩,⟨⟨Z656,Z4888,Z656,Z656⟩,⟨Z1871,(R Z5679 u100 100),Z1871,Z1871⟩,⟨(R (R Z2715 u84 84) u100 100),Z6901,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3792,(R Z7697 u24 24),Z3792,Z3792⟩⟩,⟨⟨(R u90 Z899 90),(R Z5018 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2046,Z5757,Z2046,Z2046⟩,⟨(R u57 Z2933 57),Z7056,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z4030,(R Z7825 u52 52),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4096 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R Z5045 u78 78),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨Z2083,Z5778,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7105 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4564,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1366 u28 28),Z5487,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2358 62),Z5872,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3417,(R Z7353 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z525,(R Z4818 u93 93),Z525,Z525⟩,⟨Z1726,(R Z5568 u93 93),Z1726,Z1726⟩,⟨Z2556,(R Z6804 u52 52),Z2556,Z2556⟩,⟨Z3658,(R (R Z7561 u44 44) u108 108),Z3658,Z3658⟩⟩,⟨⟨(R u71 Z736 71),(R Z4961 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1924,(R Z5699 u100 100),Z1924,Z1924⟩,⟨Z2827,(R Z6936 u28 28),Z2827,Z2827⟩,⟨Z3841,(R Z7734 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4356,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54),(R Z5424 u93 93),(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54)⟩,⟨Z2141,Z5794,Z2141,Z2141⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z7147,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4648,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1424 90),Z5504,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2430,(R Z6309 u28 28),Z2430,Z2430⟩,⟨Z3455,Z7414,Z3455,Z3455⟩⟩,⟨⟨Z574,(R Z4846 u100 100),Z574,Z574⟩,⟨(R Z1762 u100 100),(R Z5585 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2613,(R Z6841 u28 28),Z2613,Z2613⟩,⟨Z3715,(R (R Z7601 u44 44) u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u32 Z774 32),(R (R Z4978 u78 78) u93 93),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5716,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2859,(R (R (R Z6988 u24 24) u44 44) u108 108),Z2859,Z2859⟩,⟨Z3878,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4410 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5452 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2212 u44 44),Z5821,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3235 u64 64),(R Z7204 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4731,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1560 32),(R Z5532 u93 93),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2452,(R Z6533 u28 28),Z2452,Z2452⟩,⟨Z3528,Z7453,Z3528,Z3528⟩⟩,⟨⟨Z615,Z4870,Z615,Z615⟩,⟨(R Z1814 u100 100),(R Z5667 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2658,(R (R Z6880 u44 44) u108 108),Z2658,Z2658⟩,⟨Z3763,Z7652,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z845 65),(R Z5006 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2013 71),Z5737,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R Z7018 u44 44) u108 108),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩,⟨(R Z3995 u93 93),(R (R Z7799 u44 44) u108 108),(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4494 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5470,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2318,Z5842,Z2318,Z2318⟩,⟨Z3337,(R (R (R Z7288 u44 44) u52 52) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z464 u26 26),(R Z4799 u93 93),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u1 Z1666 1),(R Z5550 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R Z6744 u44 44) u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3613,(R (R (R Z7484 u44 44) u52 52) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z667,Z4893,Z667,Z667⟩,⟨Z1894,(R Z5683 u100 100),Z1894,Z1894⟩,⟨Z2719,Z6911,Z2719,Z2719⟩,⟨Z3806,(R Z7702 u24 24),Z3806,Z3806⟩⟩,⟨⟨(R u20 Z921 20),(R Z5027 u78 78),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z2050,Z5761,Z2050,Z2050⟩,⟨(R u57 Z2938 57),Z7061,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4042,(R (R Z7843 u44 44) u108 108),Z4042,Z4042⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4064 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R Z5032 u78 78),Z958,Z958⟩,⟨Z2059,Z5767,Z2059,Z2059⟩,⟨(R u57 Z2943 57),Z7070,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z247,(R Z4508 u100 100),Z247,Z247⟩,⟨(R u90 Z1322 90),Z5475,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2334,Z5852,Z2334,Z2334⟩,⟨Z3353,Z7298,Z3353,Z3353⟩⟩,⟨⟨(R u90 Z480 90),Z4806,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u65 Z1694 65),(R Z5557 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2521 57),(R (R Z6760 u44 44) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3618,(R Z7515 u24 24),Z3618,Z3618⟩⟩,⟨⟨(R Z678 u30 30),Z4901,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1902,(R Z5688 u100 100),Z1902,Z1902⟩,⟨(R Z2744 u54 54),Z6920,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3825,(R (R (R Z7708 u24 24) u44 44) u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4113 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1049,(R Z5051 u78 78),Z1049,Z1049⟩,⟨(R u121 Z2112 121),Z5783,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3029 57),(R (R Z7126 u24 24) u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4603,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1375,Z5493,Z1375,Z1375⟩,⟨(R u62 Z2367 62),Z6047,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3428,(R (R Z7366 u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z541,(R Z4823 u93 93),Z541,Z541⟩,⟨Z1735,(R Z5574 u93 93),Z1735,Z1735⟩,⟨(R Z2585 u54 54),(R (R Z6825 u44 44) u108 108),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3674,(R Z7576 u52 52),Z3674,Z3674⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1933,(R Z5704 u100 100),Z1933,Z1933⟩,⟨Z2837,(R (R Z6942 u44 44) u108 108),Z2837,Z2837⟩,⟨Z3861,(R Z7742 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4373 u93 93) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),(R Z5429 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2161,Z5808,Z2161,Z2161⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7167 u44 44) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4688,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,(R (R Z5521 u93 93) u100 100),Z1461,Z1461⟩,⟨Z2435,(R Z6395 u52 52),Z2435,Z2435⟩,⟨Z3471,(R (R Z7430 u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨Z583,Z4858,Z583,Z583⟩,⟨Z1768,(R Z5656 u100 100),Z1768,Z1768⟩,⟨(R Z2637 u52 52),Z6853,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3722,(R (R Z7627 u44 44) u108 108),Z3722,Z3722⟩⟩,⟨⟨Z802,(R (R Z4995 u78 78) u100 100),Z802,Z802⟩,⟨(R u7 Z1981 7),Z5726,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2865,(R Z6995 u28 28),Z2865,Z2865⟩,⟨Z3883,(R (R Z7772 u44 44) u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4420 u93 93),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5457,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2233,Z5828,Z2233,Z2233⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7234 u44 44) u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4740 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1598,(R Z5539 u93 93),Z1598,Z1598⟩,⟨Z2463,(R (R Z6563 u28 28) u52 52),Z2463,Z2463⟩,⟨Z3572,(R Z7459 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4881,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1822,(R Z5672 u100 100),Z1822,Z1822⟩,⟨(R Z2665 u123 123),(R Z6891 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3780,(R (R Z7689 u24 24) u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z854 65),(R Z5011 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2022 71),Z5745,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2911,Z7037,Z2911,Z2911⟩,⟨Z4012,(R Z7810 u52 52),Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4074 u78 78) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R Z5036 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2072,Z5771,Z2072,Z2072⟩,⟨(R u57 Z2948 57),Z7074,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z295 u78 78),Z4528,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5479,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5860,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3382,(R (R Z7303 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z488 u78 78),Z4810,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u65 Z1701 65),(R Z5561 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),(R Z6777 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,(R Z7526 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4954 u78 78) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1911,(R Z5692 u100 100),Z1911,Z1911⟩,⟨(R (R Z2766 u118 118) u125 125),Z6925,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3829,(R (R (R Z7723 u24 24) u44 44) u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4322 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5055 u78 78),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2121 121),Z5787,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3033 57),(R (R Z7135 u28 28) u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4624,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1384,Z5497,Z1384,Z1384⟩,⟨Z2402,Z6065,Z2402,Z2402⟩,⟨Z3441,(R Z7375 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z546,(R Z4839 u100 100),Z546,Z546⟩,⟨Z1755,(R Z5578 u93 93),Z1755,Z1755⟩,⟨Z2596,(R Z6831 u24 24),Z2596,Z2596⟩,⟨Z3689,(R (R (R Z7584 u24 24) u44 44) u108 108),Z3689,Z3689⟩⟩,⟨⟨Z754,(R (R Z4971 u78 78) u93 93),Z754,Z754⟩,⟨(R Z1948 u54 54),Z5709,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2852,(R (R Z6967 u44 44) u108 108),Z2852,Z2852⟩,⟨Z3866,(R (R Z7746 u28 28) u52 52),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z87,(R Z4390 u93 93),Z87,Z87⟩,⟨(R u71 Z1163 71),(R Z5445 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5812,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u62 Z3189 62),Z7179,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4703,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1471 u30 30),(R (R Z5525 u93 93) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2443,(R Z6497 u24 24),Z2443,Z2443⟩,⟨Z3510,(R (R (R Z7440 u24 24) u44 44) u108 108),Z3510,Z3510⟩⟩,⟨⟨(R Z594 u108 108),Z4863,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1782,(R Z5660 u100 100),Z1782,Z1782⟩,⟨Z2643,(R Z6861 u52 52),Z2643,Z2643⟩,⟨Z3738,(R Z7634 u24 24),Z3738,Z3738⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z4999 u78 78) u100 100),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u7 Z1990 7),Z5730,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2872,Z7001,Z2872,Z2872⟩,⟨Z3955,(R Z7780 u52 52),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4473 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u57 Z1250 57),Z5463,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2240 u108 108) u123 123),Z5832,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3321,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z430 65),(R Z4744 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5543 u93 93),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6715,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3589,Z7471,Z3589,Z3589⟩⟩,⟨⟨(R Z651 u93 93),Z4885,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5676 u100 100),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2703,Z6895,Z2703,Z2703⟩,⟨Z3786,(R (R (R (R Z7693 u24 24) u28 28) u44 44) u108 108),Z3786,Z3786⟩⟩,⟨⟨(R u22 Z871 22),(R Z5015 u78 78),(R u22 Z871 22),(R u22 Z871 22)⟩,⟨Z2041,Z5752,Z2041,Z2041⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z7051 u52 52),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,⟨Z4024,(R Z7815 u52 52),Z4024,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4084 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R Z5040 u78 78),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨(R Z2079 u100 100),Z5775,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7080 u52 52),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4556,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1362 u28 28),Z5484,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 Z2351 62),Z5868,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3390,(R Z7344 u24 24),Z3390,Z3390⟩⟩,⟨⟨Z515,(R Z4815 u93 93),Z515,Z515⟩,⟨Z1718,(R Z5565 u93 93),Z1718,Z1718⟩,⟨(R u121 Z2548 121),(R (R Z6789 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,(R (R Z7535 u44 44) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z723 7),(R Z4958 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1921,(R Z5696 u100 100),Z1921,Z1921⟩,⟨(R Z2771 u125 125),Z6932,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3833,(R (R (R Z7729 u24 24) u44 44) u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4344,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R (R u22 Z1098 22) u24 24) u30 30) u54 54),(R Z5421 u93 93),(R (R (R (R u22 Z1098 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1098 22) u24 24) u30 30) u54 54)⟩,⟨(R u121 Z2128 121),Z5791,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7142,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4636,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1392 u123 123),Z5501,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2413,Z6265,Z2413,Z2413⟩,⟨Z3451,(R Z7409 u52 52),Z3451,Z3451⟩⟩,⟨⟨Z557,(R Z4843 u100 100),Z557,Z557⟩,⟨(R Z1759 u100 100),(R Z5582 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2610 u122 122),(R (R Z6837 u24 24) u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3710,(R Z7592 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u32 Z770 32),(R (R Z4975 u78 78) u93 93),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1954,Z5713,Z1954,Z1954⟩,⟨Z2856,(R (R Z6982 u24 24) u28 28),Z2856,Z2856⟩,⟨Z3875,(R (R Z7752 u28 28) u52 52),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4403 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5449 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,Z5818,Z2189,Z2189⟩,⟨(R Z3232 u64 64),Z7193,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z386,Z4719,Z386,Z386⟩,⟨(R u32 Z1555 32),(R (R Z5529 u93 93) u100 100),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2449,(R (R (R Z6519 u24 24) u44 44) u108 108),Z2449,Z2449⟩,⟨Z3519,(R Z7447 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z598 u108 108),Z4867,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1805,(R Z5664 u100 100),Z1805,Z1805⟩,⟨Z2651,(R Z6876 u52 52),Z2651,Z2651⟩,⟨Z3759,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3759,Z3759⟩⟩,⟨⟨(R u1 Z823 1),(R Z5003 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2007 71),Z5734,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2877,(R Z7007 u52 52),Z2877,Z2877⟩,⟨Z3991,(R (R Z7791 u44 44) u108 108),Z3991,Z3991⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4484 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5467,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2304,Z5836,Z2304,Z2304⟩,⟨Z3328,(R (R Z7274 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z453,(R Z4748 u78 78),Z453,Z453⟩,⟨(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),(R Z5547 u93 93),(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6733,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3595,Z7480,Z3595,Z3595⟩⟩,⟨⟨Z657,Z4889,Z657,Z657⟩,⟨Z1873,(R Z5680 u100 100),Z1873,Z1873⟩,⟨(R (R Z2716 u84 84) u100 100),Z6903,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3801,(R Z7698 u24 24),Z3801,Z3801⟩⟩,⟨⟨(R u90 Z910 90),(R Z5019 u78 78),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2047,Z5758,Z2047,Z2047⟩,⟨(R u57 Z2935 57),(R Z7058 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4031,(R (R (R Z7828 u44 44) u52 52) u108 108),Z4031,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4100 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5046 u78 78),Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z5779,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3019 57),(R Z7107 u24 24),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4571,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1369,Z5488,Z1369,Z1369⟩,⟨(R u62 Z2360 62),Z5955,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3422,(R Z7356 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z529,(R Z4819 u93 93),Z529,Z529⟩,⟨Z1729,(R Z5569 u93 93),Z1729,Z1729⟩,⟨Z2560,(R Z6808 u28 28),Z2560,Z2560⟩,⟨Z3661,(R (R (R Z7562 u44 44) u52 52) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z739 71),(R Z4962 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1925,(R Z5700 u100 100),Z1925,Z1925⟩,⟨Z2828,Z6937,Z2828,Z2828⟩,⟨Z3854,(R Z7736 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4358,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,(R Z5425 u93 93),Z1129,Z1129⟩,⟨Z2145,Z5795,Z2145,Z2145⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R Z7148 u44 44) u108 108),(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4654,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1430,Z5505,Z1430,Z1430⟩,⟨Z2431,(R (R Z6335 u44 44) u108 108),Z2431,Z2431⟩,⟨Z3456,(R (R Z7419 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z575,(R Z4847 u100 100),Z575,Z575⟩,⟨Z1763,(R Z5586 u93 93),Z1763,Z1763⟩,⟨Z2630,(R Z6843 u28 28),Z2630,Z2630⟩,⟨Z3716,(R Z7603 u52 52),Z3716,Z3716⟩⟩,⟨⟨(R u32 Z775 32),(R (R Z4991 u78 78) u100 100),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R Z1973 u118 118),Z5721,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2860,(R (R Z6990 u24 24) u52 52),Z2860,Z2860⟩,⟨Z3879,(R (R Z7761 u28 28) u52 52),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4411 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1177,(R Z5453 u100 100),Z1177,Z1177⟩,⟨(R Z2213 u44 44),Z5822,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3257,(R (R Z7211 u44 44) u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u1 Z402 1),Z4732,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u32 Z1562 32),(R Z5534 u93 93),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2453,(R Z6535 u28 28),Z2453,Z2453⟩,⟨Z3530,Z7454,Z3530,Z3530⟩⟩,⟨⟨Z618,Z4874,Z618,Z618⟩,⟨(R Z1815 u100 100),(R Z5668 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2660 u123 123),(R Z6883 u52 52),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3773,(R (R Z7656 u44 44) u108 108),Z3773,Z3773⟩⟩,⟨⟨(R u65 Z847 65),(R Z5007 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2016 71),Z5738,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z7021,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩,⟨(R Z3996 u93 93),(R Z7801 u52 52),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4495 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u90 Z1316 90),Z5471,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2319,Z5845,Z2319,Z2319⟩,⟨Z3339,Z7293,Z3339,Z3339⟩⟩,⟨⟨(R Z466 u26 26),(R Z4801 u100 100),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u1 Z1669 1),(R Z5551 u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2507,(R Z6746 u52 52),Z2507,Z2507⟩,⟨Z3614,(R (R Z7497 u44 44) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z670,Z4895,Z670,Z670⟩,⟨Z1895,(R Z5684 u100 100),Z1895,Z1895⟩,⟨Z2735,Z6912,Z2735,Z2735⟩,⟨Z3809,(R (R Z7703 u24 24) u52 52),Z3809,Z3809⟩⟩,⟨⟨(R u20 Z922 20),(R Z5028 u78 78),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2052,Z5762,Z2052,Z2052⟩,⟨(R u57 Z2939 57),Z7063,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4044,(R (R (R Z7844 u44 44) u52 52) u108 108),Z4044,Z4044⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4067 u78 78) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R Z5033 u78 78),Z961,Z961⟩,⟨Z2064,Z5768,Z2064,Z2064⟩,⟨(R u57 Z2945 57),(R Z7071 u24 24),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4512 u100 100),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5476,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2336,Z5855,Z2336,Z2336⟩,⟨Z3372,Z7299,Z3372,Z3372⟩⟩,⟨⟨Z481,Z4807,Z481,Z481⟩,⟨(R u65 Z1695 65),(R Z5558 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2530,(R Z6762 u52 52),Z2530,Z2530⟩,⟨Z3619,(R (R (R Z7518 u24 24) u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z707 7),Z4902,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1903,(R Z5689 u100 100),Z1903,Z1903⟩,⟨Z2757,(R Z6922 u28 28),Z2757,Z2757⟩,⟨Z3826,(R Z7713 u24 24),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z35,(R Z4116 u78 78),Z35,Z35⟩,⟨Z1062,(R Z5052 u78 78),Z1062,Z1062⟩,⟨(R u121 Z2115 121),Z5784,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3030 57),(R Z7128 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4614,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1378,Z5494,Z1378,Z1378⟩,⟨(R u62 Z2368 62),Z6051,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3434,Z7367,Z3434,Z3434⟩⟩,⟨⟨Z543,(R Z4824 u93 93),Z543,Z543⟩,⟨Z1743,(R Z5575 u93 93),Z1743,Z1743⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6827 u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3675,(R (R Z7578 u24 24) u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4968 u78 78) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1937,(R Z5705 u100 100),Z1937,Z1937⟩,⟨Z2843,Z6950,Z2843,Z2843⟩,⟨Z3862,(R Z7743 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4374 u93 93) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),(R Z5430 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2162 u44 44),Z5809,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R (R Z7168 u44 44) u52 52) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4691,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1464,(R (R Z5522 u93 93) u100 100),Z1464,Z1464⟩,⟨Z2437,(R Z6411 u28 28),Z2437,Z2437⟩,⟨Z3501,(R (R Z7434 u24 24) u28 28),Z3501,Z3501⟩⟩,⟨⟨Z586,Z4860,Z586,Z586⟩,⟨Z1770,(R Z5657 u100 100),Z1770,Z1770⟩,⟨(R Z2638 u52 52),(R Z6854 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3733,(R (R (R Z7628 u44 44) u52 52) u108 108),Z3733,Z3733⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4996 u78 78) u100 100),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u7 Z1984 7),Z5727,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2866,(R Z6996 u28 28),Z2866,Z2866⟩,⟨Z3884,(R Z7774 u52 52),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z163,(R Z4469 u100 100),Z163,Z163⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z5459,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R (R Z2236 u108 108) u123 123),Z5829,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨(R (R Z3263 u123 123) u125 125),(R (R (R Z7244 u24 24) u44 44) u108 108),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4741 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5540 u93 93),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2469,(R Z6567 u28 28),Z2469,Z2469⟩,⟨Z3574,(R (R Z7464 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R Z647 u78 78),Z4882,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1825,(R Z5673 u100 100),Z1825,Z1825⟩,⟨Z2693,Z6892,Z2693,Z2693⟩,⟨Z3782,(R (R Z7690 u24 24) u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z856 65),(R Z5012 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2023 71),Z5746,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2914,(R Z7042 u24 24),Z2914,Z2914⟩,⟨Z4014,(R (R Z7812 u44 44) u108 108),Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4075 u78 78) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R Z5037 u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2076,Z5772,Z2076,Z2076⟩,⟨(R u121 Z2961 121),Z7075,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4535,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5480,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5862,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3384,(R Z7332 u24 24),Z3384,Z3384⟩⟩,⟨⟨Z493,Z4811,Z493,Z493⟩,⟨(R u65 Z1703 65),(R Z5562 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R Z6782 u24 24),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z716 7),(R Z4955 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1914,(R Z5693 u100 100),Z1914,Z1914⟩,⟨(R (R Z2767 u118 118) u125 125),Z6927,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3830,(R (R Z7725 u24 24) u52 52),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4332,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5056 u78 78),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2123 121),Z5788,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3034 57),Z7137,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4628,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1389 u123 123),Z5498,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2404,Z6067,Z2404,Z2404⟩,⟨Z3445,(R (R (R Z7393 u44 44) u52 52) u108 108),Z3445,Z3445⟩⟩,⟨⟨Z547,(R Z4840 u100 100),Z547,Z547⟩,⟨Z1756,(R Z5579 u93 93),Z1756,Z1756⟩,⟨Z2602,(R Z6832 u24 24),Z2602,Z2602⟩,⟨Z3696,(R (R Z7586 u24 24) u52 52),Z3696,Z3696⟩⟩,⟨⟨Z758,(R (R Z4972 u78 78) u93 93),Z758,Z758⟩,⟨(R Z1949 u54 54),Z5710,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2853,(R Z6972 u28 28),Z2853,Z2853⟩,⟨Z3868,(R Z7747 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z88,(R Z4392 u93 93),Z88,Z88⟩,⟨(R u71 Z1165 71),(R Z5446 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5813,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),Z7188,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4704,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1472 u30 30),(R (R Z5526 u93 93) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2444,(R Z6513 u24 24),Z2444,Z2444⟩,⟨Z3512,(R (R Z7442 u24 24) u52 52),Z3512,Z3512⟩⟩,⟨⟨(R Z595 u108 108),Z4864,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1788,(R Z5661 u100 100),Z1788,Z1788⟩,⟨Z2645,(R (R Z6865 u44 44) u108 108),Z2645,Z2645⟩,⟨Z3739,(R (R (R Z7639 u24 24) u44 44) u108 108),Z3739,Z3739⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z5000 u78 78) u100 100),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1993 7),Z5731,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2873,Z7002,Z2873,Z2873⟩,⟨(R Z3974 u78 78),(R (R Z7783 u44 44) u108 108),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4475 u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u57 Z1251 57),Z5464,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2241 u123 123),Z5833,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3323,(R (R Z7261 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z431 65),(R Z4745 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1605 u93 93),(R Z5544 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6716,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3591,Z7473,Z3591,Z3591⟩⟩,⟨⟨Z653,Z4886,Z653,Z653⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5677 u100 100),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2713 u100 100),Z6896,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3787,(R (R (R Z7695 u24 24) u28 28) u52 52),Z3787,Z3787⟩⟩,⟨⟨(R u22 (R u20 Z876 20) 22),(R Z5016 u78 78),(R u22 (R u20 Z876 20) 22),(R u22 (R u20 Z876 20) 22)⟩,⟨Z2042,Z5753,Z2042,Z2042⟩,⟨(R (R Z2928 u118 118) u128 128),Z7054,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,⟨Z4027,(R Z7817 u52 52),Z4027,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4086 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5041 u78 78),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R Z2081 u100 100),Z5776,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7084 u24 24),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4561,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),Z5485,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2354 62),Z5869,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3413,(R (R (R Z7349 u24 24) u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z519,(R Z4816 u93 93),Z519,Z519⟩,⟨Z1723,(R Z5566 u93 93),Z1723,Z1723⟩,⟨(R u121 Z2550 121),(R Z6791 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3653,(R (R Z7548 u44 44) u108 108),Z3653,Z3653⟩⟩,⟨⟨(R u7 Z725 7),(R Z4959 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1922,(R Z5697 u100 100),Z1922,Z1922⟩,⟨Z2825,Z6933,Z2825,Z2825⟩,⟨Z3835,(R (R Z7732 u24 24) u52 52),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4351,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54),(R Z5422 u93 93),(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54)⟩,⟨Z2131,Z5792,Z2131,Z2131⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7143 u52 52),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4644,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1393 u123 123),Z5502,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2428,(R Z6305 u24 24),Z2428,Z2428⟩,⟨Z3452,(R Z7412 u24 24),Z3452,Z3452⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4844 u100 100),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1760 u100 100),(R Z5583 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6839 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3712,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3712,Z3712⟩⟩,⟨⟨Z771,(R (R Z4976 u78 78) u93 93),Z771,Z771⟩,⟨Z1957,Z5714,Z1957,Z1957⟩,⟨Z2857,(R Z6983 u24 24),Z2857,Z2857⟩,⟨Z3876,(R Z7754 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4407 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5450 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z5819,Z2207,Z2207⟩,⟨(R Z3233 u64 64),(R (R Z7198 u44 44) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4724,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1556 32),(R (R Z5530 u93 93) u100 100),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2450,(R (R Z6525 u24 24) u52 52),Z2450,Z2450⟩,⟨Z3522,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z599,Z4868,Z599,Z599⟩,⟨Z1808,(R Z5665 u100 100),Z1808,Z1808⟩,⟨Z2652,(R (R Z6878 u44 44) u108 108),Z2652,Z2652⟩,⟨Z3760,(R Z7649 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z840 65),(R Z5004 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2010 71),Z5735,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2878,(R (R Z7012 u44 44) u108 108),Z2878,Z2878⟩,⟨Z3992,(R (R (R Z7792 u44 44) u52 52) u108 108),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4486 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),Z5468,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z5837,Z2310,Z2310⟩,⟨Z3333,Z7278,Z3333,Z3333⟩⟩,⟨⟨(R Z461 u26 26),(R Z4749 u78 78),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),(R Z5548 u93 93),(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6737 u24 24),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3596,Z7482,Z3596,Z3596⟩⟩,⟨⟨Z663,Z4891,Z663,Z663⟩,⟨Z1879,(R Z5681 u100 100),Z1879,Z1879⟩,⟨(R (R Z2717 u84 84) u100 100),Z6905,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3803,(R Z7699 u24 24),Z3803,Z3803⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5020 u78 78),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2048,Z5759,Z2048,Z2048⟩,⟨(R u57 Z2936 57),Z7059,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4036,(R Z7832 u52 52),Z4036,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4103 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1032 22),(R Z5048 u78 78),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u57 Z2089 57),Z5780,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R (R Z7118 u24 24) u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4580,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1370,Z5489,Z1370,Z1370⟩,⟨(R u62 Z2362 62),Z5993,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3424,(R Z7357 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z535,(R Z4820 u93 93),Z535,Z535⟩,⟨Z1731,(R Z5570 u93 93),Z1731,Z1731⟩,⟨Z2570,Z6810,Z2570,Z2570⟩,⟨Z3665,(R (R Z7563 u44 44) u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z740 71),(R Z4963 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1928,(R Z5701 u100 100),Z1928,Z1928⟩,⟨Z2829,Z6938,Z2829,Z2829⟩,⟨Z3858,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4364,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),(R Z5426 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u44 44),Z5800,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R Z7154 u44 44) u108 108),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4655,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1436 90),Z5506,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2432,(R Z6341 u52 52),Z2432,Z2432⟩,⟨Z3458,(R Z7421 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z577,(R Z4848 u100 100),Z577,Z577⟩,⟨(R Z1764 u100 100),(R Z5653 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2632,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2632,Z2632⟩,⟨Z3718,(R (R Z7614 u44 44) u108 108),Z3718,Z3718⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4992 u78 78) u100 100),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5723,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2862,(R Z6991 u24 24),Z2862,Z2862⟩,⟨Z3880,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4412 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z5454,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2226,Z5825,Z2226,Z2226⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z7217 u28 28),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4736 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1566,(R Z5535 u93 93),Z1566,Z1566⟩,⟨Z2454,(R Z6543 u28 28),Z2454,Z2454⟩,⟨Z3531,Z7456,Z3531,Z3531⟩⟩,⟨⟨Z620,Z4875,Z620,Z620⟩,⟨(R Z1816 u100 100),(R Z5669 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2661 u123 123),Z6887,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3775,(R Z7665 u52 52),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z849 65),(R Z5008 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2018 71),Z5741,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2903 u24 24) u52 52) u64 64),(R Z7025 u52 52),(R (R (R Z2903 u24 24) u52 52) u64 64),(R (R (R Z2903 u24 24) u52 52) u64 64)⟩,⟨(R Z4002 u100 100),Z7802,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4500 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u90 Z1317 90),Z5472,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2320,Z5846,Z2320,Z2320⟩,⟨Z3341,Z7294,Z3341,Z3341⟩⟩,⟨⟨(R u90 Z469 90),Z4802,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u1 Z1672 1),(R Z5552 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),(R Z6753 u24 24),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,Z7503,Z3615,Z3615⟩⟩,⟨⟨(R Z675 u30 30),Z4896,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1898,(R Z5685 u100 100),Z1898,Z1898⟩,⟨(R Z2740 u54 54),(R (R Z6913 u44 44) u108 108),(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3818,(R Z7704 u24 24),Z3818,Z3818⟩⟩,⟨⟨(R u20 Z926 20),(R Z5029 u78 78),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2054,Z5763,Z2054,Z2054⟩,⟨(R u57 Z2940 57),(R (R Z7064 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4047,(R (R Z7845 u44 44) u108 108),Z4047,Z4047⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4068 u78 78) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z5034 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2070,Z5769,Z2070,Z2070⟩,⟨(R u57 Z2946 57),(R Z7072 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z269,Z4516,Z269,Z269⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5477,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2339,Z5857,Z2339,Z2339⟩,⟨Z3373,Z7300,Z3373,Z3373⟩⟩,⟨⟨(R u90 Z482 90),Z4808,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u65 Z1698 65),(R Z5559 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z6764,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,(R (R Z7520 u24 24) u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z710 7),Z4903,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1905,(R Z5690 u100 100),Z1905,Z1905⟩,⟨Z2758,Z6923,Z2758,Z2758⟩,⟨Z3827,(R (R (R Z7714 u24 24) u44 44) u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4120 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5053 u78 78),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2117 121),Z5785,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),(R Z7132 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4616,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1379,Z5495,Z1379,Z1379⟩,⟨Z2370,(R Z6057 u24 24),Z2370,Z2370⟩,⟨Z3437,(R Z7368 u52 52),Z3437,Z3437⟩⟩,⟨⟨Z544,(R Z4825 u93 93),Z544,Z544⟩,⟨Z1744,(R Z5576 u93 93),Z1744,Z1744⟩,⟨Z2589,(R (R Z6829 u24 24) u28 28),Z2589,Z2589⟩,⟨Z3677,(R Z7581 u24 24),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4969 u78 78) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1942,(R Z5706 u100 100),Z1942,Z1942⟩,⟨Z2848,(R Z6960 u24 24),Z2848,Z2848⟩,⟨Z3863,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4375 u93 93) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),(R Z5443 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,Z5810,Z2171,Z2171⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7173,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4695,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1469 u30 30),(R (R Z5523 u93 93) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2439,(R (R Z6493 u24 24) u28 28),Z2439,Z2439⟩,⟨Z3505,(R Z7435 u24 24),Z3505,Z3505⟩⟩,⟨⟨Z589,Z4861,Z589,Z589⟩,⟨Z1773,(R Z5658 u100 100),Z1773,Z1773⟩,⟨Z2640,Z6856,Z2640,Z2640⟩,⟨Z3735,(R Z7632 u52 52),Z3735,Z3735⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4997 u78 78) u100 100),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u7 Z1986 7),Z5728,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2868,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2868,Z2868⟩,⟨Z3885,(R (R Z7778 u44 44) u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4471 u100 100),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1235,Z5460,Z1235,Z1235⟩,⟨(R (R Z2238 u108 108) u123 123),Z5830,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3317,(R (R Z7246 u24 24) u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z427 65),(R Z4742 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5541 u93 93),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6589,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3575,(R Z7466 u52 52),Z3575,Z3575⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4883,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1831,(R Z5674 u100 100),Z1831,Z1831⟩,⟨Z2694,Z6893,Z2694,Z2694⟩,⟨Z3783,(R (R Z7691 u24 24) u28 28),Z3783,Z3783⟩⟩,⟨⟨Z859,(R Z5013 u78 78),Z859,Z859⟩,⟨Z2030,Z5748,Z2030,Z2030⟩,⟨Z2923,(R Z7043 u28 28),Z2923,Z2923⟩,⟨Z4020,(R (R (R Z7813 u44 44) u52 52) u108 108),Z4020,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4076 u78 78) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R Z5038 u78 78),Z969,Z969⟩,⟨(R Z2077 u100 100),Z5773,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2962 121),Z7077,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4548,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1341,Z5481,Z1341,Z1341⟩,⟨(R (R Z2346 u110 110) u125 125),Z5864,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3385,(R Z7333 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z503,Z4812,Z503,Z503⟩,⟨(R u65 Z1704 65),(R Z5563 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),(R Z6783 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3645,(R (R Z7529 u28 28) u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z719 7),(R Z4956 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1919,(R Z5694 u100 100),Z1919,Z1919⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z6928 u44 44) u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3831,(R (R (R Z7727 u24 24) u44 44) u108 108),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4340,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1082 22),(R (R Z5419 u93 93) u100 100),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u121 Z2125 121),Z5789,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,Z7138,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z333 71),Z4631,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1390 u123 123),Z5499,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2407,Z6173,Z2407,Z2407⟩,⟨Z3446,(R Z7400 u24 24),Z3446,Z3446⟩⟩,⟨⟨Z548,(R Z4841 u100 100),Z548,Z548⟩,⟨Z1757,(R Z5580 u93 93),Z1757,Z1757⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z6834 u24 24),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3707,(R Z7588 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u32 Z764 32),(R (R Z4973 u78 78) u93 93),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R Z1950 u54 54),Z5711,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2854,Z6975,Z2854,Z2854⟩,⟨Z3873,(R Z7749 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4396 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5447 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5814,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3211,(R Z7191 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z369 71),Z4707,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1553,(R (R Z5527 u93 93) u100 100),Z1553,Z1553⟩,⟨Z2446,(R Z6515 u24 24),Z2446,Z2446⟩,⟨Z3515,(R Z7443 u24 24),Z3515,Z3515⟩⟩,⟨⟨(R Z596 u108 108),Z4865,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1791,(R Z5662 u100 100),Z1791,Z1791⟩,⟨Z2646,(R Z6867 u52 52),Z2646,Z2646⟩,⟨Z3742,(R (R Z7641 u24 24) u52 52),Z3742,Z3742⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5001 u78 78) u100 100),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u7 Z1996 7),Z5732,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2874,(R (R Z7005 u44 44) u108 108),Z2874,Z2874⟩,⟨(R Z3976 u78 78),(R (R Z7787 u44 44) u108 108),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4476 u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5465,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2295,Z5834,Z2295,Z2295⟩,⟨Z3325,Z7266,Z3325,Z3325⟩⟩,⟨⟨Z436,(R Z4746 u78 78),Z436,Z436⟩,⟨(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),(R Z5545 u93 93),(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64)⟩,⟨Z2489,(R (R Z6727 u44 44) u108 108),Z2489,Z2489⟩,⟨Z3593,(R (R Z7475 u44 44) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z654,Z4887,Z654,Z654⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5678 u100 100),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2714 u84 84),(R (R Z6897 u44 44) u108 108),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3789,(R (R Z7696 u24 24) u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u22 (R u20 Z877 20) 22),(R Z5017 u78 78),(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨Z2044,Z5754,Z2044,Z2044⟩,⟨(R (R Z2930 u118 118) u128 128),Z7055,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,⟨Z4028,(R (R Z7823 u44 44) u108 108),Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4092 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R Z5044 u78 78),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨(R Z2082 u100 100),Z5777,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7093 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4563,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),Z5486,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2356 62),Z5871,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3415,(R (R Z7351 u24 24) u52 52),Z3415,Z3415⟩⟩,⟨⟨Z522,(R Z4817 u93 93),Z522,Z522⟩,⟨Z1724,(R Z5567 u93 93),Z1724,Z1724⟩,⟨(R u121 Z2551 121),(R (R Z6802 u44 44) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3656,(R (R Z7557 u44 44) u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z733 71),(R Z4960 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1923,(R Z5698 u100 100),Z1923,Z1923⟩,⟨Z2826,Z6934,Z2826,Z2826⟩,⟨Z3837,(R Z7733 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4354,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u22 Z1101 22) u30 30) u54 54),(R Z5423 u93 93),(R (R (R u22 Z1101 22) u30 30) u54 54),(R (R (R u22 Z1101 22) u30 30) u54 54)⟩,⟨Z2136,Z5793,Z2136,Z2136⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7146,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4646,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1423 90),Z5503,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2429,(R Z6307 u24 24),Z2429,Z2429⟩,⟨Z3454,(R Z7413 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z573,(R Z4845 u100 100),Z573,Z573⟩,⟨(R Z1761 u100 100),(R Z5584 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z6840 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3713,(R (R Z7595 u28 28) u52 52),Z3713,Z3713⟩⟩,⟨⟨(R u32 Z772 32),(R (R Z4977 u78 78) u93 93),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1963,Z5715,Z1963,Z1963⟩,⟨Z2858,(R Z6985 u24 24),Z2858,Z2858⟩,⟨Z3877,(R (R Z7757 u28 28) u52 52),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4408 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5451 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2210 u44 44),Z5820,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3234 u64 64),(R Z7200 u52 52),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4727,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1557 32),(R (R Z5531 u93 93) u100 100),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2451,(R (R Z6527 u24 24) u52 52),Z2451,Z2451⟩,⟨Z3527,(R (R Z7451 u28 28) u52 52),Z3527,Z3527⟩⟩,⟨⟨Z609,Z4869,Z609,Z609⟩,⟨(R Z1813 u100 100),(R Z5666 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2655,(R (R (R Z6879 u44 44) u52 52) u108 108),Z2655,Z2655⟩,⟨Z3762,(R (R Z7650 u28 28) u52 52),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z843 65),(R Z5005 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2012 71),Z5736,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7014 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z3993 u93 93),(R (R Z7793 u44 44) u108 108),(R Z3993 u93 93),(R Z3993 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4488 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),Z5469,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2316,Z5841,Z2316,Z2316⟩,⟨Z3335,(R (R Z7283 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z462,(R Z4750 u78 78),Z462,Z462⟩,⟨(R u1 Z1663 1),(R Z5549 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6738 u28 28),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3611,(R (R Z7483 u44 44) u108 108),Z3611,Z3611⟩⟩,⟨⟨Z665,Z4892,Z665,Z665⟩,⟨Z1893,(R Z5682 u100 100),Z1893,Z1893⟩,⟨(R (R Z2718 u84 84) u100 100),Z6909,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3805,(R (R (R Z7701 u24 24) u44 44) u108 108),Z3805,Z3805⟩⟩,⟨⟨Z917,(R Z5026 u78 78),Z917,Z917⟩,⟨Z2049,Z5760,Z2049,Z2049⟩,⟨(R u57 Z2937 57),Z7060,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z4038,(R (R (R Z7838 u44 44) u52 52) u108 108),Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4104 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,(R Z5049 u78 78),Z1038,Z1038⟩,⟨(R u57 Z2095 57),Z5781,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3021 57),(R Z7121 u24 24),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4584,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,Z5490,Z1372,Z1372⟩,⟨(R u62 Z2364 62),Z6041,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3425,(R (R Z7360 u28 28) u52 52),Z3425,Z3425⟩⟩,⟨⟨Z538,(R Z4821 u93 93),Z538,Z538⟩,⟨Z1732,(R Z5571 u93 93),Z1732,Z1732⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R Z6814 u44 44) u108 108),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3668,(R Z7566 u52 52),Z3668,Z3668⟩⟩,⟨⟨(R u71 Z742 71),(R Z4964 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1929,(R Z5702 u100 100),Z1929,Z1929⟩,⟨Z2830,Z6939,Z2830,Z2830⟩,⟨Z3859,(R (R Z7739 u28 28) u52 52),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4367,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),(R Z5427 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u44 44),Z5805,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),Z7158,(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z361 71),Z4668,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5507,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2433,(R Z6359 u24 24),Z2433,Z2433⟩,⟨Z3469,(R Z7423 u24 24),Z3469,Z3469⟩⟩,⟨⟨Z578,Z4852,Z578,Z578⟩,⟨Z1765,(R Z5654 u100 100),Z1765,Z1765⟩,⟨(R Z2634 u52 52),(R (R Z6846 u28 28) u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3719,(R Z7616 u52 52),Z3719,Z3719⟩⟩,⟨⟨Z780,(R (R Z4993 u78 78) u100 100),Z780,Z780⟩,⟨(R (R Z1975 u110 110) u118 118),Z5724,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2863,(R Z6992 u28 28),Z2863,Z2863⟩,⟨Z3881,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z141,(R Z4415 u93 93),Z141,Z141⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z5455,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2228,Z5826,Z2228,Z2228⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z7223 u44 44) u108 108),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4737 u78 78) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1579,(R Z5536 u93 93),Z1579,Z1579⟩,⟨Z2456,(R (R (R Z6553 u28 28) u44 44) u108 108),Z2456,Z2456⟩,⟨Z3533,(R (R Z7457 u44 44) u108 108),Z3533,Z3533⟩⟩,⟨⟨Z621,Z4876,Z621,Z621⟩,⟨Z1817,(R Z5670 u100 100),Z1817,Z1817⟩,⟨(R Z2663 u123 123),Z6888,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3776,(R (R (R Z7683 u44 44) u52 52) u108 108),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z851 65),(R Z5009 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2019 71),Z5742,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R Z7031 u44 44) u108 108),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩,⟨(R Z4004 u100 100),(R Z7806 u52 52),(R Z4004 u100 100),(R Z4004 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4504 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z5473,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2321,Z5848,Z2321,Z2321⟩,⟨Z3351,Z7295,Z3351,Z3351⟩⟩,⟨⟨Z470,Z4803,Z470,Z470⟩,⟨(R u65 Z1689 65),(R Z5555 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),(R Z6754 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,(R (R Z7512 u24 24) u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z676 u30 30),Z4897,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1899,(R Z5686 u100 100),Z1899,Z1899⟩,⟨(R Z2741 u54 54),Z6918,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3823,(R Z7705 u24 24),Z3823,Z3823⟩⟩,⟨⟨Z928,(R Z5030 u78 78),Z928,Z928⟩,⟨Z2055,Z5765,Z2055,Z2055⟩,⟨(R u57 Z2941 57),Z7068,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4061 u78 78),(R (R (R Z7849 u44 44) u52 52) u108 108),(R Z4061 u78 78),(R Z4061 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39903 ok39903)
