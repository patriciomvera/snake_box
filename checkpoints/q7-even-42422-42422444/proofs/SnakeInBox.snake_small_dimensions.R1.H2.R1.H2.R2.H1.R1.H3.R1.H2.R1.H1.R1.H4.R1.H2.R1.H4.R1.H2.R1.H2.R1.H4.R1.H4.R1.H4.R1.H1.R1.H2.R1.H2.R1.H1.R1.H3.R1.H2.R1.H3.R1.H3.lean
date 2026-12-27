import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s38594 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 8855464068462118993960) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 999913474338046032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584145509) (lf 7453232293481722200100) (lf 7584145509) (lf 7584145509))) (node (node (lf 3288473613) (lf 1035911484024225803) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 8855392017465150701620) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 8781559980984648679432) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762366017710) (lf 7969930285327948841008) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 48929945346057) (lf 8412535036313332006936) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228309015) (lf 963872582892437562) (lf 4228309015) (lf 4228309015)) (node (lf 66526963769431) (lf 7305586274501646270484) (lf 66526963769431) (lf 66526963769431)) (lf 1007675)) (node (node (lf 6375596059) (lf 8043735265026314502172) (lf 6375596059) (lf 6375596059)) (node (lf 139650796044462) (lf 1080983765390327898) (lf 139650796044462) (lf 139650796044462)) (node (lf 140202699579599) (lf 7674755344256643710998) (lf 140202699579599) (lf 140202699579599)) (lf 3211553))) (node (node (node (lf 882795696851353736) (lf 3440993) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 3288670217) (lf 8412634126500250615852) (lf 3288670217) (lf 3288670217)) (node (lf 44535388872717) (lf 5903633718300100444168) (lf 44535388872717) (lf 44535388872717)) (node (lf 925737) (lf 7969903257133114802212) (lf 925737) (lf 925737))) (node (node (lf 14027202705) (lf 1035944469373550603) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 8634085131775761973300) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 7674512144379207122956) (lf 14698602707) (lf 14698602707)) (node (lf 16174940336) (lf 7969930293024530235454) (lf 16174940336) (lf 16174940336))) (node (node (lf 119307280490633) (lf 8265096191712208519192) (lf 119307280490633) (lf 119307280490633)) (node (lf 450613) (lf 963882478497087564) (lf 450613) (lf 450613)) (node (lf 119311441764505) (lf 7969714097152671875092) (lf 119311441764505) (lf 119311441764505)) (lf 1148553160883421374)) (node (node (lf 6509830161) (lf 7527046293573482151976) (lf 6509830161) (lf 6509830161)) (node (lf 6778560579) (lf 1144039658134372452) (lf 6778560579) (lf 6778560579)) (node (lf 123710025179297) (lf 6494019610548032061466) (lf 123710025179297) (lf 123710025179297)) (lf 3309867))) (node (node (node (lf 1155085) (lf 3244399) (lf 1155085) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 6863008549512073887796) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465223) (lf 6493992579054663139336) (lf 5436465223) (lf 5436465223)) (node (lf 1071985919098699946) (lf 7969903258232626429990) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10182981046451145187346) (lf 6641530511643681980440) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 132503030833321) (lf 8043618185729653817398) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232775721043) (lf 7010483400919983849484) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023635) (lf 8781650096957661364312) (lf 2023635) (lf 2023635))) (node (node (lf 85231410240267290920763402) (lf 8855446045267516456984) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104751532957909018) (lf 9371909876321398472788) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245066955) (lf 7453367392674450538516) (lf 122610245066955) (lf 122610245066955)) (lf 3195149)) (node (node (lf 6644129827) (lf 9371756729744811786280) (lf 6644129827) (lf 6644129827)) (node (lf 56630687948871) (lf 909804098395127820) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772475619) (lf 7969930273233320935450) (lf 15772475619) (lf 15772475619)) (lf 3506491))) (node (node (node (lf 139275) (lf 3187075) (lf 139275) (lf 139275)) (node (lf 1351106279510458404) (lf 8486340042399976734772) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972615) (lf 7674701293364533772296) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735787) (lf 8191264189316566958122) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84023517546408279848181766) (lf 756688308335345688) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550840499) (lf 9371927874227233570870) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415255) (lf 7674701295563557027852) (lf 135804250415255) (lf 135804250415255)) (lf 8523800663)) (node (node (lf 1279039888305635348) (lf 774704905868115996) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564735) (lf 981902374564741206) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 7453205264187376533526) (lf 69825498701855) (lf 69825498701855)) (lf 3227927)) (node (node (lf 1026919682631073957) (lf 7896161319033439420456) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5973270537) (lf 909823889604427824) (lf 5973270537) (lf 5973270537)) (node (lf 7986798631) (lf 7305793446681575456800) (lf 7986798631) (lf 7986798631)) (lf 3375437)))) (node (node (node (node (lf 548883) (lf 3440987) (lf 548883) (lf 548883)) (node (lf 3288670247) (lf 8855473075661373751336) (lf 3288670247) (lf 3288670247)) (node (lf 129206509478091) (lf 5682227753418909384712) (lf 129206509478091) (lf 129206509478091)) (node (lf 925799) (lf 7010555471708161441828) (lf 925799) (lf 925799))) (node (node (lf 5435957257) (lf 1035920280117379083) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 8265105214304626065460) (lf 7449468971) (lf 7449468971)) (node (lf 8855446076609906966672) (lf 8781623031379431981064) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9372022478413690945710) (lf 7674728344649111994430) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5972893717) (lf 819738703118647320) (lf 5972893717) (lf 5972893717)) (node (lf 34638307581975) (lf 1008908579166224442) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 6051225691885624573972) (lf 66526426882073) (lf 66526426882073)) (lf 69826438225983)) (node (node (lf 1318945) (lf 963856090218020892) (lf 1318945) (lf 1318945)) (node (lf 516129) (lf 9371972933313251541088) (lf 516129) (lf 516129)) (node (lf 1144037465621446862) (lf 6051252716781923729434) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3227941))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (node (lf 97318121808009) (lf 8412670155297269645356) (lf 97318121808009) (lf 97318121808009)) (node (lf 1495239061920104460) (lf 7969669054559328321544) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13355992209000575549514) (lf 8191327236412815376420) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1812127763) (lf 123153356161031) (lf 1812127763) (lf 1812127763)) (node (lf 7583703087) (lf 8634103146174271488052) (lf 7583703087) (lf 7583703087)) (node (lf 48933972254741) (lf 5682272791614206427148) (lf 48933972254741) (lf 48933972254741)) (node (lf 958515) (lf 7674737355146901635140) (lf 958515) (lf 958515))) (node (node (lf 972865490711134356) (lf 9371900836136794882072) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 991287) (lf 8486529206778466173004) (lf 991287) (lf 991287)) (node (lf 1008925627905638552) (lf 7453232284685629177876) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3227907)) (node (node (lf 123705863938193) (lf 6715425583125804515368) (lf 123705863938193) (lf 123705863938193)) (node (lf 6778626117) (lf 1080992561483350122) (lf 6778626117) (lf 6778626117)) (node (lf 123709958062240) (lf 7969786158045244817434) (lf 123709958062240) (lf 123709958062240)) (lf 3522861))) (node (node (node (lf 42334217805837) (lf 3342703) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167038635) (lf 8043600170231632674868) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989323) (lf 7453232278088559411208) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574823) (lf 7969786166841337839658) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108525703317) (lf 8412417942723020161048) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080961229026328744) (lf 8412634131997808754742) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232641372183) (lf 7969714092754625363980) (lf 52232641372183) (lf 52232641372183)) (lf 1728691)) (node (node (lf 85232590957989897410068490) (lf 8855464059666025971736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325083) (lf 1008922872817385556) (lf 12819325083) (lf 12819325083)) (node (lf 122060489244874) (lf 7674755343157132083220) (lf 122060489244874) (lf 122060489244874)) (lf 3162383)) (node (node (lf 55528894341157) (lf 8043600163634562908200) (lf 55528894341157) (lf 55528894341157)) (node (lf 15436726471) (lf 720660610626617370) (lf 15436726471) (lf 15436726471)) (node (lf 6778806309) (lf 7453223284083444187168) (lf 6778806309) (lf 6778806309)) (lf 3277119))) (node (node (node (lf 253963) (lf 3416479) (lf 253963) (lf 253963)) (node (lf 97318390292645) (lf 8265060178308352278580) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412365) (lf 7305793433487435923464) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192058063) (lf 7453340386469849055280) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14362542231) (lf 6862999526919656341528) (lf 14362542231) (lf 14362542231)) (node (lf 3557187621) (lf 8634103147273783115830) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061571270) (lf 7453376395475658784780) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986667575)) (node (node (lf 10805813403) (lf 8043591149838238384156) (lf 10805813403) (lf 10805813403)) (node (lf 8523341879) (lf 9371972927815693402198) (lf 8523341879) (lf 8523341879)) (node (lf 69825364451407) (lf 7969732112650693017622) (lf 69825364451407) (lf 69825364451407)) (lf 3162395)) (node (node (lf 88859811120685952352403462) (lf 8265105207707556298792) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436383241) (lf 891817187676307518) (lf 5436383241) (lf 5436383241)) (node (lf 131407143526599) (lf 7453376406470775062560) (lf 131407143526599) (lf 131407143526599)) (lf 3490125)))) (node (node (node (node (lf 1351817) (lf 3162463) (lf 1351817) (lf 1351817)) (node (lf 3288670245) (lf 1080956277599633448) (lf 3288670245) (lf 3288670245)) (node (lf 128656686547147) (lf 7969624018563054534664) (lf 128656686547147) (lf 128656686547147)) (node (lf 8121098341) (lf 7231979450987862016036) (lf 8121098341) (lf 8121098341))) (node (node (lf 10805715085) (lf 1035926877187244043) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 963869284357554228) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 6051198665889813790732) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 7674737351848366751806) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88520954929301) (lf 837753101628162072) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642742935) (lf 1035930176930496570) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 7453178241490100633620) (lf 8120901717) (lf 8120901717)) (lf 14093884496544365527102)) (node (node (lf 6509830175) (lf 1008892086491807772) (lf 6509830175) (lf 6509830175)) (node (lf 4765294659) (lf 1144037459111116896) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 7010483408616565243930) (lf 53332690018337) (lf 53332690018337)) (lf 3227943))) (node (node (node (lf 11342585993) (lf 3539301) (lf 11342585993) (lf 11342585993)) (node (lf 92919873962120) (lf 981879284820557868) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912724082829) (lf 7969687068957837836296) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962059) (lf 7231979452087373643814) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 29139004465171) (lf 1053968763756265483) (lf 29139004465171) (lf 29139004465171)) (node (lf 62125695672337) (lf 8634112153373526245428) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308436063486509076) (lf 6125012663782550487052) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1007715) (lf 7969930296323065118788) (lf 1007715) (lf 1007715))) (node (node (lf 1269787) (lf 963853891194765336) (lf 1269787) (lf 1269787)) (node (lf 335897) (lf 1053954471044661324) (lf 335897) (lf 335897)) (node (lf 1794139) (lf 7969759133148945661972) (lf 1794139) (lf 1794139)) (lf 3482023)) (node (node (lf 123156108116120) (lf 7896017203845363302440) (lf 123156108116120) (lf 123156108116120)) (node (lf 14295867589) (lf 909801899774525448) (lf 14295867589) (lf 14295867589)) (node (lf 1859683) (lf 8191210137324945391642) (lf 1859683) (lf 1859683)) (lf 3506485))) (node (node (node (lf 9887797121271134789642) (lf 3359091) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1053944579064430763) (lf 8633895980591412068404) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7449862223) (lf 7305703361494888349704) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324303) (lf 7969849217236121141290) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14295474325) (lf 9371648634557661675544) (lf 14295474325) (lf 14295474325)) (node (lf 1080961228892078224) (lf 8486457137089800208438) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511432038939215052822) (lf 7453232280287582666764) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 958549)) (node (node (lf 119859250954395) (lf 1080947481506611224) (lf 119859250954395) (lf 119859250954395)) (node (lf 855786745484361882) (lf 1026937271326900308) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 8781623037976501747732) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293455)) (node (node (lf 11611218085) (lf 819747499211669544) (lf 11611218085) (lf 11611218085)) (node (lf 5436399685) (lf 972865488294707232) (lf 5436399685) (lf 5436399685)) (node (lf 15369781444) (lf 7453250305681208459296) (lf 15369781444) (lf 15369781444)) (lf 3408193))) (node (node (node (lf 81605370723245044590002182) (lf 3539325) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686309) (lf 918833288083767348) (lf 11879686309) (lf 11879686309)) (node (lf 7584096337) (lf 8191237149027105013768) (lf 7584096337) (lf 7584096337)) (node (lf 140203773485287) (lf 7674728336952530599984) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1253401) (lf 8264952076524132401176) (lf 1253401) (lf 1253401)) (node (lf 12148170917) (lf 1035927977907241014) (lf 12148170917) (lf 12148170917)) (node (lf 9076798002144061472918) (lf 7969903243938975268876) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577781975)) (node (node (lf 10805813389) (lf 810733702887145500) (lf 10805813389) (lf 10805813389)) (node (lf 69823216705567) (lf 1144031961552978006) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025195735) (lf 7453277321781414592534) (lf 123710025195735) (lf 123710025195735)) (lf 3293467)) (node (node (lf 127005875364007) (lf 8412697174696010661928) (lf 127005875364007) (lf 127005875364007)) (node (lf 729169) (lf 999903578733396030) (lf 729169) (lf 729169)) (node (lf 131407143297191) (lf 7674755349754201849888) (lf 131407143297191) (lf 131407143297191)) (lf 3375445)))) (node (node (node (node (lf 1613965) (lf 3318163) (lf 1613965) (lf 1613965)) (node (lf 335909) (lf 810742498980167724) (lf 335909) (lf 335909)) (node (lf 1679437) (lf 7010429355525432049672) (lf 1679437) (lf 1679437)) (node (lf 8120999977) (lf 7453376408669798318116) (lf 8120999977) (lf 8120999977))) (node (node (lf 11879456905) (lf 100063611633671) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 981883682867068980) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 7010429357724455305228) (lf 6107586627) (lf 6107586627)) (node (lf 16175186128) (lf 7674755366246876266558) (lf 16175186128) (lf 16175186128))) (node (node (lf 119307817394327) (lf 8855355973274968883224) (lf 119307817394327) (lf 119307817394327)) (node (lf 1107989974220161190) (lf 1080966173204283450) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288921) (lf 6272613642368306118676) (lf 6510288921) (lf 6510288921)) (lf 140204243271902)) (node (node (lf 6509830173) (lf 1035913684256079900) (lf 6509830173) (lf 6509830173)) (node (lf 6644359235) (lf 8855491123045232099428) (lf 6644359235) (lf 6644359235)) (node (lf 1585320401457315872) (lf 7453223280784909303834) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162411))) (node (node (node (lf 106507) (lf 3457387) (lf 106507) (lf 106507)) (node (lf 32438747504683) (lf 1035922480349102124) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713499443340) (lf 7453205256490795139080) (lf 112713499443340) (lf 112713499443340)) (node (lf 130857656139978) (lf 7453367402570055188518) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 46731190542357) (lf 1144040757645852683) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524526761) (lf 1053941276905127988) (lf 97318524526761) (lf 97318524526761)) (node (lf 972894631594852500) (lf 7969687071156861091852) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 811059) (lf 8191327255104513048646) (lf 811059) (lf 811059))) (node (node (lf 50031738724379) (lf 981868289704280088) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 8412679184486756958292) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002650) (lf 7453340371076686266388) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227913)) (node (node (lf 2885984291) (lf 8486313014205142695976) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 738667312957390860) (lf 1630279) (lf 1630279)) (node (lf 6913024067) (lf 7674755346455666966554) (lf 6913024067) (lf 6913024067)) (lf 3359035))) (node (node (node (lf 112711552868493) (lf 3506547) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 7822257255745224917044) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 8191147077034557440008) (lf 16040730831) (lf 16040730831)) (node (lf 110621361578709332567638062) (lf 7453376411968333201450) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1237015) (lf 7895963151853741735960) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 963870383869182006) (lf 3557187619) (lf 3557187619)) (node (lf 122610110881991) (lf 7453277316283856453644) (lf 122610110881991) (lf 122610110881991)) (lf 8121147495)) (node (node (lf 18143888236565) (lf 8264898035527627112476) (lf 18143888236565) (lf 18143888236565)) (node (lf 1482925) (lf 9371999948313946046548) (lf 1482925) (lf 1482925)) (node (lf 69825498701915) (lf 7453178242589612261398) (lf 69825498701915) (lf 69825498701915)) (lf 3227925)) (node (node (lf 15369314469) (lf 837761897721184296) (lf 15369314469) (lf 15369314469)) (node (lf 5973352519) (lf 855777395541000234) (lf 5973352519) (lf 5973352519)) (node (lf 1892455) (lf 7231979448788838760480) (lf 1892455) (lf 1892455)) (lf 3342663))) (node (node (node (lf 13825851536) (lf 3441023) (lf 13825851536) (lf 13825851536)) (node (lf 792728653582860428) (lf 8265096207105371308084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353743) (lf 8191246156226359771144) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485231) (lf 7674755358550294872112) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 18143619768329) (lf 810731503863889944) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 1144014369366933558) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 8191327223218675843084) (lf 5973401685) (lf 5973401685)) (lf 991321)) (node (node (lf 4228128799) (lf 7822257242551085383708) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866543) (lf 1026940569861783642) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862871) (lf 7969849206241004863510) (lf 140202833862871) (lf 140202833862871)) (lf 3473693)) (node (node (lf 126456052433063) (lf 8486511172588747358248) (lf 126456052433063) (lf 126456052433063)) (node (lf 1663051) (lf 972886379418288198) (lf 1663051) (lf 1663051)) (node (lf 1071983720075411622) (lf 7969930276531855818784) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490133))))) (node (node (node (node (node (lf 286731) (lf 3490135) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 1026913082071089192) (lf 2751782949) (lf 2751782949)) (node (lf 99740291233317385855918090) (lf 1071971068376105040) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121016421) (lf 7305676355290286866468) (lf 8121016421) (lf 8121016421))) (node (node (lf 5435957261) (lf 1035913683047514123) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 954862085102796852) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670284) (lf 7969930263337716285448) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8855513644349823500462) (lf 8191327243009885143088) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5972893719) (lf 8486322012608304431128) (lf 5972893719) (lf 5972893719)) (node (lf 7986470967) (lf 8634058113476532584506) (lf 7986470967) (lf 7986470967)) (node (lf 53332287348761) (lf 7453160227091591118868) (lf 53332287348761) (lf 53332287348761)) (lf 25502367860)) (node (node (lf 4228112407) (lf 8486457122796149047324) (lf 4228112407) (lf 4228112407)) (node (lf 139650796011694) (lf 1144034160576233562) (lf 139650796011694) (lf 139650796011694)) (node (lf 1008928926708973774) (lf 7969903249436533407766) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3277089))) (node (node (node (lf 73735) (lf 3490145) (lf 73735) (lf 73735)) (node (lf 335881) (lf 8486421102795223040044) (lf 335881) (lf 335881)) (node (lf 1495239061920104516) (lf 7010438362724686807048) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 991273) (lf 8191264186018032074788) (lf 991273) (lf 991273))) (node (node (lf 7674638256168252833928) (lf 1035945568885194763) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040583343) (lf 1008905280631341108) (lf 16040583343) (lf 16040583343)) (node (lf 119861130461395) (lf 7969660049559096819724) (lf 119861130461395) (lf 119861130461395)) (node (lf 974965) (lf 8191291221909447508030) (lf 974965) (lf 974965))) (node (node (lf 119307817394313) (lf 8486457120597125791768) (lf 119307817394313) (lf 119307817394313)) (node (lf 8120623157) (lf 981896877006602316) (lf 8120623157) (lf 8120623157)) (node (lf 123709622509721) (lf 7453223277486374420500) (lf 123709622509721) (lf 123709622509721)) (lf 3162371)) (node (node (lf 87046200935750735069642768) (lf 8412490009113151242280) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 46734412128323) (lf 1053968764695822438) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025113761) (lf 7453250302382673575962) (lf 123710025113761) (lf 123710025113761)) (lf 3326251))) (node (node (node (lf 24740957921293) (lf 3260783) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884532266470469812234) (lf 7527091336166825705524) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6376005711) (lf 7231862342004387381256) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 8191264187117543702566) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645284720658) (lf 6715317487938654404632) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 132503030833297) (lf 8412553067204515938358) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 7305631306099873546252) (lf 52232775721031) (lf 52232775721031)) (lf 2023603)) (node (node (lf 85232590831888008332066826) (lf 1008889887468552216) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104751532957843482) (lf 981901275053113428) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610245066907) (lf 7969876226739257507860) (lf 122610245066907) (lf 122610245066907)) (lf 3244301)) (node (node (lf 1351717) (lf 6863008542915004121128) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 909804098797781004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128658297356515) (lf 8191327230915257237530) (lf 128658297356515) (lf 128658297356515)) (lf 3522875))) (node (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (node (lf 1351106279510458380) (lf 837768494790950964) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714439) (lf 7969849198544423469064) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090831) (lf 8781559999676346351658) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84023517546408279781031942) (lf 8633850929201975492632) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550856883) (lf 8412724203990356328502) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 7969849200743446724620) (lf 122609976631495) (lf 122609976631495)) (lf 8523800631)) (node (node (lf 1279039888305635340) (lf 6715425576528734748700) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4228341815) (lf 1008923972329013334) (lf 4228341815) (lf 4228341815)) (node (lf 52232909938767) (lf 7969714098252183502870) (lf 52232909938767) (lf 52232909938767)) (lf 3277079)) (node (node (lf 88858040197222780681601030) (lf 8265096200508301541416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 581641) (lf 936845487368699952) (lf 581641) (lf 581641)) (node (lf 6912794663) (lf 7453367399271520305184) (lf 6912794663) (lf 6912794663)) (lf 3391821)))) (node (node (node (node (lf 9518817198302440800262) (lf 3473755) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 2751782921) (lf 1035920281325846568) (lf 2751782921) (lf 2751782921)) (node (lf 129207314784459) (lf 5903588682303826657288) (lf 129207314784459) (lf 129207314784459)) (node (lf 991335) (lf 7231916400593078714404) (lf 991335) (lf 991335))) (node (node (lf 3288604689) (lf 92367030124555) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 8412679166894570913844) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670224) (lf 5534689831825006821388) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1974385) (lf 7969876249829001691198) (lf 1974385) (lf 1974385))) (node (node (lf 2214797321) (lf 9371765728147973521432) (lf 2214797321) (lf 2214797321)) (node (lf 105015642841255) (lf 8634103149472806371386) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 6125012668180596998164) (lf 6510288981) (lf 6510288981)) (lf 14093884496544902529118)) (node (node (lf 18144022470681) (lf 981870488727535644) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228259873) (lf 1035951067651424352) (lf 4228259873) (lf 4228259873)) (node (lf 1144036915530088654) (lf 6125039693076896153626) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (node (lf 792726454291169416) (lf 954857687056285740) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1495237412451287052) (lf 5903651732698609958920) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13355992209000575549482) (lf 8781623046772594769956) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 5570256915) (lf 1035953265466703883) (lf 5570256915) (lf 5570256915)) (node (lf 3288703017) (lf 8855464075059188760628) (lf 3288703017) (lf 3288703017)) (node (lf 12544308436063486623812) (lf 7453160222693544607756) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974947) (lf 7969885260326791331908) (lf 974947) (lf 974947))) (node (node (lf 972861642219094152) (lf 8043744270026546003992) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 434217) (lf 8855464088253328293964) (lf 434217) (lf 434217)) (node (lf 119311374647448) (lf 7969741118750436147220) (lf 119311374647448) (lf 119311374647448)) (lf 3293443)) (node (node (lf 123705863905425) (lf 6862999535715749363752) (lf 123705863905425) (lf 123705863905425)) (node (lf 6778691653) (lf 1144042956669255786) (lf 6778691653) (lf 6778691653)) (node (lf 123709957996704) (lf 7231979445490303877146) (lf 123709957996704) (lf 123709957996704)) (lf 3178801))) (node (node (node (lf 9887652997286160605194) (lf 3408241) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 129205167055019) (lf 8264961099116549947444) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731147) (lf 8191102041038283653128) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574799) (lf 7231979454286396899370) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12147957909) (lf 8486204919017992585240) (lf 12147957909) (lf 12147957909)) (node (lf 8855234388183685070992) (lf 918834387595395126) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215151174) (lf 7010501415318493364236) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 135255098540210)) (node (node (lf 120409073885339) (lf 1026904285978066968) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550758555) (lf 9371954912317672259668) (lf 12550758555) (lf 12550758555)) (node (lf 122060489244826) (lf 7969903248337021779988) (lf 122060489244826) (lf 122060489244826)) (lf 3211535)) (node (node (lf 10773132750418941878306) (lf 8412535045109425029160) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 15436792007) (lf 792721503199559712) (lf 15436792007) (lf 15436792007)) (node (lf 6778560549) (lf 7969732118148251156512) (lf 6778560549) (lf 6778560549)) (lf 3309887))) (node (node (node (lf 385055) (lf 3441021) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 8412634130898297126964) (lf 11879686315) (lf 11879686315)) (node (lf 6510223437) (lf 7453367386077380771848) (lf 6510223437) (lf 6510223437)) (node (lf 132507192058031) (lf 7969849220534656024624) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117659959230615) (lf 7527082313574408159256) (lf 117659959230615) (lf 117659959230615)) (node (lf 3557187605) (lf 8855464076158700388406) (lf 3557187605) (lf 3557187605)) (node (lf 8191327264458147414166) (lf 7969885229540465754124) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114783975)) (node (node (lf 10537361557) (lf 8412526031313100505116) (lf 10537361557) (lf 10537361557)) (node (lf 8523341871) (lf 1035945570093285462) (lf 8523341871) (lf 8523341871)) (node (lf 105784551419033653416149022) (lf 7453232285785140805654) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195163)) (node (node (lf 100617059377319) (lf 8412679160297501147176) (lf 100617059377319) (lf 100617059377319)) (node (lf 729157) (lf 909831586185822270) (lf 729157) (lf 729157)) (node (lf 131407143526567) (lf 7674737335355692335136) (lf 131407143526567) (lf 131407143526567)) (lf 3539277)))) (node (node (node (node (lf 1613961) (lf 3211615) (lf 1613961) (lf 1613961)) (node (lf 26940786647049) (lf 1144006672785539112) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053962173398221003) (lf 5534689829625983565832) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 925797) (lf 7453340379872779288612) (lf 925797) (lf 925797))) (node (node (lf 11879456909) (lf 98964099989511) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 9371909858729212428340) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 6124985642184786214924) (lf 6107603027) (lf 6107603027)) (node (lf 7583965233) (lf 7969885257028256448574) (lf 7583965233) (lf 7583965233))) (node (node (lf 84122774184073) (lf 9371783742546483036184) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322647) (lf 9371981919621785370682) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973385241) (lf 7969687075554907602964) (lf 5973385241) (lf 5973385241)) (lf 140204310388959)) (node (node (lf 2214830105) (lf 8486529180390187106332) (lf 2214830105) (lf 2214830105)) (node (lf 5033730115) (lf 8634112179761805312100) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 7305631313796454940698) (lf 53332689952801) (lf 53332689952801)) (lf 3260711))) (node (node (node (lf 11342651529) (lf 3359083) (lf 11342651529) (lf 11342651529)) (node (lf 96768366002312) (lf 1008900882584829996) (lf 96768366002312) (lf 96768366002312)) (node (lf 114912724033677) (lf 7010483398720960593928) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411962027) (lf 7305766428382346068006) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 46731190509587) (lf 1080990361923141643) (lf 46731190509587) (lf 46731190509587)) (node (lf 7583703081) (lf 8855473082258443518004) (lf 7583703081) (lf 7583703081)) (node (lf 119311307530437) (lf 7010456379322219577356) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007699) (lf 8781560015069509140550) (lf 1007699) (lf 1007699))) (node (node (lf 32437673631771) (lf 9371909843336049639448) (lf 32437673631771) (lf 32437673631771)) (node (lf 991273) (lf 1080976068808933452) (lf 991273) (lf 991273)) (node (lf 52232909905947) (lf 7453277320681902964756) (lf 52232909905947) (lf 52232909905947)) (lf 3383707)) (node (node (lf 123156108116112) (lf 8043591156435308150824) (lf 123156108116112) (lf 123156108116112)) (node (lf 15369609413) (lf 936823497136144392) (lf 15369609413) (lf 15369609413)) (node (lf 6913040483) (lf 7453367395972985421850) (lf 6913040483) (lf 6913040483)) (lf 3522869))) (node (node (node (lf 13758505101) (lf 3391859) (lf 13758505101) (lf 13758505101)) (node (lf 128655344107691) (lf 8855256909476329340980) (lf 128655344107691) (lf 128655344107691)) (node (lf 14027448523) (lf 7453277314084833198088) (lf 14027448523) (lf 14027448523)) (node (lf 69826438291535) (lf 8781505956480817807402) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117110136348821) (lf 6346436649659320827928) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 954863184614424630) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 7453250294686092181516) (lf 122610110882003) (lf 122610110882003)) (lf 958517)) (node (node (lf 119859250954395) (lf 1143997876692516888) (lf 119859250954395) (lf 119859250954395)) (node (lf 1532085) (lf 9371972926716181774420) (lf 1532085) (lf 1532085)) (node (lf 1826911) (lf 5903651740395191353366) (lf 1826911) (lf 1826911)) (lf 3326223)) (node (node (lf 125905692598437) (lf 9371765736944066543656) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973270597) (lf 855775196517744678) (lf 5973270597) (lf 5973270597)) (node (lf 15369781412) (lf 7969759139746015428640) (lf 15369781412) (lf 15369781412)) (lf 3522881))) (node (node (node (lf 1433745) (lf 3359103) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 9371864822732938641460) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298487312) (lf 7453376393276635529224) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 131407411994831) (lf 7453376415266868084784) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 18143619768341) (lf 8412526029114077249560) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170901) (lf 9371981917422762115126) (lf 12148170901) (lf 12148170901)) (node (lf 9076798001593970114710) (lf 8191264172823892541452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577781943)) (node (node (lf 720662262378037388) (lf 9371756723147742019612) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96114251522628260181950494) (lf 1008926171352268890) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025195727) (lf 7969786155846221561878) (lf 123710025195727) (lf 123710025195727)) (lf 3375389)) (node (node (lf 100067236446375) (lf 8486484150990983086120) (lf 100067236446375) (lf 100067236446375)) (node (lf 5973352457) (lf 1071961172771455038) (lf 5973352457) (lf 5973352457)) (node (lf 135805189808295) (lf 7969903254934091546656) (lf 135805189808295) (lf 135805189808295)) (lf 3391829)))) (node (node (node (node (lf 1351829) (lf 3342687) (lf 1351829) (lf 1351829)) (node (lf 2751766537) (lf 8412535047308448284716) (lf 2751766537) (lf 2751766537)) (node (lf 44535388921925) (lf 7453151213295266594824) (lf 44535388921925) (lf 44535388921925)) (node (lf 827433) (lf 7969885242734605287460) (lf 827433) (lf 827433))) (node (node (lf 14026940553) (lf 100063611633675) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 9371927873127721943092) (lf 12819226795) (lf 12819226795)) (node (lf 102157552558725185994768402) (lf 7231790286609372577804) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175186096) (lf 7969903271426765963326) (lf 16175186096) (lf 16175186096))) (node (node (lf 119307280507017) (lf 918817894920978456) (lf 119307280507017) (lf 119307280507017)) (node (lf 1107989974220161174) (lf 1144016568390189114) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769369) (lf 7010483405318030360596) (lf 66526963769369) (lf 66526963769369)) (lf 140204243271870)) (node (node (lf 2214797329) (lf 1053928082765594652) (lf 2214797329) (lf 2214797329)) (node (lf 97322144410151951708749891) (lf 1053967665184194660) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1585320401457250336) (lf 7969732114849716273178) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195179))) (node (node (node (lf 221195) (lf 3506539) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 1053936878858616876) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362968211596) (lf 7674566185375712411656) (lf 114362968211596) (lf 114362968211596)) (node (lf 130857656139946) (lf 7453376409769309945894) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 46732801155093) (lf 131949449314311) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849709) (lf 9371999930721760002100) (lf 132503030849709) (lf 132503030849709)) (node (lf 117112082825364) (lf 8191048000041778364428) (lf 117112082825364) (lf 117112082825364)) (node (lf 679987) (lf 8781623065464292442182) (lf 679987) (lf 679987))) (node (node (lf 32437673615379) (lf 9371927857734559154200) (lf 32437673615379) (lf 32437673615379)) (node (lf 34638576050203) (lf 8486466160781729382484) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844702937114) (lf 7674701299961603538964) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3260681)) (node (node (lf 2886000675) (lf 8633886966795087544360) (lf 2886000675) (lf 2886000675)) (node (lf 6912794691) (lf 792710508083281932) (lf 6912794691) (lf 6912794691)) (node (lf 6913024035) (lf 7969903251635556663322) (lf 6913024035) (lf 6913024035)) (lf 3391803))) (node (node (node (lf 13758603405) (lf 3539315) (lf 13758603405) (lf 13758603405)) (node (lf 26941055131661) (lf 8043618184630142189620) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 7231979435594699227144) (lf 13893198023) (lf 13893198023)) (node (lf 110621361578709332299202606) (lf 7969885246033140170794) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 47832447000599) (lf 8264898033328603856920) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187603) (lf 9371909859828724056118) (lf 3557187603) (lf 3557187603)) (node (lf 122610110881943) (lf 7969786150348663422988) (lf 122610110881943) (lf 122610110881943)) (lf 8121147479)) (node (node (lf 18143888236557) (lf 8412471988117571960860) (lf 18143888236557) (lf 18143888236557)) (node (lf 1482909) (lf 1080980466855444564) (lf 1482909) (lf 1482909)) (node (lf 53332690034719) (lf 7969687076654419230742) (lf 53332690034719) (lf 53332690034719)) (lf 3293461)) (node (node (lf 125906229502117) (lf 9371783751342576058408) (lf 125906229502117) (lf 125906229502117)) (node (lf 663623) (lf 909820591069544490) (lf 663623) (lf 663623)) (node (lf 6913024039) (lf 7453340377673756033056) (lf 6913024039) (lf 6913024039)) (lf 3195211))) (node (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 8412670159695316156468) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 7674755336560062316552) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452495) (lf 7969903263730184568880) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214797335) (lf 9371756720948718764056) (lf 2214797335) (lf 2214797335)) (node (lf 4228309043) (lf 918836586618650682) (lf 4228309043) (lf 4228309043)) (node (lf 66526426882133) (lf 8781623033578455236620) (lf 66526426882133) (lf 66526426882133)) (lf 1040507)) (node (node (lf 6375612447) (lf 8264979100320919928860) (lf 6375612447) (lf 6375612447)) (node (lf 140200551833775) (lf 1035947769116541018) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862863) (lf 8191210135125922136086) (lf 140202833862863) (lf 140202833862863)) (lf 3490077)) (node (node (lf 1384489) (lf 8634085125178692206632) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 936859781019861066) (lf 50033081294923) (lf 50033081294923)) (node (lf 1108012517094375590) (lf 8191327234213792120864) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539285))))) (node (node (node (node (node (lf 548875) (lf 3359067) (lf 548875) (lf 548875)) (node (lf 3288670247) (lf 9371972902526925963304) (lf 3288670247) (lf 3288670247)) (node (lf 99740291233317385788735498) (lf 1071978764957499486) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 843877) (lf 7453250307880231714852) (lf 843877) (lf 843877))) (node (node (lf 2214731785) (lf 85769960259591) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 9371900851529957670964) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 8191291192222633558024) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9372026984762365821102) (lf 7305793463174249873470) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 2214797333) (lf 8633895965198249279512) (lf 2214797333) (lf 2214797333)) (node (lf 3691307031) (lf 981886981401952314) (lf 3691307031) (lf 3691307031)) (node (lf 8120901719) (lf 7674521155976508391444) (lf 8120901719) (lf 8120901719)) (lf 2089087)) (node (node (lf 6375596055) (lf 8634031075386093895708) (lf 6375596055) (lf 6375596055)) (node (lf 1144019321196298414) (lf 8486529217773582450784) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1144037465621479638) (lf 8781559988681230073878) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3178789))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 97318121824421) (lf 918828890037256236) (lf 97318121824421) (lf 97318121824421)) (node (lf 12248998395249496195084) (lf 7453160220494521352200) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1925227) (lf 8781559996377811468324) (lf 1925227) (lf 1925227))) (node (node (lf 1543675923) (lf 1035947767908483083) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 9371954894725486215220) (lf 1450033) (lf 1450033)) (node (lf 48933972369477) (lf 8191020978444014092300) (lf 48933972369477) (lf 48933972369477)) (node (lf 958563) (lf 8781587032269226901566) (lf 958563) (lf 958563))) (node (node (lf 720660063086346376) (lf 8634031073187070640152) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 450601) (lf 8412724216084984234060) (lf 450601) (lf 450601)) (node (lf 123709622493337) (lf 7969732111551181389844) (lf 123709622493337) (lf 123709622493337)) (lf 3187075)) (node (node (lf 88521223381137) (lf 8486276985408123666472) (lf 88521223381137) (lf 88521223381137)) (node (lf 55531042021443) (lf 1080990362460094566) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709622460577) (lf 7969759136447480545306) (lf 123709622460577) (lf 123709622460577)) (lf 3375405))) (node (node (node (lf 42333143965709) (lf 3285391) (lf 42333143965709) (lf 42333143965709)) (node (lf 90068884532267569981440010) (lf 7822239241346715402292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 7453223270889304653832) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929895) (lf 8781559997477323096102) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10182981059645553156114) (lf 6862891440528599253016) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 132503030800529) (lf 8486340043499488362550) (lf 132503030800529) (lf 132503030800529)) (node (lf 65427317923927) (lf 7453205258689818394636) (lf 65427317923927) (lf 65427317923927)) (lf 1859795)) (node (node (lf 85232590957989897477251082) (lf 9371954879332323426328) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11585104749883086422042) (lf 8412724220483030745172) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245001371) (lf 7453376399873705295892) (lf 122610245001371) (lf 122610245001371)) (lf 3260685)) (node (node (lf 55528357437477) (lf 7822239234749645635624) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023109831) (lf 936825696159399948) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 8781623041275036631066) (lf 1876069) (lf 1876069)) (lf 3211583))) (node (node (node (lf 385041) (lf 3375485) (lf 385041) (lf 385041)) (node (lf 1351104630041640972) (lf 9371783757939645825076) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040845519) (lf 8191210127429340741640) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090799) (lf 8191327239711350259754) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782161559) (lf 774702706844860440) (lf 118209782161559) (lf 118209782161559)) (node (lf 102266796671155) (lf 1008906380142968886) (lf 102266796671155) (lf 102266796671155)) (node (lf 122609976631447) (lf 8191210129628363997196) (lf 122609976631447) (lf 122609976631447)) (lf 7986798679)) (node (node (lf 1279038238836817932) (lf 6862999529118679597084) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228341791) (lf 8486529212276024311894) (lf 4228341791) (lf 4228341791)) (node (lf 69825364451415) (lf 7231862349700968775702) (lf 69825364451415) (lf 69825364451415)) (lf 3293463)) (node (node (lf 88859811084653856798556166) (lf 8486457129393218813992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352517) (lf 936845487771353136) (lf 5973352517) (lf 5973352517)) (node (lf 61029808365607) (lf 7674728328156437577760) (lf 61029808365607) (lf 61029808365607)) (lf 3440973)))) (node (node (node (node (lf 1155209) (lf 3490139) (lf 1155209) (lf 1155209)) (node (lf 335911) (lf 9371981909726180720680) (lf 335911) (lf 335911)) (node (lf 129207314800843) (lf 7453115184498247565320) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121016361) (lf 7453277329477995986980) (lf 8121016361) (lf 8121016361))) (node (node (lf 5436088337) (lf 1035922479140667403) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 8486466143189543338036) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069898653840) (lf 5682263784414951669772) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7584211025) (lf 8781532989073698357310) (lf 7584211025) (lf 7584211025))) (node (node (lf 5972959257) (lf 7822257240352062128152) (lf 5972959257) (lf 5972959257)) (node (lf 105015642841239) (lf 1026922977675739194) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769429) (lf 7010456383720266088468) (lf 66526963769429) (lf 66526963769429)) (lf 14093884496544902529086)) (node (node (lf 2214846493) (lf 8412724189696705167388) (lf 2214846493) (lf 2214846493)) (node (lf 401441) (lf 1053965466160939104) (lf 401441) (lf 401441)) (node (lf 1843297) (lf 6272613645666841002010) (lf 1843297) (lf 1843297)) (lf 3162407))) (node (node (node (lf 1677860873) (lf 3457381) (lf 1677860873) (lf 1677860873)) (node (lf 96768366002340) (lf 9371900847131911159852) (lf 96768366002340) (lf 96768366002340)) (node (lf 1495239061920055308) (lf 6493947543058389352456) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13355992209000575352874) (lf 7453250308979743342630) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1220629) (lf 125352379449351) (lf 1220629) (lf 1220629)) (node (lf 3288702993) (lf 1026919679140855860) (lf 3288702993) (lf 3288702993)) (node (lf 12544308436063486623764) (lf 7969669056758351577100) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974931) (lf 8781541999571487998020) (lf 974931) (lf 974931))) (node (node (lf 972865490711134344) (lf 8265105198911463276568) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 434201) (lf 1026932873280389196) (lf 434201) (lf 434201)) (node (lf 123159866687640) (lf 7305676346494193844244) (lf 123159866687640) (lf 123159866687640)) (lf 3318163)) (node (node (lf 88521156264080) (lf 7527082322370501181480) (lf 88521156264080) (lf 88521156264080)) (node (lf 55531042086981) (lf 1144046255204139120) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976446263456) (lf 7453340374375221149722) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211569))) (node (node (node (lf 9887797112474236461066) (lf 3457393) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 102266259734699) (lf 8412535051706494795828) (lf 102266259734699) (lf 102266259734699)) (node (lf 6375989319) (lf 7453250292487068925960) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574767) (lf 7453340383171314171946) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295441557) (lf 8633778871607937433624) (lf 14295441557) (lf 14295441557)) (node (lf 1080961229026328720) (lf 8265096208204882935862) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038939215151126) (lf 7453223273088327909388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 991349)) (node (node (lf 12483526811) (lf 1035911485232824344) (lf 12483526811) (lf 12483526811)) (node (lf 105015911276699) (lf 8486529211176512684116) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060489179290) (lf 7969930269934786052116) (lf 122060489179290) (lf 122060489179290)) (lf 3244303)) (node (node (lf 10773348923201055662114) (lf 8486322021404397453352) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 126458200178887) (lf 792721503602212896) (lf 126458200178887) (lf 126458200178887)) (node (lf 13134604253569890156580) (lf 7453232291282698944544) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3350935))) (node (node (node (lf 647199) (lf 3473789) (lf 647199) (lf 647199)) (node (lf 11611234469) (lf 8486421107193269551156) (lf 11611234469) (lf 11611234469)) (node (lf 7583965261) (lf 7674728314962298044424) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735759) (lf 7305793455477668479024) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117659959230615) (lf 7822230218754297856024) (lf 117659959230615) (lf 117659959230615)) (node (lf 3557072917) (lf 1026920778652483638) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571222) (lf 8191246158425383026700) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114783959)) (node (node (lf 88521223348365) (lf 8486313007608072929308) (lf 88521223348365) (lf 88521223348365)) (node (lf 8523341855) (lf 1053959968602800214) (lf 8523341855) (lf 8523341855)) (node (lf 105785658228184424395685918) (lf 7453250300183650320406) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244315)) (node (node (lf 127005338443943) (lf 8486466136592473571368) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973254153) (lf 909831586588475454) (lf 5973254153) (lf 5973254153)) (node (lf 127008828350631) (lf 7969885240535582031904) (lf 127008828350631) (lf 127008828350631)) (lf 3342673)))) (node (node (node (node (lf 1220749) (lf 3244383) (lf 1220749) (lf 1220749)) (node (lf 3288670245) (lf 8264952087519248678956) (lf 3288670245) (lf 3288670245)) (node (lf 128657491853515) (lf 5682263782215928414216) (lf 128657491853515) (lf 128657491853515)) (node (lf 7584129065) (lf 7969849213937586257956) (lf 7584129065) (lf 7584129065))) (node (node (lf 14026940557) (lf 98964099989515) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 8412697181293080428596) (lf 12819243183) (lf 12819243183)) (node (lf 5704933443) (lf 6272559594774731063308) (lf 5704933443) (lf 5704933443)) (node (lf 1657386792661942320) (lf 8191246185913173721150) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 119307280507029) (lf 7822338305145354944536) (lf 119307280507029) (lf 119307280507029)) (node (lf 135801968320663) (lf 1053944575440011322) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865689) (lf 6051252713483388846100) (lf 66526426865689) (lf 66526426865689)) (lf 140204310257855)) (node (node (lf 53328528777241) (lf 1026906485001322524) (lf 53328528777241) (lf 53328528777241)) (node (lf 5570601027) (lf 8855473108646722584676) (lf 5570601027) (lf 5570601027)) (node (lf 53332287299617) (lf 7453205266386399789082) (lf 53332287299617) (lf 53332287299617)) (lf 3309863))) (node (node (node (lf 92919001391241) (lf 3391851) (lf 92919001391241) (lf 92919001391241)) (node (lf 96768365985928) (lf 8486529189186280128556) (lf 96768365985928) (lf 96768365985928)) (node (lf 114362968260804) (lf 7231844327605877866504) (lf 114362968260804) (lf 114362968260804)) (node (lf 131407411765419) (lf 7453340380972290916390) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46732801122323) (lf 126451891093511) (lf 46732801122323) (lf 46732801122323)) (node (lf 7583703057) (lf 1035926878395613236) (lf 7583703057) (lf 7583703057)) (node (lf 118761551708356) (lf 7305604284502109274124) (lf 118761551708356) (lf 118761551708356)) (node (lf 1007667) (lf 7969930297422576746566) (lf 1007667) (lf 1007667))) (node (node (lf 50029859676187) (lf 8265123213309972791320) (lf 50029859676187) (lf 50029859676187)) (node (lf 991257) (lf 1144026463994839116) (lf 991257) (lf 991257)) (node (lf 52232909840411) (lf 7969786154746709934100) (lf 52232909840411) (lf 52232909840411)) (lf 3178761)) (node (node (lf 123156108083344) (lf 8264952085320225423400) (lf 123156108083344) (lf 123156108083344)) (node (lf 15369674949) (lf 720652914045222924) (lf 15369674949) (lf 15369674949)) (node (lf 7181475939) (lf 7453376403172240179226) (lf 7181475939) (lf 7181475939)) (lf 3277113))) (node (node (node (lf 95118293082253) (lf 3424627) (lf 95118293082253) (lf 95118293082253)) (node (lf 128655344124075) (lf 819754096281436212) (lf 128655344124075) (lf 128655344124075)) (node (lf 14027448519) (lf 7674638242969750470664) (lf 14027448519) (lf 14027448519)) (node (lf 110621361578709332567834670) (lf 7453367404769078444074) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14295670933) (lf 6641584554839210524696) (lf 14295670933) (lf 14295670933)) (node (lf 3691421747) (lf 8412679167994082541622) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 7969759128750899150860) (lf 119311441748167) (lf 119311441748167)) (lf 2023543)) (node (node (lf 14631256219) (lf 6641584557038233780252) (lf 14631256219) (lf 14631256219)) (node (lf 1532077) (lf 1035944470581657684) (lf 1532077) (lf 1532077)) (node (lf 53332690034775) (lf 6493947550754970746902) (lf 53332690034775) (lf 53332690034775)) (lf 3178773)) (node (node (lf 12148088997) (lf 8412553059507934543912) (lf 12148088997) (lf 12148088997)) (node (lf 581701) (lf 909818392046288934) (lf 581701) (lf 581701)) (node (lf 125909249589412) (lf 7453277327278972731424) (lf 125909249589412) (lf 125909249589412)) (lf 3547567))) (node (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (node (lf 11879686285) (lf 7896161325630509187124) (lf 11879686285) (lf 11879686285)) (node (lf 123709085573325) (lf 7674737322161552801800) (lf 123709085573325) (lf 123709085573325)) (node (lf 131407411994799) (lf 7674737344151785357360) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 13745439023113) (lf 8486313005409049673752) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148056213) (lf 1053942376416755766) (lf 12148056213) (lf 12148056213)) (node (lf 1777753) (lf 8781559983183671934988) (lf 1777753) (lf 1777753)) (lf 16577650871)) (node (node (lf 2214846491) (lf 8412535038512355262492) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309487) (lf 8486529214475047567450) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202833862875) (lf 7231979443291280621590) (lf 140202833862875) (lf 140202833862875)) (lf 3391773)) (node (node (lf 126455515512999) (lf 981877085797302312) (lf 126455515512999) (lf 126455515512999)) (node (lf 663561) (lf 891820486613844036) (lf 663561) (lf 663561)) (node (lf 1108016365720846534) (lf 8191264183819008819232) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424597)))) (node (node (node (node (lf 1613973) (lf 3375457) (lf 1613973) (lf 1613973)) (node (lf 3288670217) (lf 819749698234925100) (lf 3288670217) (lf 3288670217)) (node (lf 44535388921869) (lf 7674512142180183867400) (lf 44535388921869) (lf 44535388921869)) (node (lf 991345) (lf 8781541981979301953572) (lf 991345) (lf 991345))) (node (node (lf 11879587985) (lf 1035930175722176523) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 8412724202890844700724) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 7305577262904345001996) (lf 14430150867) (lf 14430150867)) (node (lf 132507124760752) (lf 8191264200311683235902) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 88520954912905) (lf 7896161310237346398232) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107986125593821334) (lf 8486457149184428113996) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901657) (lf 7305631310497920057364) (lf 8120901657) (lf 8120901657)) (lf 140204243140798)) (node (node (lf 53328528744465) (lf 1080949680529866780) (lf 53328528744465) (lf 53328528744465)) (node (lf 1613893) (lf 9371999957110039068772) (lf 1613893) (lf 1613893)) (node (lf 1585320401054597152) (lf 7453232287984164061210) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3244331))) (node (node (node (lf 352267) (lf 3539307) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 1080958476622889004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 7969714090555602108424) (lf 1695823) (lf 1695823)) (node (lf 130857655943338) (lf 7969885243834116915238) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 46732801187861) (lf 131949449314315) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849705) (lf 1080962874669400116) (lf 132503030849705) (lf 132503030849705)) (node (lf 118761551593620) (lf 6051252709085342334988) (lf 118761551593620) (lf 118761551593620)) (node (lf 111830139851395718072385586) (lf 8191327257303536304202) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738740763) (lf 8412724187497681911832) (lf 50031738740763) (lf 50031738740763)) (node (lf 32439015923739) (lf 8634040113371674230868) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696388194831515674) (lf 7969849205141493235732) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293449)) (node (node (lf 3422871587) (lf 8855247895680004816936) (lf 3422871587) (lf 3422871587)) (node (lf 6912925767) (lf 792710508485935116) (lf 6912925767) (lf 6912925767)) (node (lf 15504023779) (lf 8191264180520473935898) (lf 15504023779) (lf 15504023779)) (lf 3440955))) (node (node (node (lf 13758734477) (lf 3252619) (lf 13758734477) (lf 13758734477)) (node (lf 24741897609229) (lf 8264979113515059462196) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 7305766411889671651336) (lf 14966972619) (lf 14966972619)) (node (lf 110621361574202983892762670) (lf 7674755355251759988778) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 84022336846697872777953286) (lf 8412471985918548705304) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 8634058111277509328950) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 7231979437793722482700) (lf 135804250415303) (lf 135804250415303)) (lf 8121147447)) (node (node (lf 15944730714125) (lf 8486258964412544385052) (lf 15944730714125) (lf 15944730714125)) (node (lf 1417373) (lf 1144030862041350228) (lf 1417373) (lf 1417373)) (node (lf 69825498701911) (lf 8191048005539336503318) (lf 69825498701911) (lf 69825498701911)) (lf 3162391)) (node (node (lf 15369347237) (lf 8486421100596199784488) (lf 15369347237) (lf 15369347237)) (node (lf 5436399625) (lf 909820591472197674) (lf 5436399625) (lf 5436399625)) (node (lf 7449927751) (lf 7674701306558673305632) (lf 7449927751) (lf 7449927751)) (lf 3244363))) (node (node (node (lf 1140957193) (lf 3506559) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 8486457135990288580660) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 7969903241739952013320) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773452463) (lf 8191264192615101841456) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 48930482233367) (lf 6863008534118911098904) (lf 48930482233367) (lf 48930482233367)) (node (lf 3691405351) (lf 8412670162993851039802) (lf 3691405351) (lf 3691405351)) (node (lf 48934106603545) (lf 5903633724897170210836) (lf 48934106603545) (lf 48934106603545)) (lf 1007723)) (node (node (lf 2080595991) (lf 837755300651417628) (lf 2080595991) (lf 2080595991)) (node (lf 105015844192430) (lf 1053962167626055770) (lf 105015844192430) (lf 105015844192430)) (node (lf 140202699612375) (lf 7453367393773962166294) (lf 140202699612375) (lf 140202699612375)) (lf 3522845)) (node (node (lf 26940786663461) (lf 1008898683561574440) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829174317131) (lf 972891876573773904) (lf 58829174317131) (lf 58829174317131)) (node (lf 1108016365720617126) (lf 8781623044573571514400) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359063))))) (node (node (node (node (node (lf 286739) (lf 3391835) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 8634112146776456478760) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416455883) (lf 5460866824533992112136) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121098343) (lf 7969759141945038684196) (lf 8121098343) (lf 8121098343))) (node (node (lf 3288473609) (lf 819747494782369803) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 8043744285419708792884) (lf 4228243499) (lf 4228243499)) (node (lf 1080978823360118928) (lf 8191327221019652587528) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9372026984762097385646) (lf 7453367415764194721854) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1677893641) (lf 8855256894083166552088) (lf 1677893641) (lf 1677893641)) (node (lf 7986405415) (lf 9371927876426256826426) (lf 7986405415) (lf 7986405415)) (node (lf 5973401625) (lf 7969669061156398088212) (lf 5973401625) (lf 5973401625)) (lf 69826975227999)) (node (node (lf 6375858207) (lf 954848890963263516) (lf 6375858207) (lf 6375858207)) (node (lf 516145) (lf 1026943868396666976) (lf 516145) (lf 516145)) (node (lf 1144037465621479630) (lf 8191327228716233981974) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3195173))) (node (node (node (lf 319495) (lf 3539297) (lf 319495) (lf 319495)) (node (lf 97318121824393) (lf 8265096202707324796972) (lf 97318121824393) (lf 97318121824393)) (node (lf 12248998395249496195084) (lf 7674521149379438624776) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 61030076604459) (lf 7969930278730879074340) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812111379) (lf 1035951066443415563) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688749) (lf 8486529193584326639668) (lf 62125695688749) (lf 62125695688749)) (node (lf 46734814781461) (lf 8781316788803793485836) (lf 46734814781461) (lf 46734814781461)) (node (lf 958547) (lf 8191327250706466537534) (lf 958547) (lf 958547))) (node (node (lf 7969714099905612644488) (lf 954846691940007960) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 450585) (lf 1008918474770874444) (lf 450585) (lf 450585)) (node (lf 123159866687700) (lf 8191093040436098662420) (lf 123159866687700) (lf 123159866687700)) (lf 3195139)) (node (node (lf 123705863938201) (lf 774711502937882664) (lf 123705863938201) (lf 123705863938201)) (node (lf 5704884293) (lf 1144040757646000230) (lf 5704884293) (lf 5704884293)) (node (lf 123709958062288) (lf 7453277323980437848090) (lf 123709958062288) (lf 123709958062288)) (lf 3457325))) (node (node (node (lf 42334217707533) (lf 3309935) (lf 42334217707533) (lf 42334217707533)) (node (lf 129204361732267) (lf 7896026217641687826484) (lf 129204361732267) (lf 129204361732267)) (node (lf 5302214727) (lf 6494001586253917896712) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574827) (lf 7453277332776530870314) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10537345173) (lf 7822122132363240767512) (lf 10537345173) (lf 10537345173)) (node (lf 797232803100295312) (lf 837769594302578742) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775720983) (lf 7674566187574735667212) (lf 52232775720983) (lf 52232775720983)) (lf 1859763)) (node (node (lf 85232590957988797898440714) (lf 8486529178191163850776) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12819325099) (lf 8634085149367948017748) (lf 12819325099) (lf 12819325099)) (node (lf 120410684874907) (lf 7969885233938512265236) (lf 120410684874907) (lf 120410684874907)) (lf 3293453)) (node (node (lf 55528894308389) (lf 7896026211044618059816) (lf 55528894308389) (lf 55528894308389)) (node (lf 14362984647) (lf 765694407877148694) (lf 14362984647) (lf 14362984647)) (node (lf 6778806341) (lf 6272631663363885400096) (lf 6778806341) (lf 6778806341)) (lf 3244351))) (node (node (node (lf 647185) (lf 3391869) (lf 647185) (lf 647185)) (node (lf 1351106279510409228) (lf 7822338320538517733428) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1712209) (lf 8781505937789120135176) (lf 1712209) (lf 1712209)) (node (lf 140203907735783) (lf 8781623050071129653290) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12215058583) (lf 6715425574329711493144) (lf 12215058583) (lf 12215058583)) (node (lf 1482805) (lf 8486529194683838267446) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 7453367388276404027404) (lf 122609976533143) (lf 122609976533143)) (lf 7986798647)) (node (node (lf 1279039888305586188) (lf 7822230220953321111580) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8523341883) (lf 1026938370838528086) (lf 8523341883) (lf 8523341883)) (node (lf 52232909938719) (lf 7453223278585886048278) (lf 52232909938719) (lf 52232909938719)) (lf 3326231)) (node (node (lf 88859811120685952419553286) (lf 954855488033030184) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 663621) (lf 972874284790382640) (lf 663621) (lf 663621)) (node (lf 61029808136231) (lf 7969876233336327274528) (lf 61029808136231) (lf 61029808136231)) (lf 3457357)))) (node (node (node (node (lf 1220745) (lf 3539291) (lf 1220745) (lf 1220745)) (node (lf 2751782921) (lf 1053934679835361320) (lf 2751782921) (lf 2751782921)) (node (lf 119860593524939) (lf 7674476113383164837896) (lf 119860593524939) (lf 119860593524939)) (node (lf 843817) (lf 7969786163542802956324) (lf 843817) (lf 843817))) (node (node (lf 5436219409) (lf 819754091852234763) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 8855401024664405458996) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 5903624713299868942348) (lf 1728595) (lf 1728595)) (node (lf 7584210993) (lf 7453376422963449479230) (lf 7584210993) (lf 7584210993))) (node (node (lf 5972893705) (lf 8633913979596758794264) (lf 5972893705) (lf 5972893705)) (node (lf 100617327796375) (lf 9371972912422530613306) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332377) (lf 7305604288900155785236) (lf 53332287332377) (lf 53332287332377)) (lf 14093884496544902398014)) (node (node (lf 53328528793629) (lf 8486511165991677591580) (lf 53328528793629) (lf 53328528793629)) (node (lf 175926021586976) (lf 1080987063925211232) (lf 175926021586976) (lf 175926021586976)) (node (lf 53332690018385) (lf 6493974574551758274586) (lf 53332690018385) (lf 53332690018385)) (lf 3211559))) (node (node (node (lf 9740061028098951421958) (lf 3506533) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 792726454291169416) (lf 963864886311043116) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912724082885) (lf 7453178234893030866952) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355992207350703931434) (lf 7453277330577507614758) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 15944596496403) (lf 125352379449355) (lf 15944596496403) (lf 15944596496403)) (node (lf 7583703085) (lf 9371972909123995729972) (lf 7583703085) (lf 7583703085)) (node (lf 12544308434414017740820) (lf 6051225687487578062860) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974899) (lf 7674755369545411149892) (lf 974899) (lf 974899))) (node (node (lf 972865490711117960) (lf 8486466127796380549144) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 991285) (lf 1035940072535146572) (lf 991285) (lf 991285)) (node (lf 123159866671256) (lf 7453250299084138692628) (lf 123159866671256) (lf 123159866671256)) (lf 3350935)) (node (node (lf 1008894837687255184) (lf 7822230227550390878248) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 125908377247941) (lf 909801899371872264) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709555343520) (lf 7969849208440028119066) (lf 123709555343520) (lf 123709555343520)) (lf 3424565))) (node (node (node (lf 9887797121270329483274) (lf 3482023) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 128654538801323) (lf 8486322028001467220020) (lf 128654538801323) (lf 128654538801323)) (node (lf 7449731143) (lf 7231916385199915925512) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324327) (lf 7674701312056231444522) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117110136316053) (lf 702645112806801432) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080961229026295952) (lf 8412670160794827784246) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511405016791359471638) (lf 7969732107153134878732) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 958565)) (node (node (lf 14631010459) (lf 1053925883742339096) (lf 14631010459) (lf 14631010459)) (node (lf 105015911211163) (lf 8855464092651374805076) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410617757850) (lf 8191327227616722354196) (lf 120410617757850) (lf 120410617757850)) (lf 3260687)) (node (node (lf 10773348927599102173218) (lf 8855256902879259574312) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 126458200178887) (lf 936836691275677728) (lf 126458200178887) (lf 126458200178887)) (node (lf 125909316706469) (lf 7969741125347505913888) (lf 125909316706469) (lf 125909316706469)) (lf 3375425))) (node (node (node (lf 647215) (lf 3506557) (lf 647215) (lf 647215)) (node (lf 11611234445) (lf 8855355988668131672116) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192781) (lf 7969876220142187741192) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735727) (lf 7453367408067613327408) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14362787991) (lf 8043591147639215128600) (lf 14362787991) (lf 14362787991)) (node (lf 11363716796102272647188) (lf 9371972910223507357750) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9076770979996205891734) (lf 7674755338759085572108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17114783927)) (node (node (lf 10805813397) (lf 8633886960198017777692) (lf 10805813397) (lf 10805813397)) (node (lf 69823216705591) (lf 1080981566367072342) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658223678075989245982) (lf 7969759134248457289750) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277083)) (node (node (lf 127005875314855) (lf 963862687287787560) (lf 127005875314855) (lf 127005875314855)) (node (lf 565257) (lf 972881980969123902) (lf 565257) (lf 565257)) (node (lf 135805726941351) (lf 8781541979780278698016) (lf 135805726941351) (lf 135805726941351)) (lf 3227987)))) (node (node (node (node (lf 1351821) (lf 3277151) (lf 1351821) (lf 1351821)) (node (lf 2751766537) (lf 8412526040109193527340) (lf 2751766537) (lf 2751766537)) (node (lf 128657491869899) (lf 5903624711100845686792) (lf 128657491869899) (lf 128657491869899)) (node (lf 991333) (lf 7453367401470543560740) (lf 991333) (lf 991333))) (node (node (lf 10805715081) (lf 1035927976698888203) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 8486484157588052852788) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 6493920523659648335884) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 8781541996272953114686) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88520954929289) (lf 8265060162915189489688) (lf 88520954929289) (lf 88520954929289)) (node (lf 855784546461073558) (lf 9371999934020294885434) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120967257) (lf 6125039689778361270292) (lf 8120967257) (lf 8120967257)) (lf 140203773386943)) (node (node (lf 53328528777233) (lf 9371972895929856196636) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033746499) (lf 1035953266674679908) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315920) (lf 7969714100451206758426) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326247))) (node (node (node (lf 92369178460297) (lf 3441003) (lf 92369178460297) (lf 92369178460297)) (node (lf 1400875) (lf 1026915281094344748) (lf 1400875) (lf 1400875)) (node (lf 114362968260748) (lf 7305631303900850290696) (lf 114362968260748) (lf 114362968260748)) (node (lf 129207851638955) (lf 7305793449980110340134) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 29139004497941) (lf 126451891093515) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494582086001678942224) (lf 9371981916323250487348) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 118761551708308) (lf 7453178237092054122508) (lf 118761551708308) (lf 118761551708308)) (node (lf 811091) (lf 8191291226307494019142) (lf 811091) (lf 811091))) (node (node (lf 32437539397651) (lf 8634058094784834912280) (lf 32437539397651) (lf 32437539397651)) (node (lf 11511308763640348606488) (lf 8265105231896812109908) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 12765696389844703002698) (lf 7231979442191768993812) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211529)) (node (node (lf 2617548835) (lf 8412526037910170271784) (lf 2617548835) (lf 2617548835)) (node (lf 125358554316997) (lf 720652914447876108) (lf 125358554316997) (lf 125358554316997)) (node (lf 7181492323) (lf 7969885237237047148570) (lf 7181492323) (lf 7181492323)) (lf 3309881))) (node (node (node (lf 112710479126669) (lf 3473779) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 9371765743541136310324) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 7969786148149640167432) (lf 14966989007) (lf 14966989007)) (node (lf 110620845065368920025317422) (lf 7969876238833885413418) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954862087519273109) (lf 6715371531134182948888) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3959857203) (lf 8486466144289054965814) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 7010555458514021908492) (lf 119311441748119) (lf 119311441748119)) (lf 8523817079)) (node (node (lf 1286173) (lf 6715371533333206204444) (lf 1286173) (lf 1286173)) (node (lf 1532061) (lf 1053958869091172436) (lf 1532061) (lf 1532061)) (node (lf 53332690034767) (lf 7010456384819777716246) (lf 53332690034767) (lf 53332690034767)) (lf 3195157)) (node (node (lf 125906229469349) (lf 8633913988392851816488) (lf 125906229469349) (lf 125906229469349)) (node (lf 4765294601) (lf 909818392448942118) (lf 4765294601) (lf 4765294601)) (node (lf 15369535652) (lf 7969786161343779700768) (lf 15369535652) (lf 15369535652)) (lf 3457347))) (node (node (node (lf 1695919) (lf 3408255) (lf 1695919) (lf 1695919)) (node (lf 11611185293) (lf 8043735278220454035508) (lf 11611185293) (lf 11611185293)) (node (lf 132505178595533) (lf 7969885227341442498568) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773485263) (lf 8781541988576371720240) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1677910037) (lf 8633886957998994522136) (lf 1677910037) (lf 1677910037)) (node (lf 99517749035156) (lf 1080963974181027894) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332287348821) (lf 7969930265536739541004) (lf 53332287348821) (lf 53332287348821)) (lf 1144050110474928310)) (node (node (lf 2214846487) (lf 819740902141902876) (lf 2214846487) (lf 2214846487)) (node (lf 140200551866551) (lf 8855464095949909688410) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025162959) (lf 7453340372176197894166) (lf 123710025162959) (lf 123710025162959)) (lf 3440925)) (node (node (lf 1035927981531660455) (lf 8412724196293774934056) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 729097) (lf 936857581996605510) (lf 729097) (lf 729097)) (node (lf 1108016365720846502) (lf 8781559994178788212768) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3473749)))) (node (node (node (node (lf 1613989) (lf 3408225) (lf 1613989) (lf 1613989)) (node (lf 401449) (lf 837764096744439852) (lf 401449) (lf 401449)) (node (lf 42336231399437) (lf 7969660047360073564168) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121098281) (lf 7674755351953225105444) (lf 8121098281) (lf 8121098281))) (node (node (lf 14027071633) (lf 1035940071326973963) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 8486511179185817124916) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 7453151215494289850380) (lf 14698586323) (lf 14698586323)) (node (lf 132507124760752) (lf 8781560010671462629438) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 119307817394325) (lf 8043735262827291246616) (lf 119307817394325) (lf 119307817394325)) (node (lf 1107989974220062870) (lf 954875279242330188) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509781) (lf 7453205263087864905748) (lf 123709622509781) (lf 123709622509781)) (lf 140203706269886)) (node (node (lf 6509830169) (lf 1144000075715772444) (lf 6509830169) (lf 6509830169)) (node (lf 5704818755) (lf 1080989262948466788) (lf 5704818755) (lf 5704818755)) (node (lf 123710025179345) (lf 7969741122048971030554) (lf 123710025179345) (lf 123710025179345)) (lf 3260715))) (node (node (node (lf 614411) (lf 3162479) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 1144008871808794668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 6125057697579801018376) (lf 5436465227) (lf 5436465227)) (node (lf 129207784521898) (lf 7674755353052736733222) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10182836931263069331474) (lf 6198808653873847435288) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 97318390276241) (lf 1144013269855305780) (lf 97318390276241) (lf 97318390276241)) (node (lf 1761367) (lf 6125039685380314759180) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 8781623067663315697738) (lf 2023651) (lf 2023651))) (node (node (lf 50031738707987) (lf 8486511163792654336024) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104751532957909034) (lf 963886876543598676) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825607806998102042) (lf 8191210134026410508308) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3178765)) (node (node (lf 6644097059) (lf 810740299956912168) (lf 6644097059) (lf 6644097059)) (node (lf 56630151012419) (lf 891789700288266252) (lf 56630151012419) (lf 56630151012419)) (node (lf 15772459235) (lf 8781559990880253329434) (lf 15772459235) (lf 15772459235)) (lf 3473723))) (node (node (node (lf 918828892453732493) (lf 3449251) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26941055082509) (lf 8412553066105004310580) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 7453340364479616499720) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090855) (lf 7969903260431649685546) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84023517438318590189256710) (lf 8486258962213521129496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 981884782378696758) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 7453340366678639755276) (lf 119311441649815) (lf 119311441649815)) (lf 8523800679)) (node (node (lf 18143888187405) (lf 756690507358601244) (lf 18143888187405) (lf 18143888187405)) (node (lf 102266662387868) (lf 8412697199984778100822) (lf 102266662387868) (lf 102266662387868)) (node (lf 69825498701903) (lf 7010483406417541988374) (lf 69825498701903) (lf 69825498701903)) (lf 3211543)) (node (node (lf 15369412773) (lf 918826691014000680) (lf 15369412773) (lf 15369412773)) (node (lf 729159) (lf 855780694075883568) (lf 729159) (lf 729159)) (node (lf 7449927719) (lf 7969849211738563002400) (lf 7449927719) (lf 7449927719)) (lf 3342667))) (node (node (node (lf 2214731789) (lf 3539327) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 8634031088580233429044) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579089) (lf 8191264170624869285896) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762366017742) (lf 8781560002974881234992) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1677910025) (lf 7822239225953552613400) (lf 1677910025) (lf 1677910025)) (node (lf 4228309031) (lf 954865383637680186) (lf 4228309031) (lf 4228309031)) (node (lf 6510288983) (lf 7010438369321756573716) (lf 6510288983) (lf 6510288983)) (lf 1007707)) (node (node (lf 4228112411) (lf 918820093944234012) (lf 4228112411) (lf 4228112411)) (node (lf 139650796044470) (lf 9371999951612480929882) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202699612367) (lf 7453376400973216923670) (lf 140202699612367) (lf 140202699612367)) (lf 3178785)) (node (node (lf 2751782949) (lf 8486529186987256873000) (lf 2751782949) (lf 2751782949)) (node (lf 58829979623499) (lf 972891876976427088) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 6494001601647080685604) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p38594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1db62b18fa101c615a43b287cb06e5158e2b285631fc20dca07ac0230eda21743b08fcd01ea40a600a8d2895c31da43ef8ae0a04f16942454ae185162b846178da71ab2021c10381831ed603d47f4c0151a212b86145802700763fa419d81bb048a1e7442e879115c23d6a7f4cfe91c8d06be2d081ae9fd30a2c0bf8d6d189a081c7f450258ede0912811c5870b12407e250854e9f83198438f476f9f821dba3b4c769203a1f7c80f9021870e38ba3e5c8190f95407e0bf828b15ba0e1c6298d7119b203fc03e8f6a9fd3021c7f44add840a2b7280ece351cd2317c6bb827f010e081c07f901b82fa40661828f6a9f3f0e1c72347c7851605fc19d8f5b06e61e4442e87c695c30e1c56ec20b18a52b061c383891ba91e563ef87950a9a2b841b38ac106a21b1c31f47df85fe0c046b547958a9a2b723b4cd9d1b5a30bc6d38d590516081c184808701fe060c7b547498f9a1f7a395c8610ed11c96005872b0f291656045803f1f3e16543928748a02f0b5c770479b8f3609123a7c29d0d1101c63a780709f3f10fc7cf4fdd804e3f7280ac0a12027115403c5011892e3b9a807c0a1201b115c03c4f8f9f1e013a805c15703593df67be8070a0130a147ad5007814240123edc8630fb54016148807885870b0c03c50038e1215ba7bfc0711efe037a1c2c3110709400614980789ff305fc01d8ff89fff0bfc7ad4ffd88ae162a7fdc3091ed53fe605483091f413fde122800702813fd603a82ce9fe73e943ce4fbf804606e47df82448ea71d4c0384ff18e120dca7f7c02301f2037a7f6c62708093fae3a480709ec33d840f24fe981fe3daa7f0cfe100e1214e43488530d79270e1b389c29fcf008c100802e9fcb03e4042820704fe3dae0118fe310321e540f180071ed53f8e011873d005d3df67be81e69fc31d3c3e4c8450f913f7e12b82c69fbb02a40be803d06760c240a08fcd1f021db27b7c00b00e23dbc3934fdb90321e827ecc2970d113f5e26d80e88fb31f343ec4fd58f9620643b84f8f9f1e01c23a5c74b00e13dc619d80711ee205027e9c2970d313f4604982c69f9f3e943a14fcd8152037211ec33b04793f2e24b85550a713f2614a838096eb2dd41ff8b289f8f00f411e4fc585260b1a7e1c8770f7721a43dd4fc1908a1e7a4c2c23f124b012c3f6c7a110321d1a139c09304e60b1a397c72f0fd9233646688f714fe02e44b748cd919a02dc05d8984919b249405e88cc9f7f1e84005872b90321caa7dec29303e53eee43b880790d2201a7dccf810f391d463a880709f6f200c412887c8fe721a43f94fb583d60c623dcc1ef06311cce39987b89f6711ec34f470f8dc215743874fb185ba0dbc1a04faf88b201e27d6c09703591e6e0388f6f0f353eae43087989f5306ec2f381e89f4f21743c84fa590ba1ce27d1c027040e00ba7d0c02500e23dfc0714f9f811e01c27cec8750f713e6e04f8f998b4a06d23d6c79b0f5a0ada3a0c8630e813d667ac82b69dc31af43818ee110a13e5e439870e9f2b1b347a488738e063b844394f8d807a009c0dd8f8d047e1e3c7c9c8630f353df67be87909f23009c7c64f8f8e92218439f472f80e21cbc3a9474d8e9a01c23c6c78d1f1b06ec0f24f8b82da06b27c4c39709920f0a7c3c025010e08747c2c0ff1ead1eb643187ac9f07114c03c4f8190ba1d827bfc7611efb21743a64f7b90c21d727abc02f00e23d5c39a4f79908a1dba7b3cf670f193dde0be80dc9eeb21843c64f7390c61daa7b8c76b1edf218c3a547258e4a1dfc0d14f6d8ec621143c94f6b81ba00bc7b4c75d1ecf218439a475790c61d5a7b2c2ed03951cb639687949ec721dc41ac86910693d863ca80710e5a1d427afc29b04a13d7619a89a69eb706ec0f14f5980e21eac7abc8610e91213614f81f48e631cc44264f5588ce10d27a9c4610b4d3d46333871a9e9f11c42cb4f4d81ca0c727a5c13902c13d2636b8f349e8f027c0d94f458dca3cee1de84ca8f9f1c0c2cd8f3b10cd1cce39987ce9e871664368849110421fd42564f418dc61c3a79fc5971e7b1fcc79dc869103d3ce624e85211e6f032425b4f358df61c3a799c4ff077a3aea42ac8550d793cc623f869e9e5f1ddc3fac85f0fe93cb640688250f813cae3f8880590ea2012794c09d058d3c9e26587f10ffb21d43fe47af90be1eba792c29b04993c8e14c824e891b102c21a4483890601d42464f218da213e424884aa9e3f0a6c1274f1d84da093278dc46109b2160a78cc45b082d3c5e78b8c8307b631da78bc3f107be31d278ac2b70f1a21843d54f1388c2139c2c14f1180ea06ba787c8450ec53c362c186ed0b0d3c2e381882b10be21aa784c45b078d3c1e22e84169e0b28f4781c35516313c0604b811703593bfe34c86a1052e3bf623280789df71afc36284ec9df3025c08b81ae902321844084ef78b46115c2454ef5813a0b32278c45b081d13ae27886c109d53bce0eb85d69de3168c22b85869ddf11541e44eed885e3bae229840e9dd311541e34ee78dfe0ffc772c5371dc71c0c4028ee190ea219276fc29d04a13b7637f83ff0c593b6e37f8ed984c23b5e38187a7109e21b276ac6c90d8207bc18e4ed38dfe0ffc29e4ed18be23b2a767c87510e53b3638082dd06c60cfa765c29903f13b2637f8555092e14da763c3290666273a762c2af04c13b0e2368471164d) (ReplayFast.packedGroup 6 0x21c13e8259037239a411f8d290f3a3e247d280f10f953d8637685790e3139a613e82590f2306e4176823f03961e243ce402f805e3d843c88f7d1b4e391c7348cd89f9b21cc3854e699cd206ec7e58d33050e0cec17c82450f3a3e9c0f1800f15b93f2e0ae831e9f7f21947c7c8230b2d3df67be8f8e9f63027c2424fad82ba006c6974fa98fd221927cfcf9f1f4700447024f9f810209fc0db825f03c61e3c3a0804b1f2f055c7804f7d9ec209fc3c8802f05f206ec7be8cb704b63e5c11f4f7d837609fc7be8f978f3a3e9c10281e29f2b3e9c78d4f7d848a08fc19d825b19bd1e467b0800d1efa39a43c88da69efb3df47c7cf9f1c993e3600b8e049f1305b48154f7d9ec2003401782f91f12317c1038f1b0e5a1cf400a8f7d1a713e2617c8add037609fc78d878f0e5a3e4c39e8245067630bc00a8d111efb041c817431f814e21b218bc3170d860c7a7bbc4a911d93d868108e348ac7061c2b14925850e24927adc0391f1d3d060138f6090eb009c7be48718df63e5a437c03d1f7d21b61438ff68f8f009c3e3423d807a08f2435c03f1fd921a6228900290cf0a2c7fc486380523ea2430c4491f11217e37d8f9490bb05dc7f7485b82ee3f9242ac2851f19213e3808fb090931bec7a0462d8dfa18b2317c6fd0c5d18ae37e862a8c531bf4314453f8dfe14fa29dc6ff0a7514de37f85368b9b1b3c2e64141807605020f1c02703c5013e01c804e80a300e40284243807a090a11fc03d047d050e01d8142829300ec0a4404b8072012a200c03f08010f0e01483c2828b00ec0a241e9804e07a20f2c02703c9079e01381e681c7009407140df804a037a070c02501c1037601280dc880700fc201404d80720132423c46f08450bbe36982ee89631b4425844af8da212ba256c6d10959091601e8244880b00fc202470b8df61c2a19fc701067d14f637f853c8a731bfc29c43458e020d121a1c70106850d06380834089571b44255470d8df61c32388c6fb0e21090601e8240828f00ec0a3484590be2152400c85f100120ae42f882a907f21a442d47e390d21f8a3bac8690ee9126e42e849a80172174005478990ba1e223acc85d0eb120964308fea8e47218439147d590c220fa3e9c7d50fa51f0e3ea87c28f671f543d947a98faa1ea23bec7d50ef9208e4128822901b20944064803904a200a3fcc8250ff11fa641287e88ef720943bd439b909e0e6a41cc84f10711f9e42787e6905b213c416472990ea1ca2419c87510651f363e6884890371f3440d48199032211a3dbc8190f6d1e2e40c878a902f211440b47b5908a1ed23c1c8450f051c9e43187268f0f218c3c3470390e21c0a432c86f0e05216e433870290b32194381485790da1c0a428c86b0e051af642d86bc8fdf216435e47d790ae1af2394c8510d79126e3f7849a87371f5c1cd400b8e52002a393c72700151c8e391800a9e37009c8044ef7815200947bb4ae182ea3d6a560c6ff1f951c3e37d870e930b168478d4799813e3bda3b8c16d023a40aa07ac2a31f5d00be07a802f1c6a39a43b88e4d037636b401d8e6904fe40cc69c879919be020412d815d13091e666d68e4d037600ec734827f001a317c04380e701e23e8c39a88610f3208fc12c8761802e384a39cc0c1092a3b82017c0f5158200bc7d6873915c21d847e6803b05020cec0dd8245204a081c7ff5025850230e48128c0c8ec300ec1408e2d18923734668833b010e056c12d87608e733e7c140803d206236746178cb70376096c11f879d10ba1ce4817903581e2039a818c03d20660a040bf833b206a06ec122879d10ba40c281bcc1b02ba303281ac03d19a234a412d80a702ba09043b78140a0670444073402f958200bc7d6cda71c5e1e46723803b06760a2c0dd87909eb700ec0538159028100be0178f9e8f4f213c3d3402f958200bc7d68ae1037600f4140833b0f2309143ce885d0f2100be01e8281158200bc0dd902d01e240c442e879d048a0cec617902f1ece3d6a818c2810f231e447adc02705fe2b747ad502f810e3e8a816c171205702440d6402f85022b0407a8c491b3a008c043833b01ce03c410e802f0e6a21843cc875c958303d43b18ac0a04b020412d815b1249402e805815b02b2327a805ccc502ba347a492c03d067624941224fff8f3a21743c8802705023ffa3d0c23f0f4220643a3900b0095407612d825919993fde01e817f067640940a04fad871637323c6c5931c851dae01e87830f022114431879f0ed63fda3b1c11701cd1d86492824081eb03d43b08e351cd236b472687631aed1dc61c68dda8ec706ec054817d007609fc013876319be096c11f879d10ba1e44182878c8ec709fc0138305040a3d6c3c988450ec6037407b80151a711d861c38da71c5e391c6b8803b02fe0cec054828b037609143ce87a110ba20643b087710eda0504078819302ae3eb46ea4fe1801e34a27e6c38b1ba12b861c58d948f1b08147ad476d82fe009c1848fcc81eb03d480e8dac8ed3009c01783cf0e6a1764430878c81eb1da45708e2f1c5a31246ce8d6b0fbe03d23aec03d048a06e40d7c0171c0103d6054817f010e008c19d803d050203d40a4814102ae1db4721875d01f2373404881ae8ebb05fc0438023067600f41408fcd0eba1d8c43088450e6a1f2c3cf82ab04811f2e011802e835f03c408081af1c81)) (q (ReplayFast.packedGroup 6 0x18fa734c03b004e005400b80190f9634bc7028e550e6e029c0db82ed0eae1e1c39380c31c2f0e940e74d85812209fc102901b1ada00ec0138d85022234bc053902f0e6a1cac412843d1c2e01e472e82a31cc611442278e611cb2168c273904f0b053616048827f0076009c1b0902f1f1240ac39a87371a5e055c39588250eae029c0a18141087a02fc060849300f20bac151833f1cc61f0422890528ee3044c6d1800d19a6003c0088d2f1c0a029c0ae825f0e730bb402580bf0eb21d0a349cf6d03cd044e0d7827f0376044c12d823f0f3a3e9c3498205064e3c6a349c1af037609fc089825b047e1e747d38fa501021ce41028f1b071a0c146ca8d591b0a30bc7cb9058822706bc39c8cb7040a1a4c734811302161dc2734c0f11f1234440838771801a30ba349c38d0e7232dc6ca81af040a1dc4617869320cd1dc63b88d11040a39a4833c0171b31419608a8fd6a0c711841e350619d7e114475e4bc38e2e2f0a82fc3051ded3fe612e8ff89fdf01f47f7505d85ae0cfa82dc4210099416612d8fee835f36740d78e2ca0ab02140ba803b050a1f2c39a905500e61cf2219c09107de0fdc1f18e6f1cf639cc21985a520af1154242505581120a1401387cb0e6a3fcc4125053901a14da827d0550365411e7ce8858a08313641e341138226365278ac27f0bbe1a3c78a81e49fe710f42228feb80f20a8c73f4e17887a111403c82a31cc52f0e15186868e730e3439c49058886320438b8c7e8f43413c1be4739835e0814089c1af037609f408980871c2e1ce4662825b047e1e747d28d610f951ce670b8113010e06bc13e802f0e7201cc04f87a101e21cf447bc7350f951e8604381bb04fa1e8447b9047120a096c11f87ad1fb61d1c236804e920b009c01e810f01fe33c4655903305f23f5c78d8cf31f4e3faa47bc1bb04fa241412d88f71f5608fa47bc73f010e096c027804b0f5a05742368d488f4309f46c287350e7b06ec82947399c2e044c04381af037609f439c873d01e20444825825b1fe51cf604381bb004e09f401e87a10e7a043c07f8cf1195640cc17c80e91fae3c6c26f8cf30e5a4104674473d83761e84349801b19991ce670b8113010e06bc0dd802704fa00f439e80f111ee096c5e08bc3193e029c81787350e6e3e947ba8fab0e461d5c0f18f91048a16e418382fd0e72176421e83bf079233a239cc74d02661ce280ec4e7079d23de07881bb04fa08fc3ce8fa51b091cf670b8113035e06ec3d088f705f23c6c396873d120a40ba47bc1af0376044c3d08e17120a23da3d0c08704fa00f412d87a0920b041c64f48f7805e06b41ab835b06fa0a8c31e8905064223da70bc113010e06bc13e8e171ac2407282ac53120a9358601e80f1004e043c07f8df31ac2039c0748fd705f2137c6fa8f1b1bd20604396903ea0ab055c0a150539eea3eac816c1e3201209123b7c1410ede091280ece1702261a4c00b8dc89c2f044c0d780911c2e03c47c5810720a6005c6914fff88c60f2270bd02d002e1a4c81d8d670232388400c83ed1c2d361604387ca8d27021c13e82591ffd044e0d781131b0a06ec13e901d0d26303280ec0112039411e0dd827d19de1a4e12d8692a03b06ec13e901d0d2536166c29046a0a706ec13e82590d253e567ca879ca0a30dfc1be86ed209f0a8c38c4d85822603c40068f891b091a4e11f879d1f4e0c9c0f14113835e044c0408693198a30340088081037609f480e8ccd047e1e747d381e305f2412c7349033193d1a4e089808f00ce01ec0d7827d005e1a4c6f8904f10aa3e4415887970f9a195c07a8df6a09f178c2ef8de91bee1154824c2a300f11a4e0d7800d002e1a4a821c65919011a4e0dd827d188a096411f879d1f4e078c17c8693183640cc82446939cd231121e0c6ed0e31044e0d781bb04fa00bc82183c1198a30e412d823f0f3a3f6c7d3874703c60be434981132076039c6b04693998a402c02543c18376009c13e803d0d26303412d8855047e17643ce8fdb1f023e9c3a381e305f241348198c2502fa02a406f8751097e0f0421e83cf18e5413660690370095238e3e987028d271a4c00888e2a09740ec655504582ba012a818c46300f1238e0dd827d203a08fc3d6879d1f4e078c17c904b11c6045c82248e391c60d5c818863ca09706ec80e87ad1e0241160dd827d055e08fc3ce87891f4e078c81d83210396359a349c1bb04ae1eb404b835d1e0240ec3495043802a410a089c1132089412681d8c24a08f003461c47ad84fa1eb411f5045a0763582821c00d1b0b306c73480171889360678585cc8d271a4c3478d8101ea3612820c181207f11343a8503d9a0640ee18290399e363db477b503185460df2812c8030fdd408605481750e861cfc7c0872b01ba0504804c2f906720df2801c8050aae14da7ffc1b91fe708fc7f6cff30f9506be0d78fec9ff306e47f7c04b0fda08fa7f6c38d1b9906be13e81af19a2096c0408fef1fda003c694815d00961cfc7d5823f03723fde0088e009fdf3344040825b1fde38047fb8d2902ba012c3a18fa50022312408387ca9fef33447f7801b1c013fbe040825b04fa06e411f879d1fb63e947c087890e8e072c0258157065a0c8477b87cb1ad63c046244fed843a31227f5c18108861d327f2cf0f0e761f2a7bec7cb1ed23bda0d7c00d189208740068c49035e) (q (ReplayFast.packedGroup 6 0x95c20c83f51c7e0e840508dcd0346163416388f780ee12121d0c113189238b471a828702da334403e82411ff238046ce83a50e7e013447b8d2902de00bc04e8d9d1c5a05b46688113189238d4120828700fa3fe4700875d03f60e9439f804d0096095c47b8d2907420b1a47bc3a50eaa029c06083a7003e38e2120cd9d1c5a044c624816d19a201f4017815702b605746e68d29013a09043e581fb042e38041d0878d84e20b1a1d0c09d1c6a05fc19d828700460a5c72283a1035a06cc08f81111c821f7c1f983731c7e1c242d18e42874338d40bf833b050e00ec3e287c91ee63e4c03882450742001c29881488483056c6e6809d02ae38d40bf833b050e01f4011803b0e6a1cac7d58825048a09040038257029214c41d082cd07ea38fc34b8e4508a2390c3c3c5a303650e8621e82971c8a11142288e3f1c86168c7788f0d0e3505b60898c4902da005c10b8e0082db00bc049811318923674716816d1b9a02141d0875d1c6a0a540428175004600ec3e5873b1f4a1e0c0d18079087a1d341448e4501ea3bf43c68e3e8ebb23dc1d2c33b050e1cac7d5886f000e09121d0c159205105b60178093022631247168d9d0f0e0e8471a8295002e38041d28065011238fc80a8e3b0eba05b4694879104ae2b8611882c68ebb06cc2d2875c874b1f2c39b8757074a05b46948add814e06ba437c33b02fe05023c3c02f0126044c6248e2d1b3a055c00b8e01074238d414a81b3074a022471f90150b4a38ec3aec3e11c810e960d681b900461f2c1d28d29023e0444720875d1ad50e9639b87870eae1cd401d80a705da1c8c0e780c3074a2b723aec0a902fa1f2c7be873505f23dec7d5838306fa037c19c84c7048a390c14487171c890e8662480171c020a1c19d90290eba1e743c481b9014e0bb443781cf07422b7600c8e388227044c10c8ff68e731d0c3ac832b017d044e7168113001a3734668807f1b3a056c0088e011ff21ce47f04811852a403a39cc1b9014e0bb40d787550eb61cac3c58ae10472072a139c29504e5090e7c9874b039b10f403c4113805e38b46ce8113001a33440e68123022e04746b58d290486019417e8ff6848705740548e41052a026412182891c8a1ce47008229059e1be450786638cc601e239cc25d0e71090e7fc8ff6839b0a5404c8011035a06d470081570b1a06e412e824300ca08fc3ce80130f1238e42e581cc848709740dc8ff9009601ac03782890e861cfc7228f811f562044121833906fa0e0417c87050e2e3bdc7218d6b0ada12fc0744273845209ca089ce2d1b3a38d40068cd11fee06e47e58fe0805f044c7178da71c8e009c142803b005e03c47068c5315ba042c08780ff020e375473d8d711a663e248198cd905f23f5c074807d1e3639f426f872d030240fc7394e0d9c5e08347cf44338f9a1e5a017c1131b4e00ec7238e2f050a009c017904f18a62b7481d8d71086637540ba80851c1a33640ad87cb0e6a1cdc39d88250e821e0c39e843d009a068c03984190b1a11a42428e789c1b383404a90551cf13836042817500760a140138e0d1ce6419c7ab4e0d810a05d401d8285004e383473c80f50f9639fc39a906b10493836042817500760a140138ff30ea21cb478d82f907e603bc26f8e7a8867391c81d8d711c1a022403e8e7908663362706c1bb00760a140138feb19b21f2c39a87371eea3eac3a087571e3608fc17c825d2066383469980a702ba1c8c060804d0746007c7374feb850a009c048906d0bb23fac73e8efd203a39fc2f38e729fd7024401d81811eae10f42288feaa0db0a147c88fe38e5a3f8a835c28508a239f43e5901d0e6a17647ba8f90a0d3139c7745067887a113c7f55053834601343c0c7410f01413e0898e2f209e07fc0088e0ca09f044c7cfce471c5e0a140068cd9001e34cc0088e0d05fb09743c8420582ba3fe20d7c2ed017d044e0d7811305fa03c41028c4d021e03fc72f8d6d01d2137c3b1c3e31cb1081607882051b4600ec13f87631ba2022c0ba810d01f6397c6b680e901ce3f5c26f82f91cc2396422685e310e91d8e0068cd3040a413c6b68f9f05f21d8a827c0f7205f003c69742fd82260bf41c68dd09b0b411c19f42fd82260bf4040808719a61dc60068c4c85fb00bc0d78113040a368c13f8771189a406c6b682fd19a61f2c39b87571b0a0604730902f0232044472f8d2f014e057405f80c105da12a4702801f1ca92f0e2328bc2a05f0814626827f203635b40748fd709ce397c1f08e589b0b081462687cb0e6e1d5c3a087350e5609fc80d8d6d0076009c1b088251b0a04640888e5f1a5e029c0ae8143028202fc060804d09260bac254833f0f7e1f043f3880d0846110c29b4d85804e09fc01d8205189a1f2c39a88251eea406c6b68d8503ce03a42ec902f1cc2110c2268e5d1dde3962817c4e70bc639626c2c2f901cd0c1e19080be85fb044c0d7827f1b4608143b88c4d203635b401780911b0a06047308efd1cc6414c0888d2f205e1cd439b8f75209e368c053820500762f6c5ee827f1f1a0bf418387870eae009c0db82ed039e079439380c30b660e942f3849520b30e6c3eb505384fe0814626901b1ada02446c281811cc23bf4731902f1f1240ac39a87371a5e055c7ba8757014e02fc190904f83ce17642f3901d1cb13bf61518efca03b118480e4f978b7e) (ReplayFast.packedGroup 6 0x3c6a139c29504e601d404c8093013a02846068c3918f6056c2198c25041a05d4142873d0ed61dfc22284410886068c6408c7318fe163427387170b1110ce0ba8295050a06ec01e802701521dbc19c837d07020be477b8f0f00e211144824273841a09cc2198bd5187110ce13982850e72309414a84a90e8a30347fc8c45098e09cc3cf818118fe0a1414a8739184a1cf439f874508661a2c1668257124a4132219c28517ae06cc3ca87050e2e32042ef865508663e425ebc5a30b4231ec1f88c7c924b04440b7c16f03591d1614a8285002e01e4622843d03fe1dac0c08c7f1dfa11846408c730bce21547c882570f2e0b343e6868b0cad12a614a828502ae06b40888119183640dc63e80a7002e31140ff82ed0e7a1d5406184a9003231aa39cc20d207509ce14a828504e62f5c3a28ff91ad6003c1428ff9002207ec69180a70e7224926b5c01117aa3722699c5bf0ba1336681d8d668e8b01043a24bd7852a0a145eb81171e0206d40ab87951ff233640fd8cf386ba0b1a66cc011052a01e421e857b0ed606047114bd7852a0a140dd8bd703f6003c1638257047e1e747ed8f810e8e4114629d05f1a052f5e14a82850e7a1cfc1d28ff9028a359c1148925858e095c02543a582ae05740d6811d207909ce1d28273124a0e941398cc517ab05d43cf49858cc218f2139c295050a06ec01e802700f210f44c281fb04e605d43a88fdb1fbe08fa4c2c29500f210f4142879f02ea06046fa8efd102211846fb8df11bd2179c7c887970f9a1a3432b492583fe0044666427384e6219e0ff8dc88f3f0a5403c843d0ed50e9614a83a5022e3c0400881b5001a33343ca81ff00f210f42bd876b030233ca3cac35707011dae14281bb007a009c3a687511f4e3f6c8164145852a0a140dd817d01521dbc19c837d05f240e40a28ef6874b0a541d2800d19550e9614281bb001a412c82f814583f61d7c1638f9304ae08fa055c113050a06ec01e8027005e02ac04c8093013a02846178c5f187230342b18c7b0676056c3b58245074a068c7c9873f0e9611a402640ab822602ac6d68145185d194e0088d988743083478d4145850a06ec0068cb70022366412e81448483003c688414583fe08fc17f8f948157044c14281bb007a009c01782410742158c3298795175e2ec462f8c39067621b43b582450156068c3cf8f931ef21d2c42c900302891e561428ff90f2a0a147fc801107123722329c04102b6402c0078c3887430a140dd803d004e090c1d08c5f067605fc7e589251fba091460d8257184a1e743cf8f9320663e9c3e4874b05f207a41b98f1b0ca607ec64087d5852e0b1a1d0c2851ff20e843cac0111c250e860dd8fcb0022003c691424380820a140dd815702ba090c62f9037067609143ce8f810eda309408881ac8487090c0078d3884870a140dd833b048a1e747c0876d1e02003c681424182260a140dd803d004e00bc12082430ac60e8462f8c3906763f743b58245184a068c3cf8f930b1a3de43a58145087a14c42ab8c7f1e2601e46398297089e32021d0c00d19be0e2466242438482044c0dd824318be30344368fdd014e309460d81111f15090e12081130376090c66f886d014e003c64f424382e20e82120c2410f2a317c1c48c38848309040ab8113050a06ec01e80270742317c19d817f048609121d0c113050a06ec0068cdf067609143ce8f810eda3c04655424182ae044c1208795074230323cac00d0e8b003c805456382fe05d46ed43a1801a30e400a8159183509060178297050a06ec01e8027036609042d183a118be320463f833b02fe11443cd43a1805e0a5c0d985a30e3e0a1401e80271e020c5c0068cdf19ea33cc655833b0fbe1e54228856310cd09060178297007a09043a2800d18be0e846404745807a337c67a83a1867605fc222879a848331ec0b6c00d19dd044e0178d9d1c5a044c624816d19a2090414a83a10faa37343a28985051239140ba807d17ae2f5462987350e6e1cec39587410f06012c0d1825704720b340a0814510b21a5c05588051c7e164c29b4745805e044c6248745130b02844c247459c5a00bc6ce8113189205b46688241074201f43ea8dcd02ea008c01d87450e6a1cdc39d88250e821e0c21e804d034610642c68469090a38fa3a2c17507420a5403e802300761f2c62981fb1c8a0b1c12b8fef0096001c39f87450e5620943c1814308a2113c0d185311c8638ec2c68f13204235aa3eac02f1c5a044c0b68cd104821f54624816f19b11f5604e8d9d18920e8414a807d1a52029c3ea806b051239146998c538f9607ec1678697130b0fd471f47d59b3a312404e83a1052a01f462987350e6e1f543a0804b04ae0b3434583f51c7e1a5c722898500da060432c8e430e0a168c22b9022930b1cac69480a71892008c01d88250286114422785311c8638ec2d18985036a3c4c0954c53874201f47fc8e01052a314a699c7350e6e1cac3a081410472012a66cc09d03660fd471f85a507ee3902629c09d0f96131e0fd878c87430a5403e80230076055c0ad815d1b9a34a404e81b3035a047c0888e411ad605f405483a10e6a3e947bd8ef701be0be426383831c861c5c2d18e451c7e11143aec2890e990e8611187ca8483044c624816d19a201f47168d9d005e38d4143833b02fe09041d2875d0ed61cfc0fd804b009a)))) (q (q (ReplayFast.packedGroup 6 0x14614a81bb00c601940de8051183640dc60680a701061dbc63d833906fa0e0417c87050bc23e9c1d04051837601840318065004e01448058593014e1dbc380833d041a00441cc807f1782333456e87550e563dd439181431e363e4424c86e70b723b821ccccc505fa37220a2c14500fe02346774145998a020c6f84051852a06ec033806500f6014478080110f2a1c141ae83571dea0b1c1be868b03f60be478d878f0f2e3e4c3e6823f0cb2030467a825d1c490306336807880a30a540dd806100ca01ec013839903f60b1c12b823f0f3a3f6c3ac8f810e8e314c05383a502ba0514060800b00a20e8c0098d7c874b417c655439980ca01ec82583a5028a340c17e80111acd06f614a81bb00ce018c032807b001a2ebc5d88c1b014e12a40de8c390ede023419e8c7b041a03d44089015190231fc63985e71f221e3c3cb8f730fb21f340a1865d0aca14cc38383c307323b822f0c06700ca01ec3ce8841047e095c166868b0d2e410a254c295002e31140ff873d20761d5461284a915b9051e77f85a6822b00ac08a81470bc2003c606807f1871178600a8114828f0454089802b00ca003c62f814707360cec088903301d21bd418c82df05c60cac47445939a3e01fc64f4115822606ec015807b00ca0454121800d0022158c26380a710da07fc7094563863e34e466f82fd1c250c7e0dd81cc8487317c18f8c1a822b0454121900b002e131c0ac8866898f07fc6914243822a06ec12184c7181a337c0ff801104e5131e00b800d03fe31120a3c1bb18be309419d876d1f72091208ac115037607340a341158736055c1218f0102290e6e0dd8c5f039b0cec17f8f950489045608a800d209506fe12b8790837b306c0ac8c38828f34e40ac8dda822b317c61280ab861240e2015c113005e0a940558bdd17b604540de820b037e051c66987cb0e6e1d04025802b03863b6205fc66d0e3100ae055802f022604540de80bf1a5e368c105814719a61f2c39a8f7b20be35b40df87370e82012c12b873b0f0600ac0e68dd102ea068c1cd80a11cba0fcc2c98e5f20ca39821cdc29515c1073614a809d15c106fe05f8d2f0416368c0ab814719a6056c3e58dd10e6a02740d68f7b022219520a3c20b1cd2368a05fc20b06c2368c15280a70f961cd439b872b0e821d5c0df8add017e030417581cd19a6012c13087a51f3a201419f8141028e06042498536839b368c10587cb0e6e1d5c0df8add1f1906fe105815d1cd2334a0dec1150156368c089802f1c9a0a2c10582ff039a38140bf8bdb054a06f4697801519a61f2c39a87370e563dd43a081e3000e3eb40258edb028506f6145820b05fe07340bf803b17b62f7401382a5014e1f2c39a87370e563dd441287410eae078c0f3843d037e06f42ef85e11cc60a5c1cd8cd302ba050c02580c1092609843d486bc8737024c03c41cd836e3f9c7b381e2822b02ac089802f189a04540e68295189a02646d1877119a60e6c16384c70ac5195682f8d6c8ac70d741ac8955065e257a263c15d205d0e6e1148e05205e06dc176815d15ba1d6c3c581cf0b96004c72a4115815631340898115039b07fc7d14115815639340178c4d0132368c08981cd022a3814114878c822b0bfc0bf828b013204520e6c0ab1c9a044c01782ff1b460a5c7318fa302fe0a2c01d8027036e078c3c9872d1e1e1d443b6844508a2113c6b68e5d1cc241a472c41158076009c0db81e30e5a07343a840ab822600bc055839b02291256823834088d311841e74433802e387a1dfc3e307ee0fd46748cf119de137c774439b84160a141cd873503763eac12283391eea3c6c17c829506f90e6e10587ca860f005c66c4115815604540898dad04160bfc7f18f1a82771bb42bc871c822b02ac0898285007a009c017813b013a02842b1839b1bb63a64105903b060e0fcc3e58d771a723a6c39a81151fae20942218e9c87370a140dd833b048a082c7f6413b8156044c105813a84e733347e58d22827702ac0898285037600f40138273077e05fc2b18beb17da10cc66f87cb0e6a1cdc7ba8fab0e821d5c78d8f91048a0be4373833d026604ec819804d0e4634e42dc80c1092a0e8c3eb85e3073510ce0bf82850376005469c80a70f961cd439b8fab0eae091409981af0ec10efe0178113015609cc14281bb007a009c1df8fed048a1c0419d833d17d6337c3e587350e6e1cec7ba88250e821d5c3c18f1b1f2210f417c86e7086634e48198ddb02b601340d184190b1a11a474c84890d2e177c74f44338e56131a1dfc02f022602ac1398433077d0c1e05381590f961cd439b8f750eae0c1c78d43bf850a06ec01e8027002a34e405387cb0e6a3dd441287231f2210f41df80791d1e0a5c3b48e9f09ce114474e4433850a06ec21944c7814e05743918143009a03042dc83bf09320e8c82c4273850a06ec1398d7708670cec7f6824484e70a1480d40ab822600bc0558273185e1ce404c8295050a06ec21982c704ae08fc3ce8fa71e360be41aa837c886710cc6ac84c700da026414a8285037608a43bf8d9502f636f432a8f1b1f220be42ef83830e2e36fa3bfcd991e02055c7fc8171196d10ce219873983fe194a219c099050a06ec263806d030a36f42198655852a1e3c3cb8f930f9a091411f833904ae0e0416687050e2e1a2c32c8dbe898f02643cf4433860a) (q (ReplayFast.packedGroup 6 0x3a426f8e59013a0f747cc8e5c8017002c6e88105205d002e01b8e5d0016020c0a04037801e03c404c8d2f02123e6472f400b802238140db80271b4639740ff902f0022381401d80a705da004c72a800d19a60574210804d0e861d643c4800b1c2e0312016c02b015600b405580c1006e30bc6ca807f037d00de06080ab00ce018c03d8051050a06ec01580f1005e030c01b800f175e2ec461c81cd033a043407d820d18fa309407a881101ce03a46408c7f05f20c3418984bf09ae3c6c365878f0f2616c47c98817048a15ac2b6833d0a661c1c7704037850a0c1c008807b01e200dc0fd800d0b2605b403f839881870304055802b0186003c61c808d18f5030e0a2800d060d03060b78051050a03040de8c2e818302ac03d8051005603c401780c3039e030412081cf050a0734008800d0ac6044c10284c6839f03c47cc40c3815601ec028802b01e200bc0618083047e06b40e781711819073e078807b052a0a140dd80110596327c66682ed03fe1cf4009878519ce172c0e742cb82e206b211fc0ab005601440618083050a0734008823f199a07fc2b1423f8056014400681cc82df02ac03d816f005503060608d4b01ee360a060c1090206340a055c02b018202ac11f810b1b2909ce25f856c847f02ac060805100560a14105810b1ac102ae060802b005e02ac083823f1a2102ae017802b00a20304055823f813a05be078816e815702740788273047e02ac120c295035a06d43ca85a306ba0d5c77a837d0d2e0902139c3f5020e352211fc0ff020e340a055c2850156041c69c40c180a20a140dd8027007a00ac078802f018209cc6178c3902ea0c7c05081cd021a03ec14a8c7d184a3f5c07380e918fe0be426f8c73089a1d2c3a88f930e5a08fc78d886304ae07ec640869705950c7e0ba8285004e00f40788c7b021a03ec63e8c251fae039c63f82f908861d4439683311e350c1e61c8105183509ce028802b001e09cc6ca81051a2109ce0088285001a402c0b68ff91a4604146e4416d993e041466240c180a200ac078802f013a03040b7816c835f0a54166416d813a03c40b68c1b036a16940848c7c82db0a14008816d1a2236640d781571ff206fa0d7c0f7021235646dd85a51df105b60788011013a06bc0b682950f2a06d42d1835d06ae3bd41be869704871bbc38c416d801a05b2102c1091d350306017809d005603c40b780c0839b0a14198839a839715e42d340c1805e02740288285037600ac07880c3018230bc60d810918fa06bc0ab8243052a1d140da8c0d0b423fe463f8c4504e2060422182c703f61daa060c051050a00440608d111b3207fc17e81bf801a32da060c02f00560044028809d037e00340b682950f2a0d7477a80c10d3106fe07881af813a06b20b6c2850ac6131c0898cdf040a384a089c1bb03fe09ca061c28518f635240088e1f03fe0bf40b640518056014462480c302163732061c02b01e20144624802f020e34a404e816e80cb00f41438f7080a301440328dcd00fe003466840659fc20144017802b01e202640068cd1010638fc0da85a502123902028c00f00a1018601e828706761e6a028c02b002238046948d9d03720034668825d02ba012c3a1878905da0cc40e5402b805e044c015807b00ca01440308c4d010a022403e8dd11cba334c00a8da31f1a030c14a90150ec5030e10081b71a5e029c72681af1ada0bb417f81e30f1e1e4c3ab87b515ba030c19b81570a2206b408c8e5e835f0c243b68f6d03c50186028802b00c2374403f8141801a334a030c00f022600ac028800d19a608346d1806300ca00bc697815d00c20a547d180a7036e2b743aa872b1eea050480481e280c301446d1800d19a634bc01580831cba019403d811300c235b47808117036a004400985a51c0a395472f84bd05da0d6c7bb40619c9a0c243b687650e5a078c0db8fa280a300ac031807b022600bc0288085011201f40308d951b7232dc7f4820b035e0a5480a83e31b6906be6d681151ab205c40d68119003236ec1f68db2822b0c240528f1b1eda0372030c02b00a201f40898061041e0efc82540ab84160c7a030c01500560144089802f0156082c14a8089010a06ec030806500f6009c08a8d1f1be2029c07a90151bee37a42f38f910f1e1c9c1c880191bc5045614a80890376018c032807b0e7a1d543c28115014e073480a81af037e055c3ca876f060e0ce407a837d102209061898718837f005c0d68e1919b204641f08e20835f0a54032873d014e1d540df8157035d06fe14a806500f606cc03c8475037e017a0e6c0a708660bb406181cf075600647574115852a352480a8d4507ae00646a040ab805601440448085022606ec0308065004e02ac6ed8d1f1be20cec05382450f3a3e9c00580171b9208047c883bb0bb23bbc6f440ab80a2044c105802b00a20224030806500f6044c08a80ab063e00640b88e87035a04641f68e9a815702ac05381cd207635da0e6c1bb004e0cec122879d1f023e9c005876d1f220eec2ec8eef1afd02ae69c80ab1a0504560dd81cd1d310146015806502260144617800d196e083408a8240837b34440068cb7041a045617e865280a300ac089802f022a083402881bd001e01ec606807f1872020c63d8295037640ec612903302220be40d68f1b0f2a3e9c38285e08743127425a41bd802a) (ReplayFast.packedGroup 6 0x35861cb8f6e9abb11bc7df4d59916216626abc49d0af21bb42764d499d9e1c326a2c7ef1a831fe42554d39895a1fe43f74d2f8c861c32694c64306c21c6a691c51f0ed1347e40c87509a3734540ad8c9087330e643814cd784ba096466b4ccb9996096c7044d1187fe14da686c4930959340e2da823b07fe18ba67ac7b30ff533c624e8521096d33be2a9871c99d320e43df4ce7907218aa66fc5bd0d953366254862a99a721cc3864cd190ae1cc639886949953148c6554c498e023122640cc811951330669e815d19c532066408d1b02ba3302654cca91b2133362ac8538998b36bc6ef815b19c532ee2498754996f1d1c2554cb38dfe20fa655c5790b5132a6686815f196532060ac815b193131fe0ae8cc898fb1bb438e4c73853207d2635c6ab0d6e132a62fc0e5093a13b42778c5388c20f22626c6fb0c9e20fc43b8bd4989308ec6c24c45900e207c2cc4c39807a09f43a84c2f8b421622612c0a10911306e22583970bce0f0a5f6c0a911452fae6ec815b1b552f763f2841697b70a2c0c3874c8b1f163c2b64bd7869e05325eac6df0e192f0604e80789763118c1e64baf852209a41264add8b6a1732080cca30202322a492cfbb0a71241623187189173027c0488ca08f471f343d148b78be207e2459cfcf009522c6411886491570a6c03c48a78c763c62452c0a501523232451c0251efd22860dc825d1f8d227e2bc837e913b1bcc365489780ee07d2448c4d908d1223622d83c891130d3c441c29b06f92206024842d037f06fc0b242d18d561c2a164c2d100e60b22436c4870b55219e24884f709591fae24887ea90c71574420c70f104b1664407c82310f91fae27b870f095a1fd443c47e58942152a3efc6470e191f5e3ba881e8f6b1b142e847ad893e12d2102c205116d1e962ac85988f3f127c25b4205840a185c455479d881600ba29fc5650a7d1e6e24f84ba8f2b0d9c1a147918d9a1bec41f478d90b220cc316478b83ae0bda3c4c0e50f0f1bd4279478385be0e6a3c0c6f5063512e624e84b88eff215c41c862e8ee31b143b7c5d30edb007c2e84769893a12da102c2050c46222419783291122225c0eb876385be0bda3b0c8330f491d6e205854e8eb30ebc2ea475788f616ba1cdc6f501ca0c6a102c0ad040a22e436686fb10ca1dec10288b90d9a1bec01d803910b205947ce839a8eab12b43a3c7f910c91d16323862c8e7b1fd43de43a58b7e18e21cdc883073600ec01e834505ae0e9239cc40b0a911cde3bd88648e57207c2cb45478dea039429084ec8933052c2a543998efa0592191c29b0701034606884ba860f119c2cb42e1893e1522102c3071016203c3d387c3040a0e64459420585c2229c2a388a50aea0c1c40787c3007600f419182050a961c7c1b08343093119563608548873300e401e8655007600f41aa83590731178615d82c28a8f0c1c37f88b70d9a3b8a102c307101620e41024323860e202c41c86c1040a1c62183c03b007e0c1c24783230a7a2292263c1a90b550c8e26382e1114e178418386c10e321984336866f007600fc01c803d09420f3c45183230a9a104423d85ab037a01e465d8cb5035613240748ca886471b0438c866d0cde1c742a3870700f20534240834f0b5606f46694307860e220c26382e1114e178438383230e311c1e337866d00f206a4212c4810b550c1e38388a1098e0b8445385e1007e00e4183846708f2120423d889f074e10943f287f51e42228c3768719077f19bc03c430785c2229c2f085ab03120efc183871c877f0d8417088a70bc20efc452854b007600e401e816306921dcc44e8f9d06851c1e17088a70bc21c1c2d3852511020cd445b4707898e0b8445385e1060e1c6432ec66d0cde08fa0d4c1a900f10c8e45b835b11221bbc19188968cab2234329c2af04c5178601d803f0aa615d42bc88a51146125c29f459385461a0a2b1c0bd02c914ce3f587a904c9131e459861d116d12a641c885689330d2444e443388da10a21dfc2e1114e00ec01f81cd0a7614f44508553091e125c45186ed0a3e13a477785a686273e743b94249849218ea170c313116200ec01f803d05c21a9435486d30c5e224441e83530f860d1444e42e1862622c437e803b007e00f438188590efa1f0c419862f0d720d14170889c86270c4c44e8039007a0b841aa83530ef2223444887a704ca070c0e488ab077716fc2e94313807600f41dd86a90da60d1444887c106b61dec189888287771c0401d803d10b21c0c7ce877d068a0c4c16b8883074b0d6c44843a390b20b5c7ce834487370d5c44e4399913a224416b8344867b00fc01c831f88de10a2189c03b00720b2a183c8b70dde0ca444b42e1807600e41ab8883059706640b1410982121f7c1828e348483115c11fc48100f1081601f803d0c86198431688b0839f117c34141cd892614f20dfc7e70ef106f6048807883470cec1b9416f834605f40b741a38346355c0c28db08347060c0bf81871ab9067604f878682df06040bf8d7a82db027c80641458b8218e20a0c2970d2e044e22c868282131f7c6bb40c589421522061c543029d0306376871a81570c0406e405180961e040d1403785c20532017c4a10ae21522016c0e701de136c097402b84b206e43d6400b805e00ac0168e2d0016313401b810b1ba100de0058c4d01e2043c07f8e5f1ada))) (q (ReplayFast.packedGroup 6 0x1bb436550c18c46182c4ff493d8332064c49e4adb8dba2b6a85fc5551ab142f64158adca1771b842b28870a173105c229843aa16f0cb44a550b5865e41a2859c6ad1e692d7e2ae8b5ea1630ec406850af8d9a1b3c5564f2d9e5a0d12856c47f08751cae403872aa1570cac50850a9866626ba575c32915d5429e1968952a14b0cb44a750a3896212ac17684a6a1431b8c1b4870ca13f0ca4522509d8652292284bc377212d426e19a88f2a133119c2d550978dde1c827f6c7f9105d1dfe3bf86a50d4e18bc405853c8eff21643bf88051fd9425637585fea127148c27450918d8a1afc274508f8d7612b2846c09f0915292e1948a4aa11706640b350898e6e059a843c4711161421636f86490e150b3e05082ce91a302f405d88d09b2b124c6ca50838956132c1e88596a0ff124c83f81cca1033b3c387507f9e5612aa82fd05f132941f6195832f141d41ee402881ca0f3117c34f507781de04b283ac8e3071d41ce1978b0ca0e316dc3728728a0df0d9c58648418aba13dc1b38199108141b61d58f20a0d70f1c2ff4f7189ee02f40cc8f7110cd41a61908aeca0cf0cbc832c32115e9417e1948974a0b72ab482cc329149941561d9905383ba1752827c32f163541361978b9ea0970cbc5d05045933a02f45ad50438d9a1b4454149bd866626f281fc64917a940f61d9843a970b182c5c2477f8dfa1dfa81dc199116140e61978b56a06f3e7440e502f87562b72816c6cf201140a60cc8160a04b0cbc493502192e20ca44b1501b853a1a6a3ebc1990b3a1f5c0b0501985320952808c0bd03323482805cab906522942529ca5306522af2804c6fd2011239e47c832911cd40262da877e87471c041d15003865e266a1ccc6d1017a0e6274fc50d09ee2a4252bc32914ad26ee19989ba8f1b1bf43c64abb8df61bf455d405180fe0142032c17f00c901860bf80609c3f01fc74f4cd78416387a665ccd719952f6e0138bda98bf115c2c4458f8886163a143c52118bd068e14381a2822b060c08a4f1584123c52731c3e31cc539e61f18e789beb0cd46fa4ff98106416a7fbc295178102ae0c180aa8a7f125c29f423d850e08f2434c18710d1218601488608bd31bb42f448b7854222da7f9c36910913fc603e804e9e3b0a6c78e4fef853209327f6c6b70a793fae0a5854c9fd3119414e80789fcf11848204fe388de165a7f0c6d30e02215a132c1c904c93f7e0a58f8a84c73b5c1314fdd85c60c627e7c29303ed3f2e36385fa9f8f1b2418e4fbb844a3ef27dcc09500bd3eb623287170b0d37de0dd8df69f5715f43f24fa9866a0cbc4744f0d875a2b72660ccc11b5d231e4638511119d31fe7868c7f1b2d3e9667e8c2901ee307a7d1c6e50db61b845d34f9f8aca40427ccc6130c1218745cb4f178de616f42fa4e699e2e0f8c7344f958dea139c18e4f918c4218745014f8f9eda03827c6c1b70516078a7c5c49f0a953e2604184451eb522ce03e88b30f95090e1c0824306f933ce22e85450b0d1a0604e8cf303590c562fc85f5062a1bc4077467f8cfe01dc3404f7f89fa140c2848b489c2f179c70b4f7d891e12aa7bbc49309553dc63f9881f0b3931ee0db8c7a916322c42ce4f678a8a053a78ec3471e39228e0bb808b11453d467e38fdb18713c6e17c88889e27128c3654f0d82be056465c4ef98a4a06b2771c1850992037a76dc3ef07ea3aa2757c15f00fe013274fc15f20a53a762e88c3b8d8a12ea61bc52f0a5a127425d4c35986a30ec1e88c369cc70f6c7314e998612216a397c56b10361d9a239c72f08e53a3e11d8ecc9d0f19241b48bd49cff0d5c0a74e7d87be0fac6344e7987de0fdc7554e7383763d02737c2851f21317e37a8c5e9bcb08dc7664c7b83fa388a607cc7b083e303a6f0cde107ba3792734c3f507ee3ad2731c3d518d939862de85d29cb31b1435f84ee8bfb16f42ea45f98bfa1afc2fc4cb5996a364c0ae8cc2996b057c0ac8cb49cab1aec35784ca982f1b5c3854c15881618e2605c3671e912fb60be8bec9813302460b8c0702b63052604cc09181605746154c0982be05646044e4d89223d12723c491095530860818c20982703ec6094e43984203dc60b4cfd8216041c07f8cfc81c707a47b680e29c7f3cd471ccf8f10f938d63e9887e9c5f1b948128f449c5b12447a285970ffa207231bc6350c6e17d2712cf6901c1388e13f8f409c3f03fc80c4e19836e385e14681e49c27233c19788c0870b0a7c1c24e0d814e05740a14e098dde1c6a2a1c54302a938160c3828f1fe138060be80a901c537de14281e89a3f347c32b4df586620cb44df4df1876a006c2ea4de982d60532483c335120d355e22f8631082117a62bc8f610276147c6918cab1aae169c819830d093a13a477785e90d95378e25086af0d56152c2a4813107f20d0467486289bb704c41fc854c9bab215c41c86289ba31f044068538951f0cbc547480b9072202a6e6c0591b93105c21b49039206180c4804d7b809235ea6dfc6671b7b1bac38c4db98dea1b2a6dac0e50dea12842a4888d09e536ce3148f630e15129e35b84a70b9936b620584389b571fa44174da78092367642b87e70859366637a84e89b2b156429b4d859f52211a6bfc6451afb16dc3144d7b82ce3cbc2574d778a4a1e7a6b8c6eb1ea135b61ce84389ad71b4416e836f1891359e2d986cf1dc1) (q (ReplayFast.packedGroup 6 0x1e423f860f0d420b144e250398d821c72805cabb22621d8255dc76120722aec876900aa073419c1ab90ed2072441a879c32f12ed40e681c8a510c8643b46df83f9017a1bf4368885110ae1fd441c83210c521adc2db84ad15ae13ec57850679b7e294432190ed07f21bf43688857107218a42db8a4f06522ad281cc6ed1f560d2438e4abba1da419a546c2d50dce1ca2528c71f0e321b041a4854a945b181455a476194a21d8488a832f06ae261a3b0d121080e449c890876114a20fe451686d3228a1bec1978b5710ae20e488f910316a929fe1d985d6945b1d845288abb150a29e454190430332145c6ac832906661574522860b15191d865289121080e0d54516847b0b560fe453f903922760cbc5a881c90b6a1d844148833225e18a253fca7f14f62a0c2da832921e629128a2c32f16b943f623388b0945b0fe41aa912114a228b48a290fca25b190c8965145a0721b4c8a291470df6215c416832f16a207241f58adca28f28ac513c517144d451681c913b0da61bec42b882d065e2d445a481c903322b741f388b0a2770cbc51550fd94fe29ec53c8a83208606646ea851716b3190c37d886510461c0c3e9859d1ab2119c38490fd0d3928b65428b59145a2d4c5a586d30dfa072442b882d15ba1d8423383eb2075449e23d85ab226e448a7e9cfd30d413f667ec86a0a107067c458505b9046200c3fc86e121052946893912120b60d5c528913b065e1bec36883f91336215c41c911f22062662841c4910aba420a89dc32f133d449e82d8a5106ae25c4311860b066a0ca44aa896d1182258c2de86f303de41a42fd80e51e112946890815714a211ec20385ab226e169c8938523035944de04e86a0a24f11ec29581ab22471a8434c829700f141a61718cdf8de60c72528d1372242294482d86d12276337c37d83f9171a215c41c8321223e2b945c582e320d2449a66fc0bd0642142c0cc91231e862bd45b682e319bd44ee5c8850b033202f45d591238da21bf438188650efa1fe40b09123095944de8908a5120b62afc55c8abb0da20fe442b8839223e2ad4881c5bd1efb0ecc2e84cdfa0d2337a528c32f20b62aec7be8a510c16188c54f8d99136929468908329220629441719069226e449e66f85bd1cc23c242e8842f002239a2881c6d107f2215c89391029efb2aec3688aa50a1a219452b87f905c6182c55b85bd0de61744365839d1ef944de3058ab0a2071b44286819906523564199855d151a26a45278d9983b23982546c2e320d22a3466fc4a11b321bd466f888c951b3c2454689b10b7a1bcc88150698a5e149c2508db50dea337a65bc6d1196d416e834905b226e0d5c4cd5137a0d2416c1aa913706ae25c44b081c90dfa1b4442b882d205d44de1ab8994814b02944515069865e416c30b9068a1e7062434c86a10c860a5c34482a5013a18a437982c7107a07bc3e9838f06c23f723b0c5b515ba0e7421d86990d42010432182a50c521d84133506986ae25aa82dd12120b641a419790f308f6169c5cd832d0da22eac4a786fb0a4621445b687f520d943ce05e86d117562e3437d819910a21c0c3fa877d10ce05848798b6ca11f423c17751338dea039427650698dfa0d54890905b0da20fe4899913b226e41a28a1c47b0b5544de1fc91370dfa1b4489dc8510fea20ac6ea8643017a44ec0e4902ea2830eac257513b875612c4285869908f628ca89bc0bd0dfa1b4420383f910a21c0c42b87f50efa20e41958ba1223e280c5cb913703de1bcc23d86a11fba3fdc2d55137970e219c81490f316cd44ce890832f20b7416c55486171571416e55d83f92266416a87dc47b0b4d416e82d86d11baa190c89b91390c8643ec89d51378c8644dc89c8a4aa27f0b1489ec2bd00f144ce55d82e3080e0fe489986170da23754321869908ce11ec89dc6d11546066428588b0a27311ec34c51378da214340cc90fb116144ce55683f9155e1b4442b8839223e2a9c379913308f616ac19986a1136e3fdc3dc513583320b2c12d838ea2671b445578aad153a14340cc88571ab220e419a83330aba447c47989b715162a9c07281ef0dea0c72898d0ed148a0ca45414dab885636ac2e6512f8c861a62896c2a50d3944ae30b8a7aa0130eb4368886510a240243f4882b08560974786512990ae449e41c911ea24b070c7305123891e04c42a551218822445e2299116a23f16dc3278628a23b0124215511b81420b1a88ccd2f0d31445e22f8698a22b0d5c4b3511390563c32888c4670d41443e22f8078a21b1bcc7ee510b875a436602488650fd210aa84fd09f21b22a0a84fc32f213d442641788310f661fe487fd0ff05dd40868109107865e4352882c32115c9440e0f785faa1af0cbc86b5101a19225c2550cb8d065e2a8287fc6bb095d43f6152838ea1f7119c34c50f988ce169a87bc32115951e1e3c38d9901ca14ba87ac32b13bd43ce09887e4a1e30ccc4d6507988a641e2877c453082143b61bb90eb8dde1c727a1c55d1e8543a63a384b0a1cf02f43aa50e5875a391a871c6f10be943862ae8d58a1bf116c20850dd955a40b455c50db88be1a2286cc32115a5435e19589fca1ab0c844bb50d386422b7a868c9bf064a2952867c4971dc1433636b86df172d432e3708870a1930cac4af50c785461a7a6eac6fd0b6a3752862c42f08a612d424f8416a187) (ReplayFast.packedGroup 6 0x471637e8864984b309405080770599470e375871a9eab0fe47aa4cd1855e33426a4cd490fe147061c48870a37f201429c4f3f874e11ac2858f3f1eed46f63fa8f76a37711ac80151b9874e32da8dbc647214146d61ce8cb6a36714346ac51b18df61bf45d551af907e21dc38851ad88ba10428d5c3a71e4146a62508f42a34f1bf441f51a588ce154c2cb51a38c861c628d0c8591d9e305a8cfc49307fe142c1d3846b0956108c8cec7e70fed466e2498538913b16f444e4b7f8dfa2dfa666c4931999279630589e4a33307642eb51978a26460a4d4c329066626a24f2c62313c913a678c84e8a32b016c81e51938dc61c328c8c05b076642e25a5c5171695463e2858ae4a31b2ad430789bea3172dcc2498b48a3134624551850b1505462628b851114f1461e2888acca30b0cbc893c321224d460e4a1850b124d460619588e091cf45bc473517f88ba16228bec491196d2cde59b850b0a2e45f27bfcb370a16145c4938f7f167d2cde59b851122fd2cde59b8505169145fe27c8b62a2fb13fc59f517b8b6e1914315517991f20c9c52a515d896a457425d51778c3a182455a4a938bf617d40f68684950f2a1c54d855515252a1e2ae8559150d26f630e89bca2eb03bc09251738a3a1414496517180ea160a8b7c32f06420cb4484516d8dfe1bf45be51278656274285cd0b908714486148824ea18b01dc2c1472b8aaa1cac764508389fe3562801c51921051ee637987b89fbf0cbc8824f438bf617dc23183c69773191c31486ab0e192dfe37d86ff16fd2e6637f912696b311bc024842895a313dc7a14aa180922ee250ac4cb100220224b7c61d0c2e2e623b0c1990b310596568876102ca3f7c5ac8a1482cb44843b083b10ec2127c0b28d7d097505963b0849f0a9605947ef842f097602b486284f508ce04c455090030fae25ba801c7d7200545ae15e822aa2d3125c29b5167839240b25afc55916bd3f667ec8698a2cb0a4c34d51638d8602fa8b0c32d12714576064852ca2b315942ac8b6293630ccc4d8416582ca2b4288fc46b0b2d43761f883eb07be3aa2816c85114a31ebc41582ef22ba173250bc49f142d05960b291208ef301241654165a05a05943b0849f0a9604c47ef83f9075e12ec45080ad21ba25c455a85b71b562a8c81487791072447c3148a51157d43763b0902d02ca1b4c1d788a11fbe1bf41fc90dd133216dc42c8833223e18a4528899ea1bb0ebc24f84bb1b561b4c056854b02621bf41fc90dd22af1cdc81450dd8da6228437e84a9171616dc314915714a3190c528502d82ca1bf4890832f0ec20ebc450849f097602b47ef854b0d9a04c46d588650ef640b4814860b12d940b63058a9e9b5711ec6bec015087522862de85d08fdb0bb413341658ec23f7c1aa849f0a96059486e86d30dfa0fe46be8dab16b21fb44c88961039221446ea86050c3620ac321899912be0c8456e8977073a0fac1f381ef096a22c42fc819f1e12148446747ed87f23f7c24f854b16b2106436981310dfa0ce43f68a3303922144450882b22c612d2450c6d307f2375432186050c360c845c589fd15ca07bc2fc8f0909be41a23f6c6d30dfa21444328dd5205a20ac3bd8289059640a405684b7097613d41ce903b15ba020c0e488a10fda013a6d5cd7d0ec23f7c1aa849f0a96059486e86d30dfa36ac4bf89610392214441583a915b944d60cf88ce9b571d8424f8fdf0a9628546be85b506aa059486e83f9226a28cc59381c900920ea46d551358da6127c2a581310dfa4564432883f1baa40b4876877b0fa2190c38f8361226a457e1908a1c9afb1d847ef8355093e152c0b290dd0da61bf41fc8a3722be35f423d85a70a4a42da6becfdf132a1b4c24f854b02621bf45c3886510b206643bd8833205202b405b84b722b613d46ac855d174236fc5288b970c8635f28afc99502622854596915f170d437609886fd07f242bc50c916121ba2d6623d85ab16b2169a86ec971155a42bc37e8aa310a2219486e819910561dec0b08163015a097425d9163873a2b728b0c971026228545388aa322bf0124432877b059544de37886ca96b3149489b81ac82cb0cbc0b24a17896a00743cf41658ec23f7c0b2861712d505961aa87611fbe127c2a5833902ca285c30b8a9d08f6169c292909a942f1b3437e88650ef6127c2a58131205202b43d1c3b10975059636681310dfa1a2c1fc8a1510a22194415877b0fd205940cc82cb2052285c0568dd5205a12dc25d8411051213d41ce843d0c062d6456e865b0f46228250ac41100ea114c215c5ab1df2169a0b2ca1514d20124215816522bb0e7405684ba942f29ac0248a16a2b31bf4369886510461dec428882b033240a405680b7096e12ec27a839d207616648ac855d22b60bb456e515b929614845b3515988d62cd28abcb91223e2e2a8aac49f003e454e00d84ba9ec7193c88f8f6317a945461718350a29f447c7b191309a833504417514d8926452e2488b60a29316c42e845c78b8e3b828a3c3ad196d451628583ab095544ee19a88faa263193c36f870aa24f124c65b510d83de443288bc2eb1dc14456428882b05d6129c7705107865627d2881c3331381436e0248166a0cf02e447d500b9fa6436a3b0c76115a3445c20b4abb8dfa40224e2c55d0e151d8689084070ec229443378abb201636fc876832115a2))))) (q (q (q (ReplayFast.packedGroup 6 0x4aa41ab907d1ada4b848e2882325264a2c8ef85969adb41f4922855925160fe46b68b98a5c3441c54c5289936a49746fa91030df6410c86892a906ae41f4432883f104621dc94492e12527154c2ae8db516020d9c94952e1a262165c2358b2ea5134a244da479584761e5296fc66525721a7a96ec6650c754b6e11d8260a5b315c43f252d787fe3d8a96ac411255641e2969c0c91aed2ade3058ab6a5a32c4430789d8962f1c0437e8b16960f1bfc3808b06a59f197c31d52cda5561a72965c6af1e694b263878a90a58f3fbc95e52c5864a287266ac46b1161333e6678e4919b609747074ccf999e096412f8cd4999f333c12d8e06a57f4afc75e52c386ce0d02960c7091c514afe75f87091d3546a636091a8a57b17e49178f08941b188c3058a0ca5770a441284db9894236e2955c07725554ae614882970c754ade148824ca56b08ec19f525995fe49645cc8b04a56749dc958c295058d4abe0639238a55b49ac3ea52ab80ea0b1a3b6c6c70ed94aa62df876ea54f190c34d52a5a0f2103a951cb5d17222eac59a919f17054a869398a18a53703a418e52618d8a17528c3c517230d492679a8849249131ae28890a890a71bec930887710f2200494d92a10656214c4f78a0b077a31aa950ca911c9a2ad2429c32b05ae27bc2488852a53f282c1958ab4a53b269c1958a18a0871b4c82152239f46488a94dcb011c9a2c4294cc019002e175a94bc0e523e621343c05295a4ba37d28bfc54b22fe153a949cb01145e4a045484fd58ff24712437c2a30d11068e053886f1faa068a733ce670e123992938d271147d39d658d836315f139c616f8db898ab315473883d71ce94a461ea8c76a51f3bbc7ff869ca51b46b42a7514ba40a452c5a1528ba51a0cac945528da29e282a945d14f1569029601f844b01494a26922907d25120cac538919f15314a264fa919f13bd4a1e26f8124a4d31a84934869aa4eb279c28589fc93b71b4493a49d393a60d8c4ed49c386d2270a016c02d02494a16129926f07494a0e1b3928185ae31228b9c51722e549fe548927d865627ba93dc4ab092226c2854c32f215149e61b38afea4ef01cc1c0527586ce3132874c6d121d149ce531823b157149c65d5823b163549be31f8665049949b6935869e89c328cc2858a2a89af138426b86caa4d701cc03a8688a4d31164242526788ae1212932c2a103e9498e22b869ca4c31c2c38886df06ce2c424d8c32f1361465e235859ca30715745b050d7a32e460c28c8b4893570cbc19989aa936b435c4da5103a2060cbc1958a12a4bf125c2b28f44a4bb0ccc197860b137149368c4832f2312491428590d6969749342888b4aa4b703941e484eaa4b3496457f4bd58e222f545bd8559171549661d38afaa4af0c84563525581ca0c5a89dc6c90631429e853832f2275494e29787890a4d0e8e36983a2a4a346241978321249f463c569524d96ba142c5c8524b834e16b2924c6df15e149065828ecd15bd488685092410e1946061c383891bad24d61b3833e925b0d8c489492b925624d42b2892c926724ec2aa89329beb48846fa918091ab37d419988d4a48f491c192832711c1491e484833113a13fb67f68ad291af0cd4194833311ad49164f3832b1505490e1b4924186ce2b1a91fc367067e3f0c388523d8446087c1068c46a41b1b5c90641b580ea06d20d2c1a500f129ce5398a9aa477279c27c89eea207440c55f523982aa05ca4dacaa3066626d2893c367207d2a1e235912694e72a945398a85150e3cfa91bc381062d43464d490d0a24f0e9c2858eb0a1a3449c8685235957a0acc4df49a9865e26a2916c3f9086d48ae9168513245548ce7838436923b144428e891c967b14442828b3ca463124c907522f8de217da916cb3f0a0e249a915c4f9126148a607384eea44f180c3088ab291cf0cd4473522588f2162a911c6df16d548866fa88f8a43f28e40e48ab4a0fb41f455c50a7a14e2afa0e3c1c9038e269a90ec6131579486e1198011045948663028ba4a2331b5c43b9118a42f15e46df5215947a072455e5213865a2a0a908c8791e69483e8df8858a41b1b843718ad8a41701d42c5520986d221cc81f520786f219bc38d47078e0e1c62902c493092e2cfa769c47d08ea01e2405c80b1da541661979058a2cf1b3c8b3453b8c52202c29d52038c262e3a900c6c51e8547fe1968942a3fb141454451fb9f6e13328fcc6bb0a7145e61b0839aa2df45bc8bc5161a2c22a624e4c3291391295e1978a56a3ef2afc8fac32115f147ce37a8f4ca3e30cbc54e5105865e29ea84ed10515450c0e197909c85f720fc3e8838f05f60c0c77051ef8cce36fc34d88110d3141968328ab8a1ef43dc53851eda1a62a628f5c5810e313d4613e8f50a3d3023c34882831eb1479e0e48a2ea2271b3c37e91129fdb0ca419389268fdf1ba416a87ee9e1b3fb478651e5877217d28f1c82d15b9402637e9008a3c301c440b856aa3bf0fe42338436924b1b8424b8565124a3cd28eec3692175476e3688870a3b3154c4384825904a3cd2168c2d10c5540261ff9008a3af11bc45851d5873a173271ace35071d24ae2ac855d1255474e196893a99cf215c2da8ce68933154c24c51d188be105a8e7c80b0c5147361ff8422a227444c42851cb8ffa21622c3c4ed09de11842c351c98dd213328e3c0750b11) (ReplayFast.packedGroup 6 0x1a6a499c1ab0b5d24ae495893312894dce1e284ea8a770ffc29d537185ae08ec1a2536f8dc61bec1b78cd29f9f170431d41f783ee3f3c34d536d8b824dae338863aa6d3136478445418a82105a9b3c1c31d894d961bb910ca6c7127c9b0c14d0a9d4d7e1b0833ea6bb074c2e9535b815a1da29acc3af096947de23291f6a6af102c7f553558dd619c42fb53538942103a9a8c023010e09f403851fb8dc247ec79a534f8a4a12f2030c33b0896189c030819b121d151e24e8546a69b348c28f934b803a12d2793ce4709223c9a9a4c36f05ba0cfa688c4971a214d1e072812aa59f1704967513b88f610d2759c65f0289391614e92a29187233c19488c29963057c0ac8cb09c772dac4a684fd16a90a2e14581e69a3b1b0489d487b8cfe1a0c232871c84ab0a7412a46a58dfa21ec41c862917721a94439487b90f6215c351870c9a2f11541e6477f8dfa1dfa687c5a7013e16a2685c6d1107d187e30f8e3b0bba391230fc5e30bbe3aca308c611193918363068c928c33328c689815b1a41184668e815b1a1d1836685815b1a2d180e9a2860d0c06280430389fe8c07180c3088a088c1b183430c861f17294d169a28a030c2628429a2c6210c362e7a9a1c0fb0216043461453418152037a109c2130f954cfe05084869a030f74680533d85ba0d02609c105031233f4609498f931e067c465533b853207ca99cc45b079d4cde22884450b2d4cc62ba854a83ef0a840fb4a4386520cbc5214a2381ca04b2510c6670be9268699889a1144a185c3058a211b32288a99ac1ed00f14cce0eb8e60a663188c512532f83ae4cb6779932b803a0bda994c6c5264f4a342a553258dda1c642be932388ba103a990c6c90d8613b28c0c49123014c7e37d8cd2a63b17042fb531b8876122c2048438a63308dc82e5317854208b298ac2dd05960d8c3b993139f3a0d02274cf0709d14c4640f88770b2e1a3438540c58afa0312673c6cf19cd4c3e57883211569403604d900ca61b0a6403c530b814e05d40a1530988a610c420753078b7e18ea982c6610d354c0e23787cea603198431d4cef86c233ba124c5c104914bfe1fc8638a5fb04e456052fb85ae0d0297cc7bb06814bde3dd833ea5eb02f425852f38d8e1afc18e52f18e020b5c39452ef8cc20e92976c7f31c8d3e362f892648e4b06dc3928f8c960f1bec5834b178df62c5a857c6d3215d2b8614b8ae097db00ec5f652eb8d9e20fa974c70121d14b9e2bc85aaa5cb0f1c2fc52e383263cba968c6eb0cfa1c6a8f7d1ef1ae14afe06792909bf3106c6fc52a3813e3eba948c525096d4a2e380883ea4b30a9434d524f855e0e3a1dfc66d077d3cbe24980b9095a3cbc7a551f7852e2f028c6c5750b552d1e59e8571168d460642887f5095a32dc1759149873a45247704b478a22145c5a3516f803200740b948538c763fbc2ff414786b6051a0b8c45f0b5605c421b414790a633ec0a350e39cf24a446374e67911a3bbc21a4e2b81ca44cc36487809c2b0f1433490e294af295c8fb4e0785421a6a6a7c3af0ba133ee1d99198828f0d7442992c1028d32262de8a738de607bc7a1414790a636640a34a6196e213e45ae4a4ba30239ac1c68dde91cf0ca41c2c60b149d0bf67ef8a4a8347239c8b741698c1629820a3c85303b2466400c80130ba608c411a85bf05260a94162816906ae4a2c0a384f50a56068c0dac47900f1068e85386fb20861a646ab868908ca00bc2d581890346496441f83670fa20e3a0d1c6fb1f520d9c41f911882d3214c0ec9199002608d4118829303f20be416285d30b7e3c8c363801d00321dc40fd815706ae4b440da80f1231a04bc09583cb166e06941c282fd0d2e499c229924f02d2068a17ec6c706ae4b4497141a383460bf4539832f25450bf695f8e071cce0bf46448cfb04ba22ca17ec28f0e12189c67c82fd1a9d381e63183e31d25068e6cd8d251c2a38ac7038e290302068a971c6991ffe39a2968c52f231a149a960c3b523314abe18b82250ba64a6636386bf0635488e36b92228bdf17bc36552958c1629f2949c493095d06a62a985a8828f0af41629293028e06a2945c1a7003a05cc9458154828f11e40a352938b5e403c2d448fd86ce23f2945c07908f215cc2d5528983d61a228c6c0e507021e020dad2890d12355c8c6854903694a26944924f03694a262428698a49f463434c854908a6121291cc6f30bf5461e8c3924e90a70d744294e2b9c2a4b0471541b5836a48e28c1d15923062dca8c6d2670d3211943444df585c647ca429c8531bea42061da88a09beb0d6c84048d591aa37d2840c853253249746fa908106ae44ba840c853220649746fa8f39136a0d5c37d918d25a21b4c195836710b242044f7524d88d6477e2ae8fbe91ab0cbc46a512f8192069c29285a902e6150c25b485390a635b6730801f1141214e1ad885298d731245b64853a532440c82186fb10a613d4926835718d637d492281a70b5e16a423d928b034e15c49574853a086440c6b6835723be11ec92e8df5248a069c2d785ab0a46154c911912f10a5477e6b691030df6410c954929525aa069c92e924520fa43d4944802f0a464b842d783ff08ce477a945d0f5251321943fc9289065646ac5485289a35627ba87ad0f514e1477e37d904310ca1fa41d384229adb410c8689103253226d492e8df52512)) (q (ReplayFast.packedGroup 6 0x139c6458177051632640448e7317da325407e8c8c9e8311cc6478461078e139c6458177097e314c2ec806f03fe0c140f4428b86123e3c14541e788e6323c23083c709ce322c0bb84bf18a6176404d81e7194e3d0464c830900f2038414e8765192a1cb46fb41e788e6323c645817703fe079a046c3f519410226044808d27b14f6e34b848a810f022c04393d9991e11cc60353d79dde32729eac47327754f4e1fb8ca2a7a3087c64b50418446301a7b6c44f08a2112c64e8ca526d2327a711c38b1931347e1c58c9698f70f8c6034c378026326c14983e707aa229e65090151939228e1ee8c9c8d2711cc421458f800203721efc3df193911ce0098c9b08e60fac65144739936048c1f38ca10b4a30da14cc4551942004c1f38c9a83d31a4c07040e3911a327a06fc38b191d023e6538691088a023c2ec827b00ee12fc2c78c8b004a060c0018c93053217b464a8c391032195c32d86270e12327c65288a709b2037a001c183004a0c24001874d1f423e9c00381e88007000400180e2828700f40dd8c7b1c4632441038011180d037e11b8b47194e12fc2ec803d04f601cc27385710a8a322c646802502fa3db464b80df24ce46b465086250d22023c68f40df8bb215146468f6d192e05f4452879f0a62328c01e827b083211cc650904b01e2228c06f8c8f0ebe3dcc0a1815703393db613d8293052a324c64c81bb06123db2239c17d004a1a4404784730a322fb27b6c1e91eda38025a3cca7089e11442258c9d194a327c26c8ca31f9e136478c87690ae215f45a58651168e2e342858b569da317c41854c7381e203e40738c8a8a873dec2a182f90622322c07f80e08a873b44185c3e3193903f61a7854308c222ac03d80fd192e0264603830b0b2b335c649430b9fde0afc99d8c730de60c2c2f686ca81fb0d3c07e8c9f0a8a055207ec46101fa410465140fd804a03f42ca815717ad079e25f93cf0bbe079a9e7c7931e1e0c1407041e7851a0c140f341e5800e07929e6c09900f147de1c48c98a00f0d5412a416d8882110c2228c9d194a329c8fb816d192d3c7621e80e51e3a32842208fd7878e327278ecf1d180e10f407283c7193a113465293cf19324f347eb83e119450a1613f8285192e401c64a53cf81ca10f4226844f194a329c38b8efd0b12167c9e74f1d81ca045c9e88ca1279a32647748c9d089e3c741518ca6a7a303949e853cf81ca4f3c097809b19424f46220843f193a3c2464f53cf917202742208443088a325c64e8ca502da329a9e6c389191d3f5e08c8fd6a79705dc645811b1fad4f26382856c84b3322c08d8ca2842b32546488c9704f2096410a89a2a7774eec6474f1d889a3c7465253c387ba0f449e18c06a78f0f5464d4fbd844e3ef22a0c45d0a814f161c993c38026326a806c45b0bf139ce01e8e729ff710bc8774251811605ec1284f4181363bf278ec441201a328278ac68f192a39bc3cb87cd0cae18943138c9f0a8a3c62347c29b069e05341ae824c84a31a3c2ef820904fe3c7401e803b000632546468f1503ca0d3c14d82570f2e09443e686250cad3c7613f8f4118f606ec6488f1d192905b62308ffb02da01e4650809727830fd46034ffb85460e1c64c4101991604047fd53bf86ae05529dec11b07be328a9ddc38d192d07fe00881ff1921210e1c68c8e8b1f0a3c22283c7079212fc27384df0bb232946518709030e196c2c7881710854ee6346868f1942325c14a9014a76f03240a6526380f20efc93180bea76b0b1435090d7813608d2833d06718de0f74758506787a20f5c6414b038dfa2c0a825d0d70a22147428b8920988f311c196833514e12f5638686d717a939d68258aae96270b746244af396260d8c5794e4395de0d8c5874ac586d20d9c561492d86d20d9c56244dd89ba1354365490b925a23f647e890a9843308461e80ff1ac530860878c209bff490c73a4929917e24a2581c6ff0e022c0a623c91b065e23aa620c57b017d30fe3af8f930479260e072852692b30cbc4db48d18cbe4c72465c8cb130602ec4b648bf91a2419c4b941e18eda078210dc21b033e064c4ac421b91b6066445f4203840637fc61f82031bfe3102101c2150436080c6234c3f841230fa67ed2b90cca1a6a609ccfd1826390a75bc3e71d69321664283e31d6d4ece0cc8f4aa26f127489b53b18332465a9d7c2dd06c631229d6c6fd1161288636286c114414eae237859ca753012405e816698ff21943bd81608c3331fc30c51cf87fe473c29b53a7a396132a865c367219537563678dd49f8708ec9a48fc321414e960f782329db701242164d1b9f3a3b3268ac3e31db5342668d8d08997b32f46c4815d1a2937fe1078221043637fa6b0c4471ac14e8e09981371edd32fe2858b98996b057465f4611996a18429d0c2270d353f2e3618fcaa73f32442e58c9aa73b07bc2fd86c706314e6e4468eef086d475624786b723aa12ea9ccc7ad272f127c2969395819a12ea9c9c1ef058208b261dc3af18761d62829c3b520a50f062be83c0a72317fc7848638a44f489c553860715554e3e30b8a8aa4fb0cbc93e538d886202542298486a717154c3e7538986ce217a9c3c3bf1ec14e162c080bea7071204499538196a2142c5c3537f8a22145c5a2537d930e02ec4b8537b8cde1a6a9bcc0bd15694dde8fb8698a6eb19ac95149458cd6) (q (ReplayFast.packedGroup 6 0x301c103808702f239cc0a18f2282f3002404c8c9304fe021c0018c9f007e001460380230202023464e82070bb2345c4348ca309be3d5c64580f101f23e6c64741438202002404c8c9304fe00146038207010e008c43a82f906123d5c81a8c8a81fb326422a8183030e05e46458ca5191e407427387990b4635c42c44003811a327444685d90132023464e800901fa32640808c9304fe001460380871e1212fc00185f3191503f60468c9d08aa04040028c0700120264649808711563254774888d0bb203f40a18c9b07da328c26f9369191606146524101811a327410a8101194e112c0714101811a327410a8ca70896327c21e80090132324c13f8087000a301c10381b703fe040464c88ab168e3c2210ac215194a002404c8c9304fe021c0028c07040e06dc0ff81011dfa326210ac0090132324c13f8087000a301c10381b703fe040464c844308a211246508ca7193e0a8c7c141ff836e322c21e808d193a00240028c071eda329c0ff8ca5088611246508c9f1f06223474c866b204e323a0ffc08d1fce32720f3c00507d2301a0dbc08d193a001460381b70be603a20dbc08d193a00146038f1d0be603ba0cdc11901d1026604c829f193204361c3800881fb02149678ffa813302640468c9c813302248098ca0811b001463d4089800a4f02004c009192d02162178486804f31cc6474009800a301c00480271926335c0428c9d0bba329c037808c810b001460383f51e81009e00485df0bc6329c64e8297206100260028c070446002465380050112026464985f9004e401403c8c95010a0a5401e8e6f19323e9c0028c0707ee328c7f38f6d17b6329204cc005180e1cec1854089800a301c01383c90615009e0028c0700ee0f8c26c8c9c80130014603806f052e328403c8463114500160138005194e06dc9ea4005800a00242ec85dd193a177c6498897079100260048027993a004c9e34009853200249e88009013240040ff8c92801300246498693192e0264800400988e6323c0048ca5004e326468f8009194a009c64c870908e6323c0bd8451042a02648028c951cde39cc3c987970112205c3e68ca10cb61a2c245858d04e63ba2013c45108e6323c1288c97052a4f32004c21508e6323c004806d02f205d464c8c8d27723c52004d3d5042a026480293cd192a0a5464c82ff1cde1e4c3e4878f0fb6009c3e3800906e5009e737878f1f2606ec2398c8f06ce09143288e73033603f2004cc8d067205542988545193e112c9e2886a800b11cc6478693192e00240448ca1000a009c80a40058d26325c2398c8f000a4f34013c29523ed001664e81fb0d26325c1148c91044e324c0048089194201bc65385df1c321e5c3ec845308ae327c6528c1b10c212fc645800501d100263498c97044e324c0048285051a328465381b70b1d00263498c970012329c03781b70bcd00263498c97021a4f3421e82271926009c1148c9103f611cc64785df1c323e9c0f3874d02f6329422b93cb08c232840048ca283cf324c2ef8643007e08148068c9e821b1a4c64b8227192607ec2398c8f04f60a5c14a8291194e326464a85df02f239cc22284511eda328465281e7021a328a679c89104b1335e8008c3781420232080cc8b03060402434c3e127ad0a2e2df85d4841f22e49dd4085980e0c2c6038087192e0a4c649820f052e329c2ef8291192a39bc3c988170f920a5464c8085191e0a2c434811927a521a607480e7097e139c17c8ca50e12381443487c7067214c41ef428b9916021c64b82931926083c14b8ca70bbe0a5464c80891942018c07f828b097e3ba2452c73b07ae327239dc293186e301c26cd01501190f7e0aa8c8c80df02841ef406780ce0a5c8074067991e325c7118c8f180e01bc649843d1d32036438b8cd70b123eb40338cf3193e111c64e84d91946049c3cf904a80cf10f438b8589097e03e403388a510ba3c3c39d821d0f95335e60382411da22f0a037c06700da01bc66b4e9985420a8c6498e9919313e3e31a82549e8311546504f23993222ac64a4ee3994a136412c4209813a323c07c82091ed5385e230845b194a14d464f48a7854217c40fc83cf05f212fc70045f389be4f4a105c20b03fe301a104c209041e325c9e68c068bdf22e405093ba8bdb17b42f986ca8bcf32842c7c3db1939136e2f585ee89930d547918350850b0a3465384590509130e38c86bf0c710f0e222844f114d0c161c4809d191d09661f98ca2836f118c14b93cc800b324c0db8c9d1c2e1e4c3cb872d1e1e1f640028305194a130c2648258860b324c64e81b71c2e1e4c7878fa7089e0a34078802708e6323c0f38ca101120024651811b2796322c3a683050b1d00261ec8c9c800b113c14685e701e2009c2398c8f0786001400484db194a079c650808907b21d449e58ca289b703c477193bd19150f7e14b8fae83cf11cc64783df03ce325a1efc4db08ae026c1ef8ca30b3e496424544db88ae026c03c83df1946167c2458473191e4f2c07e8c9d05420a741df8c93192a16240ff85e31cde12fc26d93cf19150f7e07e83de83cf20448fb40fd88c2314c1e384d9194603f464983f11942026c99a81e6842b09ec1418f8e83cf026c0098011261a40042fe939f042903f67a081e7194211842398c8f03fe03f413d827f1f1f4f3464b40fd98a6176423083c7097e) (ReplayFast.packedGroup 6 0xd9c38745958b661b9435e458f89fe15547df4543893e102c9b044d98516005c6d644738dd615ec22dc67b0e3111467a48877089b1eec40391f90681110e03981ac887b232c21e80b9017a23d221ec923016e29f2201c09100bd0f7e375871c879f1e8438e43c3853e0df21c1c03f1ac10dce0d9830b80e60df2182c23b22f50bfe06782fd896e0ade364829983aa0bda148c62b19d20cfa146c7371e950a1637881ef1e9a49540728df50d9213b4277927708c201e414a803303c608aa060c66101810a0e17e909c84ff490c57c42738ab2311429c425986c63b34399838e84a3460c5c842459f32091430b860b172909167cc8b9f0b8a3e6490c422988162612110c6610e35085624e8a7284270af49bd420f8cca198a105c2df0413032c17b41ff846e0cfa0f3c19b03e2079616f81b70735078e00d81bb802204aa0dbc3530701066e16f91f282f30d4c93b417781721d520b6c16d130202dc53b416d817202ec4b44149947a28cc2378a2482870a84887410d821a34140838c26821b03dc07f8c1c820312ec29540fd9e22162207cc6c10d920c6a071d06707d231da06fcbb5176e4222055cc41270601e204cc73f0f563fc423682b6811f4d0c610408d82620cec2a783f91ec5022616b81c926e208ec132815d05dd021e24e935880db102c31f406b8dfe01a6368923080cf1b1c35f8318804f074c730400991fa0da44854007852e1a5c16640058cfe1a1c22f863e800710240a2400180060014603808d192e00041854003800a4102000c0010502326413e8c950506329c13f8c9300d6001c645800300f601d40028c070be20f3c07f84bf0f96150c39a4001800e322c001807b000a301c000806d0012009c04388b88013023c64b8005180e081c0048c92804f0004002808f0006028c0138c9f191e019c64e80071916301c0348c9301121cd47bd8f751e12223425f85d903ca2172013c007191600142258449004d022664780071916001460380f9000601ec3e54069811e325c044800100ce327445b8069194d00260048000811f000403680071916000c03d8005180e02846508087810e1652044c00100da001c645800300f601d40398005180e0be40448c930412000417c80891926023c2338003000a05b4051408f800e322c0018005180e328445c80a1191e216c64b40898006021c2f78ca0810f019c64e8005180e110c2228ca5194e17c467940698006111445c884280cf001c6458003000a1104227844d194222e4013cca700ce3292004c00300e6001460381fb03ea00241108c968013000c03980a10786328465384410be23272000c005180e00246498001043a085c64b8c91003e229464d4001800e322c0028c0701fe021c0008027007a00ec64a868f191900260028c07000e322c07f820b0002002403480878006001c6458177191e22e40c28ca5000a301c9e183f3193a3f9c65140698416009e001807b000a301c0118f568013001c645800300f60014603803d007601a464a8c8d1e363daa000c001011a325a000c0090112001c6458c99030600146038023000601ec7c280091932001c6458005180e00040438c91003e326c04480270e6a3dec07f80aa8113000c0398005180e07ec10381f31925009e001807b000a301c1f487cb1172009a043cc99000a301c0038c8b01fe00146038001000e322c0c1800300f60c040474009800e322c64c8183000601ec0028c0705f2002400080871936007c6488089194222e40508c8f192e03e4047c0dd1ed2084a046c003000a30dc6034087800600146038087192e02841f48ca0810f000c0f388b901bd00260038c8b0306001460380871f0e325a003c003011a02846508009000d0236003808d193a137c6518005180e0fcc6508c970006027c421408d800a301c00183dd041d001e0028c07000e0c2a043c3050005001e0018075078d000e0028c07011a32740018ca1000e023c2308ca502f606146478c8b010e066c12c408f810e02347eb4087800e000c650808d193a0014603808719160614771408780063284004c08d193a001460384df04b1001e07e8c9500063284080808d193a002404c8c9304fe001460380870046001c3a6803f193e116c455807919320a74071808f1e11038e0468c9d007e038a003c0fd192a000c650808d193a002400383c9115601e41e38c99053a023a003cfa7000a301c0118009010e040404c8c9304fe023464e845b193e00fc3a58f73040e01dc07e8c95021a32640a1870507060c8c17c8339069e078c64680071c2e05220a1c0090132324c13f8087000a301c0118101011a327422d8c9f007e1d4c3e68207000632842318ca70d223d6412b807701fa325432c8625049d03f60018ca10202023464e80090132324c13f8005180e081c0438023037639cc61c85d91fb620644468fff0792327c65380770c4e1a44122865906ce1dac64c40038202023464e80090132324c13f8005180e081c0438455000601e414e8c9501fa39cc2ec8eee81fb000c0468c9d08aa01e415180fc8007023464e8455000617641e440038006327c653808d193a11540a180fd115632543138099192606ec080800904fe001460382071cde1e3c3cb8f930fb61f34122865706721a2c2438419080614c409e83de8287000c64f803f011a327422a810100120264649827f000a)))) (q (q (ReplayFast.packedGroup 6 0x24a428f81ad013a23ec489c32d122510fe21f8f5a91f715e4221838102a223ec6d789738272474a47dd1d3027223ce1c38da891d724a4038835906aa1a442bc8a9b11f629940c98f2f192a2a12348c51f0d2122fe309899c910b072c6538caa835306240d4451f86ba0d64709888506b2147c821807106ba0d5445f88eb11de23b446a87471eee0e741d58cf511e523ae475897303263cbc4b2c335153123ae19a8a82917f0cb445f832f026522fe812832f1272244468682d702721fc47ce92c2910b147c038835d06b20d5449488bf11d602f419789650dda15e438e8361065a24e4442891092cb254c58d92e3170523ae1969024917f22fc541833511d922fe8218965117e02e437685790e321c7447782a317320e741d388eb1da616ac815843a8e8f1bfc3a3496592e625943808335197623ba4b9cfa914c5259654c92e311f124a61ae83591c25221668682d702724c4c3f8487385ae04e41a08539214e0d842a98c7c8d230d74222cd0f035a16a2099c13326fa02e405b8a828267249c46780bd11f101c61aa807106ba390a038c35506ba39bc25083591eea152c2a980710266410c222899f17222c6c0cc870116963562222d0431cde0cbc552897314ca2a140cc87012365068605b8928826701c41aa835d1cde0d648538521034101c67ba887300e204cc27a81a08513298c196891083431e7c250934a826701c437d84a10a96154c1aa835d06b23ebc1b381a11dc604ca0d0c6a30da63cd45518c3912e104ce37d8133032347fc5514133907e207c6ac8761226901c6250854b06b20d541ae8e6f04ae14c42a9807109ea410c37d88591f3a06440d0898724f22bfc54191af02664bea0d0c35506b20d7473785530a6201c427a850b032104ce321803b2086066409987cf18f6119c15286910d3e3d5c45d81fb0889064682186fb107e21dc7f98ae515462c241b38871136a0cb436f8943050a2e2a038d0430df621647ce8faf1f8e0d9c8d788710d5a1abc19f828900e22d2455190e7132101c601d883f103e35643b0933703220684442898700e21d547bc8c9a90e71b3437d84a11eea152c2a9835506ba39bc1ac832f12ca21cc6054965865e12847ba854b0aa60d541ae835927121b3437d89650332145c6ac4fc786ce1bec42c88711f3a1abc9614faf961225f45318f6b83323daa7d3d2cb25853e6e19182789f0f411c4274f8586c64cf27bac35506ba05327b6cd0b103e1b441d3846b0a1643a42ce815f1b393dae3698d589ed306646ac4f57a1562af2709ce131eae0cd44b84f57865a384a7aaca0306562ab27a6c32f21e13d265c58b8d22622e427a0c47b0d413c561ce8cf492f3231478a8a40918b0cbc92b40bb9e8225e405d88c49e8302f405b890c9e470cbc5634f1d8ae243ea78dc3211e2b0ca45314f118bda0c72521ca4321ed3b8e0668cf09daf2e3c0cc899c9da33b2c0fc82a1260d33d60e985d6896312c467a878e9d530d649224e999f3a37d2739ccf505dd39be0a68faa981729746058aa49c87053496c4ac5958a390a71fd04d1555388e8148313862637d270cc661078135ee6bd8e17865e426a6fac36725f535ee4a5832d155935868398a5e920b160448242558d8e1b0c80c82550bed351606684b69a87157488f4d2f86de212268fd20d0dd22be256dd20d15b534162aa93a699e70ffc3954ce9a3062e0a66bc1b30249329e04f80f4994b13e482d49c58dc22712651c03d26a1328636291a8908702844214c9f86220f0a003c0a1000d32762e09354993705649854c998e0a488a64bc6ed2709325624e934c99271b446a24c918da641d2647cf492491111622291e88f431e8491548d791ae491a1f6c61721810c0e18191ec87cb0a4c5e043d982fa4d02042c45301090f4e3608fc681c7038c83383e107b20f4c63640e381c6323c1f683e518e9323e75483f318d1038e0718eaa991b0f0c6b84c8b86923f2263dc70120e931de0678cf08a6f165c7aa853698e7120c6004c458aba38fa61cc80f0ec130de238859c976b15745da4c278afe02fa610c3d50995306e05c8d42980f1b443aa4bdb8da232ea5dac36f10e12e562928f36968f0c6455cc14f09912ac609c920e955316f43ac41778da205da529c7ad1ff60b824fdc1a70b5526ee09d90491ec1260655c88690c2e182c5548d99156125a629184ea923b10dc00c843492171d1c8d548fd942e162a47ac3af1141232e049923291730eb424880b91af5038e0718eb4914b27ec1998b8c9147343c24385a6912f0bd406b4875817a0582093c013024d21ae1db8019086d21a683e832f1375218e529886186420cbc57b485d90ba2e943278ba890bb191c3248ba290b72e9c5d68645175500e601c802300fa3d5a421c45927b5206603c857f0cee15342a4814d0d821b1484b8721111219023ecc0491dae099a3e6c67102891f26377929a8f8f401c13c47ab803a00546d646878c7e18e414e86868f43141448e4799a6ee1a823cbc97f075e1e4e30989948f1f0b5c177476b8636213418e474d853e07e239dc13903260d8c7a5831326791cd61ff880b0c511cce09c933c8e13198497f46bd81ca078a0ffc36103fd1a4e2be8db48d1f128439c46638df6482232dc4f710c5196628583ab2145195e2d886ab1a5e18ea328c06d0d8a1d6a2f9c3ab21d117be27b90e48bcf) (q (ReplayFast.packedGroup 6 0x258a01ccf231481008e012852306aa01c41ae8151007236bc0118cb904ea23ca011c0250a460d5401c807106ba05446d783590016370486881fb0606169c2a985af01e212fc041806b213e348c08e81111862356c3e5830103063892005c35500e20d74012815106b2002c011852300fa06740289051027636bc52b924306ce0da41978a4080fb148c6548d971f92025a028c0e5033a13ac71584551fed008e005835500e20d7401281510a4603c42c684bf1b52008c17c80e51ab60e1c1c68daf1b2e06ac0ce8dc309d64c8477d818523e6022c070829f1b761d9c1c0844910364f22011c0250a46002c1aa807106ba05440118da88073227c8284023870e0e346d78d97033a4142005c0250a4603c4038835900a2343c2d4800b015e04ec01180e5022e026403e8e831cd639ec62b818726123e0c868830314ae336c13d81fb00710266012852300a2008c072800b00e20d6403e80a51d0501f6012852300a2008c0728d0f04e201bc03e9091013201e423c83150ba6091204cc359013101f61ac80992029008e057800b004a148c0288d0f01e2163403884bf04ae13ac77d8455011602a4135827504e202cc13d82bb00fa008c0098439114501f605d8e9a804704c40b780f3022a06e405883d91b0e32b4614807d004502c63af87671f26206c11e80b11d4d02ce291901309d502be00580250a46014468780f10b1a01c425f835502da41442758efb2266115404588ab0c7e02a47e482951ec2050434b8ed5059d02a67418e7b016635ca005c0250a4601442d48d0f026203c42c68071097e0d54057816d09d63bec054845501163af46c188ab03020f6472f87650ece1cb440d905105f205f41c0829f0546390400590611d7e37dc327856c82fb11544dd416d81ca03d47b0837e815303c403884bf06b24c842758455115603cc0b68d87030214d422480b11026205c7b98ca31852047468380a91c1a47cc656829f037905b625f80f109d6115445580f302fa0f643b3881b016205b42258ca71d8105b61ec8f0f02fa09f45f68ca30102321c0068cf881e739946b780b3830203ca057c0250a4601442d480f10b1a01c425f835d015e4c241378387016504567148d6901e714d4224872f07b102ee72f8e211b0606e461f83d8807700ec29a844923c102ce7538e9b1ca2060429a84490ad6205440b8f8119460f646318f011af102be012852300a216a4687813101e2163403884bf04ae0e1c7538181015e35e42758efb07b2022c3b38e9b103602c629a84490ad502be67180f101ca40cc08b8cc118c6087445940a99b0e029629a8302807315a401c408b9f063c64123863b0cea3bba011c03b0a6a11248f08bed004630a2028c0250a4615e42d1805101520294045838d19b5022e1aa8fc90115029601285230b46003405240a980e2095c664930904de09dc13a80191be6374c6e58dd71bce06e41088393002a00ec0948d2109ce029c7b28ded0f0a00a439140a5802a04ba028c5a30aee15e405280250a4616340288129001e04b2028c359208601c41aa8b0701e2095c072837f213e4344181849300a202a40ae8754815307ec12b88b3187a026c03c82b9149501460ad817500a1029601280cd1a45026615c90d0812f0e246d7408b8712338a012cc9503421c14494851f00e20d741ac835504ae035c348857702a2009427380971a26351c01d8029013216bc30c8d21261209bc13b827502ea352c6988d251a6a111c1cb827d0372022c9d18f50813300a41aa835d02a2344c12b84430b4606b40de83811a9a01ec04e8cc10002110469a817f050203cc7ad81151a95025e1aa835d02a20d6406b87050176018409c8db7012e110c0de81fd0702330204bc02906aa0d641ae80bb00c204e40a880d70b5e1864984826f04ee09d404a807904f6365c6dd8da91b4a366c04581b9012e062c0578382812f00a404b88ed031a02cc1c14097805202c40c6838280c305b448f80bd11dd00961aa807106ba05441ac80d703421c14494851f097e00941bf927707020c8c14a82f9035a09ec15185af0c324c2431e80610176029409c815902da24dc6e98dfd0c4e37ca030cd211a26341c69a8d511a9600ec0ba80a90116112c7d0402586aa01c41ae869102a215dc1ac80d703421c14494851f097e095c03085af035a01ec04b8091013a33040fe8d131a0e34d46a68c1f000200941408d2b0612081c7008f7b013107f61b380bb91d602ec47440259a26341c69a8d4d183e00040bf8025050203cc6a581151f123d6c7f88d5108821d0c6a38f81114d045620c840e81e7107421f406186aa01c41ae815106b2035c25f8ef10c324c24137827704ea006404a807904f60454150863d01e634846898d3d1a0e35446928d4b1a6200940dc806081e702940ac8ddf1be6374c6fe833b0c4e23ac48740a59b2e356c6dd8da91b8a03cc052411587161c946cb8d5b1b5e36946cd8da91b3e03cc0fe81148e4b00ec0ac80a71ac6377c6f98dcb1bae379c6e7802507260c240fe87248717348469e838b1a6923ae05b80b914b1068628f835d088a23ac494851f00e20d741ac83550af2054447d891312e6064c49d813914ca0e8406b81a11a25299600c801d0c3125ce489851f11f60d54038835d02a215e4475892912e6365a489c3550af2244c47548fb80e20d542bc835d11d6) (ReplayFast.packedGroup 6 0xa3427a935a8123124c09c870100d61d542c8828c81070d54041809106b23b8c05d40838122008c0388083065a3b8c49c40838252002c0118083012202dc77191fe8123020c005802300e204a41ac8355035202940488b731692462c7ef89b50272009c0f78b8724aa0d840d040b783321c0405b41a981760cb449c8943124e04e49d984931c461dcc4028f9d10e506861d592fb0e7a12ba048c0a50656020c01180710342434c5a189f5004e2de41d5850b0c2612c40488b80834304a40cc80a50e02020c05bc6d3051902961958023001601c41aa8b09160a2bfc4ec8027161a0eac65f40838da6008c1ae807102520d641aa80ad017a02dc0418133014a0b5c380802306b2022c92280e503de0c5c1b08494816f04a40058023015a02f405b81a103321b4c1ae80710bb20d641aa8257093a33c40d8893912221bfc16b813903460cac17688d502a2362401381ef04da252c6c58d8d10aa16d481641a1969233c44a1412986b20d74011812912e20cac4af8027132a184c4ce816983a24e4a094c35906ba008c4b8835d0046435207cc6ed120a0f22048c1c32725008e19783350342002c038835901221b341aa802311d223bc478870103320a32011c35906aa008c4d5835506b205a41aa8359004e185c52f402386b2008c473835921a2009c19486171499008e771807106b2008c19981a88047002c1ac9189034201c404881390252343453c80230fae119c2388a8101f24a52094c3590ff61df4814812883430d641ae81b881230d64197835d001606848c4809103730ccc4aa835d06b2182c4b68617004e25aa048c00b06b20cbc0488199025103e63338d71192e1a7c1bd82c2812301c41ac832f01f20ccc048813903510246199807106b20cbc04881a9839626ca048c33303420cbc1ac8091135e185c3058a7b004e29f2048c32f00160d640488129936a185c3058a9d004e2a7a048c1ff0926002c1ae81fd04e6154c2ad8129012206ca094c35506ba01c40d4815101ca0ccc19780ad06b2049409486f51b22495438e83871382089c6c74129835203941aa835d00e205446a98333066a0ca425f8129070209ec14f860b03d2362a094c1a901ca02b409281290dea0684197800b03721c641bd803500f20efc33d8905048a494c362935c83ff0684005807106ba0d540d881510a5e365a0fed19b20f61d82048c35906ba002c07c832f034207f438082bf006a027c04881ff14f2081c533843b003e08d2103c6cd08d640ea0ffc00b06b20cbc366820703fe0e741d3843b14d1081e2498359040e3ddc8a2839d074e10ec53581d30469081e366874683fb0ccc85481b3013e024436681fd03ff1d1c7bb41fd873a0e9c21d89ac8397185c3058a95004e2a5a0dcc359137a47bc30580398c4626e2011ca8506ce00e401141a986520d641978617149a0d648688027070906860568359065e068467886172135068624e818d876a12ea0c5c6711c1207fc7e740f9815a03e4678835506b23ea207cc0f906aa0d64038832f14b629640c5839d1731062e1ac83550c2e358467a89aa830f11c481d40f986aa0d641ae800b015a13d43b480f9065e296207cc50d12f602f452e408b834633c484f403994f2156453b400b80e20d741ac8355011600e407c800b065202b46919043022e2c1c1908abf153225c40b6c1391f0d002e01c80f906aa002c27a808b022e01c41ae8359030e0c8455f8a9912e204e442787c10f861dec43f816d03523fca0c3c329007106160e982c10bae1a6c0c1c3bb02fb00643e340f980720d541ac8f1a8107298c041897c80730d64045835506ba01c40058039022e295c1b3817d0aa6060c197897715be04e407c8df4830729244b1802314a905f627a8117160e16a40c4817d015a348c0c18051017a427a0c1c0ad1a4629542888a4482fb05f4524896314aa1b34146417d8606014409c83131e95045e3768579079d03e63e087c3101a21fc859853881e70e0414a90c6815f11547a940a582722d0c05e8a98811703e400584f50116045a04cc3550131022e07c800b09ea03cc2bc857701ca06ac045812b01f206ac00584f50af215dc0728079014a02ba0b7c5d1048903ce1aa80f901ca002c27a932101e505b654c8f4b12e103e600584f506ba0d6407c84450af2429a07cc35906ba01c407c8c9506ce05b4099816f0aa6384c0308451027201820b7c35d001613d4222416d81f20d641ae80710016325427a816d0aa611120b6c367030605b40be851502de259a0b6ca9912e223e40c9816c83070cbc1968927119e24e409c84931ba237d20bec8c1004623ba0b7c19312ca05b61b381391e961dcc7678f9d1f4d02be37a80ae81f3002c27a835506b202ec07c80e50dea03cc364932109de15e42bb8079022e022c052812a822f039408ac129001e288a07cc1ab0b5e026c51140f3873647cc14f8381110a3d8205dcfa9051102ce6298e58816319d40a240978272124c012cdd12679008e09c845080170094291800b0b4e16bc0e585770356008c04580e50dea04ac04b80a5015f13bc054c0f9053e0f4a052c0e506aa078c0068c5303e20c5c04ccfc91f35025e0d5807881170d540458fc90646005400d827881174954986801500360f9413c4083817a2bfa011c07106ba0d641aa8303004625e409c902080fb0c844b84051a1e6))) (q (ReplayFast.packedGroup 6 0xb047a041ff88160512041d3590d8a1d62027c35d06b2020c02781a903a630ec0668e1283530d741ac9100809f0d741ac897106aa25f438086d30e060d744ca804f133a06a40fec605133103e627f84970aaa38ba027c35d132a013c1ae899106b225c41aa897d05ae1c04005898901f207f44cc86e51acd03e64b886d308e203e20fec7c306ba002c4c4835512fa26441ac89710da61c0441f88770bce267c0e58851009e0b5c4228471116213143e741cb86b20d744b8835512fa0b5c2d885b51336062c338863b1bca25da041c04f06ba26441ac897106aa25f416b87010da6002c4c4897f0106265441f881f10ee179c4cf81cb133a11bc9d587cf0aa613042628d671dc226642da8dbd0ce2266a0e5c35d001626241aa897d06b225c43698701107e21dc2f3899f0c0a47bc4cc40f9916213043e7408386ba0d644b8835512fa0b5c38086d30016262404189990dca03e42d885bf1dc2125c4c581b9829a4ca207cc35d06b225c49ae90c8809f03e402741a986ba0d644b890c906ba26441aa897d0016262416091ef0d42267c23384ff0dc20d9c62240f986ba26441aa897d0e020d644b886d30016262442c8ecf01f226741c4870f02a347bc4cf40f986ba03863c9808386ba01ee1ac897100e3009c864404f86ba26441ac897106aa25f416b87010da6002c4c4899906560e244af84ff00e2262c24b85551e8a38bc40085b10b6620844ca911f03a6013a038c35d1322067c467807100f618144ca407b801601a2038c49f06ba002c4c4899109fe0d544be835912e225fc3028995272a01c42a4854f0aa604c488f903725f501c61fc81d306aa0d744be870106b225c4369839d1b0a267416086a107763fea034c3af2731013e3ac897e80170d741ac8023009e01a403d800b130e0c84709828712ed002e1aa835d004601ec4be870100162644038898b00d21b4c24988510fea020c8a2899481070d74011807b00d2020c011835d001601ec4c880711316175c1ce8cbe8107074c864407b8016008c0388069009e0d5403d8b0916e604e41968fdf12861bd41438b49231602f404187bd0f821fd43bd880d095e158c0e6839d083e01041fc8439164d020e09c92fb1bea0d841c48b910e3a3d2c2a991bf0ee501ee011807100d2020c883807b0a1601c41aa802301062c14380804f16f601a405e860521d23c545bc408381c204c4034807b017a0664011835504ae04e404187fb0fe61df440f81670642010456386f50a1616648cb859d0f4a06e42a98afb08ce11c4827837b048610dc7828661192e2f72041c07b00d202f404140e180d20cb41aa8071004601a40cc807b017a21d43bb87f50ee620147ce832101c20d8407c827f02a234348cd8ccd09ea154c715895282a32c147118b8281f30d54038802300d2066403d80bd10ea1df43bb87f50ee63e740708361104e1bb438e85530a161d82070d2fb160a020e2858d0c80f7008c03880690da60d641aa81a901062d0c57f86ff02720cb484f807b208e4bea045c6df0ab23cd203dc35506ba01c4011892702a2039437a82f915fe07ec25f8361070e0d9493c925516ba07ac38d871d08ca01e403d82bf006a35546168fe501c1020e0d4802306ba01c4034804f06b20d540e581fd065a020c09c8302810712740cc808b015a388c1908af912121bb4290815301f213bc819800f010507f60e581990016008c1ae807100d2013c1aa86f5050e06c40a8832d1272253409c81fd015a1da40348023097e0bb46c481d30c0a456a0fec13903324ecc711877312a63e7497d8361070e1c6c38e8d8f08ca07a615f82b900f1072e034804f00460d641aa832101760a1c56341b983321d843d285530e3a2c6a0d4c04f06b206a446a828721a106a60118ea8834316cc0bec3ab192504a60ca850f1e5d02de09c8f84814b1b3c94540839b2630ac1f08d9680d301c41ac835d00460d544b88a9914c604e40348083009e008c1ac8ab500e2002c1ae835514c625c45518199153204e403480a5157a02dc4c085b7103e21dc2cd913108ce2afc3768c9702520d8438d8643077e14ec6e68a708253008c1ac835506ba01c40058069014a2af40278ab514c625c45518199153204e405b898110ee44c455f8c970dda207c2cd84670fa216dc1c782a50d3e190c337853b14e2372402c9262816f2a6455180b7089a1f4440f8877071e166c15284670d3e190c3308bd5157d02de1b0836701822afa052c97115460664052881f08e2166a052ca6312e22a6409c8083900e14e4353928a80d30d64011804f00d202068bb8abc80d30d640058553004601c454c8aa30ab22afc376871d06c20d744b88199009e2ad403487d1071e0a9438c86430ab6155c1aa8a6302721bfc44a889304ae1a2c33089810b6e02940fd8083215e219466c877b04fa0b2c0408f58814b087c4df408383a605f467a406986b20d54531835d12e204e43dd83410d524a2a027c023001601c41ac83550de204a40418aa31532298c0cc813900d2154c2ab855b0ab22afc38e8dbf0e320d8432186711302013c63d838f0d524be43e8404f86b22af41aa8a6302721bfc44a889304ae48d415a82a9004e1d2c8578aad0e8221946ea877b07fe013c165406986b2008c1aa8083025201c4005835d14c62a6409c86ff154606640a8806915063b8c0d88bc91ab2) (q (ReplayFast.packedGroup 6 0x8a439288e7048e1784798881891cf19841148c15049a1afc14d822091831bbc3a1472580ee01d439248ab8cc23f0438c86c10d7e1bbc2a588892601229e098854c8cab195439748a38dde1c1a44fc6610aea1cbc3a38fc10d821bbc9808889266122160988faa90eb0b742da823b052121ce0a6854c90b71b0c36382211e4a4c02429c47b108b43ec783891c904f1704429481b90b221945cc880510460e7429b48179e12214a40ac23b1d8920460f78c9c90134c8c4c247e1a60a1f5c34c44c38cc21a6498284c30c72204435f82208faf1bbc70488110e311a363468422863f0c7c0568189008205ca3e5cb37196d1f1e2e086710c811f062d990ce8eb7102c246847f098a083c125863c869f1d6c39c840b069e18f477e847f0f2f014c21b4793876a37c425d47858032005c1454777a546001c5e647738ee60d3c3ad4773881601b431e85c117851d9e3b885488ecb1ce49ab86c50ea91d661d984d88eab102c0368bd70a991d1e2ba86c50d7e1524318872e8e8715d418a872e8e7b14843cf473583564632124c67104911cbe2ba87188e5b1d8479e88668e5306cc83b4725881a2062352c6711b791a462ba85a88cf71d2420246298dd60f7c38c83610c860cfc2e3c6b90c55164637f8ee48aff1244603456d892605da2b5c3d71bd515a6298840e8ac71b2425d455b8b8e32da2abc353079d14ee2e086712129147e2bf8f8a89df13bc307861b172d13be50186051415139e31c863f053a0932262c47708fe01e2260c3af1d3911361bb8220889311342f893a1089a17c422444a99dd21a62228c4511a1112563098b18889b00cc226445592de2e6c3098ba888a332f40af8159195d113600880130bfa110a225c7a925b5112634c827700163ba2221d3450c2e3e443118a0088830f5475b443f8272249220ec6470d490ace15582b314790f9636786d116a10f8636d8ada87b30f64194832513dd0f664e3833315b107ce15081f287170e2c57683938666272a1c5c329064a280a1c2caf706c62c621c1c383064a0ccc4bb438392ae0ca44af43658e36162a1a6c4fb0a1a27a21a0caf7064a2842191ca11055e269a058c5bf01621a1a18ac71d0b52329c2d3431380360c2600e85d4859f2a8c3c78b08814700d40d580a28587120434f42bb80e615d4121c2430e3d0ae64a8832d15790ad637d870116350aa607f80f718310a2667f810718450a0673f835084fb3fbc7af831884ef1a6434d80a11f8909ce77d922e84db0d340a6426b963a0eac5944211891a469439c41fd82ca0b82059c0b31df5072e188874c83531284276415189f22dc2070c85d10b5023623d891c80fb1b0c36385f680f704e439a407185821a6a027c35d00f62664038899501c201f44bf804f130e002c4c484f9075602342da899b1d66197c20581cb131646f43de408d86ba01c44ca804f130e0eac005898909f201ec4cc80e109220d644b8835512fa0b5c3808c930dc2054203dc35d00e22654005808d131101c61ae800b131201c4372807b133103861ae800b131201c4372899901c22672038c35d009e261c005898909f212441aa897d0e0206a465b835d009e261c1ac8971075601c44ca41a986ba013c4c3800b131212441ac897106aa25f416b87010da626646b389952292062e27c917c811b1b94027898709220d644b8835512fa0b5c3808d6680fb0d740278987001626241aa897d0e020d644b886d31215013e1ae807d009e0d6404684b50a4a384a046c35d00fa062c4ce826d06b225c41aa897d0016262424f81a919ea2654046821103f902364bf898b05ae1c04369899b011a2162108d2cf1d6609ac952418b86ba062c3c941cb86aa0d744be835912e216d40e5899b133e3f3c1b3931883170d741ac89710656257c013821080fb0d741ac897100fa4322046c497100a34442a98565133e36fc838899880fb0d741aa897d0e020d644b886d310b20d74005898904e6125c046835912e20d544be82d70e021b4c7ce807d0b62170439486e5133101f61ae804f04da09cc298827700fa25dc0058989092e02341ac897106aa25f416b87010c7e08dc19f8367133e062c4cc83b50dca359c4ca4277a6463bb420785a70b5601d477c407d86ba0d6403e427386b20d74027898b003a35dc70940998dde15d438e408d86ba0d644b890d506ba266c139835912e20d544be82d70e021b4c0058989011a262c24b8099133e1b84770409986ba09b44bf827307fe0d640058989092e0264314864312e21b4c37782770e3102661ac835d12e20d544be87010da612a2046c09909660d744cd826d009e023437785750e32152413dc45f082102361ae826d12fe0d544be835912e2002c4c4899f0dc202344cc8027132a45549c988be81330d744cd83590132384a13bc5531dcd09ce2da85b7132a009c4cc409986ba09b44bf839d009e0d644b8835512fa0b5c38086d30016262413b809913321b942db8d45091e127c394884513161f844048d1107fe154c87c8422811b16dc16b899f06ce193c7b182910e1a0ffc43b898b0f76127c0468df4813307bc379831903a209cc00c809884e711cc13942778d923512139c6f303de0c641bd807903a20afc01a822a84df149411ec3b1047909b61ae804f06b2384c4b8832b12be1494103899d08321e5c11ec0cd097908463048998840f) (ReplayFast.packedGroup 6 0x2a7a04fca9511be01f404f8b1d019e2cee0ef8762963b2a5492e409f952a237c03e8a95028e2c7459d80e50796027c2eb801b16bd027e00e8013013d2d7e008809f813e04ba59dc07d152a2a9c3b7409f8366027c7344b1d828e149c0729297154e0b8c2e98313163a495493b801119ad2c760fa801112260492553c6c7154d2c2e1da85d691bf0cd446f4adb80222aae00985d691bf188c30588de8f6b0ebc3da9358954f1afc3b54a97952e01f467d807d14fe077c46a476d8eda174a552c01b0bad2a5e03e83b300fa466454b4a9d898a10ea54bca95152e01f469985d70982149c0a381dd0022006c097891303663ca4262926c898303342604a9780fa2a5c54dc521010d2a5e03e8a9501ca2a5c0598f7c952f01f41d980e50dea2a5403e85d70ba234cc36286c7152e47cc18d81eb044a4a3c92984c50d3a11944374a9780fa17443638a95252d27e6311860b13f12a566b6807c951701d40d9492fa70e248e89f84810d4123b61ab88ec8a2b145459d85091245145628a84fb125d26ae2489146928f0d9c85d407d8c1601f430b89ab065e0cd4553896f128d2a161ff9128950344e423d900b011929de30b8b8494d71c0465b4a6996ea2e4a533c0bd180d1f8633087e094cb22c41f38cb694b744fc03c847f0d41296622b8698948b0e242cc49e18e0235646779074935b1c044d649b79f1611749b149ab80fa0fb2499c24d0c79232e4a280788f23197c34c46d7893e1b2a2f5c00f097513ae976887689bf1bec2ae86cd10b221943fe87f90922308472344a993c214044f143b986f601e213bc37500f101f61dc89ab0d9a01f426f84a90bd6232c067876306a645548f78277063a2c1c2758643234117ae254807d135617ac33386690b1201f426f82df0bd626ac333866b0cd2232c36b84db0cbe0d4c1ad814d094601e4105854d003e005c85684108daf0b7c37981b7063112a62f584a913560ee42a986430cce0c7460b879110ed12a626f84a91196033c29286818ec6007c25e44a989be01f4254852b0bd626ac33586690c860ee46df831d0dae1bec16f86f30d9a1a0418d836119a51a0608c84248bd7137c03e89ab077209de13b823e895326ac68784a90cd219ac03c44a9935601f411f81f1095113ae18e86230c2e2d7c4fb4425884a01e2254cd0f036a169a11fc4a90bf101f61dc807d0d02137c16f84eb047e0e6c8f98fad0bd636e2465c3b9047d1a061dc89ab1b7e137c275866b03ca08fa275c4df077226ac275827786b209da275c4df0772066c11f431d8c460c7226fc3b906660cbc30b89b6818f06940638124863b185c502407d877201f4291823e83cf232c7a0407d9356485c1dc807d03ce08fa139c5f109d508fe19983350c2e237203ec9ab00fa19ac33483b911aa08fc4d58241126601e211fca45135501f64d5823f00fa167c34c407d84e626ac11f83b900fa07c42918359063a11e4966431d80f2120434e86810b5501f603e823e84e708fc29183b911a901f637985f900fa137c18e423f935609cc4d59217047e079c1ad8444847f26ac1dc88d5047e09ce13981f10bf201f47ca4a49a69612da522c66b0cd2217e687807884e7090434c423f81ca09cc2d3937303e208fa1dcc9ab0772280452c81ef05be217c3338dbf1f2a17e2520c47b21f61e643ab4a0183de03948f9925520d201f4333866b07010ee64d58a5f0772296442fc1ef0de629221dcc32f1356297c42f896f271e0ee427d8a0122550ee64d58a5f10be0ee453284790d310ee64d58a5f065e25bc52d938f03de0ee45208617152929063358669148a1bcc0f788d11942299c5208efc94cf15240b2838094cb07bc9724a5f83de199c6df8a5da0c617e242fc1ef0de6217c5248a5890bf0cbc4d58a4512de0d8452d938f10be185c54e485f8aba217a52dc617155d296630b8e16949b0fe41704a4b806608c2524c2df06a60c647e4921a948b07bc3798319273a01f4231866b00f2290689f8a23806a4e924dece1f04cd26ae30b89aa8773125c37989bd0aca1b1c1dc4a01842a272e066929089971bec87043b98dae1bcc91c85f70772190c2658fb7182d156e248855a938f06ac82449c18af20c520bbc49102ed26f62b2849706320c741b080d923f526ce2ae86cd136526ee1978a8a9373244c77a49b3907e4c424d7c6fb0dfa2e724d5c61d135526b637e8b0a9357110c1978335155625bc4a4498586ce25ee2ae882492e7124405e8e73095925be0ea820a85ff149417f496b88f644620d4c5710351259e2a9914292cb1564438491f819e35da3ded33b2579195e11b86568a7b08ec29e40df8332012406f441f9b7e247c6b842658b6a1ef43df882b0f4e20e42e68265083e18ba4b1c8331a05202e09c8497101514f61ff849702723cb429e49578a5a1e7a4aac01f05ed202e4058d0292770fe42a7480984421c647928808902f19c42e087cd0dd6205a43dc87b0e350c5618a8718926f033c3b1492986c2019a492c41126c1247e862837c922701cc0d9490f8dd619c439048fb80ea06b22c0c58100f110866f38df91be5106e607841b0842303222dc6ed0b02116a479c37b25a123c60098230842b1b1410a48ef845a4f3411848eda25e032429280190979024e049805e91d7012466448e985c60ddc1cd48198aea1ce2392c57508221532114c6610816)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x350a5afc1dd18750e8629083a0908b148c23d8f1d108929d62918a7489df148c27745578dda15e42ab4b418766175253ac1a70ead24f624b893c89f713ec53a850114f12ce689f869e9653023489c8f4108be44fa579c5751b792bbe29280ef02552bae36385d295cf077c54441e783ce3bfa571c49f251a3e2a554c1c315512b5e297922894df11ac5374ad5911a0312564c47116490a4e14981f8956316dc49e4a8d866a230a544c0d5187502ce2de80b293831b4c97844ef8dda27021f6c3ed09dd1b6e36d8d1e84db1b0c1364a7788f610ea482c6ed12090f9636683e4931b1bf466c428d8e020a322c7c6ff0b1d25d637e8ce68b2b1b3c2ca45158a2a38ea49ec6d3151914464ba930e89c3144427048c9927a23240cf898c944f005485c45118a22289a534d363136f10440a689b684db1b241369330922b0eac1d4891480b7016c0104a5d9b7e199c6468a5c8a0b14142888b40949f16d41484a4d9e323c1c2794a358d9203543d1448989121a12503c64323c927ce32389c493cb15e42d649dd8aea11cc6de867d098d275e24b85651561164e37587428a1b1bf42bf44fb8a1a13ec544413b8276164c7b0468588b21a12496c92d15e526960fc82328c1b18346588cb51b15264e38086fd13ad263e2be83ce8c471b64311490380c20ca419a890292d708cc70381f892bb0eb464946dd8d6e1732011ca4d06b20d6c01146238db61b7456b402392ba2b24960860b0c46008c0308a4e92bb2b54526896b132627e4305862300461b344f289a512ba27744c78a07074e1bf486c8b99196e0fe44f98491005e27b24c9c96b15aa182c30b80230d9a2d344c98a35165214441d38b930dfa2ca486c8cb707f229a4248802f16c925ae0118ad514ee29344b589f983ae174c363932c92d7182c311802313ca27e44ae89dd12d6281a53bc60b0c2e2d344c98b93165225ac53b4ad586522b2430586230046018467d89cc9593182c30b802300c22b0e1948ae6949f0ca44e6498f87e20fac3058623140e1bf44c7426b874e09aa526c60b004627c60308975865e0ca4527491f8aa62932483c329120d09b62ba826c80470184311861d0046247c30b8aeb266625d2136c26d0e3925d630e802300c2218a48fc06115910c7668a8e6318d20f9c63a40238046420418e835b152d0e4e97b8876863b008c54b897523de2b0c30b86230d9a247c17f8c7707260c744f591dd13e125d654b91ef158601840118617019e0ca44d786cd12ea2b8c5778517033243846788ad482ab0554567c575079d2b2619489ce94370ca48c3496b8dfa3db2011cd6d004508fe34d8fbb047d1be616e853c89bf08ec65b86b719b1008e03086170c3a2bac8f780610046185c30e8aea80471be401143e18a0a144459c40238046185c54b8329135e01841f08ad515de2b3c24884df15c625ac1a98ac492d7342c65b896b074e2b22011c61d0c2e018457591ef0046286a595c3a716550e4e03083929437286c561c61715852c760f6921a95870184532c329066a240250dc0610c2e286c1948aee94371be40308a9706a60dfc030861d0c2e2b14575832900c2185c50d8acf15d22b0c5328ae30a4629041db8ac9074e3a2a532c6fb0c2e01843668c490d7629941ad819912e92a5e30b89a980c24162254c669078a17e2055c061135101f653686ef0a4a02aa030c4a900fa29f40304a95803a3bca491c6ef14da3104491807880c301f403084a9152a2a5c2f04ab7857e00d411a4a9783b2237e3eb866d152d12a62548ab711be077c03e48df956e01848f7820b11bd1f5e34c87d70d352ade03091ef24b92ace363876a953f325c54bca6d276a01e2497cc97125d25a6072896894db0dec3378e08941b2e548ae462d84764dc46ed862c925307641dd4061925201f453e806100fa24a46cc85e18c3a182c2f04a09823e169a494c06109532a5425448cd8d7e1b1c074876a8bc30cbc559448980e601dc24444a98c4618743058a08869b0d34254442b8b7a07742e9418391f616aa07ac4650855027e35082c52245018603e8061076a175c2e886c522a5018603e80f503b201f404f80f51b32175c1dd801300c21a8434d822f08f24a22030c07d0ba6027c07a8d9903060eec3b882a50bc21a647ec8d5708ca018446692af06c216ac2a4818916fe1b3483a48cd87763f642eb80e90d3211947ff80130b5604647344061813e03d403e8699028e36641dd8fd908ca060c2e98d570bae3ffc00986bf14fa007400c8771005e424c0a788fb16fe1b346238e13214e184403083e307b630722f0c0f5057a0b140da809e830744e47a08a81058a083a07ac0f503061a84138809f00fa060c34c80f5152a28344f2896d0ee2175c2e983bb073a3ffc7ec846506b21784466892922321fcc93d45e18d7e424c46a418381ea01f42f0869b03ba060c2eb45e1813e11e42f080f4931f1b34311860b134a25746d389dc81eb01f404f8d6d0ede1b1c35f896d131e1a8434d848101ea0c624c7c07d013e35b43b785bf12da019c14a898f255a1a624c7c48103692336311860b0a0a27b221ec0f50d35018621e88cd150a01824b6c1f524ca459249fc98f0326066449f409f80fa027c960807d013e29f454a8a6d00fa027c54a8a97028e01f44b68a7d85be4cba536c32f156d25b637d860b065e29f4536896d1eda) (ReplayFast.packedGroup 6 0xd6c50d8ca9000a4ae45328ad719c22b142894ce19da200cc1154a65890612ec68f83b5122d286e1a98359023e0bdc36386c909ce0fe4241837f06b639845628917076e0f9450d82b519b23a247618149133a43645994a1b9cc20d4c1ad83590906047c17b86c9158a245c1db837f143614bc0198021012608d248bc37f096e12ec29080190362004c6928c33122e34ec6ee8ce114ca057c4674a658c2e2992692c52101cd347e25b84bb0a4206c40048013125b039c609411f86a60dfc08f8023162e37fc4968c7d8046120c33f80e117e63a9442c8ec31d9e2eb48508af6925b0d4c0118dff09060dfc1ac8e6101aa0edc5a28cd91d863a2208fc11f07760d4c1bf80d5166e149c56286cd876e286c66c8e8a8a270edc680411f823e0eec122411f925a0bcc056835306fe0d6c3788e610b82250436584a1160e1b3408f81b10a5e31f400785128d9b286c27a86cc925b0d4c6ff8d1f0c1624b268fce61158903de07b8d749a2b253c48d894b2226249a684cd0915f50aa65ab8b5d189a2d52144c2a9051109767258e1104ba3372689c32715e934265658a251d1e2cc2683cb1114722e8c5d38d6b15e12f5e5ab8b550c9e2d722efcb5717ae2bfa2eec5df0bba38ca680cc2b1d0a0f9c7484cff83ae0a2a66bcb0d17422bb451b8cd716a133e642b90e9196e20b42534297852e0b3267bc4851f6200d409746358c6a094a67ad37f2701321601a81ab025931e637d8fcc87b732141fa83db18f117e62fc8007046533be27c8b50969b182c30b8b4c9587182c30b8ac2888343742208eb107b63aaa394c5270e51319609c931487bb319474a83dd1d452fae62d8cdd17d622ca675c61316dd313e5838c4e958b2b1430b8dfe823f0edc241811f19b3336466d8b50823f3a245438ec3023e3b5c6ec4ce98c2e181466c8cdd165e28e40248998995f008c6ff8cae99c7214485e8ce299cf312462b4ce595ba1152149c235052608c264dc6bf1935338e5ab8b3113562db2657cb0d15da2e6c16e8cae98333364592c60515ba2e8a514c3b709063b0c7448e4f1832336466d8a289437120c1db8a1b1d163a8430b8b2b08e22c9266dc3a707562cb266cc3a907562c7a66bcd6b173531ae5808c6b145d32be5868c49146d2d3e6578a2a8d9b1b3442887f50c2e18745a74bf184a216145f88db11a7e33940ae8989133e42ec4c54cc596e22d740bb899e9983064c6464cbd866a37fa65dcc81191932e65d38b8b0aba2daa615c3db07aa3a224a4c9491855241e1938aca8a3b1874483451382161474463851315a62bfc39d8b42995f2d5c6248afe98c73a2c1f78c629847320446149498c3a185c4a44103995e25fa07fc1031af203fc63141038206043c6114c0f9d42318c1ee8e9297df008c405410d855204346078c228217318c0858dde9627412c47289111212253c5f78b12996b008c488890905ba008c00488e51222252c4a78cb18d9e3122657cafb15961cec5914cad804630aa619cc33021603ec6114c339abe03fc6194cab925a18145624ca987923ffc44680771265328e66288c299434b3c2e08eb30cbe4b1a480c94b0652240264dd26f0c71323619a8c87864e25da495c58512563a9a63ec4830a5e412c48b8ea09017253c4678931127224444a5891b1016239245cca3d1172254263ac6ed0cee47aa04bc09716a131a637f870116090016126800491732ccc5ad899d173e22e45b745158a2a31a2637d20d10e131b658390e9167e2d744c38b4313ae2bfa5bbc94d16aa143c5c54b4f969e34345bb456d933225345aa856d16f531a65bd8d0d16a92c3e3808b0e989f313c5d04129933a2d6c5c08b1912a204a45c74c6196b62e645c04251a3060944674855516e12d1651e8ba916322bdc5ad8d6b17592cae5958b4e964b2d141d38b2498af28dc3098a3c98a312545864c4f932a2de4586816d15d930a66148af4987f0edc18e4c3d9d862ccc2358b8e87e70fcc67b4c0988ae121a100c20118111ef63de83f707d60fc46364c39a1c639e473e43d198720f441eb83e91d2130e67448c5b07ba3a12618cf6108b204ea463c8c70a2614744c34c1d87d20f7473649418b8244da48cc435111a0c72466c5bd1199122e02b848a8f7b30741f383ef1905183632f8eb30f7a4b3a228c65f104d080622882010c190f4662e83d118c10fce1f983dd19d519ee33d8752922f24644a0846d122d30b67848bb1074930a65818bab1736266c58a8c2916f930ae4a88613129530a6367816c923311ac23889188a0f45cc2834c21844e3f2a543cec316662d6c5438b8e983f1b443ec4005800a18ea60eceb107ea31ba60ccb57074e2cc259ecb3d16da13e45ab426984d2448260bcc4f07a23142607c10701fe3402606c9ef077a282a605cbed0c262d9c5bc856517412fb65b78b810aca2eb2283c5070a3213fc49845079286141c5b140db81b62bb25eec9df07fe27d257ec23b131928a657e823b145106564a98b91032a267a5ebc23b1455025e4ca8b0d15da025c5bc4bd588ca16220bec6fd0b6a05f25e6c701180d2f261d38da683531bd429180e503512e4e3ab902b172509ee3778bc30aea1cbc13d887297870ddc04c4b9d8dde1cba39ac47311e63b4c39a8078972711ec91990fa970b0a8438d479582721e525bfc0ad180d158e2b182f696eb0e1c96d4b659046)) (q (ReplayFast.packedGroup 6 0x37fc07f810d005a00740ea80131942398417b83b70d921b0c073808c805b0d4c1ad8359000a328407f810d004637fc1bf8ef3021e00b40068a770022008c6ff837f19b234dc1f282f705a609545a783dd01723232016cef306b20d4c6508289038607b423d802d086907b666c81ed1a290a26779835906a632841ad82f7046a0954144809308f6176421a428994ee33641ee81ed98b6041c69b410f9de60d641a98ca105ea003c12980ad162e005453b8cd907ba316c725810f21d2177a086c0231bfe0dfc29781b120962c4c6608dde81ff0d4c1ac80051942008c6ff837f03da13c400e80131a460d641a98ca106b60a240eb82f1047e04343cf8b9301d603fc5f7410d8cd2190c691802309660f1c26d85f901da0434480894f1212239443a89108513348c6508e610a260bdc04686c901d64d841448bee87bb23944a5891b075209720f6c1d509e200741ad835306fe0d640028ca1004637fc0d88e61029a006465d8cb4835b06b42d74009997a002207dc15f118500de77a822a800b00dc00280fa806f001401b8245003a047e57582f6806f00141a9837f06b2141c01b80230cfe03846ff8bf31d1a09142ea86c704a60bdc72985df24e20e9c08f8e971cce2cbc59986631595047e1eb800f18cd00de0028cff048900160ea8004805b340486f8017087500160028353023e008c6ff835906fe0d6c730851d07ca00dc016801d05ee1b2416993611852339c628402d9ff6007417b80130d921b0c073802d029a07b478480ef025616841ee854b181507b62918e4309d1039e7fd80e71e1214ac3d08c0e81cf390c0738a4c806f398428e83e506a6047c011835b006e07b417b86c926c2313c3098827133907b601b851d06a6047c0118dff06fe0d641a98e6104a6005421c8cd90e5100de0f6835306b6001408f8e610a3a00342fd82f70cea114c36186c7082e00dc7848a92806f00dc96c4675804637fc1bf843b19b2437c6158e848bf7003c0f6c00506a6047c0118dff06fe0d6c0f685d9271a00822ecc3d11e32390c78441ed800a0d4c08f80231bfe0dfc2ec80cb08a639840118dff06fe105c0f68de925b117661e88d7d21bd1476730811f000a0d6c1a985070a3a004c1a980231bfe0dfc1ac835b01aa348c17b8aef0d924d840758289146a202a28ec0d50a270bdc51a89b68a0f03542b144f181aa0a5e15b84ba83db252407580ff0b4a30ca08fc1d5122619d41a980050b820d641ad851305ee1b2436184e709e21024205815303da00cc2838eed005a06ac08f402d805a16aa0f6cac5052e17640f6851d002608d477a892d129114762e08fef06fe141c725800d1f7a332c28e8c568bb32b142e0837f0bb20064009822b25723bd40738c131845176656285c10c4a17641bf81fb0a0e38c40068855049a0a7498e4297958a17041bf839d0a0e0034018843b052e3fbc31d88b70bf648a43d083d51d2517ee2d285fa852f4c7414b822c8bf7320454689950756261a278c35306b2144c17b89130cea00141bf83b7158a13c42e08fef0c7619cc45b8d01090e01bc86b44f186a60d642e086c309ce13c478485fa89e31b0c1ad803725b213c42fd472984ba315a289c359122a00742e0800f0a2607b416682348a27003c2898728922b032c48a485584ba21547254915922619d41db835906b60d4c56282f30b820dfc48a892b0de2245c3658fef0c7e18ec3399352925714ac3d08e8a922f17040fd86f10d96003c00a84a10456054c95c92b71dea039c12e8c3317d5245666c89150c3a2caa48ac3351229244e0eb83ba8ceb035415b84bb003e19d2413cb070d9e185c24a8613175a2bdc0b68b808ceb035415b84bb000a348c1a982ff0b820dfc1ac835b05ee1b0c27380eb00323c240098827046a19d477a803718260024611484395da0c9c4a54729859a1b36007822a82172c3411d8a3681f7075c122400583aa001407d82f70d8e2d0408580fb05ee001451a824506a6008c1ac8e610d99042e1ad8359000a03ec17b8729146a0d4c36384e70816054c1dd810a8e53003400980312635042e2058ac506fe141c1ce801902161ca409784f51902417c30b861318c11ca64898ef50469042e0d8852f2096042a283c4090042014c08fc079257208d207dc11f01f60d4c1bf83590a0e008c33f80e1168a37fc5f982a90c12341a283c3bb01f6091208fc0fb000a2a2412240fb800a0d4c1ac835b1cc2047c2838843166e149c7308ac501f61ca40068035003a4c6a394c5270e5241dc04e823481f70dfc0d880eb0f56377c6bc80fb1255141e1a9837f06b6033c0d8852d0a0e03ac5628ddf1af203ec4959363081632b208fc3531cc20bcc1bf835906b60354562811f1087008c366ccd70c262d1208fc6f10b821b2c2508153023e032c36642cd802a0b34050843a8d9b06c4825800f002a042e0858ca2823f1704378801d0a5e1374090882707a2210c11a400589060d4c1bf835906b6047c17b86c9000a008c58b82531bfe31f4730891709761b3400c89b714534d840a68bf0936f26dc20a491794522d12366c0231bfe245a002c11f05ee1b1c36186c906a60dfc1ac84e7000a0eec56286cd0976004c1498a1b9e12209c33a8a1a8d9b2cdc29386cc943712dc25d852d002608d477a91748a274ae4115400586a60d6408f82f70d8e1b0c364848306fe) (q (ReplayFast.packedGroup 6 0x158c318c74d11e1145668d8858881f139c31d8677081d0fd64ae85150c620a64122835907e918c60eb932b19fd14561ac8299015a2574318890d06b2073c63483e509fa22e443287f90c0214524aec0d505312556489824489fb2d9c4a580e709fa2d4245cc8b912a125264a58b7916a224845ed43c98a5e0f2461c48c78c0a2e2a0bec977133225f44c3898b1336265446386e705ba124c0be45958b2a2422496cac715da287456f8d0315e9165648882dd125907b66348ad316862cfc5aa8b5115fe07b490282dd0f86165249fcf0b164924b6484891b129a24c449386e70b6612444ae474d83f21d345c243ef87de287208fc907190e0fa46648d210092047a47dc8fb029a1c9245cc99d032622e206fc8e51236233c06f894281b7036c5b349178aea245a495cba916662bdc5b78a3d133a2e0437c8b1892432d442878b8692331c0437e8b14829328ec0a493ad1465245e4db82e0922b3b7c7af871a920706c407589111286233c48d89270e023db2075c0eb1efe240a486c01d19fd0d961268f2500ee19e41b287208e77287c4728a1d12c21cec51849038a523e920e7c359039d24062a98c7891ff11149058c090359232e73784e718ea103a37bc3bb0045073e0118913039e1bdc01191ef000a232637981ef11a1230e89f8f40916f07543b142b7858a0ada459c3810f0521d62e18db890ab15e4291925a908b170c7894827841e18ea40cc783033607ac0db4225844a1a6a404c6f506a61d8c2fc87291032202400e8d7c903307ac31e869908fe3e0a404c00f000d1ef631e8eeb0d3117ee1c085fa800f001c11a4755941216aa394cfef256e1b3237bc061158518c6330863109361a7c35f92b726010fd644f88e7115614a423483f48ceb001464b913f260918c624d8eeb193517ee07492988bf30b7c18c876306a63f2436645d98dde0dec7da44e589ca11122e4c5c30d9515b600f879a8ad703543b1451d8a562302289c4650d0d13c62e09390839f01842894099813215d45ce837b039e21ca14dc6eb0ce217048e184f11ec217fc1be8f0905361f1a289c02306a6001412285078dd619c42e085f709e33fbc9b640d3893e034c9b040f7802603da274c49f000a1bac06a936103aa286a26ec6610dda3864404449b8cc220221fbc5750e8e20643aa903887eb0edc0078c3887e708ec4a74395872a126a1f7c32711c90fa60c9819f13210f8e302893e87bb2e6c5968b9717424b5c5bc42b7a4d60b0a14bc6fb0dfe2e0a144c88d18a60b82135cc351bc20fa42b5425d96ee15b212accc512a508fe27e817683db2d5c5158aff1d1e2b4a08fc0b914550416024826281f71ef418e84dd0a55039e4a58b5116f22c349718994815f12dc3b486c12401017e5438cd91d6100261f98c10800b27e40048033000a0024082805f015e0d4c1ac80fb158a0dfc08380e7076e075400e81ed1501041e5d88d170d3102be02f835306b60d64002800901f6041456283e506fe148c08783b7015e003401a81071952340423c811f041e1a6a08fc2bd200a1a5c7c1863c815f0edc07387bd12d602bc240913c821f148c422847b0b5e43ec0d58577041e2ce202fc05f00220d4c1bf8005001203ec0828359158a3284087805f001a003c17b82d304aa047c7a0808d1e12308208fcb1700460f941bf8cd9076e32bc5a78e4b04ba49c4517920d09f2156a02fc1d506a60dfc002800901f604141ad8359158a043c0658ca101e20bdc9da823105a6095402f91390286023202fc235054a008c1f28b1706fe07ec66c83b700be32bc5a78cdd18b609747088d37145e22cc50e85c90922057c17d410f86b20d4c6508023108a148c66c83b71d160fdc1f88c5b1d1200d423c913f1195041607d835906a6047c01683e5158a04140118cd7021e0d4c1ac8105162e03ec0118005023e00b41f288510fea2b1466b800903aa00b41f2835906a60bdc16986c7169e41b46358e15006644fc11a410586a60d64002811f020a002465081d503db0bdc36384e7081200cc89f822b1d964b740fc410f855218146834105801200cc1ad835906a60dfc00280fb023e00b41db800903da2b14082810f1952039a0f6c3b706fe32840118dff19b2316c1fa83f701ce3a246318f47250e149a08fc0cb0011043e1bf83e5020f33a465740ff87620a5a07dc009019e03ec07f8a3500220bda07fc0050012033c01680fb052e33c407f86f7056e28d436585c3020e25ac086c2bd098a2472083c42f0c621a6207fc009019e03ec6788005056e28d417b823f0cd2136c89f823281f700240678cf106b20d6c1a980fb056e0bfc25b80ff12aa1b1c2738107002645d2083ca8b185e05347c5840e81ff00641bf8023136e37fc51440fb819e0a5a016c1d7023d00260048013005a03de0ea829280bf005c9da805e80133bcc00440e781ce316c1f18e8481cf0fbc1ea8c5c80130d4c1ad8359000a00b407380ff001203dc23d843b001a246207bccab06fe041c0068ce9021a34dc07d89011e0203da086ccd9169a182c135410799560dfc0828ce9021a34dc62d8107120104364818cd8820b024c7dc869f1ffe0f4207dccdd1a6e376408280fa80130dfc0d8852f0012412c69e8e8b1bbe041446488c3075605640af8921121a4c5447f40ff852e039e00782f5052600b6002835306fe0d641ad8ca10046) (ReplayFast.packedGroup 6 0xb4473891901ee03fc59b81d707ca06342f982f2812303dc07f8563005a034c29381d5012106361f2891915fe2b4c2ef851481230bdc3618c270e9a00cc097822b22d62f02016c02d015a03dc0e780ff000e075c1f28090805b03fc07b8563039e00b40e581ed012f073c8a6809718d213f207fc00701a6033c07f40f781a6001c2b1847b01ee15d41368755053103de23d80f70eaa15ec89f869f0cc2474448e40f7839603dc89d8f07082e01dc336824281ef27e417f847b10d60754783841722c60bda069c18d01a63dfc29481cf04ba210c7f683ab01ee06c41f18de681a70634003852d035a134c06982890f5a10bc0098e6889a709740e7884305fb31a436787030f861f2a0d6c18d0a5a0bf20c6c563000e134c0d6852b031906b629581ac89a7001c06a80fe835b11ec42981ad0cc20b14161409198d22144381809110c9025e5bc8b67012e15545c3444598d2490428a813912ed10565638327122102463fa880d0f860e1404889871312219c4c84091882a111404881391f0a2b92222cb6110ce2dca20acb3f16864bf45a4438595fe2c044338b08856f267458c838515ee1ccc5c040978f16025a154c0cf146a0bda12ec00703af075c53f4129a29a12ba073c1290c26252c49080e68373035445c41b58d8e2d020c6c5750889001e1ad800681bf49e4154405f876e120c825852f00bd023e2368ac8800f0d4c003808f036a037c00282df037236e206fc08f000a0d6400381b50206005405681cf031a244c40c83b719b2390c06f41b5811e00144b7808f039e0ad40c687a10a5614f41db8cd9082a02b41e58eab21d2060e59f83bd16a9001e0478005000e0b7c0c191f303d622ca0c1c1cf011e14f40c683b719b21374122800506b2001c37a8415002a02b42e1825d038617e40f58e7101be0adc0da82b70d3206b434484d30305137620a82f506b214f420a82450e521ef49da820e81c729f40024007839e0634003808f06b21054056853d09ba0f940718b0718da18141f88999165e369c51c453d952a105226ec0e30752181459743dd8bce2db212ecb070c62038e09d83dc800f105417a808f000a0d6420a80ad031a244c0e7820b001e1ca465483b70a5609743de800701c510863028ba684bb14ac47f825c882b023c08143e98d9e36020c6c08f01aa040a0a4c56518f104ee8378ba0820722dc002408f86b2023c737810281bf06c4825852f01be0fa46f34103827605240478103039e13744fc873b0c0a2e8c5aa8b7b165e467c5c54149811e24bc081413b811e17a409d80cf039e005408184dd015a037c4fc873b0d9e24643028b2f23762e2a09dc08f093a040c26e89f90dda04ec16f85c88277023c08181cf09ba27e439d8149038604ea0a4c6cf123214f41d48a2515f62b2c598823b0a2904ee047849d0dda1d3447884ba820709140c688450276023c37681cf03ae040c16f85d90ec639bc056801510f60d844b78919036204a4297904b01be0fa45e8814911c6493a081c08f1cde00b40e7813b108a063424180cb002a02b40d8852f2096007406f841507d21084081418d811e091424e80d50319097663481291292180412e4845811e09142df88ca8277023c2bc8955022e04ec618890512d2060a3fdc60516a91f2e30287ca823f0df4110408f811e032c08f47cb962226645bd80b715e11e2e586836315d9047e047896f023d1cee5968b9b161a26545bc810b02720ffc3bf46918dde310489f80790902028a179cb9b161a2bb49d78a36823f1cec179811f0d2229a41f281cf12320d641db8cd90f162cdc29387cb0386094c72b85df19f2042e0858b9a8f97023c179869114d2149c1db82f70d86309c1e68cf708811e2e08f826d05311cee179811f048a1a463c586c90d864d8420891ad08be1c6227ec3ab0f95047e0e7835905e600b408f859503da023c1db84fd03863064414882f1f3a20cc3fc8d09125a46ac5b68a2f1d1e2c022cacb2d17362c344ca8aed16f228dc37c8b6689fb0d6417b86c30e9a00cc01080930455047e0e782f306b200b4581808f05fe047c36784fd038614f41d48b2712fe2c8459181990aaa420a29ecb250c0a20a45888ba316f62cbc4b18a3889fb073c1ac82f705a618145888ba313322dac5bd8b2f0a7a28e21facb6b16aa13dc5c542f392aa072e1ac817d90b60a6208fcb2d161a26545768b8716f228dc0248c6481d718fc31c86790499023e08f82f302fa03ac16f8a6906b20054056827b0362073c06f85290f92003c18d81cb011d047e45b80eb81d6073c1fa811f1efe14a41ac81b1015a005406f83ef190e241c1f488ea823f05f41798a6881bf06c406f40eb86b205f417981cf12320fd40d889571efe14a427e88430b2a047c00680ea89fb073c0eb82f70d8e240c2ea43f582fa0bcc47d8691122e14aa18dc6ef01d20c6a0bec3f513f20bcc0be82df0dde21120bec1cf07ea27e4179817d015a0d6427e880b0e76040c0f683ad229a12bc3fd877d121905f60e789f907ea13f41798359101607b429587a1076e0eac60d817c921b321c0c990da87eb035445b81d507e918c6367893e8ac727e412243f585ee158c361863086cb00742eb42f387ea0bcc48683f505be0d6442d836504da09140e78cff1207004c481436587ea1b0c1ac83650d8e103a486c3f505be1b0c17882f31173)))) (q (q (ReplayFast.packedGroup 6 0xd641a98007048e001c3778914848f3c9412686791c11073e29084b88373120c18e41b588b2115c38f418d84d623844f7850313f9001e1a9800682ef283c37e826c824f28ec517850d1455047e5968b7907fe2e6a08bc40900f103b6545858281cf0b2450781d5134e2764191812681bf2c2457f84f71601036e33c867700f1030611d80b7989234a44c6402d864a2bc2003c35b005a1bb44c780b723de0304002802d000e31dc2ab86ed06b2008c06d86d1039e2c0c07380ed258a0e0c08b80df231e066415589e0822f1b445888ac7160a066415585b709260bea003c005000e030605b802d0dda047c0608295260903fe3688856816f02dc0028247068102de1238117000a00b407f81b5123209640c683e50e061f0c0bb89d1016e22147c24177864a185457641178c42091c08b800503720d640bb41b9805a00142f4835901cd045e07f85bd005a1bb4002867103724c1c1d281170bfd091e07f802d000a008c0dac5c10ce206e49174117822e220c2e0890f09c6430c0ef81b4837319c499d8fce822f19c499240ff86b2001408b80ff068106360028c77248d03fe00280ff022e18840bbc2c913fa27444ec895f06460d8c0cc8c7b17960dcc5ef4117800a3b1c19980050652181c4e640ff822e00b61ac802c816f27444af80b713e903de5a8899516ce05dc4a5402d805a297407b802d000a03fc16680e7031a0c9457b418d800a188407341278476392207fc507004503de07b91ef005903de16682f1000a03dc9239155055229a207bc0ff059a0bc448c8127031a03dc36788591f3a185415b418d824e2b9c1234127923200140c68ae7037103fe016847305e200149238525019e03bc25b84bd0d8a049c0d580ff0cfa01e2179c2c9134e283c4ec895f064627d411d81391b410bc601182cd8a0e00b203dc5b700f5073e0e789fc85330a6456c86e515e10a6637386e916d500b612a802d05e22baa144ca2f00922c820e5c8e7039503b601180ec805b00b412a425d89f215fa016c25d019600b2136c9e713be0c8c4d38c1f12bd00b6016825d05ea0eea135c26b0a36140446c426b93d2142446d425d83ae095212cc9d9064a2b1a12ac00507d9091e310892a83db001430141d783be0bda0c6c18d134d07561a689fd13de13dc4f3419d833a1e620e5c6610b7e4c1c1d2824d081a072a0e7c32515c9039e011899301ce269a0e5c073090a4b7a0dcc9f513fa280c4af89ef09fe1b3c0cac199217d06364fa8a0f12be27bc4e889d90df2277a076c32515e9039e50789e713a2276406fc23b0da2145206dcad3064a279a02fc017003e10ea016c005000f008c923400586a6001406d802d000e0b7c37881ef03364ccc1ac81cf03aa03542fc81ef0d9a176422d91ef00f2007477a80a1059a4b9c02f40db916e00161ad8005005a39bc1ad80df0196073c63480df000a001c1ac89f901da036c07383e50e061f0c15b818d0c2603da0c6c359000a001c2e0936b256e07540bec0330469039e06f8cf10059037e002802d01be0d6c73740df86b6037c0e780ed13f2001c00280db01cd03b600281170059037e4fc8359000a00b400381cf0bd2036c06f835b18d205f407b40df805a0d6400280070de217043388941146a103c792871a81b735c4109837c805b001c016800503de25bc16f8096805b00b44b781950059025e0748cde805b0d640038a5d039e00b406f891913f20f94179818d07ca21443fa83ab1e4233aa016c35b005a03b4067879b073a073c1ac89f901b6001c04b891914d228d417b81c323de03dc3678f0b19c903de4ca8b9f146e042c5c38b0d15da0664157825881db00b406d80d512ad025e01680db000e170407b84e8805b00b404b896f0009025e016896f06b60d640e780ed01b6037c4fc8097031903b61ad80db037227e40e78359000e107c0768a351256184c2ca40ed805a033c14c40df902e001a016c007005a03b4002402d800e00b416f81ef0f9100b61ad81cf01b606e44fc835918d2037c42186cf10b2201438187c307de105411d802d1d1e11145728ac115b106e60038359102d06b65ce87350ce209ea06dc0db12de036c0cac00701db1bcc16f81ef2535036e1ad8007000a0d640e793330dd6036c5678a5d07ca205c48c87030f860adc30982f281b70bfc00380050dd603b49998359102e2b3c0e78919122a297406d817d8d9e1c0c3e18613056d036e085894b01b62f1c17941038ce23f3c8e1824706f903de3758d710cce03da07fc6eb238603de1e185f681bf344c4a740d384d60e3462a8c1d182d001e1a9835b000d00b656f83271271001e01680df01a609740ea800505be001c3b1887501c5034e016800501be034c1ac800703aa202206fc0f7015a05f407f80d3005a0d640e7825d02062cdc06582b507ca21443fa838504aa037c1b38c070afe1aec63541038206001a0bec0f705ea03dc06580ff01a60eec1f2802d01ee001c0e787ab020606c42948b370b0a09446fd8195071232644384103803a36aa07fc0d501ef00b408140e3803a289a069c24501c600b61ac802c812319842628b38805b024401682df0bb2001c2b1801d002a2a72048c8b7005b158c0168e6f0cea02440e7825d07ca0bf41794091805a1bb404882f5037102462b1802d0dda001c12e849d02fa28d42e4402d812202b40e78563000e) (q (ReplayFast.packedGroup 6 0x165609880c90f3e3ce41ab879b073a13d400280610d9e173c2ca86b905d20b5c2e68b0115f62c6c5b2882e8b9f03243cf8f39093e0d5c15a800509ea1b3c098859525d6459c40f85b30b9207bc1168c8b023517265978cb9223d046e08d82308b2b2afc5488a630aba3f1a2c3ca2f147e28c44a38a1e87bb1b2436286c103de1ee428a838080b7032401983b100b50c465d583dd1629046e08d8316861f1bbc5368a5f184e01e40d2913f006a0494115830f06221b2c2b6c2210b85158e2b18a31145e28fc85d836706ae287a2b1c0c91e721e7c27a8357146628bc51f8a25056a49322adc0c90ad9155e0f78cde8a7b102449940f781ee3aca294c215216114762d792250b510b361ab80c903de4ed48f78231015e49a408d82bd246d0afe47885eb046100e6197803881471bbc166405988fa016415f80a280bb0744019805c89db1bd429180e51daa13b42bc82848a3711cc47985179da601e40f480590145110629382f31e8e2a2c1e684408a2b01dc151906a8a2707bc68e89ca80bb017406683b1004114361bb8fdc8a13144c31c450380ee1024499840908b210d227ec5250b5d13ce36781c91db108a63308229182a1b1435f834f044113c624784b6866b190c0a2408d88160232071c33501c513a637d8b0e89c7002c1af43c38aca0f0a26fc52313c90ee637780db0e3238242bd83b883cb1e0c0f2829f033513761d684ae89b71bbc33881ef09e113563218fce84930d9c32b41038492040a269c32f0652291a25cc5c10c19121637d885088b7072455044578ce23d82228c09b090d079600381e4888b3ce4506441f897e1b6a20ac6d109bd103e368855a881b1b844d943ef8dfa2a120b6c70102d9060637f920e81eb1b845da407580ea03d201dc181007503e637f80f884cb0724132434f869e1dcc3b240b180ee02c21f1cf4d21e90f263708c448787125c8e743858ce2470a1bec0931f721a821bdc2e306ee0d5c36b8b4686e70ed43d642ff9b72128417f436386f607ac92a41138e32044c2d5434d8aea1c1a18ec6ef05c60ddc7ee831d157106e619781b886831bbc17183771c1221ec14e82808647498425a431d876a4e6218dd29711a90c3624889c085ff0c34279412b81ca148c09542fd8496209a068c6c501a10bee2db8afc8407127c10142f3825e260c09242f1893a148437a80e50b0d0ade555823485670394154c013025509ce55385d284db176443d425981ca148c05942478cc24c1a101c14d22fd06e628b91fc82ef06ac10741538816305434384591239049e32b833e82032c7c0248a2a81f70c9457c40f79e121142012c36f02720092076c65f0b821a6c67e911b0f21038e19988dc81870acc191400786b60d4c00391ef000a03ec1f640a9a2861c92003c0a9018603b4003819b01ca03dc16f80e30022032c00f81e3024a2a2c846831d09aa17b207bcf610af2148c13940ed86b2038c00380a90dde001407680110196007c07b812b1872327c7c6871a81f7077c07140ed800a038c00382df01521bbc0618c9d06323c7c0769155059206b407b82b7002248f207bc0c3000e02a407180ed22aa06b429340ed86b2038c17a80e301ee0044061800701520b7c07684db0be219c48e884a30022005c00f8439097a14940dc40ed8dde382438c8c9f025604942d080ec81ef03dc17a80e281ef030c07b800501c6327416481c30022007c00b923d2172008c0bb40f7800e038c06186ef1e861b14073c01f0975038e054820b000d030e05480cb000a0bec30140a986a602a48f780a90682001422185bd003a077c2ea40a9800e02a43778005055102a606182f5018603dc07180a9001e00740738c970791039e054800701c629b464b80c301ee039c0808079003a003c2e182df090203ea080c365018503de585825481cf001c05480e3192e29b43308079260a028434c40e386b2030c17a80a91cde038c061800502a6094c164800f040609b2071c0050186096430140c3800a0bec1f640a986a6001c0548a6d000a091c0fa86670fad02a605482f506b2001c37780a90202030c17882fd048e0b7c1799019015a038c0028f7f0a520b2401180e71232049c07b81c50566383a071c101000e1474054800705e20b7c37781010186038c179c5c10f563c4a178c359048e030c08080a9015a001416480151fde4db417985291efe333c1788333024d0bce00382df0186091c7f7936d0202001413d814d0946227401182f30662202a17ec5bd0611096600e828a848f001c37782df2535040606a80a88187001400380e90dde0b7c3b540a986a6091c08080a926da0bf41a08dbf018603a417f831b03623dfc12c8011002e3e9430c8023119d0d0617d8327800a110a18dc2fd0202001c46084a285ff001c34082fd8a5a001417d8101015211cc1e38a2108850bee0ef82588153040400386ef01d20b7c002929b015207d2166c59f1da60dec38e4101800e0b340808259003e0b7c00887c905f6327c18d42fb85be1bbc7888c38858f45c416392628203040400386ef05be00143018a6d03ea4a6a166c2cd0a550bc67ae88d2859b001c25d801f0ec50ade01180e684db008c17941018202001c16f86ef0d96227413642a9a4ca213438d426d84b2173c00883cb187109ae2018fb90b5d040600382df0dde1b2c12c85cf020109663b18006848f) (ReplayFast.packedGroup 6 0x27120bec1eb001605f40f58a01060e09d21bdc6cf22290c1e03080050c0a1b3c5c5921f0756142c0e8427583d605f4010806104ea29b464b913f00f200d49d287fa84eb0084030817d03d62d7400580e50ff607bc46490690aae4bcc9178b5715fe49e42ef82d30c86293a0f5c1eb07560c1a0f5c02102fa2cdc002806103d60b041bd83b104ea18140308ab50fc22e8c37e812e84eb0184010817d03d60dec16083b10c0a2cdc5c58b6b174e3294723887d0fe6207c13a43b180664e921bdc3b106f62d721d8cb49167e2cdc2ae86e106ba261c0cc882506aa49e20f5c02102fa018418383b114be07aa1d8c00500c20ec446481eb800a18140f543b1966e46c4367812f10ca2a8c5488ca5157d0c1e010817d00c20c1c1bdca5f0ff50c1e0308b49167e2cdc367820316b90b3e40f8877044d0b366d6850309161232159c4f704050a162488a6706ba266213acb6b07ea089c5d3426b8922445c2bf426192e6267a125c49110ca216453388231d9e089c4cf417d82fa0084030861304630eac5ad422d89221b9464942278aba291438742158816139a101c6e10aba1bec8e090e083d71b3c90f83f503a333e435886b31a8217320bec6130b8a05f412241cf81160d841b3839b05c62c62045cba50dbe022c79a8b810aa636d20bec061171e00845ad850b000a2af408e812f8d9e43a41768cf8823b1bec3808bad26ca2c6208dc7011e05045e5518e9f1505039e377850c80eb0d5c7e440218042149411e8021045a23b403e8525192a039c1608a1700ea046c0f5811682370b04019823280eb11e403a869e81cf0084116807d0a4a325407381eb03de046c24f83cb0066045c23c8e6882370184010822d01ce07bc64a852511da09ac002807d0d9e4a4425a801f050a046c113811d0b5e16a42338553073a04bc64c92a718f104be4cf8a3f1b4e2cd208dc235058a44fc23c8eff0ea9045e2c5885e81cf325403e852501ce045c08d84b5003e08c208dc525093e0f4c088851c822f325403e8525023a16a42d7847911f9039e29284bd003e292a057c11d08a216ba032c1e911e6288c03c405b8dde149418a857b25221b242ec81d1156e01e201bd2910d8a1b0429284bd1a4607bc289801f0a2a00cc01b812e80a71ebc1674021819a014c02e805300ca05a4159805b00420d5416080610dde4c1436780af093e309c492406580a601742e2824500ca0084030805b0b8a1b3c0f793651232053442b82cd105a046c0e783c70752039a032c0210b8a091426d8671028a1cf499185468043014c01082c103a205f2010c3dd00a601843678065052e215c4168117023607bc0e88033004209d4115411b83de17141ce80e6822f046c2e08a7280cb016c08d806500a5039e67281c3149501961aa820280a7016c2e2805300ca0226377800523de0d7c1bb82210b860dea032c0cd0b8a091404482150f45014e0668061045a0224032828701ce094414b8585000a1b3c029885910ca3b3c4118f49022e05941d884bd086a13d418341178d9e0a5c432882310b23b3c42b87a7105a0944188849b0b0e2b741ce84bd217213d40208599071a099a029c089045a09841d887a30d8a045c23f80530875045e413820f0496045c31c426180b6098224dc2970d9e21642c38ecf0392029a073c0cd01ce022222dc739182a01b48e38fe881cf127c3d14065842a0334073806484c300141af408980b60184044826088ab2c845938afb12fe4bf45914089819a171400286cf01120f7422a82b3015d1136377844d09351156377835f05c60ddc2b686d687bb17141224089a3de4d940f7814d059a31a42e280050d9e215c42888590f4e1ebc7ce8c570c261254408899d157a022422a43c796422ccc5938b231d86163a166c73d15c6147c1e3853a84c30334030805b000a098416683dd0567148415981ce87bb1b3c05742cd8d9e1cf43cf879b09ea007c00c828510ca208c2e488c6850b1bec4cf8abf147e116c59a426180ca007c130422d819a1714116801f048a098610a84ba845b171403282448237148414240a7957e2a8c54885e714c501960f78a4a80b70d740648f3900c2016c03283dd0c0a046c8aa87a3014e085437f8b6b0aaa0b3208dc5c50a52237c12240659e7201942ad82610d9e0854057c605015d01962e2811b1e721b3c3028065015f08b4463406581923ce40f78065015d08b65bd8b2f16d611ac2c7406583de297c032411b81923ce43cf849f061e09140f78065845a08c408d8035035d016e030806500b60f7479c915504a20a5c16680a687bb14a446342cd83860324367885725d62164416881f100a475400f84bd09ea14da02dc05b00c9029e302852916f501960308f390d9e029c032855b059a2e445b18b7321760d9c1ab8b08859b01842ad829725d6207c1ab826101923ce41ee801f0b9d098606480e6814f3ce42b1406580c200140648f3902ae1b3c2ca8585059a094414b84b3091e215c42c8b27154622a45c88b6316e61e9c40290bb039245a429c83871a4e098413383fb014e011c03244b3859a00cc11881ef00660a5c975881f1e72094406484b30b9f12f427a85c98c0a1722259c6cf019212cc09781891ab20fc43e742cd81923ce479b84bb04a20a5c16684f50d9e35640c493bf22dd165679c8061093e0b342ca917e859b480c30282cd1715))) (q (ReplayFast.packedGroup 6 0x27f450989e701d227ba0c6c21b0d9e27f4509818d099627ba04ac6cf012a0c4419889531286233c488819906ce0aac63d43118662239204ac21b13fa284c04a818d13de26144ec42c394220cc44a842958d0a17d2124c1f10701074618888a481bf2c2406f8b0104062c6a0b4c5c502d2008414a41c786aa27620b4c06100420b0c1ee802122060d74030802103a209242e2844311da49141f681c702d20f8c88980ed10d105a601082490b8a110c0e881a714ea450c23d8f41227249f40b485531fa6190c37088691fa216d49168db287bb018401090c922061bec12481d10d9e171422183dd248a02f41fa83e310a21fd426e8491092649f40d4910687eb290427a85230afe49f21eec0210b8a110c124806103a21b3c2928c9504de49f40b483e3142e21a47cf91068493008403082490587186c4df4249858609221bdc23b0e023b641c38c48858700842e28295874247bc1f64249852a0d5c124416987da1bcc96781691d6509260109103052a074403085c507ba3ce4221832b13ce0d74010806113b20b5c1b386fb0d9e071c16192eb18921c0c43b88690f661f0c11c82490f1e282c36f837a87e70b5c63543a180420f1a14ac02122060fcc17183f506560d5437d8021136a1b3c03088510fea20ac0e381d10b8a0fb414a886915ba40bc1ce83a113cd0a564a0829487eb008488189b524fa1b3c27f820287e7138c1eec02124fa440c37d8061136a4bac43b832b06e90f1e2e28442876321fc38743758bce2762161c32b134d0afe15a86cf12be276450989ef13ae27d2124c9d9049224d20eac95f13ce075418389ee852b19644f34281945602f44b042398de64b3c7f788d0843b0fcc48841d1804223520b4cf090c6d03a63f5838915a1025636f86e113d9011e705821d18850086010800500c2011c07481d1012a485c0b441d180c2001401081d102d108b678684dc83a30184002802103a204f4023822d00aa03a404a81ef095208e48b08005214e1bec1d586cf1732219427a83f10fd229048e68c46847300bc461841083a301840108095119207420a4c6e1029108b602380e90472348c24e81ef00360afa074c22d00c200140108169004207bc074906884cb029c30482b8845b0184010822d03a108e60308005004205a2116c061000a0084023822d08e623cc03c86130572199c89f82c2845b008411642319da6015c6e4422d83de08b41c08295163908b6074831683a300140b4417d87121e92023c061000a008402381698c0a029a09fca91065a24c2053c94d065a2ad2023c04703de025425480a7221a0dd4477913f00224e92053c047012a04bc0108061000a23240b480a6825f07bc2548dbf0cce29b489f85810d3a026c9d240a7827a16d437e81910d9e429c053832d017628641b3819f200649cc63d8467225a2632053c91111f24a0c47240478042001403086cf012a232409e80470dfa4d9488690a706c204ba023c095008e23240308919000a008452f80a6827b42944c040a78d9e214442c882b0fea3b3c053832d128619644934047804214b437981ef008d04be42c8ecf025e0cb49648aa2825f250c3878930823b23941968a18812b018400280210c260ae202ad213124d011e52486c9253500860be804705c600849b280e70bb20f745e182e306ee0a04876857b00f21bbc1108691049e132402a814e8043011c1aa8095008e0b8c0be8021000a018408e812f01ca148c1cd8c8504ee15dc23c85a6825f1fec1d586cf0c0a2dac90f81d0823b0f7404ac04706aa05f42768021000a01842e28095119211448d88cd9023a04bc5488a7109f226aa097d1b10d9e215c428812f105a1ebc3fa8b3d15ba0bb409f411da3621b3c5418a2b16ae215c0e491e2812b011c886837506c205f4276802100c20f1c04a811d027a3b4c1d586cf10a21fd43d7813f025e0bb405e84f502a20fa445f86ab23b2492a09ec5c50d9e21443fa87af19b204fc05e813c827f12bc87f849123cd0476309811c827b0d5c45f4095800a4872032cabd0c022ad2023c17d004217140238065027a0b0409f86ef14da310434892630a2e215404a81bd006a0b0c1db8bb101a504fe023813d0582019401080610ff61a6c321800b0c0a04fa0f1c4f9045904fe5b58ba716220d9c7d18d4920d904f61ee8065808e019416083b080cb05f4023813d08e6019209ec17d09da00840028061056a0f1c24a8613157a2dbc5d682d709f21b84207404782fa00842e28231008e1bbc5368c410d2244fc03c8095037a00d426f93a5079a3d0461f4047846205f4010800500c209945168061004205f411882650ff60ad400285c505f20fd425f80e50a4606a40f1810f076e3364210812f0d9e215c3f388591f3a18141f88205162228e490f8b7b165e108c6ce8df505ae24d46b2813f027a0fec02382391f410fd615a860516d62c447d184f905ae103a132c2b5000a1714276845119b20994541818b1521099665082650d9e0fd45808b7105ae0d9c63543f5856a124427c9147166a268459883f515f5114689c8f410cd244fa1fac36707e909965ae8a2b15fe177c5ab836705ae16d4148905d0c86099489c8b1e846317141228061004205f4276861304610fd616b8cb084630f1c00286cf04622dbc90a81d189f207421e3c61316b50c1e2488a6684eb1bec8ef41eb89d6) (q (ReplayFast.packedGroup 6 0x3ce45868a5f16ce0b5c5cb8555092e3d1407c87ff0b6216dc4038b9b0e1245a2031c0c700420a5c0318a11140627d4509814712be235404181990ab21b4c3b08cd5103e277c3f9808b13ce02f4686408b875e2a6c45089ef012e282a041c50b09fe279c17889ee80c71b4c063808300c6022c27a92c1166e039405981d90ba5022e14b86d30116051c07b8b83133e066466a8b3509822d742498a6682f31b7c41240f7828e0a5c369883f103e03dc4c593b119f62c8a07bc6d3052e20fc40f81470ab2447c67d8f6912fd022e14b86d3175a2e042ac883f1ab2080c43b838916de36640454063852e00845bc806309fe33d41788b6680c700845d080c700c62e7a04bd25f1006025a031c021107e080c40f8b6700c628048664083852e1b4c06380210572429c8b08559216e051c70980f709ea146482580831236066423587ce81ef008485b81471c26429c8b08559052e3daa063c621018e26d403080c700422e1c6cc86091715031e03081790d160b2446a8471004226fc4d380c314061b4c07b80e5031a23a44ec870119a2190c3048a0b0b7a420478b922f248a0f1422481f10a16031c0c3895e831b05e434582c90186008450189a701ee26fc3698471142605a46688647255221a207bc9bf0da62354238868b13de13fc2c79107031a0f8c2418be51d02061c29390c9093e03dc1ce8444831b27bc27f88d50c12130450592450a4e16f42488be7236a17420bec60916a905e6030847102f205f46cc917708e205f4377868b0da618240538a39031a24a4474836317462c4416b8c4906c221ea0c6c47116d606341ab89991ee207645aa83bb0639063623886d309fe28e4588870105ae33448438fbf0c860e242a98c49031a2e8a0c9c2e306ee09b20c6c6ef260e3c94390417d8dde00848578aad146e3e649b281ef161a1c0416b870319a21f0c32185f7193a019c085935e82f300840bc8d99004205e40be86d322ed05f6238868b0c1228e45d386fb19a21c0c32180e10f524c1c1dd823726cd05e623890af146e2e8437d860919a22e5c32186470de607bc98e8b9a82d30ad414b91b105c616fc6dc40f79f7e247c6c2408383b2020a076c5bf1829037e06f8f268173157405c40df900203561ce8807104214da068c5b704d502e62cb880f2109018e0be8964809b1bec27c849114ce1b8415791b9196e219442b870304d615fc1cf88030f4e1f4c05a82ed1d8a099c0e087270e461d7c3e2873f009a3abc7fc8063071e334406e83671c0a0f54268409790fa20044108226812b0ed406840478da21b4c53d402182d2011c0f2816906b20874023809502d200840308097078e171405c80072362070c36782f500be007c9a78cd907d2338c2da8b3c80bf11ec02f40b98de60f1c1a980f6812f05a4105804782d20d6c0b48359012e087404a8169004201843678c9506a6011c0e180d50172005c00f8e43041902e672180b881ab00840b482df00c20d4c36785c11b7239c405c817907a63fbc96786150585011e030802102d2025404b8c9506220d4c3678763008e005400e80d5017242e41ee81c5036e03b206ac3531c85011e2e2802102d2025410e8097192a1d8c03082df06220d4c00386cf0b8236e4738800f003a005405c8179038a03b43c081d1256603541d68046812f05a41ad816906b201840b48007031a46c410e86f3012a0b7c010831103260d4c06f83dd038a03b404b929b003e07c400b85fb036e10ec53b8ee90529083607683dd217206de88980d4812f01840108169000e46c42e280df01da0c440e283dd0de60b7c1a98763015a025c0f88015003a17ec365848f036e074653b8442836f08b406a40df91c2037c4af419380c200840b4800706a615ac8aa861b057d06362e2802102d20b7c10e86f3253607c41ac8353049a4b3c22141798d8a0b7c26b84e4817323844af89f513b2279c0c980b9051903b6198892681bf27bc11f89e6812b05a41ac809481ab0cc448d409582d2001c04a80d50f06066c14f81b681ab05a404a835b0742087407681c302f20d4c0308169000e008436782b503a20fd4975870301be21dc3d492db043e27f406a8a1282f300841d08095043a03b4030816906b6001c367835322aa0ad411c858504a20afc00b801f0022088c10f820d10b242e46388c4b18b2201422a92d503e2446c20d40ed80c205a41ad800700421b3c1a98763126e0ad40e883f5015a0e0438180df043e086422540d586ea27ba04ac16906b60e8406a81c300c200841888169000e1b3c0c6809506a6225c07682b504a61c0c3d484210362238410d895f13ce276450780b90476346204ac061012a0084188816905be001c4a0915506a646c436788591f3a186c509895f13b2283c3ca89f4812b05a41ad802100c205a4003835301290356030802106220e840b480070d9e0d4c3b1835b056a02b404a86f502f23fbc10e80ed01aa1c0c3d483fb081e108610f833112224b6c4a7440f8362086c4ec8a0f0476371a188c311134d0fee2e5821911c227f44f389d90a1e4ba20bcc35305be0c640bc83eda56610f4350421d804206362e283ec812b0ad4367818d012a087c10c831101da0cc410e8ed883a31bcc0308169000e008415a92eb10ee03dc0e843f592c228cc51f8a2f1456210450f40e9946628fc51780e914550f76198894e8703) (ReplayFast.packedGroup 6 0x6440538c97153e03944748b8d00f244fc0e18b090b6e00d4350869b04764a8c321862b024a20dc0568052812b01540638b8f00422e1c04491ef17162d8c3728aa30da6029c5c686fd0b6e4b045a480b304d5022602a80c7171e02244da8021170e064477180e8811301544da8b9116c61b8437d8aa30da600845c392c116922cdc8c040839d322162034c5b71319015602a806900422ab46b6860f156901a6195805480c7175418982a880ab031c010806300aa2ab44df8a19157a01a48f780a7156a26042db80830afa0f0487590ed0c860d845319273131a1aa41484083814e29b412791ef156a286454883cb09fe0ef49608a830a4e02ec72d855321da49ca034cabf028e1bec4b892c115063db467d8a7080ab018c06386d30106015450889a723de282c034857d1c320f048768a0f0c860bec4ec406980c6020c02a806913ce142c0638a110042280c8f78a0b0dde309c4d389ef0a4e0f341de849117f202241ab89d9025a072c43440898a16299c4af4069818e28448f78a6d0dde309c8aa81f501ce0934034828711a901a64d389d9018e28440108a03048e283c11d91ef141627bc1e684ff077a380c72d82ed0a5a34b4064835e80ab01a40448055094215f40978ad50f0d0156034808914da1bbc6138a5f166e149c04a80a700aa0d5c04b81a519f610443b8854f00f237a401a82f280ab01a453680890dde309c52f805500f200d49da801b003e1102053c6ef0442091c1bb8f24812b1bbc6138a5f079a149c59b86d300422d9c5cb8b51077a1b945fc809101a22e6a048ca6d0dde198438c85530122336c79340898dde0084044857d025e386406290eb0a8e07f4737888d05fe025485b4089a582127c0109155216e0224064830e80d3031c0108b9f00d20ae46cc869280d3031c3698a3d00d22d6c2858b6f0922029c5d486fd025a15fc58c83572089029e5b7852716b6142c0108b9f0b7e136c5d28c2d077a029c1ab80f7187a120c75a40f7985a142c1de8bf9092246d416640a7a08a0c4c6a34069818e01a42be8547057101a624f80c700422e7c0348b6f057230f427f80a717521bf44588ed7076a1112053c49f0b7e1e4a041c6d300c6031c01080831422280c50981470df6257c05389e70a1603dc2508f6d13be04f4171889d063504f64d386d313b204f4507823b10b2299c1d188330d6e04c449d862e827b16fc10a40f794261bec0ea40a78042280c03180a706e6148446a40a7893e00845018a1313de022c4ef83af272e4d62045c4ff08d609d2041c0630106022c053814700aa03a60a381d90066466415b801d058a06cc1794055a09614bc02a40a78106029c0b486d3018e2eb415c8d9910b23b3c0e740a78106031c053814701d22cdc36992a9236233ec43280f70ef62cfc4c48b2103324ea207bc6d3107e092c1678b5c81d30a0407440d59dbe18cc31a9284814f1b4c5d68b6f05662d6a045c0632582020e010808309ea146467a879f019a252a041c021018e2e7c5d086d301062d4485b80a716ce28045cb80d51736022c62682e322f103560108ba11402433425086fb01aa0b8c1cd8361069e2cb47b688710932265206ac02117422804866813b195247643c440a78da60aca045c10b173616dc327898c8107008436990b71dc600845d0820316cd018e063802100c62ab44df8abd0116029c53691ef1532020c54180d5192e44fc3509305098a26048cf8a7081ab2a0c55a8a910aaa02ea045ca9900422ab404580a7a5824622045c021155a051c4b88199157e1e9440f87f30106410c54191a71eee26041ce8d32810700849608aac80c7031c0318083142247bc46a808b0a1613fc05389e68117020c03180c71422269c4fa8021140647bc46a86ff14da1b4c04589e70926035447489d9025a03dc434412d85ae1b4c60382ed06f503de126824681ab282c53689f50dde27bc2938555077a0b1c05f83cd1d71022e505808b014f0a1c4f7408b8dfe155424b91cb1e89020e03180c70106022c05392c1016713d4536904b166e325c072913f00f21a8434d8035254604b2053c063018e020c0458a6d23de1b4c0538a3122c22dec96080b311d2325c1268b05227e091c34d8b7d0c860bea059cb4316f61b4c5b0852707961b941de8bf92301029e03180c70106022c96080a723de1bbc369914b01aa03dc059855321d643b438c8361160219841f940b39e7e02cc59040f78aaa3cfc05d80b3165d035637f8b55167e1b941de8d0481771b941de8e2d07ce3c9a053c1d9153d025e053811d14da04fc1e58357077a02ec12682471cb608ec09e405580aa06c470980d72021022e06380830da62e0437f82b9011613d428584ff16b62dbc11e8f390a8e30f476b938a81171b4c0458b5b012e23a406a40dfa3722cca06acb19147a0b5c24986ff0da62e64603839d05da0dec5d481d9051502ce24986ff1035025e5b785551e7e2ccc059855509261b947a283bd01be1ffa045c08b1e722dbc2aa8497012e3d14059cc891749025e37f91ca81171bfc76b899d19aa2ccc54d819516dd020e0108b79173e42dc04184ff19ea3b8c5b34083804242dc53686ff01062d44249808b132a025c64b8079034a00d45bf82f2812f124c52f8b67172e15543728e4d077a3cfc3ff88011e4e0354596408b89261bfc5334083804242dc369808906ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4c2388f70806f00dc00081d30dee009c1324037804235ea004ca6d0d21000603080530002002403186ef009a13bc476927f248a00dc1f1806d0e0e0d34226855325c221a48d58f2b1a2101b60008053009a00dc1f1800900c623b492284ef24fe069c0618f5700da2e748c6864308ce46ac39887f680db0004029804d25c21bfc004806311da491401b84ef24fe0f8c033c491014d00de029800900c601340d38037012e02d48c8406380120004029806311aa148c07281a70229018e004800100a60134881927f0df6018c47683e32086242c92240638002013401b8009028e35b47ab910324fe1b8437d8074809b000446a400980a6002400088d5009a06b41af82e306ee039c1c28ab8809b000401b80090dde0d7c1bb80e71c120a840334009801235b401b400980a6000401b88d500121bd429180e50d7a2acc03140098002014c01b88d524fe440494e8009009a0204233847b07c601b492283a72356467476d406d88f2120423d84670a4a16a4120858b1aee1eb4056835f073a2204036813115c5020693f808109fa0f8c92284910162440a053c3a709f232da040d27f2206326437d91010eae450c27a85250aa6410c922849101021c2c321869f2556162c0768869014e299c55a4081892221dc43c87f3100212b47269378809b440c64c86fb22024a7416480c31eae0134233808107c63ee40248bbb107e1f6442581c3018a1a52040cf5724fe01d62609043248a13e48c09176809b49fc8818c990df616bc27a8525208649148c0808080130004029803711aa440c37d9101253a0134004846708f60f8c03a90431792491203ac1ab08f201e42d185a506be0b8c13b806d14a6053c26483171a3a0444948406d8b7e0bf2004c0530002235402681ab24fe440494e806d08060f8c02486a125564ac480083171a3a04647808111079a002425b84f9248901b60d5891d00ea4aac9589001200a01b418b40758356247434f90792092050c0bb83170e9e01b608c835f0b4e3d9c8a8404d9eae1884026406783ea019c3b6831880af27bc50989df13ea0f0c507404d941618245084037800200847aa4001806e366402680530002248c2778264800300dc036804d2552014c0a38c951502015c000406d80a600dc026826500af0964291803306264d1a026c03700a601344918d6d006e013402b805320862ca40368075152229c455f8491016313e437d91b880eb410c03681470ee201d45178b711642262437d83a7009202f443290d907321fe41fc81310a9e04a203ad04300da02c40a390430776070c03a86fb0d6a054413040b1a362410c03acfa309f24602036c14706fa1dc41e58a2b167e060c5aa898716ba2c7c08086e5177e1c0c3be806d19860e341c487d919a6070c1dd8bd680db261c0c4819d02c633b409885650a962d0a026c0371b320204132805700a600dc821804d00ea2dbc5ad849109f201b41ab8b190e02037c58c8701034e2e945b78b5b092222f445d80f105f2025c0588b8080eb0134132805700a600dc03a80d702fa0d5c3048b6b165e2c4424884f9074e29aa06bc1a706ae025c8a58c6902fa02d43048ba314722dac58884f9025902d61dc847d232902c61de84f90dca301c1358851016a16ec2dc88010e4e3934267875f0ace037204bc6ef025d01d6026805700a600dc036c6ef06be0b8c5e180970b7e3c4a026c26500ae014c01b9043009a02c40d38bad0df62dbc5ad84f909222e941de8fa301ae037c1e5806d0cfe03846f7838d071239dc03a8e9681af2eb437d8b6f16b612445f693a681632eb437d8b6f16b613e42488a6713390136078904305f2182451c8b6b16aa081445a804d174d02461c493a880db16fc205806d0a1202c47f5824c8003311c08e8e1301ae04cc0004057a58200de0298021006e42bc5568021216e06a45bc8ee316a2124c37f8057021e336443287f9095e02b4019812a80af008485b84ed048900de0108053006e02440238aad00422d9c5a88491216e13e409e8057172e114452f88c919b226bc65b405796a213e40d386e5077a04fc5d086ef14da3104451869100f2154c02b8cd91e4d04fe37d8b5109f2124442c8cb70ffa33644b38e4c827b00845b384f9092228dc5cf8245027a03dc9b284db161a04b45cd413d80420cb445688af05f201345d0408980420222097c7430146463207bc6ff0e0203da048c053006e008455688ed216d00de0108053006e2ab45b38995025e2d4405e84f901222e5c52f88c9135e15fa048c4f9017a124425687f10ffa3e7437283bd1e8a154c09e8ba10dde310487590ed01220d84586810b20b904f627c84910df6299a097c021155a42dc4ca8b67146e42bc029852500fa09bc5d08b2d0df61b8402487030efa04bc0b380ad05da1e7c3ec8b79070e42ea097c189071247642d440378042014c17c8037008e2ab445788ad146e2d9c4ca8b9f16a20cb424880bd09f215fc0268bcd0dfe2e8407bcb0d17862de201bc02100a62ab485b8245019a00da074c3930e190006024800101a300340498017046903265b58b5523562cba063c7fd099d03161dd80e081771bfc2aa8d5c81671bfc0ca40a78c9e31e204bc6ef032502565d5927100d22e9a044c361221a04ea029c06100a50156199895880a7031c0108055171e2e1c519808914da47bc5c589b5012a) (ReplayFast.packedGroup 6 0x2636992808003000400481df004100260048001002601b43c1819b06a6001c12440138002004c01b801b167500de000801300430d9459d401384aa0002004c0371ada008400080050026032c0008005006e01d400382df06a60d6400486f3063249dc1f6400980020b7c01b86f300ea0d641a9823904fa0bdc00280210072070c0038b1706b607c400f8017029a2a7496a800900c226545018ba116ce2d4415580a700b900268aa8061001101d603e8075003a2a9203ec00105be075c03ac327000101b60108001000a004a01bc00106b600da02bca0b141e16dc02b405596ba2cfc5a1856507b500de02a800105ea00da031c9e71426276450589db141d00de02a8001006e0014065806280b748ec02d4063919a0c2202ec6d110ae1e9c13387030fa61f645908afb0afe0d9c0af838e80b7277c4f3808f13dd01560008b3b006f00041ac8001000a008402e8333004200dc5a88001000e2e845b3805509f21bec056857e80ab00840008005007200dc02a800705be0d4c17b805b00ba0ccc0e184e907ca265415587d900be2cb202ec061140500de0008007006e00141a98937019e0d6402d801f269d016e010803900b60ccc4ca8ba116ce04ec5c382ab0e1e066471a405b93d627dc4ad8a05140627544ff855d033214041b3817880ab07b4000403993460ccc51b4037800a0084009c0e314060cc44a54009932a2c345bc811f021604e46d1400180020d740098021001200dc215800080270084009805d001200dc01c852301ca096418982a900c500e600480390002008401b8081077a1b9402a806d09f21244030860f00b644044df839d017a4bd43f887fd099e036413981c30962071a01ac673260d004e000800b001200d40098081136a01d402a806d00fa1bcc8f788a10b7a440c1ce855d0dc207ac5038f2680fb002401a808100ea015401c86e5077a01b429388d50002016c248839d1c8e01f43f880d9018d02064d8927e80ab000402a803480fb007415440138002002c009406da1524912009c009006a01b403e80750b7a004c01a8059000101f62938035210201b203ac9b5037213fc93f403980724a7a036c0010016000401a80550a4e0f2c56d8e6918720ecc24140638376175202ec00911a9004e01a83130906000400481dd0bae1bdc0098c3d1a9a389c64182ed042e26fa02dc1dd0bad01660ee8a7e80ab0774585404d8d8a414a01bc0551ea900d6004802100aa00847aa80098002002c03080370002061401b8001009a00841608d7b00b21bbc5368c4100fa00248f79263079a145c0de8481006a0edc0694059806e00846bd8001009a2d9c73a86fb00b201b40538491040e01d202cc0210a4a23b41aa899520de2c3450b843f16f101360008037030a00845b38b87215e000402c8b2d009a2e6c37e8865104613fc9d8835d132901360108037009a1f8473a4059804200dc5b38001170e35ec55682c106ba265402e806d22223dc2026c02100022d9c0108b870aba1b8427f870500422e1c1ae8995033220941aa813a806f000402681d30dee00dc0008063009a009c0e9805916de2af45d2811b0dca02045ad849109f202245d485b701322eb402d8b1913821fc4256835d208902665d28ba90b6e2dbc5ad870510ba19fc2eb83bd073a0f2c06b81e2811334cc1ce8b6f16b613e4248811b196d02060e980b080b302240408001009a009c02c860920862e8c7ea80c880b72f0c1a0405980020134013805b006e013400081d3004e018c0408089018a410c02c84f5167a02d453088c10dfa16dc37286ef22960c54770857b05a6176428b4059806e013400081d3004e018c0408089018a01641ce860917462d5437e917c80b3000401381d30baa16c436386bf015e01641ae85d900f23b4c1aa8435013215ec8e88718818b016c2eb839d018a182405a40d785d23872062c6fb0c1245f45aa40b589f22d52058c525076a0c8a057d04316ba2afc7d191b104d5018e03180af151e2dba057c06100c60004026802700b5018e0408527166e0004026802703a6018c37b8483187a02bc5d283bd07963ad2057c52703a61bdc61e8b3709062ffc0138609165e2d54047c3a722f9018e03080630102149c59b90430002013401381d316b62af45d2811b09221b941de8097175216dc1e5808f1c35025e2df905480c701840408b370002013401380630c122e8c5aa8ab50dfa0a12047c2ed05d234e2044c00100c60132040c001009a074c585406383a60eea02dc60916d5014e2df9052809b0084026805300b6020473a802100c601b424880a700c203dc03a408180b6013437d802100c601b424880a700c201d68dc8b2c80b7008401b80530002013429280751cea1bbc02d83150af602bc0f493a50af607a42348235003e30e203ac053006e14940108063048a01840108705215e022485d8a1716f101b68828b5080a700041ae8021009a42bc71f806300a6023c27f8081012e0912026c06d004200dc000804d00c601d405382450a3639d437d8061155a26541838b50814f0f846774075806e09bc026406d86ba0002026c00106ba0084857805300c613fc71f847100da091404b80750099025e23884ff0e0a0f2430e8088810339d41228075a6ca136c4d6806120762652036c00100ba00da031c9bb16cd014e8f88b86809b2e244cb8b69155e)) (q (ReplayFast.packedGroup 6 0x45a09fc27722a1045e203815f14ee10ec2338553027e045a0b4c13d0065054e019835302ca04f600f8133802e10e2086c1d9006700cc67d813c806704cc086803302790436205863d0cca083c2628796806700cc086869b0d424c5c26240af815e2bb208bd1b110b23b3c0168f4902a63efc8988b4a806704cc1a9840702ca151401981650aa61b0c36a835106c21c5489f813f022e1a7c23f90af04ee21c452b4033880e00cc09fca5b227e2512019c5c306a605942a084070d960b8c0af84071fb210bc54080230aa642bc01991b1273204fa0afc21314b504fe7ec8467027d00ce2a08545080e15c47d58fd9227e11fc218869b2736050c097822f00662b5a0a9c99b16ae05462858f68827f2cdc4328fbf0ff2047c5b1906d170d04f61a980a682670d54099840b0277093c890901a82670d1c1a5854d027610dc23d847708fe3fa4099413b8696153480f854f20c6127c006891d003211ec2938c388267153c360854d0e36408a097cee300e904b60008a5513a2001c57c86fb025a2bb41ac8a1d06a637fc1bf8ac7055604bc57a823b0266313476c9125005904ce5ef92bb17b104be0008353158e001c6ff81df05160ed400e8ad305ee00041ac8a1d05a61b4462492a915e904b6000861b13a1020e0788074807700ec56f4075810601d2095c3ef130104a60008862824f1b3c2c84065a44e019208fc001159a0c841928a79000a278a08ec5750e5e0a8c38e411b8db2037a08bc4650e2e21ba08ac4fb022d043e000829282171824431405d86ce0172080c4f901a903de247854f229503b68228abc81cf0ffc20e402d80021444016800514150396371836f12c900b6000802c81c700041c540e18da64a2a06fc6e70dbe2be2041c00501050376000909e81b325dc05e8ad281af157471c89c481ab00042698a9106422b62023c6cf008d01960328aac807b00f43ae40d38a621612065c6d1056503260ed86f6818f00041bf40c588e623cc03c40a780024342047c08f0d32355c3b740a586be07841a84099975e1a6a047d2a921dd023600386ef21a10226000800721a1020e00088d68103283c5058bdd229d01d600081a280e73ffc7778698809f0004288403b881600ec57b8eb315e2013c1148af90df601cc50e80750eb22bb42d980af07d20e743ad407580e600ec57b840b00ea2b4c0408aed01da03547cb4081809e01cc50e803b15ee08a457c86fb08163acc57885b3015e0eac1f44075809e150a039c03b15ee013c1148af912ee01cc5728355001609fc56c81990cb6150c569404f80762bdc1ab804f06ba239a027c40b00762bdc7598af1028e2bb42d98af90dbe0d5c563815706b6295416b804f143a02bc03a8ad3093e0b84528855304fe484203ac07315ca0d5c56382d7081600ec57b8eb315e2051c57685b315f21b7c38080af014a359c1f4881f091e0e74252821080e700ec0468af68077026426c807500e625dc1ab803a80e70ebc56986d100ea2be437d807315ca461c0c3407588161f34047407380e6102c759807515ed01ce0ab83f7011a054c36285bf0e722bb40ab808d15ee1b3c1fb8af900e61e74906890080eb026403a81df077501d66cc90d080c31ae4093405d8da61c04323841d2516216443b8f9d0e2214d46fa403b84fe2be4563815706b6295402e80610aa601d4572855d15b2128439c803a80c301cc1ad8a5505ae055c91f8711046e21dc3dd8df50262194401dc03b009e287202ecac706b629543698af904fe1c0456580610aa60174572846f1aba20fc42c8c6f1f8e1f3c27a88771f3a1284098819f0e2241742a789090c86191c11b83f91e6e2bd46c28ad3260e0eb4576406195960d6c52a86d30e02018456988591f3a37d409887e500ce2b62030ca550da61c047c58131010501762a985710aea2b6457c841f04fe476c56992d300ba491a01dcaf50c262bb40448061159608ec32386fb0c12188457889d10b7a23d400285d115a62954821839d0102163444c82b1054e08ec32386fb0f1a215c41f83a3082a20e443b84f900760b42044c0611596191c37d860915e216f447a85d115a6461c1ce841480c3018457286470476029c3a2883d0f5220540e18088814f08ec38083f907fe2b7c017920d014e2b4c368898d0e0631e435c87c30aa6229c1a240a7893e0b842a780a7026221dc3dd88350b8e0d12044c6470e8a20ec41a87e9109611b4304869515e2097c2fe839d084d01860448a1d00c225dc23786fd055e03140028a550da6369c66887d9073a19140e185fd15e10316044806112ee066450e82af00921a2c37e841913a20b2405a82190fb102d65e584031775018603086d30dfa28741ab8ac710ae08ec3d38839060a2bc42de807d80fa3b12058c0ed15e902263458088815f07240e28a55000a2742053c5530ae24834385408995ee022404cc61315d9022657b860915e216f4044408f8c122bc2044c62126ba2742040c98d107e1adc4258cb707e21a5203ec1c30ba501d6563807300fa21dc03a922115ea1e74906407d85ae1eec41a8df5126a04c411b865115ea18b41ae8a1c80eb0d5c563924324421c4490685531bc501ce32186470c922bd40ff8af080db072416b823b15ba20a44188f9d0f522dd419f406186b6295202ec005034500e62828a60806f270c4e9402180ee3fd2009c07311ed) (q (ReplayFast.packedGroup 6 0x2cdc23380d68257157409f881f025504fe07786fb100e4bac97e8b78816304ec077855d027e0dbc000847109fe029406b85970c86207c40392fd01622b7a09fc4ff08e20f2209ec4ff04e904ee077868b0b1a30f427f83c906de000456540ef8df603ba095c47109fe165a05cc4ff01710116022819702c504962ac91ae82470dbc8c9411d800e051a05cc4710171046600089cf06522842028c00100a1045e195813c822700041ec411180020e0a087c00114ad04360008fde8213000485a40fb8c460a6207bc0012309000e339800281e7000418140ef8a02103206fc00124a102a60008ec681474c1c042c2371d8901861b3806080df0fe46c24047808e0eea010c001050500663698864802f04a41738005027a284200ac021267d003e00a800f15e619f42ba83df08e63b4c00b4015801e11cc2ba86a50e4a0f7c375801504f6006200bc0fb2319005600786eb06ae27742c98575002a028c1e74015802a003c4ee85750d4a43ba00ac00f0dd60d5c2ba854d00020552007c06f002e463432e8017231a01d4277800f0aea02a400a86c10dde15240778084802b005c8c6807509de003c00a811d00f2026c00091748153005c8c680150d7e1d1c0864085824a026c042816e80df01d42ba872f0d82152435f8017231a01bc1ab82bb01520034042808903b21752054c5750e3e1cbc3609331002e2e7444485490d7e463431d80a921dd01be39786c1266201bc0a640a9a2860912037c575001e005c38f8b9d0e5e1b047b080ef0a9246341bc8f830136049200dc289131100562ba845308b21952007c017231a042422c8007001e04240548017231a037c1fb80150aea22ac436801b014221cc7c780f6801f042406f8353002e463403786791786003c07941098aea037c3a38b9d0e5e1c7c3609331111218ea06fc0a9002e46342ba8109228611d408686c12662037c38f83490299037e00b918d021211d400380a9001e050406f82a1003608ac053410d823a1a0c3974109802e4634086872f08b20422086d18d0aea1b0487785488213005c2ba811d0e5e109434140a981521b040b59330815315d4054814b00020f3a054c5750e3a0d5c0548001061502a62ba854d0e5e005c08e918d08b202a4089840b10d902a62ba889f015103de13c835e802f000400b810d01ee042400b410d800e227c2ba872f0d821524998807502ca069c0a641098cda03ee4e3807481ef005c2ba871f0cda19bc0868078802f005c12240f3934a029a00bc575002e15342a486c10e3a00661a483ce802f15d400b872f0e3e1b04998807500320d241214019834e0de40a64017801a117c00b868300ea06ac06d401788be047433c86bf0822005c81e8ffb0ba1005e00b80190ba9037e2ba83f722861a0a057c49309222a641e08a90814b191c06b402f8f1e0004563401d815e2872008c5b507d10036006801d0ee215242ba8011003a003401787710a920004052859f15b641dc03a40a5803a1dc400685490ae64aa46b68fd8801b003400892a9235a43bc2d5408f83b2029a040ca13000203ea00ec075003a018e35f876e80b3008c1818a4307fe419200ec01d0edd007e16a81e2803b00748cc815f0bad007602c8011003a006400f8357028e05cc4518154803f018c2de801f0dee00b400c801d0a460f2c56d8011029e043c4b681530c1e257a031c059002216a202fc5250b51016602f80590426018c12086a080c7017c02c857b227d0166031805f000a4aa42bb8579028e061409d80810d42120402c814f027e138a02cc05f01021a84006857709021a6c03c866b0c864aa42bc80050aa6016401680df192a410c04791f50255023e8218c788103017c2bb913e80bf017c053800700c7482c7fe8efe80bf00349548d6d0af2154c02c80a705ce02040964059a552008a02ad11b0d310036008847b001a46348a192a903cd00360a3805f00221d5c8a18e61112211ec9548055001a247400a83b308ba30ec20b8117006614ac02c86f7041603cc6ff83d080b34aa4008914308f6016448e845d0306105a02bc0d914a9015602f801108f6450c9548e61086e11747ec4037800200da008c0110b4a1a8404e86991fa6168427a80f72552000403a81230a4a148c00b8079077e008c231866908be46c414c802d086e1dc413885492556015400286d101aa460409540118022168c3cc40118b4e004465385a7002211e47fb869a8023000403a81a7255243ec2d3817908f203dc008869b04d209c489f81df029e0292008c0f72552343c87d808f0b4e05e403a81a703b2391434b8643004600440f9923d13a2283c5ee9375077e042402b814f0222002c67880a506a6018a07bc0f700ea174c363820881030c940408a1281ef05dc34c818702fa05dc03a81ab0b4e048c29181190a4a03dc59480a681ef169c27a80f70287061405340f7a5521bdc8d88e6117621a843ea8ae10bae0a4c957877102860e74645932701ee32dc02a418782ee1e620c1c03306bd05f60bb807503560efc34c417780ea11e40d5817700f105e6877876682ef029c15e82b6825729c455f812b153105a60008a4282bf077c053415384023034308413d864a04b208bc5710b5504360d580748133148c03a404781324c1a019c35306ae029c0198047081604f2023c15302d200cc1a9810d22aa011c00b801f0046) (ReplayFast.packedGroup 6 0x37fc173810f056a037407b85a90aa60eac8ed86ab07d103de17382b501ee01d427a8523027e057c06a41718002457a0afc0a901ba0eac2489147173205a406491430ae6230a09fc2e701f303e4054404f85ce02a4302804f23de03e2071c6d310b1035e7d580c8815711ac7df40a981c6001406b4081800a020202ac00f0191008e02a861d025204fc01180550dee182c05489f10b7e3acc32f8225257902a605580558046001409f861d00aa02a209fc61713520014071411f8c8e260208ec7db0305046e14d845709b503ce321864902ed0136292804c819303240794107875a1b7426e40c9820e00140644107800200140b589c8819305ac4fa40c1875a0fa2057c3012391027604e81b280f305cc01040558192000400284b900a9019e2db80c080c73b4c0b884c6803f018c018800f000e007c54c86ff00f229c43768a9100ce063203cc01f00f200c400386bf00c602bc33086391f66102489f80a6815f001c0578aad01f3184c09440af8dd60034003808da2ee04a2031c0310dd6001c031800d0bc1018e0038a96803f0cbc03180790062023433091390dda1bac03c808d0d7e198431c93390dde4c0476580f9005a063466c83b7077a38dc5fa8ead0bca181400f408d8dd6091200fcaed003e2d9a03cc6eb004601e401680070c0a035a03cc11d00620034022c007025100c60188617000e26a401880450046001c0c78128808b001c37580310c0e013a018c107008a01e42988031015e001c82186ef15a600ec375802d0b6e1bf437686ef15b2124436a811b06ae405c563407980620234375802d015e001c82186ef0d7e041c5698ae5159601e4576811f15ee4d7450e813f0d6216dc0518af4827f11bc37686ef15b2124436a8f7112ee0d5c5638701202d047e3778acb00f22bb43768ad90d7e17440c7839d15ea3f5472340798dda1bbc56c86eb005a17142d983ad0bde1fdc3f8882d00f2173456383550039041e190803081f31bb400380d4808b1bb401886eb005a02bc37786d5008a041c07c8605170d041e8a5819b167d03e6375802d023e011408380f90dde181457641078b6616dc5cd40f980620b54022811f22da1bb48a586eb005a001c82187ef0ff203e45a1906d16f1011608f86ed0a4e45b48a58031011a1bac01680af000e410c37786bf0c1204fc2e88213020e061c1ce81f909561fc43fc87fd008a057c56c8ab116d9057e1de8f451c7a15542ed87ef15bd01165b18ae516e601145c6413f97522e3c57b8b6f170216dc16a80f8823f1bac01680af0dda047408f8527185a063c5b78b81171e0ef435f8555027e0fe40af8eb8823f047437680310dd600b400390430dde047c5c78af716de2e7c0c98b80823f047c376914b00621bac01680af0dde1b5435f86612602149c31c8ecb07f24ce40cd83bd032e2fe471e8ebb15ca06545c3419b95b22d845b382d50dfe06820cbc3bd027e3ccc5fc8e3d16f22b7c0cac5e507560b54649411f80621bac016800720861bbc376811f167e2b4c5a18b5103270b542d980f8806300c40038129023b1bac304802c8063001c54180af0d7e047455685d1073a00c208ec6eb0c0a00b201dc03b15e9046e56c830712ed02be3768b36812b2c340e48a62808b16dc0224073800e001450981c51741015602a800102d60ca430589cc80ab01cc2df8cfd00aa190c699839d000e020408e800d000205ac4e889fd12be02c44d38369214221dc43f887d0fc61f4c411838f054a1a84233859d1db613d493a87b513bd01ce00081f70002001c011802d02360d4c039837f1bfe1774057931f012902be5e985e317d101e6372830c8063001c0c7802313021bf45cc8cb7153202bc248866d00622a4202ac0550d3500c61e0866f011201e40ec913f006208d20c8d2c1011102fe3368a59017d063e044866125de1a649828453227d063600380dc830f001406e4117822e3dba0c1c1170e9505f608b8750814711bc66888570776190c3d381c3014501360268d4482f3191c324898102ef3f3c016417388e229ba0b7c6fb1f0d05ae192832b03f60ccc096413b82764172060c2d70181011e330804682bf1c4c31c4155933a266c323899e82a71b44381414f94e225c40248a18822f00040a78117065e0ccc4478005110d053e1948116828323b403a413f8aaa3b2424b86e5077a13fc50a412b8d9e1c0a08bc12b064222540028117111504ee3e183b08257000444d4109800a04a207ec0770a7903c6003802081df25fc0cc8b2681af26a40848aac8173074c05340b192be06644fe40a5a41a107c5b840458dfe24f201fc55d0df6029401f84ff1ab900fe052841908de02e4326864b0b1a12fc370855d01621c1406b858518be14c40228197031e162422e846117f62fdc01f8029072e19ea022c4bf0e0a163406b85850a62029420c8c5f0d4e11bc05c864d0c961b842ae80b102ae166c5e7881f104220742c480fd0eea1f8c4008ecf08ba1184078833d1e6a34bc5fd8bf706e200a41cb84050fba1d247c08753008a13fc77b84cc81af029420c846f0b1a15743458c72817313fc06b40b18d161c14312864718f202c462f8bd5180502c660284891801029605286cf0aba432a052c0b9016211c427f80a507920dbc0008ae8817304ec05c80b101de1c1425f858d005a1704095840b03fe116c321849f123a)))) (q (q (ReplayFast.packedGroup 6 0x3b40948087804211c481d8613010e02a2076c83f10ee004c0d98559007b3fcc05f4033843a065c01081990e061df442b87e7026207940a781670066008406280ed021607b41fc803c81db00840f4811523ae132c0764033832e008409b803303d104de0cb802103320874381877d029e059c05681e5033a20fc42c880510ae1f9c40f813703ae08246ca8b5901db06cc00980ec8413065c010883f103e14d48c48760826f065c01e85350ec213d43b4403d88d610a2015c1970042066410e819d03de0ce4380928b10a21c0c3e8887710561df43e1816b044606cc1b385e7249e31ec00081e9055a07643718ecd05ba2124850884f1d1e08dc100825b0056157c2b08643007a04c409b820900c2059c98381e51dc202a42538559021607b41fc839521b1088e38083390042066400980690252079492782af020a0cec3bc4221821605dc08a421f80aa008400981290aa6083c08a8fe2843b0d540ed8701007e088438187c3032e4a2c40f8021043e087406b81e90446154c27f8760844700fc10f822106aa076c38080130e061f0c0948197251600840cc821d01ae207c0648177022a30da10ec35503b6065c09c821c844300fc1aa81db0e02065c02a81390e061f0c10e421f86aa076c38087030f8604c410ecf85017d086e29884a2843314c420940c98a960322108c54d0191082e2a780c883db1544064414b881603220a4c5710191050e0a580c88217128406440cd82d607b204bc001021501c6368814880a70664981403f812e04a401f864300e2029a01fc053007e42bc0d9835503b60d9c98f405380a606ca04bc03f03f9014e37180be807f0d540ed81b30df6014c821803f001a04a441f836710ee40fc0168027014d014e029803f83b60d740cb8143004206cc094803f0415014e066849f00a62e5403a4053819a025c0298a68819b076c06482110365025e0d98097009e050c06681290df6085c821883f10ee46dc05f421784de01d2066c21716be033403a421783ae050c09481b30042025c02786fb1a1621dc4f9820a810f008427a918909fe021c0f4421186ba065c1b3843f0417002c0f442098aa615642ae80c90d1e07a2046c12901f216fc04641fd8c2602a2046c6131a9e02a2034c08d00d2095c283406980d204a40278645005a095c10081db0e0207f482188591f3a08220fec12904ae08040ed870103fa082676680be83fb1efc3e187a702563b1455480a880d3095c100804f0252076c0c88701004207f4821885910ca01a47ce8833104600b4314855323123d3a0fec975015223d48bb4191809e076c0d98fc3017d0616730802c828f004c0a340bf8002076204ec013000e065c0a78199012602746128cc681671b4c0a78bc4813f0b9c06e409b8262455a044c0050221019e0cb805986420142023c16b035100c619081e68027004c0008046802708240188089002602fc04f40138002004c02c91ef0e990166104803180620644105403389fe02ca009c20900b201dc337920706f21bb438f85830066004a02cc059260a130c0508f8280b3016404d80a100cd026e02784c5041247bc0168007077e3e0c93390570c3e1c6401881fd01920ffc0b44059841213148f7800701360efc7c1926720ae1c64876802d0062187c0fe805880cf08cc044404780ce013c023820a816f05c40ce4067830a001c10b8067215e02dc16b8211036200741bd4211864202de0038067215e085c0c2821103b1019e10b818523de00b42db8625000e064400f904300ce07640ce8201016d019e0c8817123de00b40039043003e019a10bc00712f106168f78089030a081610280a8842b0b5c16a81b6842707640ed8211a75e0672107c57d019108360068022841702a430291ef005908268f7802d001a1814054420782d6073a102c6050059080e0b5818683ab344406a404f8002013c0ea419390ee3cd2027c16b0642064c00289808047008c0274171804605c2040c023010103ce01180f28077008c01d4073804601ca04ac023012905e60118178829f008c0a740578046015a0aac02302a9029601180a48163008c05840ef804603ba00ec023003900be011802e8037008c00d40178046005a096c0230259036601180d881db008c076402d804600b202dc02300b5080601192a083ff008c61e41fb80460ad2061c023018507e60118dfe83ef008c93941f5804648d20f9c023236107c6011915883df008c44941ed80460cda0f5c02315b107a60118a9083cf008c56541e5804629c20f1c023164107860118b3283bf008c59341dd8046257a0edc02314c507660118a5483af008c54141d580462bd20e9c02315a5074601189fc839f008c50941cb804628fa0e3c02315c907160118bac8383008c59a41bd80462dc20ddc023172106e60118af8836f008c56341b380462afa0d8c023143906b60118af68357008c4be41a9804627620d2c023133d068e01189de8343008c517419f804627ba0cec0231431066e01189a6832f008c4b84195804626fa0c9c023141d063e0118976830f008c4f3418389c20eac0e490fe823f008c55f811f025105de24f80c882e71a3c064415f8f36032209fc3cb1e123aca08cc3f90213152406440c59f160322007c47311e6003c11880c481ef042408c40b785ba02da027c35d00ea069c1ab88ed009e02a40b881c90002) (q (ReplayFast.packedGroup 6 0x41c0c1c6b907d1041e1d682ef22121ec43fc810681ef0214009800102a20b9c369812f01ee06e437d81830e6e07320c1c12f02a20b9c000808501ee015c0538cfb002606e437d81d30da602a400e886510a21fe43d78183211d05ce1dd8e61009e313401640f786420542042c08504120542042c001010a0544173810f025e054419081fd03a60b9c02b86d3090a1fd43d780f70386423c1f590fe81ef398404b408582a20b9c369812f044205cc02b81b1031e071c07b8199055e1ad41698c7f10ae324409887a705d20d84042835082e705440b8815105aa0b9c02c80f7825e063411082e701ee1bfc0bc80df14cd03de1738021025e063405e86d30216083c06b810902620fe40df816902e6013c37e885910a220cc3d78d7f05de00b40e181c901ed06fe02481bf16b1088627780748437154c108415186a604bc0eb8197208600ac2a9821b0af2083c01086ff02a1086e09790430056154c0eb821383661bec68588770079004602781f3002106260d9818923b200aa039c00700e6072a104c2e7025107c609481f103ef180401641f186721b3c283804f0002084a031c6eb0059003e0ce833900d2003c2a981f12086007c38c871d0546018c01541f1825223d404bc6090059003e04b802d11ea067419c8069012e00b402a8701208605e40f883f90f9a013c1af800f0e0607643e18e8e83e3164402a4161807e06740d980cd10b23e7400681f1015200ac1ab8161194208120b0c1db009e07dc8048abb06860fe40b0409590b23b3c0ce884910e2076435786df005a025411c804e83e300ac1b3835703b507be0eb9189237107860eb904310ca208c42887f510ae1f9c42c8f9d1d9e1a2c20c81e1009e46dc0d98055043e008403c814301ae08440f4811507f2219c18f88b0828704c40a18f8503b5078682188591f3a0d5c0ed8ecd046e3b3c0f081b301e642820f0c1d720862194411821f10b23e7402a802106ae076c7c2813104220fe41d38d8480a7065c015855300a507360c781c700ae056c84541bb8f0a1b4c00081290042016419081710332028c0ad82af176e26e45de4191874e32fa023c005008d030635586ff01521b8c06e801d018106261b481d882fb086c36541258dfe15646ca8125191e0fe419a40a3836206b405181c682f3124c0c640a38146079a05fc1c1017e42840f34167892212ba0b2c16b02c7073c002810e82c304c4108415d8386398400e415b836201240f3406b80d631e209ac1b303d201c40eb412b875602a207bce610151036e094846d03c902fe0f086470381025605485b5215e0fa4624809480bf05dc25b404183e206ec2aa81bc806705dc084402b843a0674015803303ca053c0208129055e0334381885904c61f4c7678237017e493c0c4800100ea076406d81b300be007c38c864308da334206dc1292142190c0bc40bf843a0674019802b019a07940cb80bf031201d402f85ab03ae119c5e440cd8df61bfc02a81b2817f0d840208129043a06741578033029e065c38182630efa08dc0b1800102620cec0ec81db06d20d440d986c30e3901060208013043a06cc37d802b001a02a4019814f03ca06241d490991b390106015800d015208740ce803303ca065c00981b30df604ac42b87e70efa4bac43b814f02c604c400081d91fe60ea488e83f90a6a0842019c02b006604a40099143001a06cc0c480a90df64bac3e88877000207641b490a1071e190c1528fb2806700ac10e819d0066015437f8cb30fa2010466884670b56169c0c4924f06c201d438e8525003d01063218719042e007a019c21d033a0abc34580330262065c0f781b30df61c0c42c87d31d9e010409a80bf023e192c32680f3046e098c0ad8043249e05f41b480830f6e033205fd0a1017d01060d986fb10b23b3c42b88390d160674076821100d603444c083f9032207645dc878d06c208dc8a84033805600cc020805503661bec42c8ecf01a202fa035c1b30252190c08f864900d503460d9812921423a1c321811f00d700b40a58144808300ac01981290082062403a806b00be075a035c21d033a00ac01981290dfe01040c48075010e06cc42c880500d607342b283f903d2148c2d6846719a2190c08f8613074a02a2043c5ab00be119c00f91a319a101060cb821d19661f4437f802b033a31fc92780ad06c2000403a81d906d206cc38e86c12522007a019c02b043a065c009914321f611ec0d9818909ea1bec38188590efa20140b18161008202b453b8437073a0fe41af815d20fe14fc0eb8d2303d100ae10e81970042066401581db0066034406d883f0e0621648ab881f0efa2014056816b0596010404380f7002606cc0b285590f4a33340c084f509e2075a0b2c02102ba042421b822121f905760a58164810f00840cb8033043a0664068808701b7067437d86ff0dfa06cc4c08013029604a408482af0d8a18fc31c829d01b61ddc3cb40d1832e008410e819d03ca053c3bc877d0e061bec0b581b3032a004c09482af08de02740688bbc8067008410e819d026200cc37d86ff0dfa06cc4c0801302520abc07681e5029e11bc09bc09d17ca3ee45de40ed82960842019c1310056076c0cb8021033208740ce883f10ae1f443d3803301da03140eb82110192052c24786c904420594603812902ba493c3298361046e0d42076c1970042) (ReplayFast.packedGroup 6 0x3619c800b0042003408780690011003609490430e021c1407280d103c20792005c013008a410c006800b0366008437d883f10b221dc7ce802706ae076c2f381e9000207640728ff30286012a013c1b3208600ac2a9803c8017000400580452086009c38087030f66018419080570f1d002e0229043004e1c0442c8f9d1fc220b4070887700160134009810f016e01440374061804e0ce400981f90016011482181c3021e0c840b9801c804f002c006804500260634018810f01ba043406580d480170d74031800d00160432006c04501ba013402290430026009c0d9806103b60d9c03681e508f6004c0d981db06ce00fc066800d012a154c049802a80db0334009803f036600340b0855301290186009803f019a00c40c581e880a3072403685cd00c2013a013c0450026043c0138701009a01148218367041a038c4328f9d0ff237d4098805b095e4a4c24786ad23b20322013c00d008a004c08780230df60134022904310ca0c843fc800100a206dc0138355006207aa03cc00103f1013602280dd009a0eac037c14701510136031804d073a01bc022904300f2004c1d5850b0152175c69981c3009e07cc8e288510ff21ebc84780bd008a016203cc0130366065c01586fb0332154c2858d58809b0134031406f808a0082031c04501b9002e022904300260d540fd88510fea018c433800b01a9018e0229043043a016e05e8058809b0034095404b8aa603da022c00505ce004c0b5812d030e073c37183690da21bec1ac819b008a068c0a987c3263e190c1ad8111009606a4018805a80971bec3688e8f2692013c11b863d260e0fe488580a8808b0d6c002816b06b2066c00981cf0df6061c36882e7025a0da4371811110e21c0c2a987c3008a0d4c0d4404585ba05bc95a816d026203b40274027817a059a00fc14b0b7e04cc2ea4019800e037a004c009008a074c00f812f0b1a001c00c87010026120c01381e909fe012c0bb804d07f23c24031881f275606640cb915d073a36141da90ae80c711bc097858d0fc620fc4238bfd17ee0e741eb852d02be04845d9404d803e002400380190672163402281d3025e009c0f4804b02ee13fc009848308de1c04084820b0aa635748578bfd0a5a4edc1da815e809713fc23780bb19e6155424b872b0d46013c7f183f910421f344008f3b0059009e004858d0026120c02281d308de007c097800700320ce438086d301c22194425880d00961a5430486130c8600b405486eb0b7a17d42fb8f09074a013c80c804d004e0ffc7648e5d04760682026c12f1e1205dc83181088097001c00c80090e02074c369801f025e011406a84ff071a475a00fc00700321c04004858d208621944118045003e07940eb81ef03220e9c247821f0232361200fc019000e410c004858d0e0a011400981ff003e013c0b480dd0e0221647ce88510fea215c3f381910a160e9c8eb8d5d25ea36142168e47196e05ec03f855307f20ff42b7848f102607b43a0813126e2012a00fc00702d2001c8218009008a006419c8701002a16fc1dd80dd01720e9c03780ea802b07f402240098026001c0948009003e03c402780150152001c857801903a601541ff80070e0221646ea88050c8619147b0802d1b7a154c0ea4015800e05a41ae8055000e006402783ff009a00b42398219002a009e2de870110ae02e43f385d5073a11b48e64015804e004c00386d303ea2f8406d801517f5013602a83ff000e006438086451afe20e47f08857032e1a9c03d4009803e001c0108007016e018c0278055003208ec0038fe1001220e41b0804d1dba05a2031c05500320ce4003804f033a079410083ff0efe04e40cb807500aa00640038701034e23b482181791dce154c043404d8c861914031871a803f001c078801f009a029c00c807781520ce408d81f680a7004c00381f0809b001c00f90af015203c402a800100321c041ae821d05ae040c005802d01f61f0406a401f81e2014c2df8055000e01d40008019067213bc05b804d000e007c172817c80a703c400c833904ae16fc02a80eb0ad201dc2bd867704850066003801900aa008402281370406001c0df835700f2215c3d388650ef6014c0e9817100b201240dd407984060d5c0df80070da601e40cb40198032001c050809d032d028600c809d000e016204ec3570405024e4fd80748033000400c40538026001c094805303c901e62c681570026001c369819d0252053c03c82af0332027405a4019800e06fc0ab8203006204dc0098019033a04a40f281e9029e0abc24b810501b602840498fb917c502860098007177602cc05081af036a121a082c007002604a41578157005604142a982370b223b9c1fc804f1f2e1f1c0324019837e04dc00986d30642079c0d8815b035a0abc00c81050fb21fa411b801d08660fe41ff8f97009d080e003818e83770abc3f6908a826f001c0c786ff00aa0d5c0df8013000e06ec0ce8129029e008403c82af026d06ee02281fd0dfa013c37f805506ae06fc009800703750116009804483a7001c0b441cd800206da0dfc00706aa063e0ed818d80022312083c6cf263e1ab48a040f782160322018c357006102fe00080be8133075c042c005040500c604280f7006202645204031810a03dc00680a9002600040a882e7025e00c4190805703a606e400e83ad0df6))) (q (ReplayFast.packedGroup 6 0xa605486cf002a006c08786fb001200640c78355016e20fc43b812f01aa01d4000802b0392009c0bb802f00421c3c4e2828f089e1c0c3be805900521ae416d82d905d60fa4845839106da010c08b402f8d9e21443d78525252212d4056839d03060bba015c015001204bc05280a90d9e0622013c009025e005400d80d5021e159424b8019031e0d5405b8001014a02a402c81c90df600a4367818110e2215c0938c7902fe0e1c1b587a7072e111c27987d904ce189c200804302390066004812f002a006c06a810f00020ce40fc8027003210fc02c4027867200240138553029a0312013c009000200540fc801b021e04bc0528193002a006c08786fb25d602a200dc009025e0004052807502d600141a980cf0226073c0d48037003605dc02f92bf09ea02c44bd81d0804b0054087401d802a072c00e80a8803f012475992cf07f208dc299911c803b072403981b280370024097819f087e077200cc4970366076c0cb81d90aca0092001c0030019005e004812f0df604f400d8d9c801f002409781e9036600840ec80f503b5003609785890017052c01940098016005c006800f0da60b9c00f8009003a00641aa81fb0e060c843d9805b005d006600e8009003e003400786d305ce006431280010642016408780b701b21bec24282af0fb21ebc76c81e7005e08dc01d803101e601c406a401d801e00640e180270386000419083bb0039009e00782e7001a016400786d300120d540fd88650ff220fc43b87030f86006400f80bd00a20c8400081f9036e417481f8237005a03cc730804a8013007c006800f0da60064312800900020c8406c803b0dfe21443fa9293073a009c0e1828b0255009e006800f0da60064312800100120c8401d86ff10a21ebc06c802f06aa006431280010012003c190803b001a036400f82e70dfe124c60380310201007e04f800f81320034029800f000e00143688019003e07ec38187c302d604b40e781a926de198c01e8ecc803f0d4c007c6d100320034005821d0056154c01c80270012003c0ed815103d2124402280470fe6342c65980cd029604543e684ab073a007c0324047801a1b4410e800b0012003c0ed815103d212440ce802b0aa61f443ff924f0002011c02b402783661bec6858877004d00e6368800d0056154c10986d1001a00ac2a9821d0016002400781db02a207a401c8021022a1cb201cc0cd04b90066006800b009e1bf401c80070012410c00c81d7043a003c0ed815103d2097401c804f001a001c00c819703ae410c10e800b0012003c0ed815103d212440ce802b0aa6469c3ff87d10002015c022924f008f13e40574045800e066401081590302015200cc039000e037401c800d000e410c02786fd003212442498055008a016406a810d0136035a022c00d000e016a00cc039001a001c02d8039009e1bf46038075008a13bc00c40458072001c06a804f0dfa097201cc047001a002c01c8045009a014e0448196809b002c00680470072011402786d1009a191c040811e809b013404081b2809b469c43b90a1039a1bf438187c3234e21dc1b3841d263e1c441fc86af0aa64b0c098813904210116368804f0dfa1c0c3e191a710ee0114028864700990146173810e809b1b4437e91a710ee01e405e86d110ca1fe498f903f0d5a00b4257839d1142012e08380a8808b013c0d281ab02aa0d9c6fa805d083a1c4409883f9043500e6006804b000a019c02386d1009e002c8d38877008a02fc0258005008e013c026800d0da2002c1aa91a710ee00c437e80392142014401581e9026a154c370806a80a30d5401886fd017a097400081ea807306f40d98039060d0136002804f0c8e043a025c04f0096191c103404b8016011c368804f06aa469c42586fd006221943fc80c30d2a0f9c31083f11c8e067a022c045008f021406e4045809e1b440b28647008a011c8d3887721420732023c1650da2013c1aa8031234e21dc02387df00020292023c04f06a6003436891a710ee009c1aa86fd001a054c3be817101220162022c04f02ca1b4437e815301fe1f0c41c804f234e21dc323836702d61f7c5dc80e70e221abc37083f90aa64b0c09881ed021600d60cf800501a90036000800c801f001c029800f015100361ab800d05ce00d406e403d846e13540164035801600341738129001a085401e804503f20d7438086d3064206e40d882af1892013c242883f10b2215c0418c910f5e21dc4028f9d0f4e449c961802d02ea00d420c803b02ba04944de802e806b00f4005800d05ce085402281f906ba0c840dc86d30e0206c462488591f3a4b0c0988935046e20fc43b9127005a215c3f3804f03ce011c052804b01823e5c01a85688097079c08580c9041605241fc81c7014604ac42340478e021b4c0a980ff263e1f0c3f386430c92417401682370b824c1c32080a907f20eb43464045801a002c430800d0da600f438088570f4e2164419804506ba0c840d8823b1d8a070c12b8305030a0072022c00d0da61c0442b87a7009e0c840228237008e0d740d8801d0b7e01f2023cec506ba06c2022d36d012d00f6462800d801a0d5c02381da8027052c2e081450c7e190c11b80e8801b0d6c1ae81d9001604a4821870110b23e747668237107e05ac0ca887706720674100800d002605940798122802704a4004800f00ed) (q (ReplayFast.packedGroup 4 0x5a2000c015001600541ab801b06ae003c000802a801f00541ab8003001e02a400c81c902d201641d48011003e081200cc355016d003e07c8353002a002e005800d86b6006a005c0090002050401580230019000e0078015021e002400580a90d9e04bc010800301aa004e27f84ca8007000c00580130042066402c40138016000c004801501521b3c0978021032e06cc0f484ff0332132a007c003002a006a006c019031d002e10b80088007000c0a08008800700541ab800d0026002c1ad8003002a002409781b303d2076c01082010bce157427f887710f21eec4008e551269002e00a800d00260d5c004800f0015004e1ac803e801f002409780150082034c007835700f2000c09f80c71d29003e004835b011900361ab802300260d74007400b8016003423280fc801f0b9c00a8009025e000406a818f016e00840fc800e80270b9c012400f81520b5c370813b00260812001c00306ae005405486cf0012000403a802706b623b400740278012000c1ab8015000207e409781fb01520b9c011810f01aa008438792eb10ed004e367823b12ca004c02740038012000400a801b015200640c78355016e00ac01381770392043c37d812f01aa01d436788510f5e00bc010855d0052459c17785b30b6a02b4016804f00be000c27a80ab02d1) (ReplayFast.packedGroup 3 0x800700190006001800916160002001c08f00030054054861b02c6003c0008003001204bc00280110026078c07786e109fe25ea002c0a90c36000400d80a90c36000c00b81a3000a002a00bc35b01521b3c004812f01160352009c0a90c361b3c004812f0022022c01a40118152186c000801a801f02a430d80010032005c1ab80110026003c00dc1d1000a0082009c011002e0d5c000800301521b3c004812f03c6077c07780128023006400b8357040a02a43098003002a07040e5801d038a06941d4801f0021006600a835500f1005e00a8078801f02a41d480030d9e11ac00b400b8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38594 : (runProg 6 (evenMask 217) (s38594,get4 s38594 0) p38594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h64 h66 h79 h94 h96 h100 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s38594 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,Z5180,Z973,Z973⟩,⟨Z1894,Z6677,Z1894,Z1894⟩,⟨(R u52 Z2667 52),Z7495,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4031,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z5379,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,Z6873,Z2076,Z2076⟩,⟨Z2873,Z7723,Z2873,Z2873⟩⟩,⟨⟨Z555,Z4807,Z555,Z555⟩,⟨(R u28 Z1347 28),(R Z5557 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2248,Z7046,Z2248,Z2248⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z720 7),Z5013,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5835 u124 124),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2444,Z7278,Z2444,Z2444⟩,Z3470⟩⟩,⟨⟨⟨(R u66 Z87 66),Z3760,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R u52 Z989 52),Z5262,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1937,Z6749,Z1937,Z1937⟩,⟨(R u52 (R u36 Z2685 36) 52),Z7553,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨(R u71 Z370 71),Z4571,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),Z5399,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),Z6896,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7787,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z587,Z4861,Z587,Z587⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5723 u124 124),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2272,Z7078,Z2272,Z2272⟩,(R Z3263 u125 125)⟩,⟨⟨(R u32 Z778 32),Z5062,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u36 Z1715 36),(R Z5862 u124 124),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2487,Z7332,Z2487,Z2487⟩,Z3524⟩⟩,⟨⟨⟨Z247,Z3821,Z247,Z247⟩,⟨Z1047,Z5313,Z1047,Z1047⟩,⟨(R u7 Z1984 7),Z6795,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2771 u125 125),Z7619,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z462 u2 2),Z4735,(R Z462 u2 2),(R Z462 u2 2)⟩,⟨Z1221,Z5423,Z1221,Z1221⟩,⟨Z2190,Z6937,Z2190,Z2190⟩,⟨(R u121 Z2956 121),Z7850,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z620,Z4886,Z620,Z620⟩,⟨(R Z1470 u30 30),Z5760,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2332,Z7146,Z2332,Z2332⟩,Z3373⟩,⟨⟨(R u1 Z830 1),Z5087,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1782,Z6077,Z1782,Z1782⟩,⟨(R u121 Z2544 121),Z7388,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3866,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5335,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z6851,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2853,Z7675,Z2853,Z2853⟩⟩,⟨⟨Z518,(R Z4766 u124 124),Z518,Z518⟩,⟨(R u121 Z1268 121),Z5487,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2225,Z7004,Z2225,Z2225⟩,(R u57 Z3030 57)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4935 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,(R Z5794 u124 124),Z1553,Z1553⟩,⟨Z2411,Z7196,Z2411,Z2411⟩,Z3425⟩,⟨⟨(R Z912 u81 81),Z5148,(R Z912 u81 81),(R Z912 u81 81)⟩,⟨(R u36 Z1827 36),Z6509,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u52 Z2622 52),Z7461,(R u52 Z2622 52),(R u52 Z2622 52)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u52 Z977 52),Z5184,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1900,Z6715,Z1900,Z1900⟩,⟨(R u52 (R u36 Z2672 36) 52),Z7513,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4171,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z5383,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2080,Z6880,Z2080,Z2080⟩,⟨Z2877,Z7771,Z2877,Z2877⟩⟩,⟨⟨(R u28 Z562 28),(R Z4811 u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1358,(R Z5570 u124 124),Z1358,Z1358⟩,⟨Z2252,Z7054,Z2252,Z2252⟩,Z3231⟩,⟨⟨Z758,(R Z5027 u124 124),Z758,Z758⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5842,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R Z2452 u79 79),Z7293,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1008,Z5271,Z1008,Z1008⟩,⟨(R (R Z1948 u46 46) u54 54),Z6760,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2740 u54 54),Z7561,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4665 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1191 32),Z5404,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2151,Z6901,Z2151,Z2151⟩,⟨(R u57 Z2937 57),Z7798,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z595 u92 92),Z4867,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5738,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R Z2291 u124 124),Z7101,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3321⟩,⟨⟨Z799,Z5073,Z799,Z799⟩,⟨(R u36 Z1724 36),(R Z5869 u124 124),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7349,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3534⟩⟩,⟨⟨⟨Z267,Z3825,Z267,Z267⟩,⟨Z1058,Z5319,Z1058,Z1058⟩,⟨(R u7 Z1992 7),Z6812,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2830,Z7639,Z2830,Z2830⟩⟩,⟨⟨Z479,Z4745,Z479,Z479⟩,⟨(R Z1230 u96 96),Z5458,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2207,Z6942,Z2207,Z2207⟩,(R u121 Z2963 121)⟩,⟨⟨Z625,Z4891,Z625,Z625⟩,⟨(R u94 Z1476 94),(R Z5772 u124 124),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7158,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3382⟩,⟨⟨Z882,Z5094,Z882,Z882⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z6233,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,⟨(R u52 Z2564 52),Z7405,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3610⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3875,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1103,Z5366,Z1103,Z1103⟩,⟨Z2032,Z6856,Z2032,Z2032⟩,⟨Z2857,Z7699,Z2857,Z2857⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),Z4785,(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨(R u28 Z1290 28),Z5495,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2236,Z7016,Z2236,Z2236⟩,(R u57 Z3034 57)⟩,⟨⟨(R u94 Z681 94),Z4944,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u32 Z1560 32),Z5806,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2415,Z7211,Z2415,Z2415⟩,Z3441⟩,⟨⟨Z943,Z5158,Z943,Z943⟩,⟨(R u36 Z1831 36),Z6573,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2651,Z7468,Z2651,Z2651⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3750,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u28 Z981 28),(R Z5190 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6727,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u52 Z2677 52),Z7531,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 Z362 71),Z4295,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R Z5388 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z6887,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2888,Z7777,Z2888,Z2888⟩⟩,⟨⟨Z573,(R Z4824 u124 124),Z573,Z573⟩,⟨Z1384,(R Z5579 u124 124),Z1384,Z1384⟩,⟨(R u36 Z2256 36),Z7062,(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u32 Z768 32),(R Z5040 u124 124),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u1 Z1663 1),(R Z5852 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z7298,Z2461,Z2461⟩,Z3501⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3783,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5290 u124 124),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1954,Z6775,Z1954,Z1954⟩,⟨Z2757,Z7597,Z2757,Z2757⟩⟩,⟨⟨Z446,Z4695,Z446,Z446⟩,⟨Z1198,Z5408,Z1198,Z1198⟩,⟨(R Z2162 u46 46),Z6919,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2942 57),Z7808,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z599,(R Z4874 u124 124),Z599,Z599⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5748 u124 124),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2295,Z7114,Z2295,Z2295⟩,Z3335⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5079,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u66 Z1756 66),Z6007,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨Z2507,Z7367,Z2507,Z2507⟩,Z3569⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3833,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R Z1073 u69 69),Z5323,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1997 7),Z6832,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2839,Z7656,Z2839,Z2839⟩⟩,⟨⟨(R u66 Z484 66),Z4750,(R u66 Z484 66),(R u66 Z484 66)⟩,⟨(R Z1234 u96 96),Z5468,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2214,Z6965,Z2214,Z2214⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4901 u124 124),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1499 u125 125),(R Z5777 u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),Z7169,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3388⟩,⟨⟨(R u66 Z902 66),(R Z5100 u124 124),(R u66 Z902 66),(R u66 Z902 66)⟩,⟨(R u36 Z1819 36),Z6333,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7428,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 Z317 7),Z3879,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 Z1113 94),(R Z5371 u124 124),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u36 Z2047 36),Z6860,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2862,Z7707,Z2862,Z2862⟩⟩,⟨⟨Z546,Z4792,Z546,Z546⟩,⟨(R u94 Z1319 94),(R Z5501 u124 124),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2240,Z7023,Z2240,Z2240⟩,(R u121 Z3058 121)⟩,⟨⟨(R u94 Z692 94),(R Z4950 u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1569,(R Z5816 u124 124),Z1569,Z1569⟩,⟨Z2428,Z7242,Z2428,Z2428⟩,Z3447⟩,⟨⟨Z961,Z5166,Z961,Z961⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6589,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨Z2658,Z7474,Z2658,Z2658⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3756,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u52 (R u28 Z985 28) 52),(R Z5206 u124 124),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z1924,Z6739,Z1924,Z1924⟩,⟨(R u52 Z2681 52),Z7546,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4361 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R Z5395 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),Z6892,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7782,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z579,Z4856,Z579,Z579⟩,⟨(R Z1389 u92 92),(R Z5584 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u36 Z2260 36),Z7070,(R u36 Z2260 36),(R u36 Z2260 36)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u32 Z774 32),(R Z5049 u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u1 Z1675 1),Z5857,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7314,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3806,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,(R Z5305 u124 124),Z1025,Z1025⟩,⟨(R (R Z1975 u110 110) u118 118),Z6787,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7606,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z453,Z4707,Z453,Z453⟩,⟨Z1209,(R Z5413 u124 124),Z1209,Z1209⟩,⟨(R Z2186 u122 122),Z6928,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2946 57),Z7827,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z609,(R Z4881 u124 124),Z609,Z609⟩,⟨Z1447,Z5755,Z1447,Z1447⟩,⟨(R Z2318 u46 46),Z7139,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3353⟩,⟨⟨(R u1 Z817 1),Z5083,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z6047,Z1765,Z1765⟩,⟨(R u57 Z2521 57),Z7383,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3589⟩⟩,⟨⟨⟨Z289,Z3840,Z289,Z289⟩,⟨Z1077,Z5330,Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z6836,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2849,Z7667,Z2849,Z2849⟩⟩,⟨⟨Z493,Z4759,Z493,Z493⟩,⟨(R u57 Z1244 57),(R Z5479 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2220,Z6986,Z2220,Z2220⟩,(R u57 Z3020 57)⟩,⟨⟨Z653,Z4914,Z653,Z653⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5785,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2404,Z7182,Z2404,Z2404⟩,Z3415⟩,⟨⟨(R u66 Z906 66),(R Z5113 u124 124),(R u66 Z906 66),(R u66 Z906 66)⟩,⟨(R u36 Z1823 36),Z6457,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2613,Z7453,Z2613,Z2613⟩,Z3651⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z3883,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R Z1125 u118 118),Z5375,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2064,Z6866,Z2064,Z2064⟩,⟨Z2866,Z7718,Z2866,Z2866⟩⟩,⟨⟨Z551,(R Z4797 u124 124),Z551,Z551⟩,⟨Z1341,(R Z5508 u124 124),Z1341,Z1341⟩,⟨(R u36 Z2244 36),Z7031,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u52 (R u28 Z3091 28) 52)⟩,⟨⟨(R u7 Z713 7),Z4969,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1594,(R Z5826 u124 124),Z1594,Z1594⟩,⟨Z2433,Z7261,Z2433,Z2433⟩,Z3455⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z5173,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨Z1871,Z6639,Z1871,Z1871⟩,⟨(R Z2662 u116 116),Z7479,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3722,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u52 Z974 52),(R Z5181 u124 124),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1895,Z6685,Z1895,Z1895⟩,⟨(R u52 Z2668 52),Z7505,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4103,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z5380 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u100 100),Z6874,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2874,Z7727,Z2874,Z2874⟩⟩,⟨⟨(R u28 Z556 28),Z4808,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1348 28),Z5562,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨Z2249,Z7047,Z2249,Z2249⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u7 Z722 7),Z5016,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5837 u124 124),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2449 u79 79),Z7279,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3762,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 (R u28 Z990 28) 52),Z5263,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6755,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z7554,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨Z386,Z4603,Z386,Z386⟩,⟨(R u71 Z1175 71),(R Z5401 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6897,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u57 Z2933 57),Z7788,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z590,Z4863,Z590,Z590⟩,⟨(R u28 Z1398 28),(R Z5730 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2275,Z7089,Z2275,Z2275⟩,Z3317⟩,⟨⟨Z780,Z5067,Z780,Z780⟩,⟨Z1717,(R Z5864 u124 124),Z1717,Z1717⟩,⟨Z2489,Z7337,Z2489,Z2489⟩,Z3525⟩⟩,⟨⟨⟨Z261,Z3822,Z261,Z261⟩,⟨Z1048,Z5316,Z1048,Z1048⟩,⟨(R u7 Z1986 7),Z6798,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,Z7620,Z2825,Z2825⟩⟩,⟨⟨(R Z464 u2 2),Z4736,(R Z464 u2 2),(R Z464 u2 2)⟩,⟨Z1224,Z5425,Z1224,Z1224⟩,⟨Z2194,Z6939,Z2194,Z2194⟩,(R u121 Z2957 121)⟩,⟨⟨Z621,(R Z4887 u124 124),Z621,Z621⟩,⟨(R Z1471 u30 30),(R Z5766 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2334,Z7148,Z2334,Z2334⟩,Z3375⟩,⟨⟨Z864,Z5088,Z864,Z864⟩,⟨Z1791,Z6079,Z1791,Z1791⟩,⟨(R (R Z2556 u81 81) u97 97),Z7392,(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,Z3596⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3868,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5338 u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z6852,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2854,Z7677,Z2854,Z2854⟩⟩,⟨⟨Z519,Z4780,Z519,Z519⟩,⟨(R u121 Z1274 121),Z5488,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,Z7005,Z2226,Z2226⟩,(R u57 Z3031 57)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4937,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 Z1554 32),(R Z5800 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2412,Z7198,Z2412,Z2412⟩,Z3427⟩,⟨⟨Z938,Z5150,Z938,Z938⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6513,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u52 Z2623 52),Z7462,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3738,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u28 Z978 28),(R Z5185 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1905,Z6716,Z1905,Z1905⟩,⟨(R u52 (R u36 Z2674 36) 52),Z7514,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4183 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),Z5384,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u100 100),Z6884,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2878,Z7772,Z2878,Z2878⟩⟩,⟨⟨(R u28 Z563 28),Z4812,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1378,Z5573,Z1378,Z1378⟩,⟨(R u36 Z2253 36),Z7055,(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R Z3232 u64 64)⟩,⟨⟨Z759,(R Z5034 u124 124),Z759,Z759⟩,⟨(R u32 Z1614 32),(R Z5845 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2453 u79 79),Z7294,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,⟨(R Z1017 u92 92),(R Z5275 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6764,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2741 u54 54),Z7563,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u1 Z405 1),Z4675,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u32 Z1193 32),Z5405,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2157 u46 46),Z6911,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2939 57),Z7799,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z596 u92 92),Z4868,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5740,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7103,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3325⟩,⟨⟨Z802,Z5074,Z802,Z802⟩,⟨(R u36 Z1726 36),(R Z5871 u124 124),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7362,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3545⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3827,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1064,Z5320,Z1064,Z1064⟩,⟨(R u7 Z1993 7),Z6815,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2833,Z7652,Z2833,Z2833⟩⟩,⟨⟨(R u66 Z480 66),Z4746,(R u66 Z480 66),(R u66 Z480 66)⟩,⟨Z1231,(R Z5462 u124 124),Z1231,Z1231⟩,⟨Z2210,Z6950,Z2210,Z2210⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z635,(R Z4892 u124 124),Z635,Z635⟩,⟨(R u94 Z1481 94),Z5773,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7159,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3384⟩,⟨⟨(R Z885 u2 2),Z5096,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z6305,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨(R u52 Z2576 52),Z7407,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3611⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3876,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u94 Z1104 94),Z5367,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u36 Z2041 36),Z6857,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2858,Z7701,Z2858,Z2858⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z4788,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u28 Z1291 28),Z5496,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2237,Z7018,Z2237,Z2237⟩,(R u121 Z3055 121)⟩,⟨⟨(R u94 Z684 94),Z4946,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u32 Z1562 32),(R Z5809 u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2423,Z7221,Z2423,Z2423⟩,Z3443⟩,⟨⟨Z948,Z5159,Z948,Z948⟩,⟨(R u52 (R u36 Z1832 36) 52),Z6577,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨Z2652,Z7469,Z2652,Z2652⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3752,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z982,(R Z5192 u124 124),Z982,Z982⟩,⟨(R Z1921 u69 69),Z6731,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z7533,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4305 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),Z5389,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z6888,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u52 Z2897 52),Z7778,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z574,Z4825,Z574,Z574⟩,⟨Z1386,Z5580,Z1386,Z1386⟩,⟨(R u36 Z2257 36),Z7064,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3254⟩,⟨⟨(R u32 Z770 32),Z5042,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u1 Z1666 1),Z5853,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z7300,Z2463,Z2463⟩,Z3503⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3801,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5296 u124 124),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1963,Z6784,Z1963,Z1963⟩,⟨Z2758,Z7598,Z2758,Z2758⟩⟩,⟨⟨Z447,Z4699,Z447,Z447⟩,⟨(R u32 Z1200 32),Z5409,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2164,Z6923,Z2164,Z2164⟩,⟨(R u57 Z2943 57),Z7822,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z602,Z4875,Z602,Z602⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5750 u124 124),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2308,Z7122,Z2308,Z2308⟩,Z3341⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5080,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u66 Z1757 66),Z6009,(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨(R u57 Z2509 57),Z7371,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3835,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R (R Z1074 u69 69) u81 81),Z5324,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u71 Z2007 71),Z6833,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2842,Z7659,Z2842,Z2842⟩⟩,⟨⟨Z485,Z4751,Z485,Z485⟩,⟨Z1235,(R Z5471 u124 124),Z1235,Z1235⟩,⟨Z2216,Z6976,Z2216,Z2216⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R Z4903 u124 124),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5778,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2401,Z7173,Z2401,Z2401⟩,Z3390⟩,⟨⟨Z903,Z5101,Z903,Z903⟩,⟨(R u36 Z1820 36),Z6413,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7430,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3619⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3880,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,Z5372,Z1114,Z1114⟩,⟨Z2054,Z6863,Z2054,Z2054⟩,⟨Z2863,Z7712,Z2863,Z2863⟩⟩,⟨⟨Z547,Z4793,Z547,Z547⟩,⟨(R u94 Z1320 94),Z5502,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2241,Z7024,Z2241,Z2241⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z700 u110 110),Z4951,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1579,(R Z5821 u124 124),Z1579,Z1579⟩,⟨Z2429,Z7244,Z2429,Z2429⟩,Z3451⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z5167,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u36 Z1836 36),Z6597,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2659,Z7475,Z2659,Z2659⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3757,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u52 Z986 52),Z5216,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1925,Z6742,Z1925,Z1925⟩,⟨(R u52 (R u36 Z2682 36) 52),Z7548,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4363 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),Z5396,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2105,Z6893,Z2105,Z2105⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7783,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z581,(R Z4857 u124 124),Z581,Z581⟩,⟨(R Z1390 u92 92),(R Z5586 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2261,Z7073,Z2261,Z2261⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u32 Z775 32),(R Z5052 u124 124),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1680,(R Z5858 u124 124),Z1680,Z1680⟩,⟨(R (R Z2478 u46 46) u64 64),Z7316,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3808,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R Z5308 u124 124),Z1032,Z1032⟩,⟨(R (R Z1976 u110 110) u118 118),Z6788,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7612,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z456,(R Z4721 u124 124),Z456,Z456⟩,⟨Z1212,Z5414,Z1212,Z1212⟩,⟨(R (R Z2187 u110 110) u122 122),Z6929,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z2947 57),Z7829,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z611,Z4882,Z611,Z611⟩,⟨Z1461,Z5756,Z1461,Z1461⟩,⟨(R Z2319 u46 46),Z7140,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3355⟩,⟨⟨(R u1 Z823 1),Z5084,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1768 36),Z6057,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u57 Z2522 57),Z7384,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3591⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3841,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1079,Z5332,Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z6848,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2850,Z7669,Z2850,Z2850⟩⟩,⟨⟨Z503,Z4761,Z503,Z503⟩,⟨(R u57 Z1245 57),Z5480,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2222,Z6988,Z2222,Z2222⟩,(R u57 Z3021 57)⟩,⟨⟨Z654,Z4915,Z654,Z654⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5786 u124 124),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2405,Z7184,Z2405,Z2405⟩,Z3418⟩,⟨⟨Z908,Z5114,Z908,Z908⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6469,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 Z2617 52),Z7455,(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3663⟩⟩,⟨⟨⟨Z334,Z3884,Z334,Z334⟩,⟨Z1129,Z5376,Z1129,Z1129⟩,⟨Z2070,Z6869,Z2070,Z2070⟩,⟨Z2868,Z7719,Z2868,Z2868⟩⟩,⟨⟨(R u28 Z552 28),Z4798,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1342 28),(R Z5540 u124 124),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2245,Z7033,Z2245,Z2245⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z714 7),Z4972,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1597,(R Z5830 u124 124),Z1597,Z1597⟩,⟨Z2435,Z7262,Z2435,Z2435⟩,Z3456⟩,⟨⟨Z970,Z5174,Z970,Z970⟩,⟨Z1873,Z6653,Z1873,Z1873⟩,⟨(R Z2663 u116 116),Z7483,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3733,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z975 28),Z5182,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1897,Z6705,Z1897,Z1897⟩,⟨(R u52 (R u36 Z2669 36) 52),Z7506,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4113 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z5381,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2078 u100 100),Z6875,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2875,Z7769,Z2875,Z2875⟩⟩,⟨⟨(R u28 Z558 28),Z4809,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1349 28),(R Z5564 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u36 Z2250 36),Z7048,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3211⟩,⟨⟨(R u7 Z723 7),Z5017,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1605 u79 79),Z5838,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R Z2450 u79 79),Z7282,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z997,(R Z5266 u124 124),Z997,Z997⟩,⟨(R Z1946 u46 46),Z6758,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2719,Z7556,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z389 1),Z4631,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z5402,Z1182,Z1182⟩,⟨Z2138,Z6898,Z2138,Z2138⟩,⟨(R u57 Z2935 57),Z7790,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z593 u92 92),Z4864,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5732,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2281,Z7091,Z2281,Z2281⟩,Z3318⟩,⟨⟨Z795,Z5068,Z795,Z795⟩,⟨Z1720,(R Z5866 u124 124),Z1720,Z1720⟩,⟨Z2498,Z7339,Z2498,Z2498⟩,Z3527⟩⟩,⟨⟨⟨Z262,Z3823,Z262,Z262⟩,⟨Z1049,Z5317,Z1049,Z1049⟩,⟨(R u7 Z1987 7),Z6800,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2826,Z7622,Z2826,Z2826⟩⟩,⟨⟨(R Z465 u2 2),Z4737,(R Z465 u2 2),(R Z465 u2 2)⟩,⟨Z1227,Z5426,Z1227,Z1227⟩,⟨Z2195,Z6940,Z2195,Z2195⟩,(R u121 Z2961 121)⟩,⟨⟨Z623,Z4888,Z623,Z623⟩,⟨(R Z1472 u30 30),Z5768,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2336,Z7152,Z2336,Z2336⟩,Z3376⟩,⟨⟨Z877,Z5092,Z877,Z877⟩,⟨Z1808,Z6081,Z1808,Z1808⟩,⟨Z2560,Z7394,Z2560,Z2560⟩,Z3608⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3873,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5339,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z6853,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2855,Z7682,Z2855,Z2855⟩⟩,⟨⟨Z529,(R Z4782 u124 124),Z529,Z529⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z5492 u124 124),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2228,Z7006,Z2228,Z2228⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4938,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 Z1556 32),Z5802,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2413,Z7207,Z2413,Z2413⟩,Z3428⟩,⟨⟨Z940,Z5152,Z940,Z940⟩,⟨(R u36 Z1829 36),Z6515,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2626,Z7463,Z2626,Z2626⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3739,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u52 (R u28 Z979 28) 52),Z5186,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨Z1911,Z6725,Z1911,Z1911⟩,⟨(R u52 Z2675 52),Z7516,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4235,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),Z5385,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u100 100),Z6885,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u52 Z2884 52),Z7775,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u28 Z565 28),Z4816,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1379,(R Z5575 u124 124),Z1379,Z1379⟩,⟨Z2254,Z7059,Z2254,Z2254⟩,(R Z3233 u64 64)⟩,⟨⟨(R u32 Z761 32),Z5036,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5848 u124 124),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2454,Z7295,Z2454,Z2454⟩,Z3498⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3780,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5276,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6768,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2743 u54 54),Z7572,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z440,(R Z4685 u124 124),Z440,Z440⟩,⟨(R u32 Z1196 32),(R Z5406 u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2159 u46 46),Z6913,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2940 57),Z7802,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z597 u92 92),Z4869,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5741 u124 124),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7111,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3326⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5077,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1729,(R Z5872 u124 124),Z1729,Z1729⟩,⟨(R Z2505 u128 128),Z7364,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3546⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3829,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R Z1070 u69 69) u81 81),Z5321,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u7 Z1995 7),Z6823,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2834,Z7654,Z2834,Z2834⟩⟩,⟨⟨(R u66 Z481 66),Z4747,(R u66 Z481 66),(R u66 Z481 66)⟩,⟨(R Z1232 u96 96),Z5466,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2212,Z6953,Z2212,Z2212⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R Z4896 u124 124),(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,⟨Z1485,Z5774,Z1485,Z1485⟩,⟨(R (R Z2345 u110 110) u125 125),Z7163,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3385⟩,⟨⟨(R Z887 u2 2),Z5097,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R (R Z1816 u67 67) u100 100),Z6307,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R Z2585 u54 54),Z7417,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3877,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 Z1107 94),Z5368,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u36 Z2042 36),Z6858,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2859,Z7705,Z2859,Z2859⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4789,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u28 Z1302 28),(R Z5497 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2238,Z7019,Z2238,Z2238⟩,(R u121 Z3056 121)⟩,⟨⟨Z689,Z4947,Z689,Z689⟩,⟨(R u32 Z1563 32),(R Z5812 u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2426,Z7232,Z2426,Z2426⟩,Z3445⟩,⟨⟨Z950,Z5160,Z950,Z950⟩,⟨(R u36 Z1833 36),Z6579,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2655,Z7470,Z2655,Z2655⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3753,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u52 Z983 52),Z5201,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6732,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u52 Z2679 52),Z7535,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4307 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),Z5391,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2091 57),Z6889,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7779,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z576,Z4849,Z576,Z576⟩,⟨Z1387,(R Z5582 u124 124),Z1387,Z1387⟩,⟨Z2258,Z7068,Z2258,Z2258⟩,Z3256⟩,⟨⟨Z771,(R Z5045 u124 124),Z771,Z771⟩,⟨(R u1 Z1668 1),Z5854,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2472,Z7301,Z2472,Z2472⟩,Z3505⟩⟩,⟨⟨⟨Z184,Z3803,Z184,Z184⟩,⟨(R (R Z1022 u92 92) u116 116),Z5298,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6785,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2761,Z7599,Z2761,Z2761⟩⟩,⟨⟨Z450,(R Z4701 u124 124),Z450,Z450⟩,⟨(R u32 Z1202 32),(R Z5410 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6925,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z2944 57),Z7823,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z603,Z4876,Z603,Z603⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5752 u124 124),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2310,Z7124,Z2310,Z2310⟩,Z3351⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5081,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u66 Z1758 66),Z6041,(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨(R u57 Z2512 57),Z7377,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3585⟩⟩,⟨⟨⟨Z287,Z3837,Z287,Z287⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z5325 u124 124),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R u71 Z2010 71),Z6834,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2847,Z7661,Z2847,Z2847⟩⟩,⟨⟨(R u66 Z486 66),Z4752,(R u66 Z486 66),(R u66 Z486 66)⟩,⟨(R u57 Z1239 57),Z5475,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,Z6978,Z2217,Z2217⟩,Z3018⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z4905,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5781 u124 124),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2402,Z7177,Z2402,Z2402⟩,Z3412⟩,⟨⟨(R u66 Z904 66),Z5109,(R u66 Z904 66),(R u66 Z904 66)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6425,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7438,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3620⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3881,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u94 Z1116 94),Z5373,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2058,Z6864,Z2058,Z2058⟩,⟨Z2864,Z7713,Z2864,Z2864⟩⟩,⟨⟨Z548,Z4794,Z548,Z548⟩,⟨(R u94 Z1331 94),(R Z5504 u124 124),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2242,Z7026,Z2242,Z2242⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z707 7),Z4960,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1590,Z5823,Z1590,Z1590⟩,⟨Z2430,Z7257,Z2430,Z2430⟩,Z3452⟩,⟨⟨(R (R Z966 u67 67) u81 81),(R Z5170 u124 124),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6603,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R Z2660 u116 116),Z7476,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3758,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u28 Z987 28),(R Z5220 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1928,Z6743,Z1928,Z1928⟩,⟨(R u52 (R u36 Z2683 36) 52),Z7551,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u71 Z368 71),Z4403,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),Z5397,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),Z6894,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7784,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z583,Z4859,Z583,Z583⟩,⟨(R Z1391 u92 92),Z5712,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u36 Z2262 36),Z7075,(R u36 Z2262 36),(R u36 Z2262 36)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z776,(R Z5054 u124 124),Z776,Z776⟩,⟨Z1712,Z5859,Z1712,Z1712⟩,⟨(R (R Z2480 u46 46) u64 64),Z7326,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3809,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z5310 u124 124),Z1044,Z1044⟩,⟨Z1977,Z6789,Z1977,Z1977⟩,⟨(R (R Z2769 u118 118) u125 125),Z7614,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z459,(R Z4723 u124 124),Z459,Z459⟩,⟨Z1215,(R Z5415 u124 124),Z1215,Z1215⟩,⟨(R (R Z2188 u110 110) u122 122),Z6932,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z2948 57),Z7837,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z615,Z4883,Z615,Z615⟩,⟨Z1464,Z5757,Z1464,Z1464⟩,⟨(R Z2320 u46 46),Z7141,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3357⟩,⟨⟨(R u1 Z825 1),Z5085,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1773 36),Z6059,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2535 121),Z7385,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3593⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3854,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1082,Z5333,Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z6849,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2851,Z7673,Z2851,Z2851⟩⟩,⟨⟨Z514,Z4762,Z514,Z514⟩,⟨(R u57 Z1248 57),Z5484,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,Z7001,Z2223,Z2223⟩,(R u57 Z3022 57)⟩,⟨⟨Z657,Z4916,Z657,Z657⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5788 u124 124),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2407,Z7185,Z2407,Z2407⟩,Z3422⟩,⟨⟨(R u66 Z909 66),Z5143,(R u66 Z909 66),(R u66 Z909 66)⟩,⟨(R u36 Z1825 36),Z6471,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 Z2619 52),Z7456,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3885,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z5377,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,Z6870,Z2071,Z2071⟩,⟨Z2869,Z7720,Z2869,Z2869⟩⟩,⟨⟨Z553,Z4799,Z553,Z553⟩,⟨(R u28 Z1343 28),Z5545,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2246,Z7038,Z2246,Z2246⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z716 7),(R Z4977 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5833 u124 124),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2439,Z7266,Z2439,Z2439⟩,Z3458⟩,⟨⟨Z971,(R Z5176 u124 124),Z971,Z971⟩,⟨Z1874,Z6673,Z1874,Z1874⟩,⟨(R Z2664 u116 116),Z7485,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,Z5183,Z976,Z976⟩,⟨Z1899,Z6713,Z1899,Z1899⟩,⟨(R u52 Z2671 52),Z7508,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4131,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z5382,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u100 100),Z6878,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2876,Z7770,Z2876,Z2876⟩⟩,⟨⟨(R u28 Z560 28),Z4810,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1350 28),Z5565,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u36 Z2251 36),Z7049,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3228⟩,⟨⟨(R u7 Z725 7),(R Z5019 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5841 u124 124),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R Z2451 u79 79),Z7287,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3764,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1002,Z5270,Z1002,Z1002⟩,⟨(R Z1947 u54 54),Z6759,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2735,Z7557,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z392 1),Z4655,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1186,Z5403,Z1186,Z1186⟩,⟨Z2145,Z6900,Z2145,Z2145⟩,⟨(R u57 Z2936 57),Z7791,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z594,(R Z4866 u124 124),Z594,Z594⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5736 u124 124),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7092,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3319⟩,⟨⟨Z797,(R Z5071 u124 124),Z797,Z797⟩,⟨(R u36 Z1723 36),(R Z5868 u124 124),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7347,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3531⟩⟩,⟨⟨⟨Z263,Z3824,Z263,Z263⟩,⟨Z1053,Z5318,Z1053,Z1053⟩,⟨(R u7 Z1990 7),Z6807,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2827,Z7637,Z2827,Z2827⟩⟩,⟨⟨(R u66 Z477 66),Z4741,(R u66 Z477 66),(R u66 Z477 66)⟩,⟨(R Z1229 u96 96),(R Z5429 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2196,Z6941,Z2196,Z2196⟩,(R u121 Z2962 121)⟩,⟨⟨Z624,Z4889,Z624,Z624⟩,⟨(R u94 Z1475 94),Z5770,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2339,Z7154,Z2339,Z2339⟩,Z3378⟩,⟨⟨Z879,Z5093,Z879,Z879⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z6185,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,⟨(R u52 Z2563 52),Z7399,(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3609⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3874,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5363,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2030,Z6855,Z2030,Z2030⟩,⟨Z2856,Z7684,Z2856,Z2856⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),Z4784,(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨Z1288,Z5494,Z1288,Z1288⟩,⟨Z2233,Z7010,Z2233,Z2233⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4942,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 Z1557 32),(R Z5805 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2414,Z7209,Z2414,Z2414⟩,Z3430⟩,⟨⟨Z942,(R Z5155 u124 124),Z942,Z942⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6519,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2632,Z7464,Z2632,Z2632⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3741,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u52 Z980 52),(R Z5188 u124 124),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6726,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z7518,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨(R u7 Z344 7),Z4255,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),Z5387,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z6886,Z2083,Z2083⟩,⟨(R u52 Z2885 52),Z7776,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u28 Z566 28),Z4822,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1381,Z5576,Z1381,Z1381⟩,⟨Z2255,Z7061,Z2255,Z2255⟩,(R Z3234 u64 64)⟩,⟨⟨Z762,Z5037,Z762,Z762⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5850 u124 124),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2459,Z7296,Z2459,Z2459⟩,Z3500⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3782,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R Z1019 u116 116),(R Z5283 u124 124),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1951,Z6773,Z1951,Z1951⟩,⟨(R Z2744 u54 54),Z7582,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z441,(R Z4687 u124 124),Z441,Z441⟩,⟨(R u32 Z1197 32),Z5407,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2161 u46 46),Z6918,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2941 57),Z7803,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z598 u92 92),Z4871,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5745 u124 124),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7112,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3328⟩,⟨⟨(R Z806 u79 79),Z5078,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1755,Z6005,Z1755,Z1755⟩,⟨(R (R Z2506 u110 110) u128 128),Z7366,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3566⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3830,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R Z1072 u69 69) u81 81),Z5322,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u7 Z1996 7),Z6831,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2836,Z7655,Z2836,Z2836⟩⟩,⟨⟨Z482,(R Z4749 u124 124),Z482,Z482⟩,⟨(R Z1233 u96 96),Z5467,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2213,Z6955,Z2213,Z2213⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R Z4899 u124 124),(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨Z1487,Z5776,Z1487,Z1487⟩,⟨(R (R Z2346 u110 110) u125 125),Z7167,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3386⟩,⟨⟨(R Z888 u2 2),Z5099,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R (R Z1817 u67 67) u97 97),Z6329,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2596,Z7419,Z2596,Z2596⟩,Z3614⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3878,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 Z1110 94),Z5370,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2044,Z6859,Z2044,Z2044⟩,⟨Z2860,Z7706,Z2860,Z2860⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),Z4791,(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨(R Z1313 u30 30),Z5498,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2239,Z7022,Z2239,Z2239⟩,(R u121 Z3057 121)⟩,⟨⟨(R u94 Z690 94),Z4948,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1566,(R Z5814 u124 124),Z1566,Z1566⟩,⟨Z2427,Z7234,Z2427,Z2427⟩,Z3446⟩,⟨⟨Z952,(R Z5163 u124 124),Z952,Z952⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6585,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2657,Z7473,Z2657,Z2657⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3754,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u28 Z984 28),Z5202,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6733,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z7540,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R u71 Z365 71),Z4351,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),Z5392,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z6890,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2914,Z7781,Z2914,Z2914⟩⟩,⟨⟨Z577,Z4852,Z577,Z577⟩,⟨(R Z1388 u92 92),Z5583,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u36 Z2259 36),Z7069,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3257⟩,⟨⟨Z773,Z5046,Z773,Z773⟩,⟨(R u1 Z1672 1),(R Z5855 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7303,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3805,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z1023,(R Z5301 u124 124),Z1023,Z1023⟩,⟨(R (R Z1974 u110 110) u118 118),Z6786,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2764,Z7605,Z2764,Z2764⟩⟩,⟨⟨Z452,(R Z4703 u124 124),Z452,Z452⟩,⟨Z1205,Z5411,Z1205,Z1205⟩,⟨(R (R Z2185 u110 110) u122 122),Z6926,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z2945 57),Z7824,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z605,Z4879,Z605,Z605⟩,⟨(R u28 Z1418 28),Z5754,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R Z2316 u46 46),Z7137,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3352⟩,⟨⟨(R u1 Z814 1),Z5082,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1759 u97 97) u100 100),Z6043,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R u57 Z2518 57),Z7379,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3586⟩⟩,⟨⟨⟨Z288,Z3839,Z288,Z288⟩,⟨Z1076,Z5326,Z1076,Z1076⟩,⟨(R u71 Z2012 71),Z6835,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2848,Z7663,Z2848,Z2848⟩⟩,⟨⟨(R Z489 u73 73),Z4753,(R Z489 u73 73),(R Z489 u73 73)⟩,⟨(R u57 Z1242 57),Z5476,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z6983,Z2219,Z2219⟩,(R u57 Z3019 57)⟩,⟨⟨Z652,Z4906,Z652,Z652⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5784 u124 124),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2403,Z7179,Z2403,Z2403⟩,Z3413⟩,⟨⟨Z905,Z5111,Z905,Z905⟩,⟨(R u36 Z1822 36),Z6427,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7440,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3627⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3882,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u94 Z1119 94),Z5374,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2059,Z6865,Z2059,Z2059⟩,⟨Z2865,Z7717,Z2865,Z2865⟩⟩,⟨⟨(R u28 Z549 28),Z4795,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5506 u124 124),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2243,Z7027,Z2243,Z2243⟩,(R Z3069 u124 124)⟩,⟨⟨(R u7 Z710 7),(R Z4964 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1592,Z5825,Z1592,Z1592⟩,⟨Z2432,Z7259,Z2432,Z2432⟩,Z3454⟩,⟨⟨(R Z968 u67 67),Z5172,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6633,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R Z2661 u116 116),Z7478,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3759,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u52 (R u28 Z988 28) 52),(R Z5233 u124 124),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1931,Z6744,Z1931,Z1931⟩,⟨(R u52 Z2684 52),Z7552,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u71 Z369 71),Z4535,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),Z5398,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z6895,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7786,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z585,Z4860,Z585,Z585⟩,⟨(R Z1392 u92 92),(R Z5715 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2269,Z7076,Z2269,Z2269⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u32 Z777 32),(R Z5056 u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u36 Z1714 36),(R Z5860 u124 124),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2485,Z7328,Z2485,Z2485⟩,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3818,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R Z5312 u124 124),Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z6793,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7618,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z461 u2 2),Z4733,(R Z461 u2 2),(R Z461 u2 2)⟩,⟨Z1220,(R Z5417 u124 124),Z1220,Z1220⟩,⟨Z2189,Z6933,Z2189,Z2189⟩,⟨(R u121 Z2955 121),Z7839,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z618,Z4884,Z618,Z618⟩,⟨(R Z1469 u30 30),(R Z5759 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2321,Z7142,Z2321,Z2321⟩,Z3372⟩,⟨⟨(R u1 Z827 1),(R Z5086 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1777,Z6075,Z1777,Z1777⟩,⟨(R u121 Z2538 121),Z7387,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3594⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3861,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1088,Z5334,Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z6850,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2852,Z7674,Z2852,Z2852⟩⟩,⟨⟨Z515,Z4763,Z515,Z515⟩,⟨(R u121 Z1265 121),(R Z5486 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2224,Z7003,Z2224,Z2224⟩,(R u57 Z3029 57)⟩,⟨⟨Z663,(R Z4919 u124 124),Z663,Z663⟩,⟨(R (R u94 Z1547 94) u96 96),Z5790,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2409,Z7193,Z2409,Z2409⟩,Z3424⟩,⟨⟨(R u66 Z910 66),(R Z5146 u124 124),(R u66 Z910 66),(R u66 Z910 66)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z6497,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u52 Z2620 52),Z7457,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3886,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z5378,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2072,Z6871,Z2072,Z2072⟩,⟨Z2872,Z7722,Z2872,Z2872⟩⟩,⟨⟨(R u28 Z554 28),Z4803,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1346 28),(R Z5549 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2247 36),Z7044,(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z719 7),(R Z5010 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5834,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2441,Z7272,Z2441,Z2441⟩,Z3469⟩,⟨⟨(R u28 Z972 28),Z5178,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1879,Z6675,Z1879,Z1879⟩,⟨Z2665,Z7490,Z2665,Z2665⟩,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38594 ok38594)
