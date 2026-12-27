import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s16923 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008906378532192310) (lf 57349) (lf 57349)) (node (lf 35737416605737) (lf 6272559594774731063308) (lf 35737416605737) (lf 35737416605737)) (lf 123710025195727) (lf 8264952078723155656732)) (node (node (lf 81000834017446539126980612) (lf 105559962189888) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819259563) (lf 972858889278455828) (lf 12819259563) (lf 12819259563)) (lf 16510550200) (lf 954862082686615592)) (node (node (lf 2214780949) (lf 981901275455766612) (lf 2214780949) (lf 2214780949)) (node (lf 48933166964745) (lf 118753161773088) (lf 48933166964745) (lf 48933166964745)) (lf 3162443) (lf 1008905279020367916)) (node (node (lf 11476967587) (lf 7305586267904576503816) (lf 11476967587) (lf 11476967587)) (node (lf 119311307415701) (lf 972878680487821360) (lf 119311307415701) (lf 119311307415701)) (lf 100064618266664) (lf 8265006135112823734324))) (node (node (node (lf 1597579) (lf 8265123229802647207990) (lf 1597579) (lf 1597579)) (node (lf 1387139475112869908) (lf 7231817308207136849932) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 15101313240) (lf 864776897073512476)) (node (node (lf 1433759) (lf 116555346772040) (lf 1433759) (lf 1433759)) (node (lf 1581121) (lf 972859988789952534) (lf 1581121) (lf 1581121)) (lf 3178765) (lf 100064014286888)) (node (node (lf 5972959241) (lf 1008923971389489238) (lf 5972959241) (lf 5972959241)) (node (lf 44535388921869) (lf 6789149506826970382372) (lf 44535388921869) (lf 44535388921869)) (lf 3539285) (lf 105559827677228)) (node (node (lf 98967120789636) (lf 74774172925960) (lf 98967120789636) (lf 98967120789636)) (node (lf 122610110881991) (lf 891813886658396216) (lf 122610110881991) (lf 122610110881991)) (lf 1008905281637974068) (lf 98962758008884))) (node (node (node (lf 13221601413) (lf 105559961960512) (lf 13221601413) (lf 13221601413)) (node (lf 34638307581975) (lf 882782500161093644) (lf 34638307581975) (lf 34638307581975)) (lf 13208400242012121219142) (lf 7896161312436369653788)) (node (node (lf 12013707411) (lf 8456552520) (lf 12013707411) (lf 12013707411)) (node (lf 15235326147) (lf 7231952421693516349462) (lf 15235326147) (lf 15235326147)) (lf 3162407) (lf 116553870311464)) (node (node (lf 18143888236565) (lf 123152416669792) (lf 18143888236565) (lf 18143888236565)) (node (lf 14966972619) (lf 8191183121224739258404) (lf 14966972619) (lf 14966972619)) (lf 3457381) (lf 1008922871206674476)) (node (node (lf 22542605918217) (lf 7969741112153366380552) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973401685) (lf 972885277557784644) (lf 5973401685) (lf 5973401685)) (lf 117653516124167) (lf 963869284760207412))) (node (node (node (lf 79174032212100) (lf 954868682575216704) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653869361651826838) (lf 891794094777696276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1859795) (lf 85770363519004)) (node (node (lf 117110136348821) (lf 123152013983820) (lf 117110136348821) (lf 117110136348821)) (node (lf 14228693124) (lf 828746997589868570) (lf 14228693124) (lf 14228693124)) (lf 3522869) (lf 117656200593448)) (node (node (lf 6375596059) (lf 666607513789169672) (lf 6375596059) (lf 6375596059)) (node (lf 14295916691) (lf 7305739406784581795878) (lf 14295916691) (lf 14295916691)) (lf 3424627) (lf 7114358828)) (node (node (lf 24741897609229) (lf 7305793433487435923464) (lf 24741897609229) (lf 24741897609229)) (lf 1558297154224275482) (lf 864776894657396764) (lf 864791188845625398)))) (node (node (node (node (lf 548883) (lf 7896161326730020814902) (lf 548883) (lf 548883)) (node (lf 3691421747) (lf 7231790286609372577804) (lf 3691421747) (lf 3691421747)) (lf 8265145767599913156766) (lf 810733703289798684)) (node (node (lf 85771370446980) (lf 105561572851776) (lf 85771370446980) (lf 85771370446980)) (node (lf 12752142490) (lf 7305793440084505690132) (lf 12752142490) (lf 12752142490)) (lf 1040481) (lf 98962757812264)) (node (node (lf 2214780937) (lf 1008922873220038740) (lf 2214780937) (lf 2214780937)) (node (lf 48933703852041) (lf 101160438923296) (lf 48933703852041) (lf 48933703852041)) (lf 3457357) (lf 98964502642732)) (node (node (lf 12013854883) (lf 693629111553441800) (lf 12013854883) (lf 12013854883)) (node (lf 117112082825364) (lf 972886377069330480) (lf 117112082825364) (lf 117112082825364)) (lf 4832165899) (lf 864790092957876276))) (node (node (node (lf 7158066364012550996100) (lf 1008906378800791606) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716973740197) (lf 882782497342226444) (lf 101716973740197) (lf 101716973740197)) (lf 1859683) (lf 954848888547246108)) (node (node (lf 2214731789) (lf 117654589980744) (lf 2214731789) (lf 2214731789)) (node (lf 35737953509409) (lf 7969732112650693017622) (lf 35737953509409) (lf 35737953509409)) (lf 3162383) (lf 981890277923356712)) (node (node (lf 10330573028832359645192) (lf 117656200708182) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1495239061920104460) (lf 6789167521225479897124) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3490135) (lf 116553870278700)) (node (node (lf 56627600613411) (lf 6789140484234552836104) (lf 56627600613411) (lf 56627600613411)) (node (lf 135804250415255) (lf 972878680488017976) (lf 135804250415255) (lf 135804250415255)) (lf 100064618446902) (lf 7896161325630509187124))) (node (node (node (lf 1105927) (lf 963875879145537600) (lf 1105927) (lf 1105927)) (node (lf 101717107957927) (lf 6789077440436839301140) (lf 101717107957927) (lf 101717107957927)) (lf 1630363545429098570) (lf 954848890023739420)) (node (node (lf 14161207443) (lf 1008922871206674508) (lf 14161207443) (lf 14161207443)) (node (lf 14161633475) (lf 8191183113528157863958) (lf 14161633475) (lf 14161633475)) (lf 3408169) (lf 8456339496)) (node (node (lf 1279038238836817932) (lf 123153758896224) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 53331750363153) (lf 7969876235535350530084) (lf 53331750363153) (lf 53331750363153)) (lf 3424615) (lf 116556688949292)) (node (node (lf 31339370061861) (lf 882780298319101960) (lf 31339370061861) (lf 31339370061861)) (lf 53332287332425) (lf 123154362794056) (lf 981883681927544884))) (node (node (node (lf 106507) (lf 963875880219361344) (lf 106507) (lf 106507)) (node (lf 31339772813353) (lf 6272631656766815633428) (lf 31339772813353) (lf 31339772813353)) (lf 8523800679) (lf 4832198696)) (node (node (lf 954862087519248530) (lf 6845923404) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 98531217785703672605851654) (lf 7305739400187512029210) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3277119) (lf 123152013983784)) (node (node (lf 14966579355) (lf 6789068426640514777096) (lf 14966579355) (lf 14966579355)) (node (lf 14698569875) (lf 8191183122324250886182) (lf 14698569875) (lf 14698569875)) (lf 3449251) (lf 8456585260)) (node (node (lf 3288719399) (lf 8191237149027105013768) (lf 3288719399) (lf 3288719399)) (lf 122060489244826) (lf 85768618180636) (lf 8265006136212335362102)))) (node (node (node (node (lf 1138821) (lf 954863183406465078) (lf 1138821) (lf 1138821)) (node (lf 12148170915) (lf 7969660049559096819724) (lf 12148170915) (lf 12148170915)) (lf 1004422578034032798) (lf 8264961085922410414108)) (node (node (lf 1433745) (lf 6845726792) (lf 1433745) (lf 1433745)) (node (lf 1564735) (lf 8191327227616722354196) (lf 1564735) (lf 1564735)) (lf 3195139) (lf 864791188308672552)) (node (node (lf 5972877321) (lf 116555346919508) (lf 5972877321) (lf 5972877321)) (node (lf 1663051) (lf 891820483057057824) (lf 1663051) (lf 1663051)) (lf 3211601) (lf 1008906378532012076)) (node (node (lf 1351717) (lf 74770012176392) (lf 1351717) (lf 1351717)) (node (lf 52232641372183) (lf 855785089639366712) (lf 52232641372183) (lf 52232641372183)) (lf 123154362794024) (lf 1008905279020531764))) (node (node (node (lf 2483134469) (lf 100064014663734) (lf 2483134469) (lf 2483134469)) (node (lf 101167217918100) (lf 6789149493632830849036) (lf 101167217918100) (lf 101167217918100)) (lf 15235301538) (lf 85768618442780)) (node (node (lf 3288473609) (lf 119855223881800) (lf 3288473609) (lf 3288473609)) (node (lf 1597507) (lf 7305658333195195957270) (lf 1597507) (lf 1597507)) (lf 3293455) (lf 105560230330408)) (node (node (lf 87421711769747) (lf 1008926170010091610) (lf 87421711769747) (lf 87421711769747)) (node (lf 6376005711) (lf 882795691481890852) (lf 6376005711) (lf 6376005711)) (lf 3473755) (lf 8456306732)) (node (node (lf 88859811084653856798556166) (lf 738665111048454152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8191327264458147414166) (lf 7305793463174249873470) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 105562176553024) (lf 954862083894837300))) (node (node (node (lf 581639) (lf 105560230428736) (lf 581639) (lf 581639)) (node (lf 101717107859607) (lf 6125012668180596998164) (lf 101717107859607) (lf 101717107859607)) (lf 13503516619794991923246) (lf 8265123215508996046876)) (node (node (lf 5704491029) (lf 116556688949324) (lf 5704491029) (lf 5704491029)) (node (lf 55530505183301) (lf 882787995705966614) (lf 55530505183301) (lf 55530505183301)) (lf 3522861) (lf 116554944118824)) (node (node (lf 10537353356) (lf 5460866824533992112136) (lf 10537353356) (lf 10537353356)) (node (lf 12396644407632502259728) (lf 8191246171619522560036) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3506539) (lf 117656200593452)) (node (node (lf 10920724719606218145828) (lf 7010591485112017682440) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 123709622509781) (lf 1008922873824018516) (lf 1008905279691817012))) (node (node (node (lf 1155211) (lf 981890278594658368) (lf 1155211) (lf 1155211)) (node (lf 3825655849) (lf 6789149498030877360148) (lf 3825655849) (lf 3825655849)) (lf 7986798647) (lf 123151745122344)) (node (node (lf 5838725143) (lf 8456585292) (lf 5838725143) (lf 5838725143)) (node (lf 117661100425350) (lf 828752495148040224) (lf 117661100425350) (lf 117661100425350)) (lf 3227973) (lf 8456536104)) (node (node (lf 4362346525) (lf 8191020976244990836744) (lf 4362346525) (lf 4362346525)) (node (lf 1531272257522516036) (lf 7969876236634862157862) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3383707) (lf 8043600170231632674868)) (node (node (lf 4228243499) (lf 8191246156226359771144) (lf 4228243499) (lf 4228243499)) (lf 1826911) (lf 85768618213404) (lf 954863182198407222)))) (node (node (node (node (lf 1204359) (lf 8265105215404137693238) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 6272568601973985820684) (lf 1466531) (lf 1466531)) (lf 53332689952801) (lf 864776895462899740)) (node (node (lf 1695883) (lf 981901273039798344) (lf 1695883) (lf 1695883)) (node (lf 12953575607) (lf 855766396733489174) (lf 12953575607) (lf 12953575607)) (lf 3547567) (lf 963870381587218472)) (node (node (lf 5972959253) (lf 981902373222563926) (lf 5972959253) (lf 5972959253)) (node (lf 119860593516682) (lf 972886377069330464) (lf 119860593516682) (lf 119860593516682)) (lf 3391829) (lf 105557948629036)) (node (node (lf 55528894341157) (lf 891787497707929608) (lf 55528894341157) (lf 55528894341157)) (node (lf 103367511432038939215052822) (lf 7969876246530466807864) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9329164328) (lf 954862082686812212))) (node (node (node (lf 10000343173) (lf 963875879145504832) (lf 10000343173) (lf 10000343173)) (node (lf 1499191) (lf 972854491231944716) (lf 1499191) (lf 1499191)) (lf 1603336999258325028) (lf 963856087936237596)) (node (node (lf 5436219409) (lf 123153758814280) (lf 5436219409) (lf 5436219409)) (node (lf 6644392003) (lf 891795194289455126) (lf 6644392003) (lf 6644392003)) (lf 3522841) (lf 117653516124200)) (node (node (lf 14698143899) (lf 119855223963738) (lf 14698143899) (lf 14698143899)) (node (lf 6375989319) (lf 7010591500505180471332) (lf 6375989319) (lf 6375989319)) (lf 3514795) (lf 7114162220)) (node (node (lf 100067236438150) (lf 6789149491433807593480) (lf 100067236438150) (lf 100067236438150)) (node (lf 9076798001593970114710) (lf 7969885257028256448574) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 105562176798784) (lf 8265105214304626065460))) (node (node (node (lf 1630343) (lf 8265096213702441074752) (lf 1630343) (lf 1630343)) (node (lf 7010591510958326464662) (lf 738671705165398036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1666396739890462770) (lf 1008892085552283676)) (node (node (lf 99516339626131) (lf 117654589980748) (lf 99516339626131) (lf 99516339626131)) (node (lf 97926090784102505085681668) (lf 8191246163922941165590) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 3391797) (lf 981902372551442472)) (node (node (lf 2214846487) (lf 6272523563778688778248) (lf 2214846487) (lf 2214846487)) (node (lf 6107619411) (lf 891803990382477350) (lf 6107619411) (lf 6107619411)) (lf 3342703) (lf 123152148201516)) (node (node (lf 90068884478223274941366282) (lf 828737103596027912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 123159866687700) (lf 123154362826848) (lf 98964503035956))) (node (node (node (lf 1155085) (lf 1008911876358930496) (lf 1155085) (lf 1155085)) (node (lf 12416639157) (lf 747678907372978196) (lf 12416639157) (lf 12416639157)) (lf 16577650871) (lf 819754091852234792)) (node (node (lf 963857191810515078) (lf 963886875604074580) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 48933166964805) (lf 972868784883023904) (lf 48933166964805) (lf 48933166964805)) (lf 3260743) (lf 98960878764076)) (node (node (lf 2886000675) (lf 675614714117668872) (lf 2886000675) (lf 2886000675)) (node (lf 1531272257522401300) (lf 972870983906361386) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 85771235426332) (lf 864790089333997620)) (node (node (lf 7449600047) (lf 5682263784414951669772) (lf 7449600047) (lf 7449600047)) (lf 69825364451415) (lf 6715425576528734748700) (lf 100064014434358))))) (node (node (node (node (node (lf 286725) (lf 100062269636662) (lf 286725) (lf 286725)) (node (lf 26941055115281) (lf 666609713886167052) (lf 26941055115281) (lf 26941055115281)) (lf 122610245099727) (lf 810733701544968220)) (node (node (lf 702640716170477700) (lf 105560230625344) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819259547) (lf 7231952420594004721684) (lf 12819259547) (lf 12819259547)) (lf 8523735135) (lf 963869282075574312)) (node (node (lf 1543675913) (lf 1008922871475208276) (lf 1543675913) (lf 1543675913)) (node (lf 48933703852101) (lf 855785088431357984) (lf 48933703852101) (lf 48933703852101)) (lf 3195211) (lf 98962757812268)) (node (node (lf 12013838499) (lf 675614716265152520) (lf 12013838499) (lf 12013838499)) (node (lf 118761551708356) (lf 972881979022753840) (lf 118761551708356) (lf 118761551708356)) (lf 105562176487464) (lf 864790091213045812))) (node (node (node (lf 1335443) (lf 981884781036519478) (lf 1335443) (lf 1335443)) (node (lf 11363446580124630417428) (lf 7305604284502109274124) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1843422) (lf 864776897207730204)) (node (node (lf 1695903) (lf 116556688949320) (lf 1695903) (lf 1695903)) (node (lf 35738356228145) (lf 999881586956828694) (lf 35738356228145) (lf 35738356228145)) (lf 3195149) (lf 105557948629032)) (node (node (lf 5973155873) (lf 1008923972731666518) (lf 5973155873) (lf 5973155873)) (node (lf 42336231399437) (lf 7231871364596804927524) (lf 42336231399437) (lf 42336231399437)) (lf 3359063) (lf 105560230330412)) (node (node (lf 98967120789636) (lf 6125057697579801018376) (lf 98967120789636) (lf 98967120789636)) (node (lf 122610110881943) (lf 7969885253729721565240) (lf 122610110881943) (lf 122610110881943)) (lf 98965107228724) (lf 98962892226612))) (node (node (node (lf 11074183301) (lf 105560230395968) (lf 11074183301) (lf 11074183301)) (node (lf 93696104730989123407855654) (lf 675621310113693716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 13208400242012121219110) (lf 8043735265026314502172)) (node (node (lf 14161191059) (lf 8456585288) (lf 14161191059) (lf 14161191059)) (node (lf 13624729795) (lf 7305739397988488773654) (lf 13624729795) (lf 13624729795)) (lf 3227943) (lf 117653516156968)) (node (node (lf 18143888236557) (lf 123153758847072) (lf 18143888236557) (lf 18143888236557)) (node (lf 14966972615) (lf 7305793448880598712356) (lf 14966972615) (lf 14966972615)) (lf 3506533) (lf 116554944118828)) (node (node (lf 31339370061863) (lf 765686706665242632) (lf 31339370061863) (lf 31339370061863)) (node (lf 53332287348809) (lf 972886377069412422) (lf 53332287348809) (lf 53332287348809)) (lf 117656804573256) (lf 8265123228703135580212))) (node (node (node (lf 79174032212100) (lf 8043744292016778559552) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653868811560468630) (lf 81369229426708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1859763) (lf 85770363551772)) (node (node (lf 117110136283269) (lf 123152148201548) (lf 117110136283269) (lf 117110136283269)) (node (lf 1630279) (lf 882790193923620890) (lf 1630279) (lf 1630279)) (lf 3359031) (lf 1008926169741606952)) (node (node (lf 6375596055) (lf 6051198663690790535176) (lf 6375596055) (lf 6375596055)) (node (lf 14698602707) (lf 7453313359374526644262) (lf 14698602707) (lf 14698602707)) (lf 3473779) (lf 8456536108)) (node (node (lf 26941055082509) (lf 7453367386077380771848) (lf 26941055082509) (lf 26941055082509)) (lf 1558295504352788506) (lf 954848888546983964) (lf 7822284278442500816950)))) (node (node (node (node (lf 548899) (lf 8043735279319965663286) (lf 548899) (lf 548899)) (node (lf 3691405331) (lf 7305577262904345001996) (lf 3691405331) (lf 3691405331)) (lf 1008928926708973726) (lf 819740899189112860)) (node (node (lf 81605370723245044590002182) (lf 117653516157000) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12752076954) (lf 7969876226739257507860) (lf 12752076954) (lf 12752076954)) (lf 1040449) (lf 98962892029992)) (node (node (lf 3825475607) (lf 116555078467668) (lf 3825475607) (lf 3825475607)) (node (lf 12101460469257547055112) (lf 972878680487821344) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 3490125) (lf 954863182198259756)) (node (node (lf 15235080355) (lf 6789095448238279049224) (lf 15235080355) (lf 15235080355)) (node (lf 118761551593620) (lf 118753162035248) (lf 118761551593620) (lf 118761551593620)) (lf 9328721960) (lf 98961147363380))) (node (node (node (lf 872488965) (lf 1008906378935009334) (lf 872488965) (lf 872488965)) (node (lf 101716973740181) (lf 891789696731185164) (lf 101716973740181) (lf 101716973740181)) (lf 6913040483) (lf 963856087936204828)) (node (node (lf 3288473613) (lf 117654858416200) (lf 3288473613) (lf 3288473613)) (node (lf 12953567416) (lf 8191093041535610290198) (lf 12953567416) (lf 12953567416)) (lf 3211535) (lf 1008911876090232872)) (node (node (lf 10330573028833030733832) (lf 117654858547286) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1495237412451287052) (lf 7231889378995314442276) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3539287) (lf 123151745351724)) (node (node (lf 30239724216359) (lf 7010501413119470108680) (lf 30239724216359) (lf 30239724216359)) (node (lf 122609976631495) (lf 999900278654894136) (lf 122609976631495) (lf 122609976631495)) (lf 963870384875814966) (lf 8043735278220454035508))) (node (node (node (lf 73735) (lf 981890277923455040) (lf 73735) (lf 73735)) (node (lf 101717107957911) (lf 7305586274501646270484) (lf 101717107957911) (lf 101717107957911)) (lf 1630363545429098538) (lf 954848891365916700)) (node (node (lf 1220629) (lf 116554944118860) (lf 1220629) (lf 1220629)) (node (lf 15235375299) (lf 7305766419586253045782) (lf 15235375299) (lf 15235375299)) (lf 3457321) (lf 963886874261880872)) (node (node (lf 86322065875085) (lf 8456552548) (lf 86322065875085) (lf 86322065875085)) (node (lf 101553310987325458780586000) (lf 8191237164420267802660) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3359083) (lf 981902372551442476)) (node (node (lf 26940786647049) (lf 891787497708060680) (lf 26940786647049) (lf 26940786647049)) (lf 6510288981) (lf 9060515912) (lf 981883683269722164))) (node (node (node (lf 221195) (lf 963875880487796800) (lf 221195) (lf 221195)) (node (lf 3825655861) (lf 738671705970737172) (lf 3825655861) (lf 3825655861)) (lf 8523800663) (lf 116553870049320)) (node (node (lf 954862087049461892) (lf 7114358860) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 98531217821735768159698950) (lf 828746999200677914) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3350935) (lf 123152148201512)) (node (node (lf 12819095703) (lf 7231790284410349322248) (lf 12819095703) (lf 12819095703)) (node (lf 8043744303020015894674) (lf 828753598283710502) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3187075) (lf 7084369478396991160372)) (node (node (lf 4228259887) (lf 882780301137838088) (lf 4228259887) (lf 4228259887)) (lf 122060489179290) (lf 85770363011100) (lf 864791190724673590)))) (node (node (node (node (lf 1204357) (lf 954863183674900534) (lf 1204357) (lf 1204357)) (node (lf 1499315) (lf 8191020978444014092300) (lf 1499315) (lf 1499315)) (lf 1843297) (lf 819740900799725596)) (node (node (lf 1695889) (lf 7114162248) (lf 1695889) (lf 1695889)) (node (lf 69823350956087) (lf 747680004065984534) (lf 69823350956087) (lf 69823350956087)) (lf 3293443) (lf 100060390408232)) (node (node (lf 5973155863) (lf 116556689096788) (lf 5973155863) (lf 5973155863)) (node (lf 58829979623499) (lf 107757508788256) (lf 58829979623499) (lf 58829979623499)) (lf 3244369) (lf 100062269456428)) (node (node (lf 29140078370853) (lf 828737101985218568) (lf 29140078370853) (lf 29140078370853)) (node (lf 103367511432038939215151174) (lf 7969849224932702535736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 123154631229480) (lf 98962757976116))) (node (node (node (lf 4630618117) (lf 100064014712886) (lf 4630618117) (lf 4630618117)) (node (lf 828761849185206420) (lf 6789167508031340363788) (lf 828761849185206420) (lf 828761849185206420)) (lf 195719848542276) (lf 85769021095964)) (node (node (lf 5435957257) (lf 123152013983816) (lf 5435957257) (lf 5435957257)) (node (lf 4765294659) (lf 7969741119849947774998) (lf 4765294659) (lf 4765294659)) (lf 3326223) (lf 105561572507688)) (node (node (lf 10671595675) (lf 1008926170144309338) (lf 10671595675) (lf 10671595675)) (node (lf 7449747535) (lf 891802890870849572) (lf 7449747535) (lf 7449747535)) (lf 3277151) (lf 116553870311468)) (node (node (lf 88859811120685952419553286) (lf 7969732104954111623176) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 9076798002144061571222) (lf 882809985938522174) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 954868683179196480) (lf 954862084163272756))) (node (node (node (lf 1122439) (lf 105561572606016) (lf 1122439) (lf 1122439)) (node (lf 105015642841239) (lf 6789095454835348815892) (lf 105015642841239) (lf 105015642841239)) (lf 811091) (lf 981870487385358364)) (node (node (lf 3556941829) (lf 981902372551442508) (lf 3556941829) (lf 3556941829)) (node (lf 55531042054213) (lf 7969876227838769135638) (lf 55531042054213) (lf 55531042054213)) (lf 3244337) (lf 116555078336552)) (node (node (lf 86321998758028) (lf 5682227753418909384712) (lf 86321998758028) (lf 86321998758028)) (node (lf 1728595) (lf 8191264186018032074788) (lf 1728595) (lf 1728595)) (lf 3539307) (lf 1008926169741606956)) (node (node (lf 10920724715757726105608) (lf 7231952413996934955016) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 14564384981) (lf 1008923973335646294) (lf 1008905281033994292))) (node (node (node (lf 1269899) (lf 981890278728876096) (lf 1269899) (lf 1269899)) (node (lf 4362543157) (lf 7231871355800711905300) (lf 4362543157) (lf 4362543157)) (lf 7986667575) (lf 6845464616)) (node (node (lf 5838921751) (lf 8043744303011894837332) (lf 5838921751) (lf 5838921751)) (node (lf 117661570228358) (lf 972867685371379744) (lf 117661570228358) (lf 117661570228358)) (lf 3162439) (lf 8456552488)) (node (node (lf 6509830173) (lf 675614713043927048) (lf 6509830173) (lf 6509830173)) (node (lf 1531272257522515988) (lf 7969885243834116915238) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 9060286475) (lf 8264961099116549947444)) (node (node (lf 7449468971) (lf 972852292208951304) (lf 7449468971) (lf 7449468971)) (lf 53332690034775) (lf 85768752431132) (lf 963870381587365942)))) (node (node (node (node (lf 1335431) (lf 963870382527004726) (lf 1335431) (lf 1335431)) (node (lf 1466515) (lf 675616913140924428) (lf 1466515) (lf 1466515)) (lf 6510288977) (lf 7822284264148849655836)) (node (node (lf 1302663) (lf 1008922871206674504) (lf 1302663) (lf 1302663)) (node (lf 12819292335) (lf 882787994900365334) (lf 12819292335) (lf 12819292335)) (lf 3178761) (lf 981884780365135912)) (node (node (lf 3825377289) (lf 981902374967394390) (lf 3825377289) (lf 3825377289)) (node (lf 119860392116362) (lf 118753162035232) (lf 119860392116362) (lf 119860392116362)) (lf 3424597) (lf 954868679756480556)) (node (node (lf 98967120789636) (lf 74772159660040) (lf 98967120789636) (lf 98967120789636)) (node (lf 122610110882003) (lf 8191237175415384080440) (lf 122610110882003) (lf 122610110882003)) (lf 9060286508) (lf 963869282075770932))) (node (node (node (lf 11074084997) (lf 981890277923422272) (lf 11074084997) (lf 11074084997)) (node (lf 34638441930791) (lf 828739302619283468) (lf 34638441930791) (lf 34638441930791)) (lf 195719848296484) (lf 1008892084881031196)) (node (node (lf 9731940489) (lf 6845923400) (lf 9731940489) (lf 9731940489)) (node (lf 13356277955) (lf 82468741185558) (lf 13356277955) (lf 13356277955)) (lf 3195163) (lf 123151745351720)) (node (node (lf 14698111123) (lf 119855223980122) (lf 14698111123) (lf 14698111123)) (node (lf 7449731143) (lf 7231952429390097743908) (lf 7449731143) (lf 7449731143)) (lf 3375461) (lf 8456339500)) (node (node (lf 819750800901554310) (lf 7231871349203642138632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1777753) (lf 972881979022901310) (lf 1777753) (lf 1777753)) (lf 105562176995392) (lf 963869283015376948))) (node (node (node (lf 1122313) (lf 954868680830386240) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 747678904554356756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2023651) (lf 1008892086894460956)) (node (node (lf 117108525670547) (lf 117656200593484) (lf 117108525670547) (lf 117108525670547)) (node (lf 14228693186) (lf 8191264178321450680342) (lf 14228693186) (lf 14228693186)) (lf 3424565) (lf 1008923970718318632)) (node (node (lf 4228128799) (lf 630578717843881992) (lf 4228128799) (lf 4228128799)) (node (lf 5839151171) (lf 972868784883105830) (lf 5839151171) (lf 5839151171)) (lf 3482023) (lf 123152416636972)) (node (node (lf 95668988559498) (lf 7969822176946659196936) (lf 95668988559498) (lf 95668988559498)) (lf 1794139) (lf 85764860084252) (lf 98963160875060))) (node (node (node (lf 42334217805837) (lf 1008911876493148224) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953526455) (lf 7969741118750436147220) (lf 12953526455) (lf 12953526455)) (lf 2023641) (lf 864790088797028392)) (node (node (lf 963870385950048390) (lf 963886876946251860) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 40136939708425) (lf 107756703318048) (lf 40136939708425) (lf 40136939708425)) (lf 3293511) (lf 98961147199532)) (node (node (lf 3422871587) (lf 6789077433839769534472) (lf 3422871587) (lf 3422871587)) (node (lf 119311307530437) (lf 882798992835510314) (lf 119311307530437) (lf 119311307530437)) (lf 85770967253020) (lf 7822284277342989189172)) (node (node (lf 11745452199) (lf 666609712812425228) (lf 11745452199) (lf 11745452199)) (lf 69825364418639) (lf 7084360458003596869660) (lf 954863182198439990))))) (node (node (node (node (node (lf 548869) (lf 100062672289846) (lf 548869) (lf 548869)) (node (lf 11215908654132681310224) (lf 6789068428839538032652) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 122610245099679) (lf 810733701679185948)) (node (node (lf 79174300680324) (lf 105561572802624) (lf 79174300680324) (lf 79174300680324)) (node (lf 12819194011) (lf 7305739396888977145876) (lf 12819194011) (lf 12819194011)) (lf 8523735103) (lf 981883680853491752)) (node (node (lf 3825393685) (lf 1008922871609426004) (lf 3825393685) (lf 3825393685)) (node (lf 44535120437257) (lf 882806686598234144) (lf 44535120437257) (lf 44535120437257)) (lf 3375437) (lf 98962892029996)) (node (node (lf 15235063971) (lf 7969669054559328321544) (lf 15235063971) (lf 15235063971)) (node (lf 118761551708308) (lf 891820483057057840) (lf 118761551708308) (lf 118761551708308)) (lf 105562444922920) (lf 864790091347263540))) (node (node (node (lf 1597587) (lf 981884781439172662) (lf 1597587) (lf 1597587)) (node (lf 1387137825643986964) (lf 76969035431948) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15101313240) (lf 864776897476165660)) (node (node (lf 1695919) (lf 1008923970718318664) (lf 1695919) (lf 1695919)) (node (lf 35738356228129) (lf 6272631657866327261206) (lf 35738356228129) (lf 35738356228129)) (lf 3244301) (lf 954868679756480552)) (node (node (lf 5973155849) (lf 117654590095446) (lf 5973155849) (lf 5973155849)) (node (lf 44535388872717) (lf 7305658340891777351716) (lf 44535388872717) (lf 44535388872717)) (lf 3408215) (lf 105561572507692)) (node (node (lf 12080947332) (lf 6272631650169745866760) (lf 12080947332) (lf 12080947332)) (node (lf 135804250415303) (lf 8191246182614638837816) (lf 135804250415303) (lf 135804250415303)) (lf 864791193073483830) (lf 98963160662068))) (node (node (node (lf 13221666949) (lf 105561572573248) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730989123407855638) (lf 6051207677487115059220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 13208400238163494748198) (lf 954848889621086236)) (node (node (lf 10403111059) (lf 963886874261880908) (lf 10403111059) (lf 10403111059)) (node (lf 14161600707) (lf 828744800177422358) (lf 14161600707) (lf 14161600707)) (lf 3309863) (lf 119852807847976)) (node (node (lf 15944730714125) (lf 123152416686176) (lf 15944730714125) (lf 15944730714125)) (node (lf 53331750412361) (lf 7453367401470543560740) (lf 53331750412361) (lf 53331750412361)) (lf 3539301) (lf 116555078336556)) (node (node (lf 26940786663433) (lf 7231889363602151653384) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510288983) (lf 8191327255104513048646) (lf 6510288983) (lf 6510288983)) (lf 119855827861576) (lf 981883681524891700))) (node (node (node (lf 9195012228) (lf 8265105220901695832128) (lf 9195012228) (lf 9195012228)) (node (lf 1515577) (lf 972858889278324756) (lf 1515577) (lf 1515577)) (lf 1728691) (lf 100059182366760)) (node (node (lf 810733704834072708) (lf 123152416637004) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 56630687899719) (lf 891797393312579610) (lf 56630687899719) (lf 56630687899719)) (lf 3408183) (lf 119853881704488)) (node (node (lf 10671579287) (lf 6124985639985762959368) (lf 10671579287) (lf 10671579287)) (node (lf 14430134467) (lf 828753596270444582) (lf 14430134467) (lf 14430134467)) (lf 3506547) (lf 7114375212)) (node (node (lf 1351106279510409228) (lf 882780299124572168) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 122610245001371) (lf 981870486713860124) (lf 7896071254737473241142)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265096208204882935862) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282405043) (lf 7453151215494289850380) (lf 12282405043) (lf 12282405043)) (lf 1008928926708908190) (lf 7822239228152575868956)) (node (node (lf 1187979) (lf 119852807848008) (lf 1187979) (lf 1187979)) (node (lf 11946770586) (lf 8191237155624174780436) (lf 11946770586) (lf 11946770586)) (lf 794689) (lf 98963160465448)) (node (node (lf 5972959255) (lf 116555346903124) (lf 5972959255) (lf 5972959255)) (node (lf 12101460473106039095304) (lf 999900278654697504) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 3539277) (lf 963870381587218476)) (node (node (lf 12013887651) (lf 738665108095631368) (lf 12013887651) (lf 12013887651)) (node (lf 1761367) (lf 7231979461982978293816) (lf 1761367) (lf 1761367)) (lf 116557292929064) (lf 954862082686779444))) (node (node (node (lf 4630585349) (lf 1008906379203444790) (lf 4630585349) (lf 4630585349)) (node (lf 101716973625493) (lf 6789140486433576091660) (lf 101716973625493) (lf 101716973625493)) (lf 7181475939) (lf 981870486714122268)) (node (node (lf 5435957261) (lf 117656200593480) (lf 5435957261) (lf 5435957261)) (node (lf 1581246) (lf 6789149499130388987926) (lf 1581246) (lf 1581246)) (lf 3244303) (lf 105559827677224)) (node (node (lf 1269787) (lf 117656200724566) (lf 1269787) (lf 1269787)) (node (lf 5436465227) (lf 7969759141945038684196) (lf 5436465227) (lf 5436465227)) (lf 3359067) (lf 6711476268)) (node (node (lf 56628540153895) (lf 7231862342004387381256) (lf 56628540153895) (lf 56628540153895)) (node (lf 122609976533143) (lf 8191327247407931654200) (lf 122609976533143) (lf 122609976533143)) (lf 1008906381149601846) (lf 8265096207105371308084))) (node (node (node (lf 188423) (lf 1008911876090331200) (lf 188423) (lf 188423)) (node (lf 105015777091751) (lf 675621313334919188) (lf 105015777091751) (lf 105015777091751)) (lf 1630361895557480490) (lf 8043744272225569259548)) (node (node (lf 3556941843) (lf 116555078336588) (lf 3556941843) (lf 3556941843)) (node (lf 1613893) (lf 7969849206241004863510) (lf 1613893) (lf 1613893)) (lf 3522857) (lf 981901273039798312)) (node (node (lf 86321998758028) (lf 8456585316) (lf 86321998758028) (lf 86321998758028)) (node (lf 12396576851988690042896) (lf 882795694300626980) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3441003) (lf 1008923970718318636)) (node (node (lf 31338833158153) (lf 74772159791112) (lf 31338833158153) (lf 31338833158153)) (lf 5973385289) (lf 9060532296) (lf 1008905279289163828))) (node (node (node (lf 352267) (lf 963875881829974080) (lf 352267) (lf 352267)) (node (lf 35737953558569) (lf 7969732111551181389844) (lf 35737953558569) (lf 35737953558569)) (lf 8523800631) (lf 117653515894824)) (node (node (lf 954862087519248516) (lf 8456536140) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 963883583311200390) (lf 747687700647411744) (lf 963883583311200390) (lf 963883583311200390)) (lf 3547567) (lf 123153758814248)) (node (node (lf 14966579351) (lf 7305577260705321746440) (lf 14966579351) (lf 14966579351)) (node (lf 1744981) (lf 7305766428382346068006) (lf 1744981) (lf 1744981)) (lf 3219847) (lf 7822239241346715402292)) (node (node (lf 7449485359) (lf 891787498379329544) (lf 7449485359) (lf 7449485359)) (lf 120410617757850) (lf 810733698323677212) (lf 864791192469504054)))) (node (node (node (node (lf 1335429) (lf 954863185017077814) (lf 1335429) (lf 1335429)) (node (lf 12282388643) (lf 666609718046916620) (lf 12282388643) (lf 12282388643)) (lf 53332690018385) (lf 819740901202378780)) (node (node (lf 1302667) (lf 8456339528) (lf 1302667) (lf 1302667)) (node (lf 69823216672815) (lf 82466593570838) (lf 69823216672815) (lf 69823216672815)) (lf 3318163) (lf 100060658843688)) (node (node (lf 2214764553) (lf 116556689129556) (lf 2214764553) (lf 2214764553)) (node (lf 99739700883462732043010058) (lf 972885277557686304) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3342673) (lf 100062672109612)) (node (node (lf 55528357437477) (lf 855758700152094728) (lf 55528357437477) (lf 55528357437477)) (node (lf 103367511432038939215151126) (lf 7305793459875714990136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9060515880) (lf 98963160629300))) (node (node (node (lf 4630683653) (lf 105558217130048) (lf 4630683653) (lf 4630683653)) (node (lf 99517749035156) (lf 7969759128750899150860) (lf 99517749035156) (lf 99517749035156)) (lf 195719848542244) (lf 85770363273244)) (node (node (lf 3288604689) (lf 123152148201544) (lf 3288604689) (lf 3288604689)) (node (lf 5033730115) (lf 765694403246637078) (lf 5033730115) (lf 5033730115)) (lf 3408153) (lf 5100863528)) (node (node (lf 10537361555) (lf 1008926170412744794) (lf 10537361555) (lf 10537361555)) (node (lf 5302214727) (lf 909817289648767012) (lf 5302214727) (lf 5302214727)) (lf 3318163) (lf 6711509036)) (node (node (lf 95668720124038) (lf 738665113061720072) (lf 95668720124038) (lf 95668720124038)) (node (lf 9076770979996205891734) (lf 7969876249829001691198) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 963875882433953856) (lf 954862085505450036))) (node (node (node (lf 1237127) (lf 7896161332227578953792) (lf 1237127) (lf 1237127)) (node (lf 105015642742935) (lf 7231817312605183361044) (lf 105015642742935) (lf 105015642742935)) (lf 811059) (lf 1008892085149630492)) (node (node (lf 5704687637) (lf 1008923970718318668) (lf 5704687637) (lf 5704687637)) (node (lf 55530236715013) (lf 891795194960723990) (lf 55530236715013) (lf 55530236715013)) (lf 3309873) (lf 116555346772008)) (node (node (lf 10537304204) (lf 630578716770140168) (lf 10537304204) (lf 10537304204)) (node (lf 5839167571) (lf 6789167522324991524902) (lf 5839167571) (lf 5839167571)) (lf 3285391) (lf 119855223881772)) (node (node (lf 10920724719606218129416) (lf 7305739390291907379208) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 15101272279) (lf 117656804704342) (lf 98962892423220))) (node (node (node (lf 1400971) (lf 981890278997311552) (lf 1400971) (lf 1400971)) (node (lf 3825639465) (lf 7305658332095684329492) (lf 3825639465) (lf 3825639465)) (lf 2023639) (lf 7113900072)) (node (node (lf 118209782145171) (lf 8265105231896812109908) (lf 118209782145171) (lf 118209782145171)) (node (lf 963883583311200390) (lf 91262686642208) (lf 963883583311200390) (lf 963883583311200390)) (lf 3211591) (lf 819754091852234796)) (node (node (lf 6510092321) (lf 6051207670890045292552) (lf 6510092321) (lf 6510092321)) (node (lf 12544182333624451366932) (lf 972868784883367974) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 85764591550471) (lf 819754094939258932)) (node (node (lf 4228243495) (lf 8191327221019652587528) (lf 4228243495) (lf 4228243495)) (lf 69825498701915) (lf 85769020866588) (lf 1008906378532159542)))) (node (node (node (node (lf 1597575) (lf 963870382661222454) (lf 1597575) (lf 1597575)) (node (lf 1482805) (lf 7969669056758351577100) (lf 1482805) (lf 1482805)) (lf 53332287299617) (lf 8043645193033766928412)) (node (node (lf 1433735) (lf 116554944118856) (lf 1433735) (lf 1433735)) (node (lf 12819292319) (lf 891795194289324054) (lf 12819292319) (lf 12819292319)) (lf 3211529) (lf 1008906378532012072)) (node (node (lf 5972860937) (lf 1008923970986836054) (lf 5972860937) (lf 5972860937)) (node (lf 981897982089117834) (lf 999917870841004064) (lf 981897982089117834) (lf 981897982089117834)) (lf 3473749) (lf 981890277923356716)) (node (node (lf 12080947362) (lf 972852292208558088) (lf 12080947362) (lf 12080947362)) (node (lf 119311441748167) (lf 882806689416904760) (lf 119311441748167) (lf 119311441748167)) (lf 98965106786356) (lf 981883680853688372))) (node (node (node (lf 13221568645) (lf 1008911876090298432) (lf 13221568645) (lf 13221568645)) (node (lf 34638441930775) (lf 7969822179145682452492) (lf 34638441930775) (lf 34638441930775)) (lf 56631493189671) (lf 85768618475548)) (node (node (lf 10134659219) (lf 7114358856) (lf 10134659219) (lf 10134659219)) (node (lf 13624713411) (lf 972859988790083606) (lf 13624713411) (lf 13624713411)) (lf 3440925) (lf 6711476264)) (node (node (lf 8043492070650799079562) (lf 119855224012890) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7449862223) (lf 828752496758816804) (lf 7449862223) (lf 7449862223)) (lf 3391845) (lf 963886874261880876)) (node (node (lf 26940786663461) (lf 7305658325498614562824) (lf 26940786663461) (lf 26940786663461)) (node (lf 53332287348821) (lf 891820483728162884) (lf 53332287348821) (lf 53332287348821)) (lf 105561572507659) (lf 963869283149594676))) (node (node (node (lf 4899282953) (lf 954868680964603968) (lf 4899282953) (lf 4899282953)) (node (lf 9076653869361651925142) (lf 828743699054985236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2023635) (lf 85769021325340)) (node (node (lf 117110136283283) (lf 1008926169741606988) (lf 117110136283283) (lf 117110136283283)) (node (lf 13222035588) (lf 972859988790345750) (lf 13222035588) (lf 13222035588)) (lf 3473717) (lf 117654455762984)) (node (node (lf 6375612447) (lf 5534689829625983565832) (lf 6375612447) (lf 6375612447)) (node (lf 14430150867) (lf 7010591501604692099110) (lf 14430150867) (lf 14430150867)) (lf 3359091) (lf 123153758814252)) (node (node (lf 26941055131685) (lf 8191183105831576469512) (lf 26941055131685) (lf 26941055131685)) (lf 52232909840411) (lf 810733698323644444) (lf 98964503052340))) (node (node (node (lf 80999653353768227677749252) (lf 1008911876761583680) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953526453) (lf 8191102047635353419796) (lf 12953526453) (lf 12953526453)) (lf 2023609) (lf 98960878764072)) (node (node (lf 963870386419851398) (lf 8265123246295321624660) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 48933703852103) (lf 108856349163552) (lf 48933703852103) (lf 48933703852103)) (lf 3408201) (lf 954862082686615596)) (node (node (lf 6644097059) (lf 7010438362724686807048) (lf 6644097059) (lf 6644097059)) (node (lf 119311307530389) (lf 855785088431358000) (lf 119311307530389) (lf 119311307530389)) (lf 98965106622504) (lf 7896071253637961613364)) (node (node (lf 12819226795) (lf 6051198665889813790732) (lf 12819226795) (lf 12819226795)) (lf 105784551419033653416149022) (lf 7822230220953321111580) (lf 963870381587398710))))) (node (node (node (node (node (lf 548875) (lf 100064014467126) (lf 548875) (lf 548875)) (node (lf 1466419) (lf 7010429357724455305228) (lf 1466419) (lf 1466419)) (lf 1008928926708973774) (lf 810733701947621404)) (node (node (lf 85771571798154) (lf 105561572819008) (lf 85771571798154) (lf 85771571798154)) (node (lf 12752142506) (lf 828743700665794580) (lf 12752142506) (lf 12752142506)) (lf 69826438225983) (lf 1008905279020367912)) (node (node (lf 5972877333) (lf 1008922871877861460) (lf 5972877333) (lf 5972877333)) (node (lf 48933166948361) (lf 891813885987192864) (lf 48933166948361) (lf 48933166948361)) (lf 3440973) (lf 98963160465452)) (node (node (lf 11476983971) (lf 8191029983444245594120) (lf 11476983971) (lf 11476983971)) (node (lf 972894631594852500) (lf 972885277557686320) (lf 972894631594852500) (lf 972894631594852500)) (lf 9060286504) (lf 864790091615698996))) (node (node (node (lf 1597603) (lf 981884782781349942) (lf 1597603) (lf 1597603)) (node (lf 1387139475112755220) (lf 828739301008474124) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1843416) (lf 85767007830044)) (node (node (lf 1187857) (lf 117654455763016) (lf 1187857) (lf 1187857)) (node (lf 35738356162593) (lf 738672805482364950) (lf 35738356162593) (lf 35738356162593)) (lf 3326221) (lf 963875879145439272)) (node (node (lf 10330573028833030750228) (lf 117654858530902) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1495239061920104516) (lf 7969741127546529169444) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3424599) (lf 5100863532)) (node (node (lf 1368103) (lf 738665108900970504) (lf 1368103) (lf 1368103)) (node (lf 119311441649815) (lf 909828285167910968) (lf 119311441649815) (lf 119311441649815)) (lf 100064618414134) (lf 98964502839348))) (node (node (node (lf 13221798021) (lf 954868679756578880) (lf 13221798021) (lf 13221798021)) (node (lf 93696104703966975552176150) (lf 6124994653782087483412) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 61030076604459) (lf 954848889755303964)) (node (node (lf 12013723795) (lf 981901273039798348) (lf 12013723795) (lf 12013723795)) (node (lf 15235342531) (lf 7969822184643240591382) (lf 15235342531) (lf 15235342531)) (lf 3326247) (lf 6711509032)) (node (node (lf 18143888187405) (lf 123153758863456) (lf 18143888187405) (lf 18143888187405)) (node (lf 53331750395977) (lf 882795692287361060) (lf 53331750395977) (lf 53331750395977)) (lf 3359079) (lf 116555346772012)) (node (node (lf 31338833174537) (lf 828737101985349640) (lf 31338833174537) (lf 31338833174537)) (node (lf 5973401673) (lf 999907976310145094) (lf 5973401673) (lf 5973401673)) (lf 123151745351687) (lf 981883681659109428))) (node (node (node (lf 9664798854) (lf 963875880085143616) (lf 9664798854) (lf 9664798854)) (node (lf 35737953558581) (lf 6125057704176870785044) (lf 35737953558581) (lf 35737953558581)) (lf 135255098540210) (lf 105557411594280)) (node (node (lf 954848892909928580) (lf 123153758814284) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 98530627489893313900199942) (lf 6789149501329412243482) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3522871) (lf 119855223881768)) (node (node (lf 12819095707) (lf 666607514862911496) (lf 12819095707) (lf 12819095707)) (node (lf 14430134419) (lf 7969822193439333613606) (lf 14430134419) (lf 14430134419)) (lf 3252619) (lf 8456552492)) (node (node (lf 1433647) (lf 7969876220142187741192) (lf 1433647) (lf 1433647)) (lf 122060489244874) (lf 1008892084880736284) (lf 8043645207327418089526)))) (node (node (node (node (lf 1106053) (lf 954863183272247350) (lf 1106053) (lf 1106053)) (node (lf 1482931) (lf 666609716033650700) (lf 1482931) (lf 1482931)) (lf 1008928926440472734) (lf 7896026204447548293148)) (node (node (lf 1302673) (lf 123151745384520) (lf 1302673) (lf 1302673)) (node (lf 104465551409306) (lf 7969885233938512265236) (lf 104465551409306) (lf 104465551409306)) (lf 3187075) (lf 98964502642728)) (node (node (lf 3825393673) (lf 116556689080404) (lf 3825393673) (lf 3825393673)) (node (lf 12101460473106039078920) (lf 972881979022753824) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 3178833) (lf 981884780365135916)) (node (node (lf 15235113123) (lf 747672307484590088) (lf 15235113123) (lf 15235113123)) (node (lf 48934106488855) (lf 7305766438277950718008) (lf 48934106488855) (lf 48934106488855)) (lf 117656804573224) (lf 963869282075738164))) (node (node (node (lf 1409392645) (lf 1008906380545622070) (lf 1409392645) (lf 1409392645)) (node (lf 101167217918116) (lf 7969732107153134878732) (lf 101167217918116) (lf 101167217918116)) (lf 7181492323) (lf 1008892084880998428)) (node (node (lf 2214731785) (lf 1008926169741606984) (lf 2214731785) (lf 2214731785)) (node (lf 1581240) (lf 7231871356900223533078) (lf 1581240) (lf 1581240)) (lf 3260687) (lf 105559961894952)) (node (node (lf 10404098780955983101962) (lf 117656200757334) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5436465223) (lf 828752495148138532) (lf 5436465223) (lf 5436465223)) (lf 3440987) (lf 7114129452)) (node (node (lf 88858040197222780681601030) (lf 7305649318299359805448) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9076798002144061571270) (lf 972878681964478520) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 100064618856502) (lf 954862083760619572))) (node (node (node (lf 319495) (lf 105559827775552) (lf 319495) (lf 319495)) (node (lf 105015777091735) (lf 7969669061156398088212) (lf 105015777091735) (lf 105015777091735)) (lf 69826438324327) (lf 8265105201110486532124)) (node (node (lf 3557007381) (lf 116555346772044) (lf 3557007381) (lf 3557007381)) (node (lf 46734412161093) (lf 7305793441184017317910) (lf 46734412161093) (lf 46734412161093)) (lf 3326251) (lf 1008922871206674472)) (node (node (lf 10537353364) (lf 8456585318) (lf 10537353364) (lf 10537353364)) (node (lf 12396644407632502292496) (lf 7969885242734605287460) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3457387) (lf 117654455762988)) (node (node (lf 31339370061833) (lf 972852292208689160) (lf 31339370061833) (lf 31339370061833)) (lf 6510288969) (lf 9060728904) (lf 1008905279423381556))) (node (node (node (lf 614411) (lf 8265123235300205346880) (lf 614411) (lf 614411)) (node (lf 4362543159) (lf 747678905225494548) (lf 4362543159) (lf 4362543159)) (lf 7986798679) (lf 119852807585832)) (node (node (lf 5838659603) (lf 8456552524) (lf 5838659603) (lf 5838659603)) (node (lf 113263053914246) (lf 90163174998048) (lf 113263053914246) (lf 113263053914246)) (lf 3195205) (lf 6845923368)) (node (node (lf 14966841503) (lf 7969660047360073564168) (lf 14966841503) (lf 14966841503)) (node (lf 48933972254741) (lf 7969849215037097885734) (lf 48933972254741) (lf 48933972254741)) (lf 3416479) (lf 7896026217641687826484)) (node (node (lf 3154468903) (lf 7969885227341442498568) (lf 3154468903) (lf 3154468903)) (lf 999919527894007962) (lf 954848888547016732) (lf 100060658991158)))) (node (node (node (node (lf 1597573) (lf 8043744286519220420662) (lf 1597573) (lf 1597573)) (node (lf 12282388627) (lf 6051207673089068548108) (lf 12282388627) (lf 12282388627)) (lf 6510338129) (lf 864776895194464284)) (node (node (lf 1433739) (lf 963886874261880904) (lf 1433739) (lf 1433739)) (node (lf 11732417495893667069982) (lf 828744798566613014) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 3514795) (lf 954863182198259752)) (node (node (lf 3825475605) (lf 8265123247394833252438) (lf 3825475605) (lf 3825475605)) (node (lf 113263322349706) (lf 108857020432416) (lf 113263322349706) (lf 113263322349706)) (lf 3375445) (lf 100064014286892)) (node (node (lf 55528894308389) (lf 882780298318970888) (lf 55528894308389) (lf 55528894308389)) (node (lf 103367511405016791359471638) (lf 882806687403638840) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 9060728872) (lf 98964502806580))) (node (node (node (lf 9463472261) (lf 954868679756546112) (lf 9463472261) (lf 9463472261)) (node (lf 101167217803412) (lf 828739301008605196) (lf 101167217803412) (lf 101167217803412)) (lf 1603336999258325028) (lf 954848888547278876)) (node (node (lf 5436088337) (lf 123152416637000) (lf 5436088337) (lf 5436088337)) (node (lf 5033746499) (lf 882787994900496406) (lf 5033746499) (lf 5033746499)) (lf 3490073) (lf 116553870278696)) (node (node (lf 14698127515) (lf 1008926171754922074) (lf 14698127515) (lf 14698127515)) (node (lf 7449731147) (lf 972867685371478052) (lf 7449731147) (lf 7449731147)) (lf 3342687) (lf 6845726764)) (node (node (lf 100066766635142) (lf 747672308155727880) (lf 100066766635142) (lf 100066766635142)) (node (lf 9076798002144061472918) (lf 891817185193279550) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 105562176782400) (lf 8043744285419708792884))) (node (node (node (lf 1368199) (lf 8043735284817523802176) (lf 1368199) (lf 1368199)) (node (lf 135802505322647) (lf 7305604288900155785236) (lf 135802505322647) (lf 135802505322647)) (lf 679987) (lf 1008892085283848220)) (node (node (lf 46732801187861) (lf 117654455763020) (lf 46732801187861) (lf 46732801187861)) (node (lf 55531042086981) (lf 7969885235038023893014) (lf 55531042086981) (lf 55531042086981)) (lf 3375413) (lf 116556688949288)) (node (node (lf 2214846491) (lf 6051162634893771505672) (lf 2214846491) (lf 2214846491)) (node (lf 6107603027) (lf 828753594659766310) (lf 6107603027) (lf 6107603027)) (lf 3309935) (lf 123152013983788)) (node (node (lf 1400875) (lf 7453313342881852227592) (lf 1400875) (lf 1400875)) (lf 15101272277) (lf 117656804900950) (lf 98963160858676))) (node (node (node (lf 1663115) (lf 981890280339488832) (lf 1663115) (lf 1663115)) (node (lf 4362543145) (lf 7453232284685629177876) (lf 4362543145) (lf 4362543145)) (lf 2023607) (lf 8456077352)) (node (node (lf 819742003734659206) (lf 963886875335639124) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 44535120453701) (lf 828753594659684384) (lf 44535120453701) (lf 44535120453701)) (lf 3227975) (lf 864790088797028396)) (node (node (lf 2617548835) (lf 6124994647185017716744) (lf 2617548835) (lf 2617548835)) (node (lf 1531270608053633044) (lf 828755793683021866) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 85764591550475) (lf 819754096684089396)) (node (node (lf 7449468967) (lf 5534689831825006821388) (lf 7449468967) (lf 7449468967)) (lf 69825498701911) (lf 85770363043868) (lf 100062269603894)))) (node (node (node (node (lf 1335435) (lf 963870384271835190) (lf 1335435) (lf 1335435)) (node (lf 1387139475112869924) (lf 6789095450437302304780) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 15101313240) (lf 8265006121918684200988)) (node (node (lf 1695879) (lf 116555078336584) (lf 1695879) (lf 1695879)) (node (lf 864796144030826654) (lf 82468741054486) (lf 864796144030826654) (lf 864796144030826654)) (lf 3227913) (lf 100062269456424)) (node (node (lf 3825475593) (lf 1008923971121053782) (lf 3825475593) (lf 3825475593)) (node (lf 44535388921925) (lf 747687701318516772) (lf 44535388921925) (lf 44535388921925)) (lf 3490133) (lf 1008911876090232876)) (node (node (lf 11074289796) (lf 999873890375434248) (lf 11074289796) (lf 11074289796)) (node (lf 119311441748119) (lf 7453376419664914595896) (lf 119311441748119) (lf 119311441748119)) (lf 963869285364187188) (lf 1008905279020564532))) (node (node (node (lf 10000375941) (lf 105559827742784) (lf 10000375941) (lf 10000375941)) (node (lf 31339772698647) (lf 8191237151226128269324) (lf 31339772698647) (lf 31339772698647)) (lf 61029808136231) (lf 85770363306012)) (node (node (lf 10403094675) (lf 8456536136) (lf 10403094675) (lf 10403094675)) (node (lf 14161584323) (lf 7010591492808599076886) (lf 14161584323) (lf 14161584323)) (lf 3522845) (lf 8456306728)) (node (node (lf 1286173) (lf 123152148234336) (lf 1286173) (lf 1286173)) (node (lf 13893198023) (lf 7969822192339821985828) (lf 13893198023) (lf 13893198023)) (lf 3424613) (lf 981901273039798316)) (node (node (lf 31338833174565) (lf 747672310303211528) (lf 31338833174565) (lf 31338833174565)) (node (lf 48934106603593) (lf 7969885260326791331908) (lf 48934106603593) (lf 48934106603593)) (lf 116557292929096) (lf 963869283418030132))) (node (node (node (lf 79791760605864921497911300) (lf 954868681233039424) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9076626847213796245654) (lf 882786895388737556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2023603) (lf 85770363502620)) (node (node (lf 99516339626117) (lf 119855223881804) (lf 99516339626117) (lf 99516339626117)) (node (lf 116561454579844) (lf 8191327228716233981974) (lf 116561454579844) (lf 116561454579844)) (lf 3506485) (lf 117654858416168)) (node (node (lf 4228112411) (lf 5682263782215928414216) (lf 4228112411) (lf 4228112411)) (node (lf 14698586323) (lf 7231952430489609371686) (lf 14698586323) (lf 14698586323)) (lf 3391859) (lf 6845923372)) (node (node (lf 26941055131661) (lf 828737105609293832) (lf 26941055131661) (lf 26941055131661)) (lf 1558297154224275530) (lf 819740897712603164) (lf 98964503085108))) (node (node (node (lf 81000833945388945089052676) (lf 1008911878103760960) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105565532897460) (lf 765693303735009300) (lf 105565532897460) (lf 105565532897460)) (lf 1777849) (lf 98961147199528)) (node (node (lf 7896026205551422750854) (lf 981901274113589332) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 44535120453641) (lf 5369102368) (lf 44535120453641) (lf 44535120453641)) (lf 3490121) (lf 963869282075574316)) (node (node (lf 11208532131) (lf 7231799291609604079624) (lf 11208532131) (lf 11208532131)) (node (lf 117112149942421) (lf 101160438923312) (lf 117112149942421) (lf 117112149942421)) (lf 98965375057960) (lf 8043645206227906461748)) (node (node (lf 12819226791) (lf 6124985642184786214924) (lf 12819226791) (lf 12819226791)) (lf 123710025195735) (lf 8043591149838238384156) (lf 981884780365316150))))))
set_option maxRecDepth 524288 in
private def p16923 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31da644c1950875321e1ea8c6288b31164642c51f06e1294e52e8a5302862812641c4351903150426e4beb84122faa63fc209044131f61e88c328a6b14d4258415381d6054a63dc3d3186531e60b98a64848b11cc1224c7786aa0f041b94c7588e603cc1e080d1072a2fb41b94c7386ae0f2c06a8c7186e631be1108c6d89c21482635c07100e60542634c5410865319e0ca8c4898cb10b421a4c6388ea12020c3c1fb030e06d2360c6d10d820b4435b418f88ce063c1464c6182fe06d262fc363185d3176216843884af011c12b4c5b86420c7c5044c59942204444fb449d86120c1456944918922127262bc047005131560b280c501fd314e1d0833f86860bca161c33f0585314623b82790901313e14c8213050d31360d6826d16b9312e5b3823d156531262158434877b0d541de837281db151c29d40e981da004c0744c4783fa0a7a622c35f07050b0e16182ee85c310cc280854c85b70b6c00b82e09887138410f43298a120ca2620c35f070930fe107828c987b13ec29e843308a60dc261dc35f071130e61078234986f11e412e4c3586ba0e1a619c35d070930c61dd841e985f04dc1f44c2d89de1442615c35f07cd30a606b8148984f14242984c258302076a226c42d0899303e1ab83e28337004c0cd4b8985760bd25c3c4a309e90ba61748c0f00bd0a5e0f582a7052d2e165c38b89060e2e125c3c2fb06022e1a611c16501ed30860568033064a0202208c3db082110c62188466858f0b1c1628466825f01b40f8812e983f08341174c1d866212a260dc02301c930660b680f6982f10741a54c0d85660b9a5edc0bd01fd131e26384eb89d6114212bc45f05bd094e12b825308cd15c6192807e8adb009c0d0456b845206822b4c5311791159601382dc8ac72f540cf455b871a10222acc49309ad155e2548c168aab143c1a545298a52116222fc2c1057e119a0b0c1610951098607c847904b5096612c845f04c106ce02781b2891f0144247454981663032250c1eb094114fe0218bda80c7016403144c58086131202fc04b00bd06be02781ae810301a404041d980da0762174c05105d101f6034807c85cf014417342eb80a20baa0d8c04f03610c56037831480ff01a403f451b8ad2146a29cc5690a91149e2b485268a0315a429f44a98ad612a2276c56b0a01138627684e089a313b426844cd89da133225fc4ed097d12e627684b88a5314e4294451f8a72147a285c5390a1513fe29c84fe8a9f156c2a745098ab614222a0c55b0a81124e2b884928a9715c42a545478ae2151a275c4eb0ab114de27585368a2b13ac28a45358a6a155a299c5550a6512462b6849089df15b427744598aca11622aec56308b1124e2ae8458801b124c0064491892200325fdc47517f502260388088810b01c4042431780ee0c5a18dc077063506ee02b81ba836f015c0db41b580ae06d20dcc0570371076e03a81da85df016417740f780aa03da07ec05501f903fe02a80fe810701c4041408780e2021a07dc05501f503e602a80f8827b01cc09e42f180b20bc2179c05905e50bb616182ec9797015c5e54c0580aa301260bc50f069d0bd602c82f4982b1034207836307d915be2b7887489cf24dc245886e895f05fc0cf408b895e022a01bc03700a6139a609c08f0136018a033c08f0136019a608c05300cd303e279849a836706cc04545038ada140a18cc07706310c7603b831c981b0c141a544b38966022a1dbc419076d15be245893c895312a4045455f8ade157c22c44a1854e08120d9c4a1036513a62aa84e8980f00340458c070921302e20c8c0a8acf01540b683a301f113c62b384f0897702f40d24495892a022a255c4ab011504be04584bb025d302e19883b781160d441db84a897ff02f402a8bfe8f0f122c3c34c098a2a13ac2534c03819e035432444cb8ab6132a030c08f0136018228cc48d129112c6258808a89f715bc28c41a580aa05ac0d244c5845a066a01dc03b17bd130e2b384c2893f159c24f406580a600e403244a38ada128a260c459180614ea250cc0b09851256254856b0941123e26084c5091e125424d84fb181112b6256808a9813302402f44f78ace13da030c03900c1302e2b384ac89ab125426a4c09800a0ba2382c44f0e0913ce2b584f2897712ec603c56d0955301605e80f6980715c42ae4c01892a13120d2c24f01ed06760ce801503492ffe0b580f697fb015c0ff817f0369139e05d8062893312642734bfb87a612020c5c1890316119a26cc56f09b10e4e23782e507252fe6106823097ef11dc13d848097eb2f540144bf386ba0f4c070838489c715c4271456186ae0dca122c0f30489146e2b08458896f15a428d4497892e12da5f8c5170a5b15c42964bef88b214bc2b4856097db145c291c5710a452fae067822085170a24145821903b52fa65f38466897b088425e84db8ad2136a5f3c023004a10c25f2c473078a03cc1ca43bf877e2f8e1aa83708307060c0c0828c97c30a241468075030207f40ed4bdf80a601925eec077067e0b0c18e4bdb81ca008c0d04bd9811e024c2064bd7841e08ba5eac183030a119a176c059067e0bb25e9c45b08c20eca5e8c0bd01cd2f3e0298062876f15ac28743b1876e11741d8440b80b20aec17744078816028c203453d8ade14f25e6c31307c52f2e0c381fb03752f261f9835907bd) (ReplayFast.packedGroup 6 0x5ec249495589ba132c0e9495388c2116c1da45d989b2089a2eacac102122c122e9c5d315ca051451545d3828e050451145d1959e042458845a980b2015454e810314c1165604f801d062d163615b83148b0316044b089510286257a2c0c58112aa05144c44581828e05044a9457b833210ea279c01d001e0b7220dc2770b010ba6005800305d1044e21584328167044c5d6805900aa014c00c800f08fe02cc65a841b01d633144fa84f30af615f417b89d5020a26022bec05500a6274c082897e8af70c140818c8c89e7016427982ff060a2a22279c05900a625b417b896a893701540298cca8837044c23f8bad013e026c1e9840f198a106c02a805305fe0bdc4ee898713d204141c089708167044c23f8bad00b20154059849b09e60bfc182857b0236043c5258381159d15ee02c805515862e540818381150913ce24d811301660f4c23f805900aa003c00d85a70b8603cc4f88ac309e606844ef44f38af60384279457b8b9201542bd8173152d13ce02a8a488937044c23f805700aa014c564811301660f4c24d85a709e6170a24dc11301660f4c23f8bad09360d1c2ea85a909e703cc08983d3013e026c02a8053081e261a24dc5ad0ba613cc2c840b3822611fc02a8053003a003c059849b05be15f42d685c90ba22abc2ec457d822600740078bad05be11fc2be858700aa014c2c0858d0b2a2abe16989d3047e25fa2bec01d001e0b7c02c80530afa09c40d689d313aa0bdc2e6457d8b4e0d1c2d444f380aa014c079827112f5126e5d680b3022611fc00e800f05be126c2d38cb70b0d126e02c82ff060a2e544fa810f00b2015456782ff13e102ce089847f175a015c02a857d071a2b64059849b021e27d4557449b80ae007400782df16bd02ce02b8055060a169c0598aad02122bda059c02d060a02cc02c805700aa043c1388ab100be0cbc159849b09e60b9a56cc05700a60154564c9b912ee042c4c74aa3970e01fa4fac01d001e0b7a4f8c5a704e2161a2bec3d90225106e02c805500a62e944f8810f15b1103606a8378822710342c3841b081a044c65c8cd28837106c2068113196a161c007801b19a607040d08ce088371034089805313ea2b2466a841b197a267220dc05500a6261400c800f17ee09f420d8cbf0afa336c075858d01aa25ba20dc27d00ae014c4e0800f003606844d981bd139d10360898bad08363354206441b80b2014c4fa82ff1789044e0898591078a335c23a858e8227106c551827d02252a8e5ac812102222a8a65ac47704f232d2551c05519b22a8a5accbad00b201540298b59130225cc17e8cbc96b3014c0868cd9133d106e5ac8bad00b2014c007801b0342106c17e8309135e272e0de89ca96b32eb4672841b88361722592cb2503962d62673c47519b5339602c805700a60bf418489bc8ab3156410f4ce3837a07044e7440d813e026c02c8055081a103a670c05500a62bce55489b302122bca66ec1c5023a29aa66bc59119ae0f1466d858e99b3337466c4cdf92f2041c4b34cdd99aa3372669c05700aa014c4e08ab302122be25f6c05700aa014c5f68977023a291a5f6c05700a604440838964898308240cb842b189211c42604bad97da2eb466a8cd319b2337666d8cdd0ba60f3c2e14cdd878a0f1c2e44cdb80b201541ae83b499b333641e683cb0b9133662e883cf0b7d335e2c883cb0b19335604f809b08ea103a669cbed00a6334c4f9440d876a0d8c2064cd397da015456e810916352eb65f68cd500aa2b7c5d68cd302122c7266acbed175a3354669805502422a8a66acbad17da0444669c05900aa014c4fa8987071e27c25d6c05517da01641d885d68bab17542d581ad0b1d2b2604f809b19a5044e04f809b00aa044c66a8bad0222334c5644bad99aa027c04d8cd317593356089809f01360154087812515be334e631840e8227027c04d805500a6318c20789f513ba044c4c34ccf92e6044c4c94ccb9492332c6678cd192d2042c4ae4ccf80aa014c08b8ccd820225ea665c0551492014c4b98961020a264a524cccb023e042408a8a489997332c52e810f1485332e081811b152d2fb623f8bec9993046c0818ac4998f065c5a545d78bae12242e94cc58b9e12242e44cc3826e053a660c4d9044132f62e481750b61293608481151499277e02985870b9a32f421f8cbb13bd32fe2c780f30b0132f602b805313722d5c0e58b20997707140e08b2e9973169c65bc1ad0b9932d602b8055041a097a5f6c05500a62fb456289d902122c225f6c05500a62fb44c1810b13352fb608f8a9f821e2a7a294c46f0a520e4a14bc355052e2fb45f2429781aa0ef20adc15b052d123e24781b09967084c1444cb182ca14d61d380f889d70acc17c82e6899f05dc263c1f70361114601e8bde888f0af418e42038596119a0ecc051087e01bc223817903b2131c0d841d98406076427584ce8407080c29a8450995f153c2244cad8a9e14c2131c0f904c532ae65580cf01aa1912655c60301a21eba654c42d085e23a2653c35d08f2119a652c2d306f21474290854109c210e422a822299470b4c650c42d0865327e1688432993b05440a7803f0109326e2158433064e3266285854285c30b842244c9787ea0f7a64ac54b0891324e4dc8b5f05f62d82648c42d086a310e6218544991f145c2918394991b046c5604c8b81a2)) (q (ReplayFast.packedGroup 6 0x2c44474473586a60d5465988d68e2f23b40cc8cf50e07035c66d8c5c8c0710d429d85450a9613842268ceb03ae313a1dfc2e102a60efa2fbc0d50be7335c2a145f1890632ba1dfc2c306220efc2f886030be61e8c2fb460385ae0c4406b860309121c0c29d85430a96147c567837918621d62381c2d71941180e06b86030e4a0a6438b87030a8a13846148c7e8e0726ec33bc1970ced0a661098c4f053211dc13d818704b5180e06b82d7085a12343ae8433083e150c1dd8cd68be31cdc39d8acf0a9a14046518726877f1cd43b185f10ebe035c567854d096e1cb416783bf06f20ddc3a783bb06a632c2170c15306220b8430187030f42182430287a3959e15342808cf08f430b5c03d832b0a0e1414280854b137606543478acf0d151c0e30187a70f462b3c2a6850119461e2a301c7a10fb21f543018acf00f61544285870282a7054c54e470585ae10ca381c32b059e1e4a170c3110e061bec16b8703085a1c1417045398a9a14e42204d11833231922dfc01b0b7d343e104821e9a1b32041134b1196222b3a685cc6f13e1342629084b902551c1638287089a0f1f4c22787ce9a0b310c21c4c998656326421c4d0385ae01ec2864d018a82328267fc54d09b6089267ec0d50449186631f848b0c31080e164820299f709a43744cf984d21bc267bc8ed19d6066426e854118ba33d616988948ce3065c3384c2984d219da286c0d70656141c28684b7097e0ddc6148353025a0fa21b4c19905ae0da2567c42f089e1122564c48b0fb1054e5648acf14c6054a679c74909121d02678c5db137518ee31f84890c7533be32f84890ca933b6472848911e133ae39d8807033208241124ce991c212244764ce78e1212243804ce58f4e12243cf4ce18fb212243e64153826e054a564c023004a2b2266dc5430a8a138428f8cd9844a115c1bb4cd78a3e0de21b4c9bb19320caa09dc36902760fa266ac1971891261e1a3898699a721dc5e4886c8b7b123424485bc978f113c5e34ccb82e61882664c0a3053d32f600b82bd197932fe2a68501194132f61c480bf01c90c7623a8bdd17ee0ebc1d8836506ce0c7405180f69977120c1ef4cb9804a005c0754cb7802e0682659c3d5196311d41d74bf182ca031409e44fb89b213ec110845706e50ef65e48bf10779326e23f8992978f0fe41728bc6992f0d5c64b4c0f86ae303c5f88370991b3234245848d12853236442848910f130b66168c75891612344844c2d90b212244304c2390aa122c47d485f922a122c42f4bc58f6a122c3bd4bad90da1224432415f82be1f4c245878096672ccc28cc48b0a312cce599887c96b312243ef4b3389122222592c2091623146c2a645d18ba20de20afc48d09121e22097c15f025d01f605a807c930f0b4464d420581720812018c031130d2c160e38cba8ae302b42b84ae586aa31d2250c0b5094109260c48248856b0cb415a4ad982d207ba054c02f01512b560628cb095a303146114a89841e0a1a044c3d319cd021e04180411511021653180890126021c0428a9d002e0c6a044ca6306320c5c54e80170111298e5318085159f005400b8ac983b6029418b4aaf887e0ba254ec13707d211941464a89802e00fc61d831a94c7024404981db004e0c5a526c34307422e22525c1370629288e109825a93e3035463b49eb87ae12024f4c38308ba12024f1c5010869277e0ca81d31892272629e84c88337008c0cd4249849206da0bfc17f036d2716232825e891f083c14442e985d2123a4ddc2d718b91ad616b82d30d6923be46082d111dd260e01c8bd0862b0d7c1f442b5856a0c7c18a45e9964a07144e245db8bb617a42f681970be117a60c981950c05176e2ed85e9033217724c0c0bd049603da277c303064a00cc056832f0566260427584f509ee13bc28982d907960d2a4c0c303064a00cc05683c1078a0b64616834a8b5330445ef8093002e0bd2263c43f098d15f608a8aa080fb051c03e401b803616a4279805513060bec17f8ad08037006c23f857c88130d5c1b843e587b610220f7c3e50279006e00d81030036041c02981ef0b5115f600d80530b5201542be897b05fe33222bec01b020613cc029801b0b5226ec2be407d83c601f22d4c01b1392032c2d489809393006c08a8980938b070459940a9828e02a403f49818036014c02c8055130204044cc49bb85ee27624c4c3f10845260e02a805312fe0bdc4c1498783c602024b6c10913f505de0bb81ae8ba3148427082268b2b0bfc5d441d986122e8200dc1d90b2a006c2e8496b8332089c4afcc810875174618082fb05fe13cc5e045958036076402c80550b2a0c240888ad48b2b01645e1830509e62efa0ecc01b00b2014c0ec89ef13da0c0c27989e083b3014c0ec81ef93e60bdc27989e683b3014c17e82f909e6279200dc95f0ba225b44c382f70036015c029801d001e25ac4dd401b865e0154029898912fe265c0ac801b138a07bc2ca89eb13c607644e4401b813a006c0ed4989870227d24c3c5d100a611fc4ec4971826e32ca4b6c5d100a6016423f89d48ba3174417d830500b2015456a8109162d17464af801d001e17444b5c38105bd174602c805512d60bfc2e8496b95a20424589495f92be014c02c896d00aa292c0848a6092bf257c17f8055149a298a4afc05300aa25744b48961021a11fc4b7417b82fa) (ReplayFast.packedGroup 6 0x20ca0a9c8e50eb60524416413b9666021e042808702730f5c20f4087810a0c440438bdd06320c6c0518027004a005c16482cb057a14e431b80ff034204e409d84890bfa19c40a98933123e22d437583f905a2331a0a9c42d159e15342808c490866065c16886ba827704e4216860b0bea04ec0a988ef125a34042b441538c0e06644f181530a5e261c2ae413b91ce251c49188b90dda0b941688197168504e609d8929117e17d44a183c30271054e3fc88ad07e603cc555413b891222cc48e893f178e24c209cc9391252252c45f883112860fcc1ac842f041214a2043c08506be0fa409c82c30a7204ec5258cbd062e03e40498087025a0c4419482990aa6054c2fa84890ce1054e1af81530912142c2fe864f065605243ac432b959e0cac39583890e99054e21686070cb6054c31f8661130e18d20a9c199085a054c301465b91ce054c32d455399d2338467786d509121d5c19585528dab1d8c418814980f60522338c7910f9e0e243dc464f8c9e195c1c4862e8bfb23544718389111d0ca6042835f07d2292c65e831701260b0c0438539025a0c4464683290916122431d871f0c3e0cac4264329865219c424685fd10a519c64738947124622e443f865b05ca01ec0b88a2a8c77122c567887a8aa7250c567893e8aa30664338453987a632c2285c82b10320e243fa44db804a005c07244bf80ba04aa25ec28d051207f40ed422589b61404112863b0871052610480cf04d612f40a4432b8aa6154425f850b06550e26235842d089e2b3c172853882a70d7c03d819919320b341688389115a1fe407280f302a6285a301c0cf0c05199e16888b88cbb011416e46498eba064c376463d9a1a3172195c07b0656052431dc2cd01960e22319cc83044d054e1af804700860e22042c0850c66233c3a387b302a60c6c15e82cb0592005c0138319014a24340d181990c6e204c48881bb11421b54168863c83a327240e84633810a054c188831906360294013801705920b2c15e86370376068c3198649091218ec485874510221b4c44f88cd120a066413482d1083e11fc59d463b959e153428084230c75192648788d10e92205445189130dae0b440cc863d835a2c8a31dc9030e82319c3674637842611dc23346338f6a1ebc3cc87b10f1a2b3c1688cbe8c631504633436985a6328c18ecc850a850b860cc81970ccd021621181530632029418d8027002e068c15e8bdd0622021430a861905c22ccc676848905320b5c3ad8945037606645918b4d087e2d0a170c489128102160a9831b0632029401381db002e068c15e808506220c74170848b09120da43188299089a066431982d7169a120c5a5463391c6223c22782d3169918c643d871f109a113c0cc82d716990da62448c8d126224fc14c8357085e11a45678b2510510b86170853b091233846738ce51a0e0b5c4dd8b7b03c2290218ec31b06322f74052802703b6005c0d182bd062217d418e8369053206ec30381990c620b5c5a18b4b168e2d345918417087e251a318c0d519ed0da619481990c62239c16b83691656077c5984631891a214c16b8630863b323414c80d5063918c65a58417168d189616b82d3112518663eb87d10f4a1f6c4c387948c2b25344a488f1129e261c461461384d2087a305c93711be22c44c3893a8c0f1d743988767130e1cea2fec845130e221a170c52d0a960b822fac7d30fb21e9c3ee89870f2d17c628383268abb2f2446d450d85ae1416680851d06e1113624487530e221d5c1ab820908da10b42ae851b0a9e14bc65d8448863b0c444a1893910620ef41ab820912520c741dd8cf918e10ca6392848d0eb90b8656787c7192e1f3a0a9c2e1010a054c22683290e8e233c324890d00f60b6c45080e918060b445044329889a054c17083290c6e192c2f78645033210b4245861b05321834314820905a209ac6824329889a054c17082c3010a0c4419485050332143403d80e9019e06744fe450d8a0a066421688d10916211c14c87fb0412033c1358c830441141621687490e66122c38d82db0e520a64168870b01d20824067826b04422a342f884dc8653243c4658743091601ec42d8299101e0b6c44e80e9195608241358a091416088417b832909b911360a982e1010a0c4437e87990f6617f43da87af00f610b416d878d05a20cac51f8505090632521dfc1d708990b86042831102a60b841df86630cba181c2fa81990916189414c8c030c2a184c31943bf877e035c305850d0332340c478848b10a20a6440288930c2709ac1e68ca48a1b23ac03d850d059e22f2305c0d70e721d843b482d709161c8c14c87150e5e09ac1e68c7f18da0de21dfc7a50fae1c1c03d82d705b603a40688a0885c30b841df860b0c26066416b89bb0a86151428f84e101aa3362309c60b05c2054c30c865f0916188414c86130c6208241678cab079a09ac31ccc6f06f1186630582e1077e0c4406b807b0a1a0b3c30c848b107e0a6431c81930d7918e645d875f0fed189e25b89f08c330b841df860b062201ec28682cf117d182e1df82e102a60b0c381863d0c7e10b40cc86190c760a64313860b05a608242368c5d0a76124c1a98355196618e2381c2e1077e0c4406b87170e6a066438182d3091620d414c87ef11221d7e1048cff159d1cd6161831119d2122c42782991006082423687351952))) (q (q (ReplayFast.packedGroup 6 0x664104826b043e13742a0875f18b91136104826b0ab20f8e236847312450b2e0d1830f05321d140b783e30eb6241c47287d1105a0b2c49a819906ae0b5c10480d5043e31b41bb43e3861e1d140b781a305320b6c1c4878b07c60d5c2268507100111361898527033211343ae45078412223c135832a87c723243a0880d033209ac1048c430a650e2632c88fc864f1e7c1898662863703cc04341a3861e0e2406d830f0712063c244829909fa0c6c2a783270ed220cc4978199041209ac1f9835903450c9e2448327100e207c3fc83130af50c9e216848904120f8c193840384d61862193c209085a1224189834705a2100c19387470a0d1866104873b0eca236a1f1c489112a0f8c45645f1833219da2a7c8df104e24f43aa820904d6066410f84dd0a82317416888b086371f7c18d87ca89fb0c3c0c7816e8713122418782990e8a153c30c84fd0be21c1c4038389106517c62448cf3122a23444518199085a0c4c1a382d113c617c227ec8270eaa240427e88b08c3312243da86190f95153e187874502dd0f8e189840286bf082413583c2861f0c3c646432b81aa0f34638430f861e0f8c195835f1666139c0af85510e2e196c5998c2d05b6149e1ab82d70626317429d852d07be0fc404285268a6726ec299452785ae0c4c0ce8b4486570f8c187832b1666196c273840702be0c4c042819d0a9e122c3ae86490a4e1bb22a7c86510fe0b841fc8b528a63320462e452784022cd228cc2d70a610f8e187820f0a4e122c1f1835f17e625246168767079a22e21f1c5270a32083c2a780e1046a06443a88137025a149c245830f11ce248c49b831306b20f8c29785010cce31722a7c5270a32149c245820f061e0cac4918c2d07821d9a043c08707c114c6169888e8a4f083c187887d109a149c1af8bf310de21641df83cd1079149e187884d10fa21942938751025a04dc437835906262f34298887f0a9e18ea293c30f10ca213443e885906aa0b5c1e08504861f1224246830f065621dc4298b330e4a0c4c293878903321c0c38bcbfb04ca1c5a381c489091a1c943c4819910ee2eb420383f3010a19c60ce8b528a4f21dc5f985268af70d1c1688bc9184e0c9a201c47306b21cd2187c32b185a1234187848d085a0f2c2bd8357080515ee381884a880b212c431867105ae0d5418ec31d1375100e246857b0a1a20d20c7c20f01c209f4118416f853204dc04a847518be0d8c2018405182a063c10d816e86570d7c195478b885a1e7c3d687d30ee61e4416b835708da0f3422c8207077d14ce62e82d11135022e045853307f91d9e49b88e7077e242209ac02302691d961ac8473033215623afc8dd05a222ba3acc1990412124c29d8c648ea303840a7435f98be0d8c09b8475031e086c109820f0806101460a816f81ee05ba06dc29901b5025609b809508ca12f41af85088e8f1d440cc89e28a370824239851a81b711d41ae83d304c60e1402282dd01b60aec09d8c19076905be23a82c3062e0ed400b83d302dd1d1613e82ae8e87315407d8023043612f239acbef17910c6e3e087a706b20c4c2fe831a8cef19dc384472f83320b4462e4527841e214c43688890e5e0c4c1ac83f301c2334c118852f04f2149c5f287ec8e071c0c41d472f90a621dc444886107960efa38bc3d304c630cc16680cb0c7911ae235846d0edd112e03c8150863309cc18c43eb885a112a195c09508ca0d7c1f5418f831e12f204ac137185e0fb404a832a87d704dc1468be10e2e0fac5eb809504f2142a268c4d10a891cae0cc8c908e5306b44ef472389b212d238fc1ad08851c5e28484bc810f021c1ca4715995a1122383c20904d631ca36ac2d30f1513f61e482d301aa09ac36a430f8c4a0f2c42188510d620d1c02e8c3d09fa0c3a381c34705a219c435483cf087201742a184ff061d0efe18982d70812303c28e812d0a9e0efc146457b87920da2219c57b086610ac3b246d583321742338c71d032a1aa232cc65911b9198e3e987730f7203cc1fc8ada8beb083c13e85f48cb7213424588e68cb320843e188af04d60f3441087c3115e082406a82cf0c71193e0a781510c7f00fc075438987121fe230cc48919ca1f7c1c4879686371f043bb831b17c9185606a8638877b0c4c1de461386aa323a305c3cf078a225a303c3cd07822292207c093081d0fae1f58a6302a1180e06480fa8bfb021c5e445f597c208ba2cec317002e05ba2b4c8170e961b642aec2090326184a2a9c3f1016514e61ac83f317c914a6285808f1939142e1468c470511142600a802302dd0f0e06a8d0a86830d0418b438986ae0c4c1e482cf068e0dc419385090a3905be075814e812b02540b7432b8682103a194c01b0b390a5e1fb829686370c6c3e583f30f810c6e1fb83f50f6d04d609a84bc863309ac13a869086230c4c56d42cb84d620b2145c27f0901098e1ae83d3070505be050816f0515061e23b8213050e0a240c38133026a098a164c94d05ae23c20d1cbe5043e13642924149833a2aaa09dc35d0a71021e293852e810b108c04383110c3204ec18d82c9002e009c5ee8087010a0c440d18149091218520a4c9350eb625044a48539033224844a288b707f20b945a8413b810a04e4042835f07d204b4525808702760a640a4815396b21f420a4c1490cb21224331414982a633b424487690292) (ReplayFast.packedGroup 6 0xdbe15982f906de0b62282c109155102c61208b9280bf02c402f43f78bae01f405983f70b46141400d82750b2d141e03e80b308ea16ec1fb85b48a0311d403e85010b3e02cc1fb85a28a0311d403e8501003602cc282c5c307ee173a280c47500fa02cc23b850104d2163c1fb85968a0316ac1fb85ae88b7015c02a846308b6097a248c0ed08890816248805e80fb164403e801b0b9101f603e8cb504ea168203ec2710b5900be017807c815707b41024031815600c227ec1c119b903d607a84d1876a09841d942a385462e0c1548b0e896f2104227884289070fc4210446b808a03aa233ca49132633344b4445980ba0c2a22bcb771652078c5194403971a2e6c2438b9c80ef01dc201444d889a2de451c81e1166d113622681dd03c628d2226ca2f03be2cb2224cb3f147a078c5c0443982ca03e2219c20103a910260198570880b083c1184403857a00a2200c40114ca25bc0848a4e88030fb42be898487db0404081899c87c7097c12d816b01f10f864ed8b81038a2d9a1e4c1ff036909861a182ee826304c40a7425984c209621dfc4890d750a9e15389a9160a2c821dec25f07530324233434f81b200a2188c3a9073e119a153c2a706210cae00d8586854f072c0de89b8854b2e4c5c082a716150a8e15182a516010c9e139868e863b0f2c305431b87ee0fd436c431196ae2c144e340c3863219e4137867a818303040618466861f0d1c16783c917810b2e18783cd05950c3e42a83c7106d0b2e1e088388593109c042429b876a30641d742838036166a043c085084e021c112c3d70109081e048808f053d063e15d82f0812b03cc5634087810e0214099820f0436063c04a82250506081c2b78625081214742a08432840f0254112820f06220a0c1ab8213040e1434282831905a61cac393428390be084c103831919221cac0cb866a812b083c10d8095031f193c14182ac812b083c04a87870fbd0256112820f0426081c216818f06220d5c04a846b08b20b5c36a40958f4e1f043bb82d701290896107821b08ca021409b8c2f07da10042ce418f841e2f120c3c48b0e6104d606a8ca4810f021c042813387aa109a096cc09069d021e0428087053204cc0968137026a067416d818f030e0d5c11286250812145c296898907c108961ab842d077e089414d86c30f36222c3fe826904120caa14dc35707f20b2a112c7a70806201a0c3c29b044a1b2c462873d0f5220240c38896844b0d6416483f906b208941f0852f0a020c3c62e86fd032a1a02164c7490f6a20542398326844b0d6411283f907c214bc187879905a21e32112c8a305a223420c7c18f044a0b2437288250f9209a40cb8b3b08fe2d22164c2c90e96234c3db8199137632042b442c9844a0d54282418f918e23fc39f87ab10161b3444c818783320824134818e826b1d140434133897a17d4284408787c604b409b8087026615bc42f8135063a0d5c1fc83e10a5e12dc20482d70916214209ac2c90ed21f7c20481990a3a14842a084e10872115467e4133810e0f8c09b8133025a04d407c82db030e15bc14d86250812145c296831b125e0c76245886a86370d641f083f9111220cc079826f158211fc569429b86362452043c3e3026e021c188829b18460efc22488da85370f8c096835905360fe418e83bf07c214bc25b840905a60da62458834863b0fe41ac83e10a5e122c280871b1a221dea188c311077a246a188c36911be1d5448087cb05ae0d540cc831c810f0f8c09b8133025a04d407c818706220da40438405077e11262458848880b122c42a408787f20d6404383bf0595021e1fc848b06b2021c3f143bd8916218a1b4c369091610121b4c48b10ad0c461f1813708920a6c47d83bf11b50a6e1f1812d06b20c441df8368830f11dc0c3829b04f208bc630825e86d30d641b4889486231d244688311077a2f32224c8df12361d5448082d706aa0dc428e85411376065437343e397c212f4294850904f208ba1dec52f0a0231920f2c4d103c90e262818510863723e418d8812864f10b43ac431b87f20d640434311832a1b5a187c42d0a02146c38587fb0e5e1fc2165c3e10a5e12dc20482d3010e1fba0c7c2d1031d089616b82d31119068e00d85b0831f14c410f416f88e60fcc1ac855f0a4a2f920a4c04705ba036e013819e812b11cc22c408788e60c6a042c30f010a036c187874502920a6467080871052240c1048cfb02de22cc1c483570655021e18787450292338414c84891062243c383816f127102160a4830f0532021c0c784fd0e86101c04a8941105224744a18931010a03cc1fc831111c1025624489291062253449c80f307e6021456d831311d9021e0a4830f0532068c4a08829123a250c48183e306aa238404387cd012a24c418983f907be189c297408786aa05241878299105217d4096813701e60f0449883f9010d068e0a4830f053212244948831121e23b40d18ce1012a1c1c49c41a3929a083c13e85f5046204dc06583bd1271052618782cb01b60c3c165818f03460a6427e8743080e08943ad89210fa220b449a8949033203cc1fc8148844b0b2c27e8407061e0a643a1818f034610b40428507064e11341a9845706b21d3449188d503320c4c112854d0892120c338444d889a2004388882f10320c4c0cc83f90ce1113621685510899141e3a988210f86)) (q (ReplayFast.packedGroup 6 0x1e42f78aa503c62ad20fdc07903be115a0fcc27704e21f820f8c0150046039a0f3c6c103ca0b3c35e41e58d6a1b020ddc5e101a2033c3d8413d817e04f20d9c03f010506be067826b024e1c8c63f418b858e0bc20bcc1970c65048e0cb8123044d056e0ad81791322070457a4179839606f44c7415b95de26340e28aec82af008c009819e824b079421a4123990210da05cc0b90c86033c3d540b981a203542ff4067814206d2031c611060a27ba02fc1230249013e10483c2801702dc60e4003800627dc03182548007056c507800b0172282c02f89ff1406018c4a883a7075a28445098309082a000c289804e8017018c4a8800b18b20cdc50a400b8172282c005806701f20eb45098331141d02e6507805f13fe018c4a88a030172285205ac0470ad60eda02fc06312a2002c033805e8157062c0da4063942a280c4fd80b513ee055c2ad8a0b141e02ac4ff862500c5055e0ab806f058628320abc0b513ee055c509862f18a628420abca0f0c820ccc05a89f7009a280c31589fb02b212cc29b84190aae055c50682ed0c8e2f720abc62d141d02d6507815b13f602d40ae8a13075a282c0ab85091419056e005864e816b280c05a8a0b018b30445ef80930be902d6313832f00a218ac320800b00ce0bdc159803b01f227f41c682e7016a13dc50284ad0392162205ac9fb0016019c07c80f7034a0e3411c8a0705ce13e4274815a80c7282c4fd80ab13fe163c21f89fd099e130c2698062815730445ef8091002a06d2031c0ab05520cea02fc9fb0482047c50282510c51000e0f4800b00ce127c261800318b208e407b404f816a0d42005c01300162f7c4a8400b80161812001c1c500be000c0d7400b942a280c06281e7001627fc0ff81fb018e0a3a005c1e70122004c00581c50c4a25440318a0a801702d40bc8a13067a186402780c513f201ac0dd84ad09ee12c4600806703e2282c21f84c70366002c11c82eb071a03f20f8c1e7014a0094177417983e2013c05a861903ce03144fc806b0376009425884d5180205e450384a113f505e605281fd140205e426381f914151866062861883f30eb417a41f18666283a0f3c0c5018e0a3401181da8377195c0f380230376195c50a81f9140e07c44fd465793fe07a4501464f80ce03e2324c15d1815017e0e2805e8c8f0e341ed83fc8c8302dc4fd463b85ee3032317c10d13f5181631489fa816b02d44fd406780ce18144a84629821227da302c605142204844fd460593f6047c19dc47f14090cde19d833d066e282c509859f1419156e0868a108753031c1d4425592da2542120c10901ee27da0f8c24d04aa09044fb406d80da07c425643b788be315a0abc629016e0144196806f140618ac1db8513095a05740ac8157142627dc4fc80c50c0a159c50844ab82da03e21dbc32d016e0144037862b0956284c0ae83b6895713dc15b838d095605640ab89f7087227e2255c62b00a201bc19680b70956140c254850f09ee156c05b832d142214c4316c45118b5156e6298a0b0c5a104c2288c111412023c04982f7056a0adc1ed855a8c5b0cb428784511412316c17b834a8c5707b450a462985ee189e2288a088c4b06f44fe8a0f0b1f02e401d8950817302e40fb81c505fe163a284c15902ae27dc4fc81550a1118664fc815713f5184630889e705fe2f02308c2f705f627ca305c04301cd05160a28a52824b04944ce8b0b021e2a82092cccf0222049454b4609822204740908a428bdf17bc0f081dd143517be50b81df154d17b630485ef01aa17b2304c0cf01a21bf2189c35906250a9615182a48bab175408f810f15351816197841d05fa0d422fac01705dd059e1468167050d178632380d50c09175e06a80d10c11174e2e9817502e617822e9c6ab02e2179a2e4c48d09121aca2ddc5bb0c820f3431545bb878e0f0431444678cf60b8435641178f2e122c3bc41059492119c08b8961020a25ca1efc3df108a123445c43df8916122441e41a18022007c0d0431386261c541ef45af83c2077c53545ad9606042455f457d8ba615f22d1c5a30b5a255c0ee895a8b5b077c0f089a68b57065c4d5407580ea01cc61f45a392b226940f189c284472554111456d8d0e1f340ca87008aa3011c2b682de86df15443ab81930dd1087e22a821e806b00d41b745a188e21c7a2cfc3a105d9159600a85648b3b0844117459b98fa0f4402283828af7011407241458b3615ec0a28ae08b37051c2bd459183fe06ea2c7c33b155d05062c78145028228a22c7ca21028e2b8a2beca0b14c2050c52b457b944e050450f45718ae21dd40c987128ae3065c0ca86f4824715c4091810d0216276a091c57112f6048c4c245718242047c0848ac68adf15bc0908109157915be2b889788a0b15bc09085048ae304344e7456f936604344ba456980420b722afc10d12b915661ed813c8a9b004c2a6454f82da03f208bc117149233422a6c02505b90906080810b140908f611e8b6104822e3a11ec23f047a2db21fac6350c5e0fd4316450d8c22179c0d6865680c302f403080f6819314340dc80c9014203da21cc0c5087100e601c80ea8a670d741d9453185fa305a1a0c2bd068114be05e80fa8a5b05ac07e452981aa3302293cd0906f1146e25c8520869b02e41a6450d831606da275c32f071e13aa15bc335056e0b9a284c0c515b1) (ReplayFast.packedGroup 6 0x59a285cad10a16154e0b582888a970a1c0b3829e820701e408185a28a632c5458d83051339039e07381ce8a5b02946644519885611040768434866f0cdc28c811f021625f228cca99021e2652284cad117fe0a22283c2c70769141602e86c48a03146444d44c189820eca0a0c57d0b020bec0a080030a02050c52a450194be0bec53044f392c606f44b244c18146301224ecadd093a26120ecc1d909810ace15989b8893f00ec24f44c996e62dc417b8b7489832e8c2ca89da85672d8417f8b648137026c159449f80ca30e21f0c591055908fe11f8ce31366071459b423f96b6142459341cf808a0b7a0e3c3e1039e070c0e389ce839f27040e78b5a8163127c11f80b1158d08fe11f823b1599127e6258b6e81b7036c16f40e7804a005c073449b970a07145b882fb16e5114e0e781cd038e2c7a1c3c10b047e263a0ecc1d913b20bf44ea41d98602076211bc065007608da11ac23508ca0e1a217c05d0251103e34b80f30d950fde06883f385a617cc6514231845e08c40218bd087e313240ea43eb993626721dfc1930d350dde2298376877b10bc22785a080b30b4402c43b9832e343a1dbc03700ca0552170c2e108ce065437b439581a217ca1b9c17106e504c607d813101f90e0e1ca8171199621e2162c2c507050ea605b83a8875b09ac5f540ef809a03ba128c47504a1002e0ae800a87530cbc29843958c4205d432a437382ea18021acc0fb0a5e0d841c24211845e08c40ab860a824b0844092435381ae18e21a7c48b11590cae1df86be865302f425543178182039a07ac47901e9067e0138017033d0b66047840e856710e42474109958a04244ec42ab817a097a110c3bd07c5086e1e8849e84170b0c1d84205858e0bba0e0c55d0d7906be0b983c5035d06ae29d854b07d505ee0bd867c81c30384202417b833219a2020c04105b904960f88234816b01ec092400f801e0eb2059c00f076d027e00780b480ef003c03b4029801e00a204dc24f0a5902260658bf880fb086c10780e480b30b5c41b4057801e037c1a74055817a03e2029c3a901f1013e15982d880932bc45a08419167900b64c989dd0832276200ec9bf136206f44e6401b94de259c0e08a6a803308b4200400f801e0994157809a801f006c027800f190e3312007c01d0b7e006c2e183550ae6013c04d805900ae015402980490782003c65a85a701e611cc5568ac312f6126c0658c77055627d428b8a9705222b04271852302f602bc159802d048a0e54105833902ba08140d58c06801f006400780eb0935013e00e801b013609ec13e807d0b8616fc2d3804f065101f602a847500b2007403e83d5076a0d4c007809b003209f4075827b003616fc2d383290656082406a822109be147c1b985cd035a2fb203ec09b04fa09ec00d805900aa01f405983f70a020fc41dc85bf0b4e0ca41b187070b89007600d809b003a0f5c5fb85a70b9a027c19585cb09820ca413e84f313d1007604485c300fa02cc1f9801c813f022400d85c306b200762e2809f003a13cc18b8c4518560f5c2a941a387822f8a04dc09b08fe068a20dc977037a25d2141c15b0ade04840868505037a25da0d1c41b013609940d1805500a60a0c100856f13222a540888b0088b725cc08389608837026c132832a86af1504382409d8baa274a04dc05700aa026c1ab845b0c6d026e0d1809d01360a7c20d85570526141a2abc55704de006a2abc0570b9a31342c345078b9e165c136801a8837169c00d81a304de106a27cc1c3134d08f62ea897f0216265a0d1c4f9013a026c02c805700aa068c2d88507190e16d42ab8477053e16e42d282e5047a2b2c11d8ab08aaf13e42838c870b6a16c402c8053003a003c24083d70b660b7c2db85b90b06017416982e513c1141e0d184f900b2015c02a850701660fc42c182710b4a32d41ab83b907ed14260e589c089f309940d1436f86de15b20eec1dd14590206196832106963024040441f87aa107a21bc437170e30820b0c06b02c112862508bd289d30f0c3478195032e1c2226cc5af0005135656281011611134e01b8154824b08040ca8124897f0f3c25f44cf85760982263c0110ad112c62eb864b019e1ed2250c26112a5127e1ae838288b311643c182750d59116613b82730d110d36199834c866b0cd42c64437865e18ea1f6c35d0b350ef610b83bc878708742f843af820e0fb21d6c04317e90dc602082bd857a0b721abc45d1389018e031861106020bf417c89e480c7018c1ab8307060627b21abcbbd06122782031c063177d0cee0ff81b884a30f4c1288bfa82a711cc172842b035a1112078c33b02a503be07880ef180d0cf61e68a8a8677108c19d8c8708ea0f5419e82510f650cf619d87950fb61f5c1ff87c906ae0b4c215833d079a0dc219ecc690a390cee3ca87d70f7e1e943ed82e508560b4464f854309fe1a341e3845880c7018c5e143378b5a274212cc25901ed0c7618e860711360f1c47a41fd870207f203cc0790bde286214dc3b5017a0a6a0d7c0f3035d0bae12e825f03fe02aa160caf7155a04244dc428f85ba11f422f425588561c120c3c1870e3109461ae8c330706011416e802505820aec1d783b502da03dc4c08ca683a713240e9421f833214f426c821f086909061d1854e83cf033c06a861a83cb07940f386c683fb011465c82de80f3)))) (q (q (q (ReplayFast.packedGroup 6 0x657b806916ca2da4198803d012201bc1c68159001600045ab82ed16c602040f181df164230945aa4159807a2d94053850f06960c841768b6280df2da40ae806916ca0cc401e80a702b212a4045850f07b60d2c190806e82b300f42e085c7074e109201ecb65012600f45b3830305fa2d7c2058b60825b29c405f8b6280df2f745b1403d83de024c5b5806f16d204b45af8b89074e2ab4026816305822d9419980a701762d5c51881ed00d2125401e412d80de2da45b28333014e0c144dc80bb16ae28c457b832500621064096406f96ca0ccc0f780a70126023c526859f07422d7c5b182f5060a01bc18f8025137202ec29a8af716ae28c4556803103da01340ac849483df2d941598b6105ee11445af403d807a00c419082bd16c500c6018803b164102fe09f814315ce02fc0f7428380aa2ab2139c2c1022a0e8c1948a7084d704845b3425b95ee26e41608115180a29c20e8c1d118cd08d62f180cf0d0108ce28f8376845b2dd45c581c513e508a61c0846a839308e4079847f044a072407e852f13de2c6408a8a8e844b16a40c782f1004a03ec24e41c988fe2b5a081c1030392156a0f4c0151835075e008827504d61a4a070cbf300ea03820d5c1ab0f1e1d141a788388357229c45688a9085622ac22786b9032e10d40d5853b03ae151c1de87f3189e122c41c4177891622fa0a8c1e9037a05da01cc15502a202fc01c417586de05d4110c2e108ce1e0c0c98720842f0ed41d8836317b108466088bdf011e004c07b41f7874e03ea0dfc1bf054d07c61e882dc82f709740bd41a193ae27741ee898a82af055c1c482b4813f131c2a68565013d055e196831f0a9103f607d80fd0026304a0a4c11d09fa044452341378802182409b83af023225ca09bc6090abe2582073c0e715722aec50d84ef156d039e08680e682370f041e286ce81cf2bfc5128afb09de2bf2071c283047d036624686b28167180c1c2409b9796152c0ff8a8880eb01d4071822d013602cc0a48225071502ce071809b045a08a423e814f02ae067c09b836b0861026e23f80e3045202cc071822d0716038c04d822d00760362059c54d0aca11f405940e381ce038c032845108fe08d2071c47f01ce046c61c822b01c60a3c06e40e781ce0b6c1db811b08fe083c06e40e781ce30e20c8c33f0849039e23f811b01ce019411580dc823711fc08d4141917e0b5c44a411b8e8a109c1ef40d98e8a0362077c6a309161afa06fc0df0d590376031847d0315036620082cb0c1216ec0b8845a8133121c19b4097842e2fa2046c45d0441019e5b0833916d100865438a8305ee2a12008c067004200441328745190e3232033c02104ca015e106847700ce2fe406e80d9183d008614c801108b1007e23b89ea8023015c03a802100ae06840468011179e025c00f81b5037d008602b808d00222f3c04c8071004201cc132857f04e616145fb80ef190e31ac1eb857901d2162c17a82df028103be02b85930912166202bc47704ca015c643848107ae019c08d805704ca11dc24083d7030a08cc0f882d30776321c1558c890a8613fc13b827500ba03bc10882e50615061613282ae8237099423b8057190e12041eb806707760abc12d8191030a0b4c089854309fe147c0fb835505ca0dd408d830a83e309dc0f8425d832e065437c423384ea08ca12dc25b0d0106160c286ae84b709cc352423d8bee044a119c2770ef507de0fb8682842309dc3be41f784e61a9a0d4c1a904ea09dc3c441a9864e1aca0c8c6a304e619f20c2c2730d1503be13a878481bf1a9416986a2811303c40cb823c80cf083404480670466055c06cc3e317fa318412e80a101f102261068c1f17f2037c06c84af07c5015e0c8829908ee099412d8481011203bc0c2827707b20eec41e885910f6015c1698c49072a187a0c2c08904ca09dc5fd883d10f6219443f846f0a32113c43e40ef84b60994077820d08ee12041ec821100af083423b8c1f17f2067c06f8057095e0614188825e81df0a6424683df0532064412d808904ca2fec23b84810776122402e85bd0786221c436853b0a8610ac23782e50a46151c27f851906160c3422282d506920d1420b81f7035203ba044c26508ee12041dd85c90d761bac2158c490a76150c2a3851f06f21b3c169808886f31bac106847717f61b6c23782e5088a069c1f180dd02ae08ca044c08906f1096e14c825b04ea057a12dc5c904b50aae13b82750ded096e12d827704ea1e0212dc68704e61aaa0f8c2750ef106461328191183e0a64229406783e2019c1e482ab07c5019e12e825b00ce0152229c2e1091a0dba11ec0f1033219d20e4c00309b2078c53f41bf837e07220e6c2650479072622984f9134506fe0e481bf039a26da129c39f04a513b624484b088cb014c5f380f8844311842328220892314f46244471879a10321fccbfd04bd0fb616982d1108d006600c805e87a3009c65b43c3910e1acc6338724877313b42aa431387f20c4a1ccc42b08e10e4e13483b8816f02dc32440b9827e02e216bc2d705a2228a1adc3c30f2d02b60cc8672810302b404040ef85ca0e4c1cc835b01dd03d62f48491135d039663e83ed06ba0f4426d80f501c912462f489cb137906ae0d58c6488632f54218447188e206b42488c668ad306dc0bf859c8a330b9428c455b89b229a22abc0a103b6) (ReplayFast.packedGroup 6 0x5965e58249050d04fe0b082af04ca2fdc09f870d0326089c26e8631103504fe157816104ca08240d5805d035a04fc111416183560abc13e87bd17ee20740b088d882c71144032838a82c301b4492413d827a08fa09fc197027d057e53c800314ea10dc53940c1817a1284060415d81e60b941e3822515ae14bc547415986de122401f41139902044a0a5c489123d052624480728287122c434413f83261d3a09ec01b029204f4083841a8037006c27981cb038a299a09ec14919bd03ee0d680fa82770d7414d40e781ce2c0455e8101150104ce298899b060e2c4a04ec1cd013904c602e86e2825f11440328c34825b11d4115812788be1972087c42b0726065c64140fb840206540e840ef8ad20002076c48b096103ae06b8197044e048c11984de81b708d406880d50bb9030e26d865c817f11741ae8075090102ee33d868b04f60b940e48678816f00440fc405b818e016a058c3650a0d02be1e683f68153043c1c340a7808e036a019c0a9035602c4349847301e6029c33e820903ae1afc05b86b701aa0d544f883c10a5200cc28b84b509ca14941fd8493024e04a41228247072e02bc14a843d05d102de03f832a81630a6407740a982660caa053c74501dd022e24587e08103020400887f7014e022c3c940a7810200443fb87450d7a09b441f408b84d21af2040c72d02ee20fc3a2879305321fdc0e08177107e22fc3a2879309ae138c14c87f7041211b445d86bd035a090c14882ac80ff0f5c213407d8676263c4e08119021a259425d897680e71f3c3e687d302be01cc14c877280e703c4380868700e3319c07683bc80df065c100821f07e101b6168819712be0e4a035c197092101a60f385fa80cf17f429c4061822a2a1202dc24b01f5014639c844f0e6d013e2b886790cca066434f404b84420116245803f89d21bc43b181930fb100f62978130807300443f182770d2d00d600887ed04ee1a82019c61313e100c61ac8a1c80570344067876c803300dc01c400f84ca0064007802b17062d6c11d8031054a1a42018c02b001e099420281c700c22c040858abc805709942028019001e0a8c01581c70386018457c810b156500ae13284050032123c0078691016205946318bda80330994103802917ae10140218bcf17fe0062014c319018609c413b876a801f099401482070b2207fc14f8015179e003a014c1b717960624143400f82d6017a004c74118ea216400482991019002648186cf00121eb40ca855d09ba15046248904801331d43a288588003000457b4007817a08a2002c4b50255000600289b900023042002c05b022a04841608a7116ce02f400283a701f2028c1794005800a016c16080090aa6002402d812116ce001c002811514e20b0405e825b01f211e41cf800f146200fc014813b0c7d00a62b1822e801f02f407c8ae70286112c02d800f005208c45b483810436324c1fa4029827603a2007c315046203a2004c05b02422d9c0038067000a2da40ae811514e20b0405e80af009600040b2843904b20e340078a3100d2002409f817317e20a141ed8b55011607cc5b5400f829606ca004c439073e0e345688b61017a00ac0078b63005208a40048b5f056e0c8c551402988f208bc0218562801f10e41cf8ad108f201cc05e8203001e08bc21c838d017a08a40048b5f181a13d4251840916c900161098004801302f41148b5f060a2d92002c0051462016c0908b67000e2da40ae811514e20b0405e80af17fe14bc0fb838d16c2019c0048029192500260048b5f005301141c0820f01d500265ae8069009600c4606400580b604845b3800716d2057408a8a71058202f4057804b007e00140b5816515ce084c29781f700fa019c5b0838d00d62d7401f8071027e00240c6802905620acc173803189ee12b40f58b5680132d845aa812f00da002427b82b305cd0016109825a80032bdc00089b9006209aa000c03116ce000401e8b65014e023c05d8a3115ee10740028b5f064a00cc09f8147028629c457380bf027a2d8c1ed832d07720ad2019c0bb14622d940028b5f064a2d5c01e8409094e14541a68b6a800b00145b080930815001605d8a3100622d9c0008b6500662d7c002832106822d8a002cb65065e2bdc05d8a3100622d9c000803d011e0ea4289851109ee140c25180a914e200d400282e7071a0e3c1414035817628c457b80a914e2029c047807f00de04fc0a183db027a2b9a019caf7017628c401e8b65014e0c9401983a90a26144427b84f1094613ac027803500fe2ab41b68a71027e260a018c0511462020405b8b5f16ca0c945ab803d16d60d3428884a3006102de2288081800e0002037c0a7011e02a403f83350259014600080bb000f2bdc13989b88003001c000400b874a0812003cb6516d2106457b400196d200045b0800714622dac0058b56809b0f6c223400b80d201445b2803d03da02dc57b400780022d845b48b65066200f4053835115ee02ec0288b65066200f405385130a1e13dc026800b02c2001c1608ae705ce0e3421c4001800201365ab81ed16d500065b28b690662000451880bb009a26e40258af716ca0cc4053850f02c204841608ae715aa2d9a026c03d16ca029c1a8400196ca2da4198803d014e024c0348001155a01340b184a90966143c29b834b064a0c845af8b6317ba0f6c1fe838d1711)) (q (ReplayFast.packedGroup 6 0x230c019842d043a0d6c05a8c6500de18d42a2808709c20474113405980b203641b4405981b20874019819d02f6003c1ef848b1086016431e80cf0c2e021c1db811d096e26d202cc0d9108610b4166805904a20f5c0d58c45096e0c4c41d40d9800611fc15740538746014a027c457009e077451b40d3891a00e2066c0d90dd902de24586d6814f0a74144409b925a050c496892b02961d143de800307760f5c47b81ab01aa0fcc4924039985a00e400786a48073216c38d80390ef6066442e86a5033a319c2a2883709c2089c0f3805d05b60edc1f689ac80731c6c42d885d0d4a003c633853b0a8e20dc00687e3035a054c1cc89df10aa0b8c180820f01360f5416d849a801b09e4006400b80160bd2007c2710052003c3a280b6801f00a43a280cd0022099464380d317ae003c05383d701b9003e13280e3080a083c00885090e8a033464380d304ee0f1c00783d700721fac169809c81c7099411b40dd878e003a066c029019a1d1401a40cd830a122406640d3802209dc3f240cd802209dc3f440c38912019a060c48b00cd02ee033848909cd02ce0b9817110dd02b6328848d0c39020e1e6861480f700a409a40798a823352033c8b10dce0174033875480d706b4035819703a5019e49c86e7127606546338545099a019c413801103aa080414c887680cf09c4394405b81aa13ea02bc39f0c05013e22b81fb03c22cba006c05708ee314460f804f041a003412983f8809f307c5fc804308ee11842b14047841e026a014c265055e0044014401b803614c418181328037006c4cb403180e60dcc0b985fa803714c41848132801b0c4461b4003855e09f400d8427008e00345fb838d009e03f40ce800301e605645544003855e013c13e819d0036109c023800d17ee0e3407e80030ae216a4554806518222d3c16c83910061013e02382db055e09f40ce82af00360e342138047063a000c13e804f01ba092411f404f871a0c74040825d169205042448500808f0b2402782af04fa016c02381f080b70abc13e804f0a7e0e2a027c04f0716019400d838d17ee14bc00180e3055e09f40f48bf707c1013e5fb845100360e340278359026d013e157827d018500c65488adf02022c72006c3c1078a0022001c01b015a003400182af00360e3413e8bf7009e02cc0188679019e01e2018cbf700360e34001800d009e02cc0798a4f154204dc0a380370061013e16482af00360e3413e8bf70542032c29781e9098a013c0798aa9010600ca027c2af04fa2fdc164801b071a14bc0f484c5009e0194579400d85920abc00d838d04fa2fdc2ef80f3001a14bc0f484c50bb62aa2006c2af059209f42ee8bf70bbe082400d80031882179402d80d3019a003421385e6801b03cc23985770aea0e34132853902de019c29582b90932091412381f502fa003460081b1087a0724019405b8bbe03cc1c68359149d000e16482af003609f45fb800300b6177c2ee85e70bc60a5c2f5405b8006006c157811b04fa0b2406d80e917ee016c03d8c790d3901ee0d7835f0011016e63c807280070abc13e82c900360e345fb80bb01ce000c33c85dd09062b92001cbf7055e09f400d838d059202ec07380db01d209944f8851709c6000c2ef80f304120914527829100b5000e00d8bf7055e09f41c682c90176039c4f8852109c2036c074826518fe1a5406080f7000601ec33240f7806e04da073c0db01d2103c52780c78a9e108205dc01b015b0f1c0194083871a057405d80ad0ddd016e62a805b051101e60ce8a4f14da03cc027401b80360abc13e80790d062fdc34c820904ca1b7c336872b0db901e600d80790592020c157827d04ca2fdc12880db0d2e1b440f286d3022631fa041c2af04fa0db406a80e900660b6c0f2833c80fb0b3c2384079855e006c13e867f084e01cc12880330d020b6c187401b859201f400d82af04fa067403c402b8056183406a85f880f301e401b8083047e04640ad407988ea030403c8083055a0a0405880c71822024c1778427042d031e065813c81830abc09f8bf715a2008c06384bc80f3020c157827d00f204fc065801317be08fc06085ed023a168a060c367070901e60658475055e09f406085ed089a041c03c40c186ba30d41da84cf0765020e06582af04fa2fdc5e581b702fe06e400a8023012202845ef808301ee31ec08185ec80370abc5fb801b1796092419d8286803701f416480c102222fdc157827d08ea04ec073819d0035039e228803718222f7c01d808f002603dc07381bd14b229b40868a44822301f423a82c9055e09f45fb8157018a04420abc4db01d20bbc130835d0981044609b82af022204fe0d282ac822309f40cd801a818301f423a82c9055e09f40888157057604fc060857a827f114409f4157855e114423a827d17ee057a088c07d08ea0b24157827d17ee04440ab815f827e04ee09d80e882af00dc032803b14de000c0af81e314cd044606282c302c20bbc13080a3022203a46028532822329cc4b28a7b14f229dc53e8111082a291c0ab8ad107ba29420b0c4db027f259453d812114b501f60d5816105920abc13e8bf700ba04fc0b581ad00fa114460885a901fa02440dc84c90232041c549407d855e2fdc03e8165138204644c7416b8ede033c307413f827e0abc0d5805d17ee058413e876f035a099437f89df0f75) (ReplayFast.packedGroup 6 0x321c1784043841e00d423f822f080a010c23d856308c20df418b4035841e1d14006850b041e00d403a847d0162094424f84d106ce030402f80670236044c20f808480cf00d423e807504a2083c05884d100be03041b3849f0042044c20f82ef010a029409281db022d017e107806704ae30e2023cc6305e5002e0058265080a083c0068508801709940058035893e017a005c265080a083c1178745001a11ec098850b093e02743a2800d001e00d43488265093e002c08f810b055225e201ac20f04ca08bc202847b0262003c3a2800d0a16127c137809d001600d41eb80de806b003c08f8745001a011c24f80a9041e142c2e980e1001e1d144b989790552037a005c47b041e1d140068047026625cc0548035133600cc4cc82c7001626841a1852d0132267a099c0f3153d04c61c0825680ff0194228807e81fb047407e412f81ee2c5a096c3eb1336040c4cc41298222048e0d080fb174a2ba41ee8b9e823b04744e980fb1729047601980f313a901f606080c3041601f208bc20f022d046e1078be10236155c2ac411b804608640c1818102ce156208bc1670ab20a3207ecb9713b203f45d0411387560e6c0104111974e2eac1ee8aea821b122c33041078916006a019c2f70065040e17e803281fb0bec01940fb85fe00ca07bc301006503ce182803281df0f3401940e785f200ca072c3c70065038e172803280070fa400140dd87de000a061c3ff000503061b1800280a705b402940bf801e0752033c2bf00cd02ee13a812280df09d403740b5960e11fc58c409b83fa11440824083868e00ca03fcc3b000501f61f3800280f70c54001406d859e00ca035ccc30005019e1bf81ce80bb01740194063806601f4041851d08aa0d5a010c0630065006e0108bad00361df400687e50d4e026c0d6807501dd00f64b880028037006c3534021801e1a9a00dc867003601fc01c401b81360066215800f01aa05e2001c003018221c4019801b003200e41e680868033000c06088710182000c354801b01c20304001803300ba003c01087e70efe01ac439400380061d1403381490042000c03d803301862084498806d0dc5000e3a2801b0052008400183d5007a0f5c00c8033016a202c36680bf11e502d63a2802900060f5403d83bb00660b3c06e80d5081a02ec29084b9004200cc33780b5085d03763a2801b0052008400183d5007a0f5c00c80330ee21a143db80bf80ba03cc23f897a8177008401980d50106174410483be80f7000c1dd8745004202ec1ea83d70ffe1e7446388d30412035401480f30a5212d403d81288177030c46e40218532008203dc50500650086060800d0efe00cc35480bb10de0f3c010807b0071008601980c1017621bc1e78021001a1dfc00880dd04c602fc63d40dd81821aa4019805d10e6218c172847f02c627bc067c2f1031e0b1205dc0c10d5200cc02e887301760f5c0b180cf10c60f1c17289ef067e04e2067c0bb018200343bf801104c631f405fc2cd0e3a032c4b58870817703043548033001a1dfc01c83cd00f5008606086a900660174439800d0efe004405d886f003e321c01c886301aa0b940108cb900ca0bc44ea40bb882602ea05cc3cf006502d638780f30e9502be1688032803700cc00d8427019d006e05c80cf003602bc1dd83d7016a02fc0b880390d5201ee03d8870817f033c1eb83bb0172006c2f2864300f6194a05ac01b0052033c1eb80e9017202d423f8a5c8173006c06780af0bfe1dfc0b880b90f6e03741eb87ab1916148425c80bf01c5037600d80b90f6e02bc3bf85ff02e21a1402e80dd0f56038c28d8c8a81bb006c342805d01721edc1e380af0efe17fc0b8802902c60faa05cc01b017203743b840b9819e02bc00d877f0bfe05c4014868500ba1f1407287ab01720b4c1e6852681c700a43d580b9079a04aa06ec0cf07aa11d4057801b04720a2a067c0af017502fe02e8684815f0a6405740b5819e0354321402192d216a4228802081670b4c01940af8036000c1dd8033015e0f5c1ea80b30bfe1dc43d587b70172322c07980290a421a1425c842e8167000c05783d507ae00cc1dd801b0166205c32688f3041200a41a982d3123102ce059800300660eec00d835f10461a6c03dc19700f502ce00180af07ae00cc1dd801b0c86202c05c802901e60eb426f80b50d9902be01980030776006c05783d3018601cc328882100120824014835305a624c2057c0b3015e019a05ac497085d02ce019801b0f6e205c48b864d075a05cc067802909be125c25f86d8815f122401980030776006c03986511042033c01483ad01e6137c24b8131025102b600781950865006e3a2806701ba006c3a280330182187401c80af10e9006e00d8745001a003c354826f0d35006e3a2803301c611fc03a80bf025e039c05680b3003611fc05a838481cf01d410d80b518f9038e0198bfb046e038c1eb819103b1038e3a2803300ce101c05680b3161a264c02e831b0dc502b63a280ac81bb122c43840b5825a01d2045c00901aa01ca040c303006501c6184803280b3122c01c403381b201c402c8033030d016602c800d01b2022c3fc407181b223042458840806700cc007808101b203ec42180590066003404080d9108a1f84038884080b3036408b808101b2016442280b50022099c3fc40b580b2036442288950e62))) (q (q (ReplayFast.packedGroup 6 0x8e11c800e80430154042401f80aa010a00bc05501d500061268000802b11f4000401380aa089a008c24f0001003e05f8000801311fc0004007801202bc0ce8009000e03a4100804514d5002602a8039000e03a40088013001e064c11384df092e0174004812b0ba202cc088400f8002004c07480070072042c00780bc8027015407480070072004400980ef021e037c2e8401381d2001c01c80110326015411384df0a3e00e40778561013a31dc00d40118002004423f8426802300040398031001f0f2c23f8a64800f03b40344003800211fc0104001800e000400f800f05b6001c0008c870006004407e400f8002001c64384770426062a003c047000e0004009800b033a003c000801101fa0004003802f00160944008806500ce022c0418c1101222f7c00a81b5006e11dc00b814d00d6013c1428a22802f001c128800b09d9003e0038001001e0944008800b08a215444d481171325003e02e800f008e001c0008013874e0e7423b821305d5003e00780fb005d003e00380010022094400781e51729003e0008011160e011c00581fd00c1001e0008003008e0f6423b8011001e001c0118027042a0bc41f180fd06f602aa007c001000611dc05080a505e6119400580470002004404d80fc800f000423b81b5000e084c12f4007800206d4003808d008e0f640018477012e10e4000801101f212ac051807b05e603f403b8128800f011c1ec802f0002000c23b80110026005c1f182f108c603f4003843901f2014c03d812301460132003c00b008e07f40828003800211dc6088bdf0122005400981b504260f8a000c00b0052011c0078001074e0092000c00f008e08440178ad10482015c005811d000e11ec0648001010a000c0158371028a108c085850d00ba00b2001c02f023a05340018371025100ae09480dc804b0bc41798025014603fa007c03501b2002c0ce800f00aa06fc0dc81b7014a009c2b2805a801f019426980350016003c1288029005600dc0328c1100762f7c03f8091011e024c009855907ca06e40a280010a1a012c024402b8016011c007802904a2041426d838105e203f2007c00b005200d4005805100be06ec0158071035a000405a833b02fe003a02fc051001603a402f4051801603a406d810b14b900d600580290102321c02885a905e6044c01a89d080a3011c1eb800b00a202642588c8700ea02a456140b5806e002c5e5803b009e17b2054c101160d01d60dd80e300e90266005804707ae014407480670016011c1eb805101d20412040c00b008e0f5c028807101d20154033810480e312c4015829300d301a4068803880d71bec06a873280a30edc028804707ae0b6a028c00b0052321c01780fd00a2108c035814f068605a42084051808e002c01483d7190e32e402882f102390146023800b03f9011e6318055084e01440178071020602042408477172a011c08980a880e31144038405180a201c6038802e80a32ebc0058037005e06742248b3f06de020c028407180e202d40c78099174501c6073808100e2274a073cb9901e6276a054c103172a0d0c5cd8403082a02a205ac10301f6276a019c0b517722eec0198bb4816b02d45db80e7176502d6040810317610216096807101f602d200ec01d010a08fa00ec22d01ea03dc00e4119933604bc58d40d980c6122c24480bc80d30364034404b81b2012a08bc0d902e900c606c803081bf036406f411581b20b82089c0d90a59044606c8382821f0364110410b81b2174a084c0d91105041e06c86228037036400d403981b200e2070c0d90f09034e06c867a819f03643c140cd81b21e22063c0d90d61030e06c8880818303643f540bf81b209fa05ec0d90d5502e606c86ae816f036439040b181b22212057c48b00c5027e06c8c8c812b00143224055801600a2004c0ef01720022017c00b00522c240058029005e2764090811502122ea45438007017a03f42b383a705da10e402a8111014601ec65c82f4805f002c014803714762c240328bdf007630445438013167a02440478b7f023213540178ba9042203e4252823908ee0e7c261815101560002036c4dd0996017405f406381b2033406c86f100161a3c0d4806d00c61b5c12886e101ca027c04a40638016036437886c90d1e06a4031406d8d920f541eb86e10dae01b40d1851d0a821bc412a86f2812b03643708029018e1a8413f8094813f036435986c900c61b5c12886e101ca027c24680a8813f11dc10e801f07ae094437086c9015e1bcc03c80e3177e027c2748b4e80c702bc03140a981b2250c005807310fe1bb402e806f0eb9026603889d480f30944067407581b2041a002c0590dae001402c881500161ed404c890e800b036401c80b701b200e40b880d9001a004403a803900f203b402c87b5032e1764072805d0009021608180f480eb01d403cc0d90072122c4874075801601d4004808500b21ed436b84b1032e089c26e8079122502761ea80c30841021606c803904ca00440058c87010902660878912810b202413387a880eb0364069405981b2016202fc05f00cf11446088bdf15062a1c049801700660bbc542405f80ba25a202dc2ef01f90146028873a8087035402d8004806b063c5c680f31721003e00789d11672072c5be400b893e010c01a820f08fe08bc202847b0262002c0cf808501fa) (ReplayFast.packedGroup 4 0x2c401f80d5040201b4009400d8916008c00680150002006408780c10022035400984df0a3e027c4f880ef003615841ea807c80330054000810f001a008c06080d50026137c28f80ef0ac200f200ac003002a00e424580030002005400c80390e920174037401980061b5a00ac001016603bc11e40018002122c03180151592000200ac003002a1ed405980010e12017464489c9015900562458001819e038406680030856034c01c80b3022a10ec29d8547033a11a4000844108860b8c0d380ef00122d24228801c801f05c400f400d80b2000e001800900f1000e00c800d0042000c005800f0426005409340218016003c1098009002a0e2c0aa845f0081003601080cb0016003c00c8009004a000c00682cd06fe00c408581110c6e10a405d40258012109a010c251003200240108439026d0086005800f0426029c004838506c2094400c80f9026d00660048162801b008408c40018002002c00740018002113c2428019004a00340ce80f100ba16ac02e800d033a03c40048761004e064c1288163124e03944d94019801211440628032800300242278001004a00640b18079001a03c40ce805d005202240c987608053268c21f89ae804f0174004890d0ec203bc06a819314da01944d94019801a03c42458109003200e2012c48b018d)) (q (ReplayFast.packedGroup 2 0x1406b80ef0011003e008800702190036008800f000602540088007000200343774011800600e40778011010e004400180390166001c00080b9002e041a008c007018500260048a8a801f122c32f400d81de0032003c015000e1d8c24580b6801b017400740078006001c0018015000200340318763121e) (ReplayFast.packedGroup 1 0x16004400380010916000a000c0ef000a021c0004005800e252c24580108007000c48940018006003416d800101d2003c00280b30006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16923 : (runProg 6 (evenMask 217) (s16923,get4 s16923 0) p16923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h93 h94 h100 h110 h116 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u120 (R u116 Z2697 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2703 116) 120) 124)
  have u56 := (R u120 Z2878 120)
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
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have u119 := (R u120 (R u118 (R u116 Z2905 116) 118) 120)
  have u104 := (R u120 (R u118 (R u116 Z2916 116) 118) 120)
  have u88 := (R u120 (R u118 (R u116 Z2917 116) 118) 120)
  have good : Claims4 f s16923 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5457 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1193,Z6889,Z1193,Z1193⟩,Z2429,Z4945⟩,⟨⟨Z270,(R (R Z5638 u114 114) u115 115),Z270,Z270⟩,⟨(R u93 Z1484 93),(R Z7124 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R u124 (R Z3120 u122 122) 124) u128 128),(R Z5078 u84 84)⟩,⟨⟨(R u12 Z547 12),(R Z5767 u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1827,(R (R Z7440 u80 80) u88 88),Z1827,Z1827⟩,Z3661,(R Z5201 u86 86)⟩,⟨⟨(R u65 Z843 65),Z6757,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2177,(R Z7693 u88 88),Z2177,Z2177⟩,(R Z4130 u84 84),Z5345⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5481,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6924,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z4985 u114 114)⟩,⟨⟨(R u71 Z330 71),(R (R Z5668 u100 100) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1606,(R Z7198 u80 80),Z1606,Z1606⟩,Z3372,(R (R Z5101 u84 84) u127 127)⟩,⟨⟨(R u12 Z564 12),(R Z5798 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1928,Z7491,Z1928,Z1928⟩,Z3715,(R (R Z5241 u86 86) u114 114)⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R (R Z6792 u80 80) u119 119),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z2220,(R Z7749 u104 104),Z2220,Z2220⟩,Z4286,(R (R Z5367 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5593 u100 100) u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1358,(R Z7015 u119 119),Z1358,Z1358⟩,(R Z2634 u52 52),Z5012⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5701 u100 100) u115 115) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1695 65),Z7249,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3498,(R (R Z5138 u84 84) u102 102)⟩,⟨⟨Z653,(R (R Z5839 u114 114) u117 117),Z653,Z653⟩,⟨(R u71 Z2018 71),Z7528,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3780,(R Z5270 u86 86)⟩,⟨⟨Z973,Z6814,Z973,Z973⟩,⟨(R u12 Z2246 12),(R Z7808 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R Z4477 u100 100),(R Z5389 u127 127)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5616 u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1392,(R Z7075 u80 80),Z1392,Z1392⟩,(R u121 Z2961 121),(R (R Z5050 u115 115) u127 127)⟩,⟨⟨Z485,(R (R Z5732 u102 102) u114 114),Z485,Z485⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R Z7297 u80 80),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,Z3570,(R (R Z5164 u84 84) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z6733 u80 80),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u121 Z2119 121),Z7590,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3837,(R (R (R Z5299 u86 86) u114 114) u117 117)⟩,⟨⟨Z1082,Z6856,Z1082,Z1082⟩,(R (R Z2318 u46 46) u61 61),(R Z4908 u84 84),(R Z5431 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5464,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1239 57),Z6893,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2449,(R Z4951 u127 127)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5649 u117 117) u127 127),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z7145,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R u64 (R u62 Z3267 62) 64),(R (R Z5082 u84 84) u114 114)⟩,⟨⟨(R u12 Z551 12),(R Z5773 u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1836,(R (R Z7448 u80 80) u104 104),Z1836,Z1836⟩,Z3675,(R (R Z5207 u86 86) u127 127)⟩,⟨⟨(R u65 Z851 65),(R Z6764 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7714 u88 88),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R (R Z4143 u84 84) u100 100),(R Z5351 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5488 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1316,(R Z6938 u80 80),Z1316,Z1316⟩,Z2507,(R Z4992 u100 100)⟩,⟨⟨(R u7 Z336 7),(R (R Z5675 u100 100) u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1623,Z7211,Z1623,Z1623⟩,Z3382,(R Z5119 u84 84)⟩,⟨⟨(R u12 Z570 12),(R (R Z5806 u114 114) u127 127),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7502,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3722,(R (R Z5248 u86 86) u100 100)⟩,⟨⟨Z921,Z6796,Z921,Z921⟩,⟨Z2225,(R Z7759 u104 104),Z2225,Z2225⟩,(R Z4326 u102 102),Z5373⟩⟩,⟨⟨⟨Z88,(R Z5599 u102 102),Z88,Z88⟩,⟨Z1369,Z7043,Z1369,Z1369⟩,(R (R Z2740 u54 54) u61 61),(R Z5017 u117 117)⟩,⟨⟨(R u65 Z428 65),(R Z5710 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1703 65),Z7254,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3509,(R (R (R Z5147 u84 84) u102 102) u127 127)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5849 u117 117) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z2048,Z7542,Z2048,Z2048⟩,Z3787,(R (R Z5276 u86 86) u127 127)⟩,⟨⟨Z981,(R Z6831 u88 88),Z981,Z981⟩,Z2253,(R Z4486 u100 100),(R Z5393 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5620 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1396,Z7083,Z1396,Z1396⟩,(R u57 Z3029 57),(R (R (R Z5061 u84 84) u86 86) u100 100)⟩,⟨⟨(R Z489 u76 76),(R (R (R Z5738 u102 102) u114 114) u115 115),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1788,Z7355,Z1788,Z1788⟩,Z3610,(R (R Z5172 u84 84) u114 114)⟩,⟨⟨(R u71 Z746 71),Z6738,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u121 Z2128 121),Z7594,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3861,(R (R (R Z5309 u86 86) u117 117) u127 127)⟩,⟨⟨(R u7 Z1135 7),Z6860,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2344 u110 110) u125 125),(R (R Z4915 u84 84) u114 114),Z5436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5468 u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 Z1270 121),Z6897,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2453 u127 127),Z4959⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5658 u100 100) u102 102) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1553,Z7167,Z1553,Z1553⟩,Z3319,(R Z5089 u84 84)⟩,⟨⟨(R u12 Z555 12),(R (R Z5779 u115 115) u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1871,(R Z7461 u80 80),Z1871,Z1871⟩,Z3690,(R Z5215 u86 86)⟩,⟨⟨Z864,(R (R Z6782 u80 80) u88 88),Z864,Z864⟩,⟨Z2207,(R Z7736 u104 104),Z2207,Z2207⟩,(R Z4162 u84 84),(R Z5356 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5498 u114 114) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6961,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R Z4996 u100 100) u114 114)⟩,⟨⟨(R u7 Z340 7),(R (R Z5686 u100 100) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1659,Z7220,Z1659,Z1659⟩,Z3388,(R (R Z5123 u84 84) u117 117)⟩,⟨⟨Z626,(R Z5817 u114 114),Z626,Z626⟩,⟨(R u7 Z1986 7),(R Z7514 u88 88),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3738,(R (R (R Z5257 u86 86) u100 100) u127 127)⟩,⟨⟨Z940,(R Z6801 u104 104),Z940,Z940⟩,⟨Z2237,Z7769,Z2237,Z2237⟩,(R Z4422 u100 100),(R Z5377 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5604 u102 102) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1375,Z7055,Z1375,Z1375⟩,(R Z2848 u56 56),Z5029⟩,⟨⟨(R u12 Z453 12),(R (R Z5716 u102 102) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1724,(R Z7267 u104 104),Z1724,Z1724⟩,Z3534,(R (R Z5151 u84 84) u114 114)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z6713,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R Z2055 u56 56),Z7549,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3808,(R (R Z5284 u86 86) u127 127)⟩,⟨⟨(R Z992 u52 52),Z6839,(R Z992 u52 52),(R Z992 u52 52)⟩,Z2269,Z4562,(R Z5399 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5626 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u12 Z1402 12),Z7097,(R u12 Z1402 12),(R u12 Z1402 12)⟩,(R u57 Z3033 57),(R (R Z5066 u84 84) u86 86)⟩,⟨⟨(R u12 Z500 12),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z7401 u80 80),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,Z3635,(R (R (R Z5182 u84 84) u114 114) u127 127)⟩,⟨⟨(R u12 Z770 12),Z6745,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7608,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3881,Z5319⟩,⟨⟨(R u7 Z1143 7),Z6866,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2401,(R (R Z4931 u86 86) u114 114),(R Z5444 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5474,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6905,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2463,(R Z4980 u102 102)⟩,⟨⟨(R u71 Z326 71),(R Z5664 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1580 93),(R Z7193 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z3339,(R Z5093 u84 84)⟩,⟨⟨(R u12 Z559 12),(R Z5790 u114 114),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z7470 u80 80),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,Z3708,(R (R Z5235 u86 86) u100 100)⟩,⟨⟨Z882,(R Z6786 u80 80),Z882,Z882⟩,⟨Z2214,Z7744,Z2214,Z2214⟩,(R (R Z4188 u84 84) u127 127),(R Z5363 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5589 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1341,(R Z6988 u88 88),Z1341,Z1341⟩,(R (R Z2585 u54 54) u58 58),(R Z5003 u102 102)⟩,⟨⟨(R u7 Z344 7),(R (R Z5692 u100 100) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1678 1),(R Z7241 u88 88),(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z3439,(R (R Z5129 u84 84) u100 100)⟩,⟨⟨(R u93 Z641 93),(R (R Z5827 u114 114) u127 127),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u7 Z1995 7),Z7522,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3763,(R (R (R Z5264 u86 86) u102 102) u117 117)⟩,⟨⟨(R (R Z968 u84 84) u115 115),Z6808,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z2241,Z7778,Z2241,Z2241⟩,(R Z4450 u115 115),Z5383⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5610,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1388,(R Z7068 u80 80),Z1388,Z1388⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5038 u117 117)⟩,⟨⟨Z472,(R (R Z5720 u102 102) u115 115),Z472,Z472⟩,⟨Z1734,Z7275,Z1734,Z1734⟩,Z3564,(R Z5157 u84 84)⟩,⟨⟨(R u7 Z710 7),Z6719,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u57 Z2095 57),(R Z7581 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3825,(R (R Z5293 u86 86) u115 115)⟩,⟨⟨Z1046,(R Z6843 u104 104),Z1046,Z1046⟩,(R (R Z2290 u76 76) u100 100),(R Z4650 u114 114),(R (R Z5407 u114 114) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5632 u114 114),Z247,Z247⟩,⟨(R u124 Z1424 124),(R Z7102 u104 104),(R u124 Z1424 124),(R u124 Z1424 124)⟩,(R u121 Z3060 121),(R Z5073 u84 84)⟩,⟨⟨(R Z541 u76 76),(R Z5757 u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1820,(R Z7419 u80 80),Z1820,Z1820⟩,Z3647,(R (R Z5196 u86 86) u100 100)⟩,⟨⟨(R u1 Z823 1),(R Z6753 u88 88),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7639 u88 88),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R Z4052 u84 84),(R Z5340 u100 100)⟩,⟨⟨(R u7 Z1149 7),Z6885,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2413,Z4937,(R (R Z5453 u100 100) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5458 u102 102) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1194,(R Z6890 u88 88),Z1194,Z1194⟩,Z2438,(R Z4946 u114 114)⟩,⟨⟨(R Z294 u86 86),(R (R Z5639 u114 114) u117 117),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u93 Z1485 93),Z7129,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u64 Z3219 64),(R Z5079 u84 84)⟩,⟨⟨(R u12 Z548 12),(R Z5768 u114 114),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1829,(R Z7444 u80 80),Z1829,Z1829⟩,Z3663,(R (R Z5202 u86 86) u114 114)⟩,⟨⟨(R u65 Z845 65),(R Z6759 u104 104),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7701 u88 88),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R Z4138 u84 84),(R Z5346 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5482 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1312 u58 58),Z6925,(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z4986 u115 115)⟩,⟨⟨(R u71 Z331 71),(R (R Z5671 u100 100) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1611,(R Z7199 u80 80),Z1611,Z1611⟩,Z3373,(R (R Z5115 u84 84) u100 100)⟩,⟨⟨(R u12 Z565 12),(R Z5801 u127 127),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1931,Z7493,Z1931,Z1931⟩,Z3716,(R (R Z5243 u86 86) u117 117)⟩,⟨⟨(R (R Z915 u86 86) u114 114),Z6793,(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z2222,Z7750,Z2222,Z2222⟩,(R Z4310 u127 127),(R (R Z5368 u102 102) u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5594 u100 100) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1363,(R Z7038 u80 80),Z1363,Z1363⟩,(R Z2635 u52 52),Z5013⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1698 65),Z7250,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3501,(R (R Z5139 u84 84) u102 102)⟩,⟨⟨Z654,(R (R Z5842 u114 114) u127 127),Z654,Z654⟩,⟨(R u71 Z2021 71),Z7539,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3782,(R (R Z5271 u86 86) u114 114)⟩,⟨⟨Z975,(R Z6818 u88 88),Z975,Z975⟩,⟨Z2247,(R Z7823 u104 104),Z2247,Z2247⟩,(R Z4478 u100 100),Z5390⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z5617,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1393,(R (R Z7077 u80 80) u104 104),Z1393,Z1393⟩,(R u121 Z2962 121),(R (R Z5053 u117 117) u127 127)⟩,⟨⟨Z486,(R (R Z5733 u102 102) u115 115),Z486,Z486⟩,⟨Z1765,(R Z7299 u80 80),Z1765,Z1765⟩,Z3572,(R Z5165 u84 84)⟩,⟨⟨(R u7 Z723 7),Z6734,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u121 Z2121 121),Z7591,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3839,(R (R (R Z5302 u86 86) u114 114) u127 127)⟩,⟨⟨Z1088,Z6857,Z1088,Z1088⟩,(R (R Z2320 u46 46) u61 61),(R Z4911 u84 84),Z5433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5465,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1251 57),Z6894,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R Z2450 u127 127),(R Z4955 u102 102)⟩,⟨⟨(R u7 Z317 7),(R (R Z5654 u100 100) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z7148,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u64 (R u62 Z3268 62) 64),(R (R Z5083 u84 84) u115 115)⟩,⟨⟨(R u12 Z552 12),(R (R Z5774 u114 114) u115 115),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R Z1842 u52 52),(R Z7449 u80 80),(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z3677,(R Z5212 u86 86)⟩,⟨⟨(R u65 Z853 65),Z6769,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z7723 u88 88) u104 104),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R (R Z4144 u84 84) u100 100),(R (R Z5352 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5489 u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1317,(R Z6939 u80 80),Z1317,Z1317⟩,(R u57 Z2509 57),(R Z4993 u100 100)⟩,⟨⟨(R u7 Z337 7),(R (R Z5676 u100 100) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z7212,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,Z3384,(R Z5120 u84 84)⟩,⟨⟨(R u12 Z572 12),(R (R Z5807 u115 115) u117 117),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7504,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3724,(R (R Z5251 u86 86) u100 100)⟩,⟨⟨Z922,Z6797,Z922,Z922⟩,⟨Z2226,(R Z7760 u104 104),Z2226,Z2226⟩,Z4334,Z5374⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5600 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1370,Z7046,Z1370,Z1370⟩,(R (R Z2741 u54 54) u61 61),(R Z5020 u127 127)⟩,⟨⟨Z440,(R (R Z5711 u102 102) u114 114),Z440,Z440⟩,⟨(R u65 Z1704 65),Z7258,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3512,(R Z5148 u84 84)⟩,⟨⟨Z683,(R (R (R Z5856 u114 114) u115 115) u127 127),Z683,Z683⟩,⟨Z2052,Z7543,Z2052,Z2052⟩,Z3801,(R Z5277 u86 86)⟩,⟨⟨Z982,(R Z6832 u88 88),Z982,Z982⟩,(R u12 Z2255 12),(R (R Z4490 u100 100) u114 114),(R Z5396 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5621 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u12 Z1397 12),(R Z7084 u88 88),(R u12 Z1397 12),(R u12 Z1397 12)⟩,(R u57 Z3030 57),(R (R Z5063 u84 84) u86 86)⟩,⟨⟨(R Z490 u76 76),(R (R (R Z5739 u102 102) u114 114) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1791,(R Z7357 u104 104),Z1791,Z1791⟩,Z3613,(R (R Z5173 u84 84) u115 115)⟩,⟨⟨(R u71 Z748 71),Z6740,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2131,(R Z7596 u119 119),Z2131,Z2131⟩,Z3866,Z5314⟩,⟨⟨(R u7 Z1137 7),(R Z6862 u119 119),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2345 u110 110) u125 125),(R (R Z4920 u84 84) u127 127),(R Z5437 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5469 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6898,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2454,(R Z4960 u114 114)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5659 u100 100) u102 102) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1560,(R Z7189 u80 80),Z1560,Z1560⟩,Z3325,(R (R Z5090 u84 84) u100 100)⟩,⟨⟨(R u12 Z556 12),(R (R Z5782 u115 115) u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1879,(R (R Z7463 u80 80) u104 104),Z1879,Z1879⟩,Z3691,(R (R Z5216 u86 86) u114 114)⟩,⟨⟨Z875,(R Z6783 u80 80),Z875,Z875⟩,⟨Z2210,Z7737,Z2210,Z2210⟩,(R Z4164 u84 84),(R (R Z5357 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5505 u117 117) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1338 u122 122),Z6972,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4998 u100 100) u117 117)⟩,⟨⟨(R u7 Z341 7),(R (R Z5687 u100 100) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1663 1),Z7223,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3390,(R (R Z5126 u84 84) u127 127)⟩,⟨⟨(R u93 Z628 93),(R Z5818 u115 115),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u7 Z1987 7),(R Z7515 u88 88),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3754,(R (R Z5258 u86 86) u102 102)⟩,⟨⟨Z942,Z6802,Z942,Z942⟩,⟨Z2238,(R Z7771 u104 104),Z2238,Z2238⟩,Z4430,(R Z5378 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5607 u102 102) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1379,Z7058,Z1379,Z1379⟩,(R u57 Z2945 57),(R Z5030 u114 114)⟩,⟨⟨(R u12 Z454 12),(R Z5717 u102 102),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1726,Z7268,Z1726,Z1726⟩,Z3547,(R (R Z5152 u84 84) u115 115)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6715,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z2083,Z7554,Z2083,Z2083⟩,Z3809,(R Z5285 u86 86)⟩,⟨⟨(R Z994 u52 52),Z6840,(R Z994 u52 52),(R Z994 u52 52)⟩,(R u124 Z2271 124),Z4594,(R Z5402 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5627 u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u12 Z1406 12),Z7099,(R u12 Z1406 12),(R u12 Z1406 12)⟩,(R u57 Z3034 57),(R (R (R Z5068 u84 84) u86 86) u115 115)⟩,⟨⟨(R u12 Z503 12),Z5753,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z7407 u80 80),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,Z3642,(R (R (R Z5186 u84 84) u115 115) u127 127)⟩,⟨⟨(R u12 Z771 12),(R Z6749 u80 80),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7614,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R Z3927 u100 100),Z5320⟩,⟨⟨(R u7 Z1145 7),(R Z6874 u104 104),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2402,(R (R Z4932 u86 86) u115 115),(R Z5445 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5475 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6906 u88 88),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u64 Z2471 64),Z4981⟩,⟨⟨(R u71 Z327 71),(R Z5665 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u93 Z1590 93),(R Z7194 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z3351,(R Z5094 u84 84)⟩,⟨⟨(R u12 Z560 12),(R Z5795 u127 127),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z7479 u80 80) u104 104),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,Z3710,(R Z5237 u86 86)⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R Z6788 u80 80) u104 104),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2216,Z7745,Z2216,Z2216⟩,(R (R Z4206 u86 86) u100 100),(R Z5364 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5590 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1346,(R Z6996 u104 104),Z1346,Z1346⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5005 u102 102)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5693 u100 100) u114 114) u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1689 65),(R (R Z7243 u88 88) u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3443,(R (R Z5131 u84 84) u100 100)⟩,⟨⟨(R u93 Z644 93),(R (R Z5831 u115 115) u127 127),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u7 Z1996 7),Z7523,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3775,(R (R (R Z5267 u86 86) u102 102) u127 127)⟩,⟨⟨(R Z969 u115 115),Z6810,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2242,(R Z7787 u104 104),Z2242,Z2242⟩,(R Z4466 u127 127),(R Z5384 u114 114)⟩⟩,⟨⟨⟨Z141,(R Z5611 u114 114),Z141,Z141⟩,⟨Z1389,(R Z7069 u80 80),Z1389,Z1389⟩,(R u121 Z2955 121),(R Z5041 u127 127)⟩,⟨⟨Z473,(R (R Z5724 u102 102) u127 127),Z473,Z473⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z7280,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,Z3566,(R Z5158 u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z6720 u88 88),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u57 Z2097 57),(R Z7584 u88 88),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3830,(R (R Z5294 u86 86) u117 117)⟩,⟨⟨(R (R Z1072 u86 86) u117 117),Z6844,(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,Z2295,(R (R Z4904 u84 84) u86 86),(R (R Z5408 u115 115) u117 117)⟩⟩,⟨⟨⟨Z267,(R Z5633 u115 115),Z267,Z267⟩,⟨(R u124 Z1427 124),Z7103,(R u124 Z1427 124),(R u124 Z1427 124)⟩,(R u124 (R u116 Z3105 116) 124),(R Z5075 u84 84)⟩,⟨⟨(R Z543 u76 76),(R Z5760 u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1822,(R (R Z7436 u80 80) u88 88),Z1822,Z1822⟩,Z3649,(R (R Z5197 u86 86) u102 102)⟩,⟨⟨(R u1 Z825 1),Z6754,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2164,(R Z7666 u119 119),Z2164,Z2164⟩,(R Z4074 u100 100),Z5342⟩,⟨⟨(R u71 Z1167 71),(R Z6886 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2418,Z4939,(R Z5454 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5460 u102 102) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1207 u56 56),Z6891,(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2440,(R Z4947 u115 115)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5642 u114 114) u127 127),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u93 Z1487 93),Z7130,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u64 Z3220 64),(R Z5080 u84 84)⟩,⟨⟨(R u12 Z549 12),(R Z5769 u115 115),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1831,(R Z7445 u80 80),Z1831,Z1831⟩,Z3671,(R (R Z5203 u86 86) u115 115)⟩,⟨⟨(R u65 Z847 65),Z6760,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7705 u88 88),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R Z4140 u84 84),(R Z5347 u115 115)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5484 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z6935 u80 80) u88 88),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z4987 u117 117)⟩,⟨⟨(R u71 Z332 71),(R Z5673 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1612,Z7203,Z1612,Z1612⟩,Z3375,(R Z5117 u84 84)⟩,⟨⟨(R u12 Z566 12),(R (R Z5802 u114 114) u115 115),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1937,Z7494,Z1937,Z1937⟩,Z3718,(R (R Z5246 u86 86) u127 127)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u114 114),Z6794,(R (R (R Z916 u84 84) u86 86) u114 114),(R (R (R Z916 u84 84) u86 86) u114 114)⟩,⟨Z2223,Z7751,Z2223,Z2223⟩,Z4318,(R (R Z5369 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5597 u100 100) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1364,Z7039,Z1364,Z1364⟩,(R Z2637 u52 52),(R Z5015 u114 114)⟩,⟨⟨(R u65 Z424 65),(R Z5708 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1700 65),(R Z7252 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3505,(R (R Z5140 u84 84) u102 102)⟩,⟨⟨Z657,(R (R Z5843 u115 115) u117 117),Z657,Z657⟩,⟨Z2035,Z7540,Z2035,Z2035⟩,Z3783,(R (R Z5272 u86 86) u115 115)⟩,⟨⟨Z976,Z6821,Z976,Z976⟩,⟨(R u12 Z2249 12),Z7827,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R Z4482 u100 100),(R Z5391 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z5618,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1394,(R Z7078 u80 80),Z1394,Z1394⟩,(R u121 Z2963 121),(R (R Z5058 u84 84) u86 86)⟩,⟨⟨(R Z487 u76 76),(R (R Z5734 u102 102) u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1773,(R Z7300 u80 80),Z1773,Z1773⟩,Z3574,(R (R Z5168 u84 84) u117 117)⟩,⟨⟨(R u71 Z742 71),Z6735,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u121 Z2123 121),(R Z7592 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3840,(R (R (R Z5303 u86 86) u115 115) u117 117)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z6858 u104 104),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2336,(R Z4913 u84 84),Z5434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5466,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1265 121),Z6895,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2451 u127 127),Z4956⟩,⟨⟨(R u71 Z318 71),(R (R Z5655 u100 100) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z7149,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u64 (R u62 Z3280 62) 64),(R (R Z5084 u84 84) u117 117)⟩,⟨⟨(R u12 Z553 12),(R (R Z5775 u114 114) u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1843 u52 52),(R Z7450 u80 80),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z3679,(R Z5213 u86 86)⟩,⟨⟨(R u65 Z854 65),(R Z6779 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2189,Z7733,Z2189,Z2189⟩,(R Z4150 u84 84),(R Z5353 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5490 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1328,Z6949,Z1328,Z1328⟩,(R u57 Z2512 57),(R Z4994 u100 100)⟩,⟨⟨(R u7 Z338 7),(R (R Z5679 u100 100) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),Z7217,(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,Z3385,(R (R Z5121 u84 84) u114 114)⟩,⟨⟨Z599,(R (R Z5810 u115 115) u127 127),Z599,Z599⟩,⟨(R u7 Z1981 7),Z7508,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3733,(R (R (R Z5252 u86 86) u100 100) u114 114)⟩,⟨⟨Z926,Z6798,Z926,Z926⟩,⟨Z2233,Z7763,Z2233,Z2233⟩,Z4342,Z5375⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5601 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1372,(R Z7048 u104 104),Z1372,Z1372⟩,(R (R Z2744 u54 54) u61 61),Z5021⟩,⟨⟨(R u12 Z443 12),(R (R Z5712 u102 102) u115 115),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1712,Z7261,Z1712,Z1712⟩,Z3515,(R Z5149 u84 84)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z5859 u114 114) u117 117) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z2053 u56 56),(R Z7545 u119 119),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3805,(R Z5278 u86 86)⟩,⟨⟨Z984,(R (R Z6834 u88 88) u104 104),Z984,Z984⟩,(R u12 Z2257 12),(R (R Z4494 u100 100) u115 115),(R Z5397 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5624 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1399,Z7091,Z1399,Z1399⟩,(R u57 Z3031 57),(R (R Z5064 u84 84) u86 86)⟩,⟨⟨(R Z492 u76 76),(R (R (R Z5742 u102 102) u114 114) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1813 u100 100),(R Z7398 u80 80),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z3620,(R (R Z5177 u84 84) u127 127)⟩,⟨⟨(R u71 Z749 71),Z6741,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2136,Z7598,Z2136,Z2136⟩,Z3868,Z5317⟩,⟨⟨(R u7 Z1139 7),(R Z6864 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2346 u110 110) u125 125),(R Z4921 u86 86),(R Z5442 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5472 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1276 121),(R Z6900 u119 119),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2459,(R Z4962 u117 117)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5662 u100 100) u102 102) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1571,(R (R Z7191 u80 80) u88 88),Z1571,Z1571⟩,Z3326,(R (R Z5091 u84 84) u102 102)⟩,⟨⟨(R u12 Z557 12),(R (R Z5785 u117 117) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1893,(R Z7464 u80 80),Z1893,Z1893⟩,Z3696,(R (R Z5218 u86 86) u117 117)⟩,⟨⟨Z877,(R Z6784 u80 80),Z877,Z877⟩,⟨Z2212,Z7741,Z2212,Z2212⟩,(R (R Z4166 u84 84) u114 114),(R (R Z5359 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5587 u100 100) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6978,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5001 u100 100) u127 127)⟩,⟨⟨(R u7 Z342 7),(R (R Z5688 u100 100) u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1666 1),(R Z7227 u88 88),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3433,(R (R (R Z5127 u84 84) u100 100) u102 102)⟩,⟨⟨(R u93 Z631 93),(R Z5819 u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u7 Z1990 7),(R Z7516 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3756,(R (R (R Z5262 u86 86) u102 102) u114 114)⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z6805 u119 119),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z2239,Z7772,Z2239,Z2239⟩,Z4434,(R Z5381 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5608,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1384,Z7060,Z1384,Z1384⟩,(R u57 Z2946 57),(R Z5036 u114 114)⟩,⟨⟨(R u12 Z456 12),(R Z5718 u102 102),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1728,(R Z7273 u104 104),Z1728,Z1728⟩,Z3550,(R (R Z5153 u84 84) u117 117)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z6716 u80 80),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u57 Z2086 57),Z7568,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3823,(R (R Z5291 u86 86) u127 127)⟩,⟨⟨(R Z996 u52 52),Z6841,(R Z996 u52 52),(R Z996 u52 52)⟩,(R u124 Z2274 124),(R Z4602 u115 115),(R (R Z5403 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5628 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u12 Z1408 12),Z7100,(R u12 Z1408 12),(R u12 Z1408 12)⟩,(R u124 (R u121 Z3047 121) 124),(R (R (R Z5069 u84 84) u86 86) u117 117)⟩,⟨⟨Z535,Z5754,Z535,Z535⟩,⟨(R Z1817 u115 115),(R (R Z7412 u80 80) u88 88),(R Z1817 u115 115),(R Z1817 u115 115)⟩,Z3644,(R Z5193 u86 86)⟩,⟨⟨(R u12 Z777 12),Z6750,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z2160 u58 58),(R Z7623 u104 104),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R Z4049 u84 84),(R Z5321 u114 114)⟩,⟨⟨(R u7 Z1146 7),Z6878,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2404,(R (R Z4933 u86 86) u117 117),(R Z5447 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5476 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1288,Z6913,Z1288,Z1288⟩,Z2472,Z4983⟩,⟨⟨(R u71 Z328 71),(R (R Z5666 u100 100) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1591 93),(R Z7195 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z3352,(R Z5095 u84 84)⟩,⟨⟨(R u12 Z561 12),(R Z5796 u114 114),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1923 u117 117),(R Z7483 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3712,(R Z5239 u86 86)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u114 114),(R Z6789 u80 80),(R (R (R Z912 u84 84) u86 86) u114 114),(R (R (R Z912 u84 84) u86 86) u114 114)⟩,⟨Z2217,(R Z7747 u119 119),Z2217,Z2217⟩,(R Z4266 u100 100),(R Z5365 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5591 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1347,Z6997,Z1347,Z1347⟩,Z2629,(R (R Z5006 u102 102) u114 114)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1692 65),(R Z7244 u88 88),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3454,(R (R (R Z5132 u84 84) u100 100) u114 114)⟩,⟨⟨Z647,(R (R Z5834 u117 117) u127 127),Z647,Z647⟩,⟨(R u7 Z1997 7),(R Z7526 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3776,(R Z5268 u86 86)⟩,⟨⟨Z971,Z6811,Z971,Z971⟩,⟨Z2243,(R Z7798 u104 104),Z2243,Z2243⟩,(R Z4467 u127 127),(R Z5385 u115 115)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5612 u115 115),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1390,(R Z7072 u80 80),Z1390,Z1390⟩,(R u121 Z2956 121),(R (R Z5043 u114 114) u117 117)⟩,⟨⟨Z476,(R Z5725 u102 102),Z476,Z476⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z7283 u104 104),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,Z3568,(R (R Z5159 u84 84) u114 114)⟩,⟨⟨(R u7 Z714 7),Z6731,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u121 Z2112 121),Z7588,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3833,(R (R Z5297 u86 86) u127 127)⟩,⟨⟨Z1077,Z6845,Z1077,Z1077⟩,Z2310,(R Z4905 u84 84),(R (R Z5411 u115 115) u127 127)⟩⟩,⟨⟨⟨Z268,(R Z5634 u117 117),Z268,Z268⟩,⟨(R u124 Z1433 124),Z7104,(R u124 Z1433 124),(R u124 Z1433 124)⟩,(R u124 (R u116 Z3106 116) 124),(R (R Z5076 u84 84) u100 100)⟩,⟨⟨(R Z544 u76 76),Z5761,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1823,(R (R Z7437 u80 80) u88 88),Z1823,Z1823⟩,Z3653,(R Z5198 u86 86)⟩,⟨⟨(R u1 Z827 1),Z6755,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2166,(R Z7688 u88 88),Z2166,Z2166⟩,(R Z4126 u84 84),Z5343⟩,⟨⟨(R u71 Z1169 71),Z6887,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2423,Z4942,(R Z5455 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5463 u102 102) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1235,Z6892,Z1235,Z1235⟩,(R Z2448 u127 127),(R Z4948 u117 117)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5646 u115 115) u127 127),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z7132 u104 104),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z3231,(R Z5081 u84 84)⟩,⟨⟨(R u12 Z550 12),(R Z5770 u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1833,(R Z7446 u80 80),Z1833,Z1833⟩,Z3674,(R (R Z5204 u86 86) u117 117)⟩,⟨⟨(R u65 Z849 65),Z6761,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2186 u122 122),(R Z7708 u88 88),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z4142 u84 84) u100 100),(R Z5348 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5487 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6936 u80 80),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R Z4991 u100 100) u102 102)⟩,⟨⟨Z334,(R (R Z5674 u100 100) u114 114),Z334,Z334⟩,⟨Z1614,(R Z7204 u88 88),Z1614,Z1614⟩,Z3380,(R Z5118 u84 84)⟩,⟨⟨(R u12 Z569 12),(R (R Z5803 u114 114) u117 117),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7497,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3719,(R (R (R Z5247 u86 86) u100 100) u102 102)⟩,⟨⟨Z917,(R Z6795 u88 88),Z917,Z917⟩,⟨Z2224,(R Z7754 u104 104),Z2224,Z2224⟩,(R Z4322 u100 100),(R (R Z5372 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5598 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1365,Z7040,Z1365,Z1365⟩,Z2735,(R Z5016 u115 115)⟩,⟨⟨(R u65 Z427 65),(R Z5709 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1701 65),Z7253,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3506,(R (R (R Z5142 u84 84) u102 102) u114 114)⟩,⟨⟨Z663,(R (R Z5846 u115 115) u127 127),Z663,Z663⟩,⟨Z2041,(R Z7541 u104 104),Z2041,Z2041⟩,Z3784,(R (R Z5273 u86 86) u117 117)⟩,⟨⟨Z978,(R Z6829 u88 88),Z978,Z978⟩,⟨(R u12 Z2251 12),(R Z7831 u119 119),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R Z4485 u100 100),(R Z5392 u115 115)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z5619 u114 114),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1395,Z7082,Z1395,Z1395⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5060 u84 84) u86 86)⟩,⟨⟨(R Z488 u76 76),(R (R Z5737 u102 102) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1787,Z7322,Z1787,Z1787⟩,Z3579,(R (R Z5171 u84 84) u127 127)⟩,⟨⟨(R u71 Z745 71),(R Z6737 u88 88),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u121 Z2125 121),Z7593,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3854,(R (R (R Z5306 u86 86) u115 115) u127 127)⟩,⟨⟨Z1129,Z6859,Z1129,Z1129⟩,(R (R Z2342 u110 110) u125 125),(R Z4914 u84 84),Z5435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5467 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z6896 u104 104),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R Z2452 u127 127),Z4957⟩,⟨⟨(R u71 Z320 71),(R (R Z5656 u100 100) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u93 Z1499 93) u125 125),Z7154,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z3318,(R (R Z5087 u84 84) u127 127)⟩,⟨⟨(R u12 Z554 12),(R (R Z5778 u114 114) u127 127),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R Z1844 u52 52),(R Z7457 u80 80),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3689,(R Z5214 u86 86)⟩,⟨⟨(R u65 Z856 65),(R Z6780 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2198,Z7734,Z2198,Z2198⟩,(R Z4154 u84 84),(R Z5354 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5493 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6955,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u57 Z2518 57),(R Z4995 u100 100)⟩,⟨⟨(R u7 Z339 7),(R Z5680 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),Z7219,(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128)⟩,Z3386,(R (R Z5122 u84 84) u115 115)⟩,⟨⟨(R Z620 u29 29),(R (R Z5813 u117 117) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u7 Z1984 7),(R Z7512 u88 88),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3737,(R (R (R Z5254 u86 86) u100 100) u117 117)⟩,⟨⟨Z938,Z6799,Z938,Z938⟩,⟨Z2236,(R Z7765 u119 119),Z2236,Z2236⟩,(R Z4366 u127 127),(R Z5376 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5602 u102 102) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1373,Z7049,Z1373,Z1373⟩,Z2836,Z5022⟩,⟨⟨(R u12 Z452 12),(R (R Z5713 u102 102) u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1723,Z7265,Z1723,Z1723⟩,Z3525,(R Z5150 u84 84)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z5865 u115 115) u117 117) u127 127),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R Z2054 u56 56),Z7548,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3806,(R (R Z5279 u86 86) u114 114)⟩,⟨⟨Z987,(R Z6835 u88 88),Z987,Z987⟩,(R u12 Z2260 12),(R (R Z4510 u100 100) u127 127),(R Z5398 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5625,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u12 Z1400 12),(R Z7096 u88 88),(R u12 Z1400 12),(R u12 Z1400 12)⟩,(R u57 Z3032 57),(R (R Z5065 u84 84) u86 86)⟩,⟨⟨(R u12 Z497 12),(R (R (R Z5746 u102 102) u115 115) u127 127),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z7400 u80 80) u88 88),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,Z3633,(R (R (R Z5178 u84 84) u114 114) u115 115)⟩,⟨⟨(R u71 Z751 71),Z6744,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2151,Z7601,Z2151,Z2151⟩,Z3875,Z5318⟩,⟨⟨(R u7 Z1141 7),Z6865,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2347 u125 125),(R Z4927 u86 86),(R (R Z5443 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5473,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1277 121),Z6903,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u64 Z2462 64),(R Z4979 u100 100)⟩,⟨⟨(R u71 Z325 71),(R Z5663 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1574 u29 29),(R Z7192 u80 80),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z3337,(R Z5092 u84 84)⟩,⟨⟨(R u12 Z558 12),Z5789,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z7469 u80 80) u104 104),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,Z3707,(R (R Z5221 u86 86) u127 127)⟩,⟨⟨Z879,(R Z6785 u80 80),Z879,Z879⟩,⟨Z2213,(R Z7743 u104 104),Z2213,Z2213⟩,(R (R Z4186 u84 84) u127 127),(R (R Z5362 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5588 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z6982 u88 88),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R (R Z2584 u52 52) u58 58),(R Z5002 u102 102)⟩,⟨⟨(R u7 Z343 7),(R (R Z5689 u100 100) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1672 1),(R Z7240 u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3437,(R (R Z5128 u84 84) u100 100)⟩,⟨⟨(R u93 Z635 93),(R Z5822 u127 127),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u7 Z1993 7),(R Z7518 u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3757,(R (R (R Z5263 u86 86) u102 102) u115 115)⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R Z6807 u88 88),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z2240,(R Z7777 u104 104),Z2240,Z2240⟩,(R Z4446 u114 114),Z5382⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5609,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1386,Z7061,Z1386,Z1386⟩,(R u57 Z2947 57),(R Z5037 u115 115)⟩,⟨⟨Z459,(R (R Z5719 u102 102) u114 114),Z459,Z459⟩,⟨Z1729,Z7274,Z1729,Z1729⟩,Z3563,(R (R Z5156 u84 84) u127 127)⟩,⟨⟨(R u7 Z707 7),Z6717,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u57 Z2089 57),(R Z7578 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3824,(R (R Z5292 u86 86) u114 114)⟩,⟨⟨Z1023,Z6842,Z1023,Z1023⟩,(R u124 Z2280 124),(R Z4618 u127 127),(R (R Z5404 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5631 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u12 Z1411 12),Z7101,(R u12 Z1411 12),(R u12 Z1411 12)⟩,(R u124 (R u121 Z3048 121) 124),(R (R (R Z5072 u84 84) u86 86) u127 127)⟩,⟨⟨(R Z540 u76 76),(R Z5756 u115 115),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1819,(R Z7413 u80 80),Z1819,Z1819⟩,Z3645,(R Z5195 u86 86)⟩,⟨⟨(R u1 Z814 1),Z6751,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7633 u88 88),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R Z4051 u84 84),(R Z5326 u127 127)⟩,⟨⟨(R u7 Z1148 7),Z6884,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2407,(R (R Z4936 u86 86) u127 127),(R (R Z5448 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5480 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6922,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),Z4984⟩,⟨⟨(R u71 Z329 71),(R (R Z5667 u100 100) u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1604 u127 127),(R (R Z7197 u80 80) u104 104),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z3353,(R (R Z5096 u84 84) u114 114)⟩,⟨⟨(R u12 Z563 12),(R Z5797 u115 115),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1925,(R Z7490 u88 88),Z1925,Z1925⟩,Z3713,(R Z5240 u86 86)⟩,⟨⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z6790 u80 80),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z2219,Z7748,Z2219,Z2219⟩,Z4278,(R Z5366 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5592 u100 100) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1349,Z7013,Z1349,Z1349⟩,Z2632,(R (R Z5011 u102 102) u127 127)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1694 65),Z7248,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3458,(R (R (R Z5137 u84 84) u100 100) u127 127)⟩,⟨⟨Z652,(R (R Z5838 u114 114) u115 115),Z652,Z652⟩,⟨(R u71 Z2016 71),Z7527,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3778,(R Z5269 u86 86)⟩,⟨⟨Z972,(R Z6813 u104 104),Z972,Z972⟩,⟨Z2244,Z7799,Z2244,Z2244⟩,(R Z4474 u100 100),(R Z5386 u117 117)⟩⟩,⟨⟨⟨Z164,(R Z5613 u117 117),Z164,Z164⟩,⟨Z1391,(R Z7074 u80 80),Z1391,Z1391⟩,(R u121 Z2957 121),(R (R Z5046 u114 114) u127 127)⟩,⟨⟨Z483,(R (R Z5731 u102 102) u127 127),Z483,Z483⟩,⟨(R (R Z1762 u100 100) u114 114),Z7287,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z3569,(R (R Z5161 u84 84) u117 117)⟩,⟨⟨(R u7 Z719 7),Z6732,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u121 Z2115 121),Z7589,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3835,(R (R (R Z5298 u86 86) u114 114) u115 115)⟩,⟨⟨Z1079,(R Z6847 u119 119),Z1079,Z1079⟩,(R (R Z2316 u46 46) u61 61),(R Z4906 u84 84),(R (R Z5414 u117 117) u127 127)⟩⟩,⟨⟨⟨Z269,(R Z5637 u127 127),Z269,Z269⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z7107 u88 88),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R u124 (R u116 Z3117 116) 124),(R (R Z5077 u84 84) u102 102)⟩,⟨⟨Z545,(R Z5764 u117 117),Z545,Z545⟩,⟨Z1825,(R (R (R Z7439 u80 80) u88 88) u104 104),Z1825,Z1825⟩,Z3658,(R Z5199 u86 86)⟩,⟨⟨(R u65 Z840 65),Z6756,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2171,(R (R Z7692 u88 88) u104 104),Z2171,Z2171⟩,(R Z4128 u84 84),Z5344⟩,⟨⟨(R u71 Z1172 71),Z6888,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2428,Z4944,(R Z5456 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16923 ok16923)
