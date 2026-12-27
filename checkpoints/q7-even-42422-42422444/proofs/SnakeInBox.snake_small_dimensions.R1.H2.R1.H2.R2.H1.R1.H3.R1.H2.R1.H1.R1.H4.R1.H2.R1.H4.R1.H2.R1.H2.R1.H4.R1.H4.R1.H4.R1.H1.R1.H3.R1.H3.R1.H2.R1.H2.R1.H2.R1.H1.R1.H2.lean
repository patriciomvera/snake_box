import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s24887 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1053936877918584872) (lf 155653) (lf 155653)) (node (lf 31338833174537) (lf 1117018065604477004) (lf 31338833174537) (lf 31338833174537)) (node (lf 14966972619) (lf 6789140490831622602772) (lf 14966972619) (lf 14966972619)) (lf 3522845)) (node (node (lf 1155211) (lf 1116991675177533484) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 6124949611188743929864) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 909811792090497050) (lf 1794139) (lf 1794139)) (lf 3195211)) (node (node (lf 10182981046450943836164) (lf 1117010367412355124) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639157) (lf 7305676339897124077576) (lf 12416639157) (lf 12416639157)) (node (lf 15369543845) (lf 7231889378995314442276) (lf 15369543845) (lf 15369543845)) (lf 9328721960)) (node (node (lf 10671579287) (lf 8412679170193105797178) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276964839618) (lf 6493992581253686394892) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1859763) (lf 8781478938181588418608) (lf 1859763) (lf 1859763)) (lf 16644833287))) (node (node (node (lf 1597579) (lf 131953878057000) (lf 1597579) (lf 1597579)) (node (lf 129205167038635) (lf 1080989269122383956) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698569875) (lf 7231952420594004721684) (lf 14698569875) (lf 14698569875)) (lf 3457321)) (node (node (lf 7527046280383705464964) (lf 1008922876306948140) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550856883) (lf 81372987424776) (lf 12550856883) (lf 12550856883)) (node (lf 1794261) (lf 8191183115727181119514) (lf 1794261) (lf 1794261)) (lf 3440987)) (node (node (lf 12282224791) (lf 1080992565509832756) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276715) (lf 7453367386077380771848) (lf 105015911276715) (lf 105015911276715)) (node (lf 15503777959) (lf 7453367401470543560740) (lf 15503777959) (lf 15503777959)) (lf 136351522545716)) (node (node (lf 15235063971) (lf 981896874993221704) (lf 15235063971) (lf 15235063971)) (node (lf 118211393151171) (lf 7453250294686092181516) (lf 118211393151171) (lf 118211393151171)) (node (lf 1117028512710705334) (lf 111063023042616) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 774704900767809564))) (node (node (node (lf 10000343173) (lf 123159530078248) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 136355549724758) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775720983) (lf 84672461881366) (lf 52232775720983) (lf 52232775720983)) (lf 3391797)) (node (node (lf 1433759) (lf 1117019162968637484) (lf 1433759) (lf 1433759)) (node (lf 101167217918116) (lf 6789095448238279049224) (lf 101167217918116) (lf 101167217918116)) (node (lf 122610245099727) (lf 891803990382395424) (lf 122610245099727) (lf 122610245099727)) (lf 3359083)) (node (node (lf 101165137297544) (lf 1008922876978036790) (lf 101165137297544) (lf 101165137297544)) (node (lf 860289795624386718) (lf 7453151215494289850380) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13355938164155175485482) (lf 7305703377987562766374) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 15033491528)) (node (node (lf 99517413499043) (lf 123159932780616) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979639883) (lf 8191264172823892541452) (lf 58829979639883) (lf 58829979639883)) (node (lf 3318163) (lf 122058944790596) (lf 3318163) (lf 3318163)) (lf 1008906382558543900))) (node (node (node (lf 1237127) (lf 128657893703720) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 136354744500324) (lf 11879702699) (lf 11879702699)) (node (lf 9076798002144061571222) (lf 7453250300183650320406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3440955)) (node (node (lf 1812111379) (lf 136351522029620) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 7453223270889304653832) (lf 105015642841239) (lf 105015642841239)) (node (lf 15772459235) (lf 909835981346619424) (lf 15772459235) (lf 15772459235)) (lf 3187075)) (node (node (lf 6862900449933387776138) (lf 136355549462582) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235342531) (lf 7453178237092054122508) (lf 15235342531) (lf 15235342531)) (node (lf 131407411994799) (lf 111061815083046) (lf 131407411994799) (lf 131407411994799)) (lf 136353669611531)) (node (node (lf 56628003266595) (lf 1008922878454431820) (lf 56628003266595) (lf 56628003266595)) (node (lf 42336231399437) (lf 7969687075554907602964) (lf 42336231399437) (lf 42336231399437)) (lf 3326223) (lf 1008926173768138780)))) (node (node (node (node (lf 548883) (lf 981883680853491752) (lf 548883) (lf 548883)) (node (lf 31339370061833) (lf 1008923978502946900) (lf 31339370061833) (lf 31339370061833)) (node (lf 16040845519) (lf 7969732111551181389844) (lf 16040845519) (lf 16040845519)) (lf 3277089)) (node (node (lf 1155085) (lf 837764093523214380) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 7453115184498247565320) (lf 16174686381) (lf 16174686381)) (node (lf 1558297154224209946) (lf 6789140494130157486106) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3490125)) (node (node (lf 10537312389) (lf 1080983769416679476) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 8781415865796572561416) (lf 16711622839) (lf 16711622839)) (node (lf 13208400242012121219142) (lf 7453277329477995986980) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 16107266088)) (node (node (lf 14966579351) (lf 8486484160886587736122) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 7305649320498383061004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 974951) (lf 107763951239216) (lf 974951) (lf 974951)) (lf 131956697292900))) (node (node (node (lf 7158066364012550996100) (lf 117653516124200) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695816810634) (lf 1117021364676280404) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1531272257522515988) (lf 8191183112428646236180) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3260715)) (node (node (lf 9961593105863934033926) (lf 8412679162496524402732) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12550824083) (lf 6272568599774962565128) (lf 12550824083) (lf 12550824083)) (node (lf 1843405) (lf 111061009776666) (lf 1843405) (lf 1843405)) (lf 3318163)) (node (node (lf 118209782210711) (lf 1008908583326662710) (lf 118209782210711) (lf 118209782210711)) (node (lf 104466155454634) (lf 111059801817096) (lf 104466155454634) (lf 104466155454634)) (node (lf 16712081639) (lf 7453376408669798318116) (lf 16712081639) (lf 16712081639)) (lf 123157516566539)) (node (node (lf 12013887651) (lf 136353132675144) (lf 12013887651) (lf 12013887651)) (node (lf 963883583311200390) (lf 7231952416195958210572) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 909407) (lf 122058139484216) (lf 909407) (lf 909407)) (lf 131951864643612))) (node (node (node (lf 11074117765) (lf 131955623100456) (lf 11074117765) (lf 11074117765)) (node (lf 96768634470564) (lf 131956429504602) (lf 96768634470564) (lf 96768634470564)) (node (lf 103367511432038939215151174) (lf 10066591766) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522869)) (node (node (lf 1187857) (lf 8412535051706494795828) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 7453178234893030866952) (lf 1499191) (lf 1499191)) (node (lf 1008928926708908190) (lf 1071947978161569824) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506539)) (node (node (lf 118759605059720) (lf 1117010367546572854) (lf 118759605059720) (lf 118759605059720)) (node (lf 1556656) (lf 8781316788803793485836) (lf 1556656) (lf 1556656)) (node (lf 130857656139946) (lf 7453313359374526644262) (lf 130857656139946) (lf 130857656139946)) (lf 128652189450312)) (node (node (lf 125906229502117) (lf 128657893703752) (lf 125906229502117) (lf 125906229502117)) (node (lf 129206509478091) (lf 6051207677487115059220) (lf 129206509478091) (lf 129206509478091)) (node (lf 3227913) (lf 122059079008326) (lf 3227913) (lf 3227913)) (lf 918820090991411228))) (node (node (node (lf 40134926016521) (lf 131956696973352) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745452199) (lf 131957100642410) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 7453340372176197894166) (lf 1777753) (lf 1777753)) (lf 3211583)) (node (node (lf 12013707411) (lf 8633995059783214399540) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 8781388844198808289288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007363) (lf 999917870841004064) (lf 15504007363) (lf 15504007363)) (lf 3383707)) (node (node (lf 8043618172539877081226) (lf 123157785149498) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 738667307118886924) (lf 1613893) (lf 1613893)) (node (lf 1080995317645164718) (lf 122056931524646) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1035945568885194763)) (node (node (lf 88859811120685952352403462) (lf 1117010369022967884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 747678904554356756) (lf 112713566560397) (lf 112713566560397)) (lf 3211543) (lf 1053965468576858140)))) (node (node (node (node (lf 1204357) (lf 136351521865768) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 1117012568583127124) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 7305658332095684329492) (lf 6107603027) (lf 6107603027)) (lf 3260709)) (node (node (lf 81000834017446539126980612) (lf 123156845625388) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 5682263782215928414216) (lf 1466419) (lf 1466419)) (node (lf 14698569931) (lf 7453232287984164061210) (lf 14698569931) (lf 14698569931)) (lf 3424597)) (node (node (lf 14295670933) (lf 1053965470187470900) (lf 14295670933) (lf 14295670933)) (node (lf 2039993) (lf 96766150443016) (lf 2039993) (lf 2039993)) (node (lf 16040911075) (lf 7305739405685070168100) (lf 16040911075) (lf 16040911075)) (lf 94562832187399)) (node (node (lf 19327623184) (lf 1035951072080609338) (lf 19327623184) (lf 19327623184)) (node (lf 56629748359235) (lf 8781388846397831544844) (lf 56629748359235) (lf 56629748359235)) (node (lf 7986798647) (lf 7969903263730184568880) (lf 7986798647) (lf 7986798647)) (lf 136354743804004))) (node (node (node (lf 2483101701) (lf 16106717224) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 1117012568717344854) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 107762072190996) (lf 117112149942421) (lf 117112149942421)) (lf 3457325)) (node (node (lf 1433745) (lf 1117012565898772524) (lf 1433745) (lf 1433745)) (node (lf 31339638464533) (lf 82472499068936) (lf 31339638464533) (lf 31339638464533)) (node (lf 1679517) (lf 828752495148040224) (lf 1679517) (lf 1679517)) (lf 3424613)) (node (node (lf 14563860629) (lf 1026920777310076982) (lf 14563860629) (lf 14563860629)) (node (lf 1564735) (lf 130851011411976) (lf 1564735) (lf 1564735)) (node (lf 16644964582) (lf 7969903257133114802212) (lf 16644964582) (lf 16644964582)) (lf 102263910105146)) (node (node (lf 29140078370853) (lf 1053958868151468104) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489704943750) (lf 8191183108030599725068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 3162371) (lf 7453367415764194721854) (lf 3162371) (lf 3162371)) (lf 8412490002516081475612))) (node (node (node (lf 13221798021) (lf 136353803845672) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 1117018066544001114) (lf 3288719403) (lf 3288719403)) (node (lf 122610110881991) (lf 6789140491931134230550) (lf 122610110881991) (lf 122610110881991)) (lf 3473719)) (node (node (lf 2214731785) (lf 1116994974249336884) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 909801896485847048) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101313240) (lf 855785088431357984) (lf 15101313240) (lf 15101313240)) (lf 3359091)) (node (node (lf 50031738724379) (lf 1026943872557416502) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 82472767504396) (lf 4765294659) (lf 4765294659)) (node (lf 1957999) (lf 7453340380972290916390) (lf 1957999) (lf 1957999)) (lf 136353133158476)) (node (node (lf 1026919682631049378) (lf 131956696973384) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 129207314800843) (lf 6051225691885624573972) (lf 129207314800843) (lf 129207314800843)) (node (lf 3195149) (lf 130855440597066) (lf 3195149) (lf 3195149)) (lf 136349911416860))) (node (node (node (lf 9740205152082650513412) (lf 131957099675688) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040452263) (lf 136355549839460) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930391) (lf 118757322850326) (lf 136904298930391) (lf 136904298930391)) (lf 3547567)) (node (node (lf 14161207443) (lf 8412670159695316156468) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 7305658325498614562824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 7231871364596804927524) (lf 1876069) (lf 1876069)) (lf 123155772399644)) (node (node (lf 15944730714125) (lf 8043699252721969889338) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 855760899175350284) (lf 55531042054213) (lf 55531042054213)) (node (lf 811091) (lf 101166478721066) (lf 811091) (lf 811091)) (lf 136354072313867)) (node (node (lf 1035927981061849222) (lf 1080983771027292236) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 891794094777696276) (lf 1695823) (lf 1695823)) (lf 3326231) (lf 1117018062383251484)))) (node (node (node (node (lf 1335431) (lf 131953609588776) (lf 1335431) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 131956429455444) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698602707) (lf 7231889370199221420052) (lf 14698602707) (lf 14698602707)) (lf 3227943)) (node (node (lf 95118293049477) (lf 136350985158700) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 6493920521460625080328) (lf 12282405043) (lf 12282405043)) (node (lf 122610245001371) (lf 7010591495007622332442) (lf 122610245001371) (lf 122610245001371)) (lf 3359063)) (node (node (lf 1252047976952643590) (lf 8634103146174271488052) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1414164371814629418) (lf 8191183105831576469512) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16040911047) (lf 8781478931584518651940) (lf 16040911047) (lf 16040911047)) (lf 136350984929291)) (node (node (lf 2886000675) (lf 1117018064396517434) (lf 2886000675) (lf 2886000675)) (node (lf 47834057990211) (lf 91268860657676) (lf 47834057990211) (lf 47834057990211)) (node (lf 16712130743) (lf 107764488110136) (lf 16712130743) (lf 16712130743)) (lf 136355146457194))) (node (node (node (lf 4630618117) (lf 1026932871938015272) (lf 4630618117) (lf 4630618117)) (node (lf 1351106279510458404) (lf 131956429471830) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295802005) (lf 111060607123476) (lf 14295802005) (lf 14295802005)) (lf 3244337)) (node (node (lf 1695883) (lf 131956429127724) (lf 1695883) (lf 1695883)) (node (lf 1387137825643986964) (lf 693629111553441800) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376087639) (lf 972867685371379744) (lf 6376087639) (lf 6376087639)) (lf 3359079)) (node (node (lf 12416360585) (lf 1008918478931460150) (lf 12416360585) (lf 12416360585)) (node (lf 12819325103) (lf 6789068428839538032652) (lf 12819325103) (lf 12819325103)) (node (lf 1630363545429098570) (lf 8781623046772594769956) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 136351925231674)) (node (node (lf 88253503491431971867082756) (lf 1035945568885194824) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933166948361) (lf 107761535320076) (lf 48933166948361) (lf 48933166948361)) (node (lf 3227907) (lf 108864805060676) (lf 3227907) (lf 3227907)) (lf 8412526031313100505116))) (node (node (node (lf 188423) (lf 131956025802792) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 136355549757530) (lf 4228243499) (lf 4228243499)) (node (lf 135804653068439) (lf 8781388851895389683734) (lf 135804653068439) (lf 135804653068439)) (lf 3277113)) (node (node (lf 11879456909) (lf 123157382496308) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091763) (lf 6493992579054663139336) (lf 105015777091763) (lf 105015777091763)) (node (lf 7181492323) (lf 12348489760) (lf 7181492323) (lf 7181492323)) (lf 3506547)) (node (node (lf 102815008792731) (lf 136354475720758) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161584323) (lf 6789095450437302304780) (lf 14161584323) (lf 14161584323)) (node (lf 132507192090799) (lf 8191237165519779430438) (lf 132507192090799) (lf 132507192090799)) (lf 123159530496084)) (node (node (lf 1026919682631049348) (lf 136354877718600) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8634058124478226456714) (lf 7231817312605183361044) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3211535) (lf 1008922875233206300))) (node (node (node (lf 106507) (lf 7896017206044386557996) (lf 106507) (lf 106507)) (node (lf 11215841098488869093392) (lf 5534653800828964536328) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101272277) (lf 828746997589868570) (lf 15101272277) (lf 15101272277)) (lf 3227975)) (node (node (lf 29139004465171) (lf 8043744285419708792884) (lf 29139004465171) (lf 29139004465171)) (node (lf 171527639580724) (lf 8191102041038283653128) (lf 171527639580724) (lf 171527639580724)) (node (lf 1603336999258325028) (lf 7969741127546529169444) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 136349911932956)) (node (node (lf 10537361557) (lf 1008922877246472250) (lf 10537361557) (lf 10537361557)) (node (lf 125907840311491) (lf 9395503116) (lf 125907840311491) (lf 125907840311491)) (node (lf 2023651) (lf 8781541985277836836906) (lf 2023651) (lf 2023651)) (lf 125359359090788)) (node (node (lf 31338833174565) (lf 1053965471798083660) (lf 31338833174565) (lf 31338833174565)) (node (lf 6375989319) (lf 999880487445200916) (lf 6375989319) (lf 6375989319)) (lf 3277083) (lf 136355549249564))))) (node (node (node (node (node (lf 286725) (lf 136350984929320) (lf 286725) (lf 286725)) (node (lf 31339370061861) (lf 1117019165116121164) (lf 31339370061861) (lf 31339370061861)) (node (lf 16040714443) (lf 7231862348601457147924) (lf 16040714443) (lf 16040714443)) (lf 3178785)) (node (node (lf 1269899) (lf 819749695013699628) (lf 1269899) (lf 1269899)) (node (lf 132503030849709) (lf 6272523563778688778248) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909840411) (lf 10335027226) (lf 52232909840411) (lf 52232909840411)) (lf 3342667)) (node (node (lf 10537312403) (lf 1008926175378751540) (lf 10537312403) (lf 10537312403)) (node (lf 136901614297269) (lf 7453250292487068925960) (lf 136901614297269) (lf 136901614297269)) (node (lf 125909249589412) (lf 7969759141945038684196) (lf 125909249589412) (lf 125909249589412)) (lf 117656804573224)) (node (node (lf 12819095707) (lf 1117010367815008314) (lf 12819095707) (lf 12819095707)) (node (lf 954875284410613892) (lf 6789140486433576091660) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1728691) (lf 7305766433879904206896) (lf 1728691) (lf 1728691)) (lf 16644833415))) (node (node (node (lf 1335443) (lf 136351924568104) (lf 1335443) (lf 1335443)) (node (lf 129205167022243) (lf 1117018066141347924) (lf 129205167022243) (lf 129205167022243)) (node (lf 8043744303020015894674) (lf 7305739396888977145876) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162411)) (node (node (lf 7527046286980976582794) (lf 8486457131592242069548) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388643) (lf 675614713043927048) (lf 12282388643) (lf 12282388643)) (node (lf 1794253) (lf 7453340374375221149722) (lf 1794253) (lf 1794253)) (lf 3473755)) (node (node (lf 14429708439) (lf 1117021362528796724) (lf 14429708439) (lf 14429708439)) (node (lf 105015911276699) (lf 107761266884616) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076870067985174806694) (lf 107763145932836) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 136351521865739)) (node (node (lf 11476983971) (lf 123158993141832) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 93467883945996) (lf 127007486173379) (lf 127007486173379)) (node (lf 16712130777) (lf 7969903268128231079992) (lf 16712130777) (lf 16712130777)) (lf 810733698323644444))) (node (node (node (lf 11074084997) (lf 1026937269984591912) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 1026943874973335642) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 738672804677025814) (lf 48934106488855) (lf 48934106488855)) (lf 3424565)) (node (node (lf 1695903) (lf 1117021361991925804) (lf 1695903) (lf 1695903)) (node (lf 101167217918100) (lf 7010456377123196321800) (lf 101167217918100) (lf 101167217918100)) (node (lf 122610245099679) (lf 909818389160312864) (lf 122610245099679) (lf 122610245099679)) (lf 3391851)) (node (node (lf 118757323341960) (lf 8634031089679745056822) (lf 118757323341960) (lf 118757323341960)) (node (lf 12819308721) (lf 81373255860236) (lf 12819308721) (lf 12819308721)) (node (lf 131407411962027) (lf 7453277330577507614758) (lf 131407411962027) (lf 131407411962027)) (lf 15032975371)) (node (node (lf 125905692565667) (lf 136354072313928) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 8781559983183671934988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3383707) (lf 111063962566726) (lf 3383707) (lf 3383707)) (lf 1116992773615435804))) (node (node (node (lf 1368199) (lf 16107962408) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 1053968771675144294) (lf 11879702695) (lf 11879702695)) (node (lf 9076770979996205891734) (lf 7453277321781414592534) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3473723)) (node (node (lf 1812127763) (lf 7822338320538517733428) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 90169080578056) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789635) (lf 13288128544) (lf 15369789635) (lf 15369789635)) (lf 3219847)) (node (node (lf 8043492070650799079562) (lf 918836583665827898) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161633475) (lf 84671790792716) (lf 14161633475) (lf 14161633475)) (node (lf 1080995317913796814) (lf 7969903258232626429990) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 136353670062164)) (node (node (lf 56628540203047) (lf 8486457149184428113996) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495237412451287052) (lf 8191048004439824875540) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3195157) (lf 1117012564825030684)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123157382332456) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920724719606218145828) (lf 1117010369559838804) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1071978770998051014) (lf 8191093040436098662420) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3293473)) (node (node (lf 42334217805837) (lf 918828887084433452) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030833297) (lf 76974940848136) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558295504352788506) (lf 7453223280784909303834) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3539277)) (node (node (lf 12147990677) (lf 1117012566435643444) (lf 12147990677) (lf 12147990677)) (node (lf 1515701) (lf 6789194527430081380360) (lf 1515701) (lf 1515701)) (node (lf 13208400242012121219110) (lf 7969786163542802956324) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 16644104232)) (node (node (lf 14966841503) (lf 1080983769819332666) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276964839556) (lf 7453223273088327909388) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 974935) (lf 7453376415266868084784) (lf 974935) (lf 974935)) (lf 136354743484423))) (node (node (node (lf 1089541) (lf 15032975400) (lf 1089541) (lf 1089541)) (node (lf 8633913990596238000266) (lf 136355549708372) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1531270608053633044) (lf 7231979442191768993812) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3309867)) (node (node (lf 1187979) (lf 1117010366875484204) (lf 1187979) (lf 1187979)) (node (lf 6863008549520194945170) (lf 6789077433839769534472) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843357) (lf 8191327230915257237530) (lf 1843357) (lf 1843357)) (lf 3514795)) (node (node (lf 7896026205551422750854) (lf 1116994974383554614) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 104466155454618) (lf 7969903241739952013320) (lf 104466155454618) (lf 104466155454618)) (node (lf 16712081637) (lf 108862657576996) (lf 16712081637) (lf 16712081637)) (lf 136351656763446)) (node (node (lf 15235113123) (lf 123159530078280) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 7305739392490930634764) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 909375) (lf 130854232637496) (lf 909375) (lf 909375)) (lf 136349911154716))) (node (node (node (lf 13221601413) (lf 136353669611560) (lf 13221601413) (lf 13221601413)) (node (lf 96768634470540) (lf 136354476015706) (lf 96768634470540) (lf 96768634470540)) (node (lf 103367511432038939215151126) (lf 6125057705276382412822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3359031)) (node (node (lf 1140957193) (lf 8633895980591412068404) (lf 1140957193) (lf 1140957193)) (node (lf 34638441930791) (lf 84671522357256) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008928926440472734) (lf 909820588183601184) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3539307)) (node (node (lf 118759605043336) (lf 1008926175512969270) (lf 118759605043336) (lf 118759605043336)) (node (lf 12752191664) (lf 675616912067182604) (lf 12752191664) (lf 12752191664)) (node (lf 130857655943338) (lf 101166210285606) (lf 130857655943338) (lf 130857655943338)) (lf 16644104264)) (node (node (lf 125905692565637) (lf 16107962440) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206375243971) (lf 7231799298206673846292) (lf 129206375243971) (lf 129206375243971)) (node (lf 3260681) (lf 130855172161606) (lf 3260681) (lf 3260681)) (lf 981870486714122268))) (node (node (node (lf 9740061023700435124228) (lf 136354743484456) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819226795) (lf 136355147153514) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603593) (lf 107762206408726) (lf 48934106603593) (lf 48934106603593)) (lf 3244351)) (node (node (lf 14161191059) (lf 1117004869854134324) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 6272640657369000624136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007331) (lf 6272640672762163413028) (lf 15504007331) (lf 15504007331)) (lf 3473791)) (node (node (lf 1286173) (lf 1026922976333332538) (lf 1286173) (lf 1286173)) (node (lf 55531042021443) (lf 747674506507845644) (lf 55531042021443) (lf 55531042021443)) (node (lf 1076488969238724782) (lf 7305703380186586021930) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 136353804247126)) (node (node (lf 127005875298467) (lf 1008926176989364300) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980237) (lf 828743699054985236) (lf 13758980237) (lf 13758980237)) (lf 3227927) (lf 131956428996636)))) (node (node (node (node (lf 1335429) (lf 100060390408232) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 1026943874570682452) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933443) (lf 7453232284685629177876) (lf 5704933443) (lf 5704933443)) (lf 3309861)) (node (node (lf 81000834017453136398098442) (lf 1026915279751938092) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3691421747) (lf 666607513789169672) (lf 3691421747) (lf 3691421747)) (node (lf 14698569883) (lf 91269800181786) (lf 14698569883) (lf 14698569883)) (lf 3473749)) (node (node (lf 7822230220957683957892) (lf 131956429193268) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1531963) (lf 7231952413996934955016) (lf 1531963) (lf 1531963)) (node (lf 15504007367) (lf 7453313358275015016484) (lf 15504007367) (lf 15504007367)) (lf 94562832187403)) (node (node (lf 1335331) (lf 131956429242426) (lf 1335331) (lf 1335331)) (node (lf 47834058006599) (lf 6789149493632830849036) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986667575) (lf 8191264192615101841456) (lf 7986667575) (lf 7986667575)) (lf 136354877718539))) (node (node (node (lf 4630585349) (lf 16643588136) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 1026943874704900182) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564368581) (lf 8191237155624174780436) (lf 14564368581) (lf 14564368581)) (lf 3506477)) (node (node (lf 1695889) (lf 1026943871886327852) (lf 1695889) (lf 1695889)) (node (lf 1387139475112869924) (lf 7969669054559328321544) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1008926177527169180) (lf 891802890870751264) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3457381)) (node (node (lf 12416376969) (lf 131953609736246) (lf 12416376969) (lf 12416376969)) (node (lf 4228341815) (lf 8781623031379431981064) (lf 4228341815) (lf 4228341815)) (node (lf 16644964580) (lf 8191264186018032074788) (lf 16644964580) (lf 16644964580)) (lf 1053944576715079738)) (node (node (lf 55528357437477) (lf 136353669611592) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964805) (lf 7453340366678639755276) (lf 48933166964805) (lf 48933166964805)) (node (lf 3187075) (lf 7453376422963449479230) (lf 3187075) (lf 3187075)) (lf 8633850931400998748188))) (node (node (node (lf 7231862348606289805445) (lf 123159932780584) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719399) (lf 1080990369036681306) (lf 3288719399) (lf 3288719399)) (node (lf 135804250415303) (lf 7231862349700968775702) (lf 135804250415303) (lf 135804250415303)) (lf 3178809)) (node (node (lf 3288473609) (lf 918833285130944564) (lf 3288473609) (lf 3288473609)) (node (lf 93696104730989123407855654) (lf 9127067656) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1859683) (lf 882806686598234144) (lf 1859683) (lf 1859683)) (lf 3391859)) (node (node (lf 10404224881745549475850) (lf 1035951071812173878) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 5033746499) (lf 6051225687487578062860) (lf 5033746499) (lf 5033746499)) (node (lf 7449960551) (lf 7305793449980110340134) (lf 7449960551) (lf 7449960551)) (lf 136353132675083)) (node (node (lf 1026915284114751620) (lf 136354743484488) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314768067) (lf 6125012668180596998164) (lf 129207314768067) (lf 129207314768067)) (node (lf 3244301) (lf 122060286967896) (lf 3244301) (lf 3244301)) (lf 1008918477186629660))) (node (node (node (lf 9740205152083120300038) (lf 136355146186792) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16040583343) (lf 136355549855846) (lf 16040583343) (lf 16040583343)) (node (lf 15101272279) (lf 122055857782806) (lf 15101272279) (lf 15101272279)) (lf 3195205)) (node (node (lf 12013756563) (lf 8486457135990288580660) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 7453232278088559411208) (lf 1515577) (lf 1515577)) (node (lf 195719848542276) (lf 7305658340891777351716) (lf 195719848542276) (lf 195719848542276)) (lf 123155771523083)) (node (node (lf 18143888187405) (lf 1008918479199895610) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 882782497342226444) (lf 55531042086981) (lf 55531042086981)) (node (lf 811059) (lf 8191183124523274141738) (lf 811059) (lf 811059)) (lf 136354072715354)) (node (node (lf 1035927981531652230) (lf 1117012568046256204) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 909808493555613716) (lf 5302214727) (lf 5302214727)) (lf 3162395) (lf 8634112140179386712092)))) (node (node (node (node (lf 1597575) (lf 136351656099880) (lf 1597575) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 136354475966548) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134467) (lf 7453250299084138692628) (lf 14430134467) (lf 14430134467)) (lf 3260711)) (node (node (lf 112711552835717) (lf 1008918478260371500) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550840499) (lf 6789068426640514777096) (lf 12550840499) (lf 12550840499)) (node (lf 120410684874907) (lf 7305739400187512029210) (lf 120410684874907) (lf 120410684874907)) (lf 3424599)) (node (node (lf 1252047979033059334) (lf 1117018063993864244) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 1414164371814629402) (lf 8781478916191355863048) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16040911015) (lf 7453340379872779288612) (lf 16040911015) (lf 16040911015)) (lf 136350985707564)) (node (node (lf 11208532131) (lf 1117019163908161594) (lf 11208532131) (lf 11208532131)) (node (lf 56630151012419) (lf 8191102043237306908684) (lf 56630151012419) (lf 56630151012419)) (node (lf 16577781975) (lf 8781532985775163473976) (lf 16577781975) (lf 16577781975)) (lf 16644964487))) (node (node (node (lf 2483200005) (lf 131955086164008) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279510458380) (lf 136354475982934) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 972894631594852500) (lf 118757188632596) (lf 972894631594852500) (lf 972894631594852500)) (lf 3260721)) (node (node (lf 1302663) (lf 136354475638828) (lf 1302663) (lf 1302663)) (node (lf 1387139475112755220) (lf 6051225685288554807304) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 6376054863) (lf 765703198936973344) (lf 6376054863) (lf 6376054863)) (lf 3408231)) (node (node (lf 14563844233) (lf 8412634131997808754742) (lf 14563844233) (lf 14563844233)) (node (lf 12819325087) (lf 7010429357724455305228) (lf 12819325087) (lf 12819325087)) (node (lf 1630363545429098538) (lf 6789167522324991524902) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 112159514787912)) (node (node (lf 88255274378863047984037892) (lf 1053959967663112264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101460469257547055112) (lf 7453376395475658784780) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 3260675) (lf 8191246189211708604484) (lf 3260675) (lf 3260675)) (lf 8633886960198017777692))) (node (node (node (lf 319495) (lf 136354072313896) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 1035953273654001764) (lf 7449468971) (lf 7449468971)) (node (lf 135804116066455) (lf 7231871356900223533078) (lf 135804116066455) (lf 135804116066455)) (lf 3309881)) (node (node (lf 11879456905) (lf 1026919677798449204) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091751) (lf 6789140484234552836104) (lf 105015777091751) (lf 105015777091751)) (node (lf 6913024067) (lf 999900278654697504) (lf 6913024067) (lf 6913024067)) (lf 3539315)) (node (node (lf 102814874558611) (lf 1117018064128081974) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 7010456379322219577356) (lf 15235326147) (lf 15235326147)) (node (lf 132507192058063) (lf 108862791794726) (lf 132507192058063) (lf 132507192058063)) (lf 1035944469373550603)) (node (node (lf 1368103) (lf 131957099675720) (lf 1368103) (lf 1368103)) (node (lf 8634058123378647646346) (lf 7305604288900155785236) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3244303) (lf 1117009266290098204))) (node (node (node (lf 221195) (lf 8043591158634331406380) (lf 221195) (lf 221195)) (node (lf 11215841098488869093392) (lf 5682227753418909384712) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711885013) (lf 855768595756744730) (lf 16711885013) (lf 16711885013)) (lf 3260743)) (node (node (lf 29139004465157) (lf 1008923976355463220) (lf 29139004465157) (lf 29139004465157)) (node (lf 171527639580712) (lf 8781397851398063046664) (lf 171527639580712) (lf 171527639580712)) (node (lf 195719848296484) (lf 8191102056431446442020) (lf 195719848296484) (lf 195719848296484)) (lf 136349911056395)) (node (node (lf 10537361549) (lf 1117009268303364154) (lf 10537361549) (lf 10537361549)) (node (lf 125908377182403) (lf 972854491231813644) (lf 125908377182403) (lf 125908377182403)) (node (lf 2023635) (lf 111062083518506) (lf 2023635) (lf 2023635)) (lf 126458870685798)) (node (node (lf 22542605918217) (lf 131956429389900) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 1071938082556870676) (lf 7449731143) (lf 7449731143)) (lf 3293467) (lf 94562832187432))))) (node (node (node (node (node (lf 155659) (lf 98960878764072) (lf 155659) (lf 155659)) (node (lf 26940786647049) (lf 1117021364139409484) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 7453223277486374420500) (lf 14966972615) (lf 14966972615)) (lf 3211553)) (node (node (lf 1400971) (lf 1008906383632285740) (lf 1400971) (lf 1400971)) (node (lf 16174686383) (lf 6493884492663606050824) (lf 16174686383) (lf 16174686383)) (node (lf 1558297154224275530) (lf 972862187813208090) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440973)) (node (node (lf 12147925139) (lf 8412697181293080428596) (lf 12147925139) (lf 12147925139)) (node (lf 1515703) (lf 93467615510536) (lf 1515703) (lf 1515703)) (node (lf 1892455) (lf 6789194542823244169252) (lf 1892455) (lf 1892455)) (lf 15033491496)) (node (node (lf 14966579355) (lf 1008926175781404730) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878448541828) (lf 7010501415318493364236) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135255098540210) (lf 7453340386469849055280) (lf 135255098540210) (lf 135255098540210)) (lf 16644833291))) (node (node (node (lf 1597587) (lf 112155286896680) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 8634112170965712289876) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1744981) (lf 7453313349478921994260) (lf 1744981) (lf 1744981)) (lf 3195179)) (node (node (lf 7527046286980775231620) (lf 8634031084182186917932) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 6051207670890045292552) (lf 12282388627) (lf 12282388627)) (node (lf 1794205) (lf 107762474844186) (lf 1794205) (lf 1794205)) (lf 3490139)) (node (node (lf 14429905047) (lf 136355549446196) (lf 14429905047) (lf 14429905047)) (node (lf 105015911211163) (lf 108860778528776) (lf 105015911211163) (lf 105015911211163)) (node (lf 16175128805) (lf 8191237164420267802660) (lf 16175128805) (lf 16175128805)) (lf 136351522578484)) (node (node (lf 12013854883) (lf 1026932871938015304) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 7453277316283856453644) (lf 127008023044291) (lf 127008023044291)) (node (lf 16711884985) (lf 8191264197013148352568) (lf 16711884985) (lf 16711884985)) (lf 123155771621404))) (node (node (node (lf 13221568645) (lf 1035944469373550632) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 1035951074228093018) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641470535) (lf 747680004065984534) (lf 52232641470535) (lf 52232641470535)) (lf 3473717)) (node (node (lf 1695919) (lf 136355549380652) (lf 1695919) (lf 1695919)) (node (lf 99517749035156) (lf 7231817306008113594376) (lf 99517749035156) (lf 99517749035156)) (node (lf 1008928926708973774) (lf 11140382752) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3441003)) (node (node (lf 118759605059732) (lf 1117009268034928694) (lf 118759605059732) (lf 118759605059732)) (node (lf 12752191664) (lf 7969660049559096819724) (lf 12752191664) (lf 12752191664)) (node (lf 131407411765419) (lf 7231952430489609371686) (lf 131407411765419) (lf 131407411765419)) (lf 15033524296)) (node (node (lf 125906229436579) (lf 125359358771272) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291233317385788735498) (lf 130851279847436) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3178761) (lf 8781560015069509140550) (lf 3178761) (lf 3178761)) (lf 1008908581581832220))) (node (node (node (lf 1630343) (lf 16644833320) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 131956832206950) (lf 12819243183) (lf 12819243183)) (node (lf 9076798002144061472918) (lf 7453313350578433622038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3506491)) (node (node (lf 10134659219) (lf 8043699249423435006004) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322647) (lf 7969732104954111623176) (lf 135802505322647) (lf 135802505322647)) (node (lf 15369789603) (lf 972886377069330464) (lf 15369789603) (lf 15369789603)) (lf 3416479)) (node (node (lf 8043618172539944263818) (lf 954865381221662778) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235375299) (lf 7969687071156861091852) (lf 15235375299) (lf 15235375299)) (node (lf 1080995317913796782) (lf 8191264187117543702566) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 123159664713814)) (node (node (lf 88858040197222780681601030) (lf 8634031101774372962380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 182524098150412) (lf 8781343814799604269076) (lf 182524098150412) (lf 182524098150412)) (lf 3227925) (lf 1026943870812586012)))) (node (node (node (node (lf 1106053) (lf 1026919677798285352) (lf 1106053) (lf 1106053)) (node (lf 10920688686960707141640) (lf 1008926177526235220) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1728595) (lf 6494001592850987663380) (lf 1728595) (lf 1728595)) (lf 3195173)) (node (node (lf 80999653353768227677749252) (lf 954857684640268332) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686353) (lf 8781280757807751200776) (lf 16174686353) (lf 16174686353)) (node (lf 12765570287405265141786) (lf 7969732114849716273178) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3375445)) (node (node (lf 12147925125) (lf 1026943872423198772) (lf 12147925125) (lf 12147925125)) (node (lf 16711622837) (lf 7305703361494888349704) (lf 16711622837) (lf 16711622837)) (node (lf 13208400238163494748198) (lf 7010591500505180471332) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 16643325963)) (node (node (lf 158331889221648) (lf 1117012566838296634) (lf 158331889221648) (lf 158331889221648)) (node (lf 1630279) (lf 90169349013516) (lf 1630279) (lf 1630279)) (node (lf 974903) (lf 108863462883376) (lf 974903) (lf 974903)) (lf 136354743771236))) (node (node (node (lf 872488965) (lf 125351037042728) (lf 872488965) (lf 872488965)) (node (lf 8633913991695749628042) (lf 1008926177660452950) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1531272257522401300) (lf 7453340371076686266388) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3391789)) (node (node (lf 1187975) (lf 1008926174841880620) (lf 1187975) (lf 1187975)) (node (lf 1482805) (lf 7305586267904576503816) (lf 1482805) (lf 1482805)) (node (lf 1745101) (lf 8781650062872800903194) (lf 1745101) (lf 1745101)) (lf 3375461)) (node (node (lf 10134659209) (lf 963870381587365942) (lf 10134659209) (lf 10134659209)) (node (lf 104466155389082) (lf 118756383326216) (lf 104466155389082) (lf 104466155389082)) (node (lf 16108011748) (lf 8191246171619522560036) (lf 16108011748) (lf 16108011748)) (lf 136351656099851)) (node (node (lf 8338730055520019054755) (lf 1026937269984591944) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575395639430) (lf 7453313345080875483148) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 778303) (lf 8781623057767711047736) (lf 778303) (lf 778303)) (lf 6641602571436743295004))) (node (node (node (lf 11074183301) (lf 123159664312360) (lf 11074183301) (lf 11074183301)) (node (lf 95119165653132) (lf 8486529214475047567450) (lf 95119165653132) (lf 95119165653132)) (node (lf 103367511432038389123694614) (lf 6272631657866327261206) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3408183)) (node (node (lf 2214731789) (lf 1116992775226048564) (lf 2214731789) (lf 2214731789)) (node (lf 34638441930775) (lf 747672307484590088) (lf 34638441930775) (lf 34638441930775)) (node (lf 1004422578034032798) (lf 891809487940616224) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3285391)) (node (node (lf 1269787) (lf 8412697182392592056374) (lf 1269787) (lf 1269787)) (node (lf 1507504) (lf 6051207673089068548108) (lf 1507504) (lf 1507504)) (node (lf 129207784521898) (lf 8191183122324250886182) (lf 129207784521898) (lf 129207784521898)) (lf 123158993141771)) (node (node (lf 125906229436549) (lf 16644833352) (lf 125906229436549) (lf 125906229436549)) (node (lf 129207314784459) (lf 7453160227091591118868) (lf 129207314784459) (lf 129207314784459)) (node (lf 3293449) (lf 118760812511306) (lf 3293449) (lf 3293449)) (lf 123155771883548))) (node (node (node (lf 9740205138888510980100) (lf 131956831207464) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 16644964576) (lf 16040452267) (lf 16040452267)) (node (lf 136903762043093) (lf 108861718052886) (lf 136903762043093) (lf 136903762043093)) (lf 3277119)) (node (node (lf 10403111059) (lf 8043735278220454035508) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 6494001586253917896712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772442819) (lf 6494001601647080685604) (lf 15772442819) (lf 15772442819)) (lf 85771235426332)) (node (node (lf 18143888236565) (lf 131953878171706) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412161093) (lf 765688905285763084) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175194289) (lf 7453277332776530870314) (lf 16175194289) (lf 16175194289)) (lf 123159932780555)) (node (node (lf 819750800901554310) (lf 8412697194487219961932) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758931085) (lf 855765297221861396) (lf 13758931085) (lf 13758931085)) (lf 3277079) (lf 136354475507740)))) (node (node (node (node (lf 1597573) (lf 954863182198259752) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 1035951073825439828) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107619411) (lf 91269397528596) (lf 6107619411) (lf 6107619411)) (lf 3162407)) (node (node (lf 95118293082253) (lf 1035922479140896812) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959857203) (lf 6051198663690790535176) (lf 3959857203) (lf 3959857203)) (node (lf 14698504347) (lf 7453250302382673575962) (lf 14698504347) (lf 14698504347)) (lf 3490133)) (node (node (lf 1237015) (lf 136354475704372) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 7453313342881852227592) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007335) (lf 101166076067876) (lf 15504007335) (lf 15504007335)) (lf 94567328710700)) (node (node (lf 2617548835) (lf 136354475753530) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 7231871351402665394188) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712130791) (lf 7453340390867895566392) (lf 16712130791) (lf 16712130791)) (lf 136354878021734))) (node (node (node (lf 1409392645) (lf 954875276826345512) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 1035951073959657558) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564368533) (lf 8781532965983954173972) (lf 14564368533) (lf 14564368533)) (lf 3522861)) (node (node (lf 1302667) (lf 1035951071141085228) (lf 1302667) (lf 1302667)) (node (lf 1387139475112869908) (lf 8191029983444245594120) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1826911) (lf 909817289648668704) (lf 1826911) (lf 1826911)) (lf 3506533)) (node (node (lf 14563860617) (lf 136351656247350) (lf 14563860617) (lf 14563860617)) (node (lf 1432179320012849198) (lf 6051198665889813790732) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1925227) (lf 118758262374436) (lf 1925227) (lf 1925227)) (lf 136351925198906)) (node (node (lf 55528894308389) (lf 123159664312392) (lf 55528894308389) (lf 55528894308389)) (node (lf 40136939708425) (lf 7305793435686459179020) (lf 40136939708425) (lf 40136939708425)) (node (lf 3195139) (lf 108864402407486) (lf 3195139) (lf 3195139)) (lf 1116987276057215004))) (node (node (node (lf 1105927) (lf 1026940568519524392) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 1117019166055645274) (lf 4228259887) (lf 4228259887)) (node (lf 118211661586583) (lf 7453223278585886048278) (lf 118211661586583) (lf 118211661586583)) (lf 3211577)) (node (node (lf 3288604689) (lf 954862082686779444) (lf 3288604689) (lf 3288604689)) (node (lf 93696104730989123407855638) (lf 6125057697579801018376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6913040483) (lf 891813885987192864) (lf 6913040483) (lf 6913040483)) (lf 3424627)) (node (node (lf 10404368996933625331722) (lf 1053965470321688630) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 13356277955) (lf 6125012663782550487052) (lf 13356277955) (lf 13356277955)) (node (lf 132507192090855) (lf 7453367402570055188518) (lf 132507192090855) (lf 132507192090855)) (lf 136353133191244)) (node (node (lf 1026919682161262724) (lf 1053968763756265544) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8043708269824413548682) (lf 6789095454835348815892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3293453) (lf 8633995046589074866204))) (node (node (node (lf 9731907717) (lf 16644964392) (lf 9731907717) (lf 9731907717)) (node (lf 1450033) (lf 136355549888618) (lf 1450033) (lf 1450033)) (node (lf 16711885015) (lf 738675003700281370) (lf 16711885015) (lf 16711885015)) (lf 3162439)) (node (node (lf 14161240211) (lf 8634031088580233429044) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813353) (lf 91268592222216) (lf 31339772813353) (lf 31339772813353)) (node (lf 195719848542244) (lf 7453232293481722200100) (lf 195719848542244) (lf 195719848542244)) (lf 1035913683047514123)) (node (node (lf 1279038238836817932) (lf 1117004870256787514) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412128261) (lf 891789696731185164) (lf 46734412128261) (lf 46734412128261)) (node (lf 679987) (lf 7453340383171314171946) (lf 679987) (lf 679987)) (lf 125359359058020)) (node (node (lf 8486322024707295297670) (lf 1026943874033811532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 9932374036) (lf 6375989323) (lf 6375989323)) (lf 3195163) (lf 1117019161894895644)))) (node (node (node (node (lf 1204363) (lf 123157785034792) (lf 1204363) (lf 1204363)) (node (lf 102816082665643) (lf 8486529211176512684116) (lf 102816082665643) (lf 102816082665643)) (node (lf 14430134419) (lf 7231916391796985692180) (lf 14430134419) (lf 14430134419)) (lf 3309863)) (node (node (lf 6346382602072256233604) (lf 8412634126500250615852) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170915) (lf 7305577260705321746440) (lf 12148170915) (lf 12148170915)) (node (lf 999919527894007962) (lf 7453313352777456877594) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490135)) (node (node (lf 10256777044238822162438) (lf 8634112153373526245428) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1414164371814563866) (lf 7453340364479616499720) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16577781959) (lf 7969849213937586257956) (lf 16577781959) (lf 16577781959)) (lf 123157383012404)) (node (node (lf 11476967587) (lf 1117021362931449914) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 8781397853597086302220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781943) (lf 108863999754296) (lf 16577781943) (lf 16577781943)) (lf 16644964363))) (node (node (node (lf 4630683653) (lf 136353132675112) (lf 4630683653) (lf 4630683653)) (node (lf 1351104630041640972) (lf 1117018066275565654) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1761367) (lf 6051225692985136201750) (lf 1761367) (lf 1761367)) (lf 3309873)) (node (node (lf 1433735) (lf 8634103141776224976940) (lf 1433735) (lf 1433735)) (node (lf 99517816152213) (lf 6125012661583527231496) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025162959) (lf 828753594659684384) (lf 123710025162959) (lf 123710025162959)) (lf 3424615)) (node (node (lf 14564139157) (lf 1117004869988352054) (lf 14564139157) (lf 14564139157)) (node (lf 12819292335) (lf 7231790286609372577804) (lf 12819292335) (lf 12819292335)) (node (lf 1630363545428901930) (lf 7453250308979743342630) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 117657073008712)) (node (node (lf 88255274414891845003001860) (lf 131955757334600) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 108861046964236) (lf 1663051) (lf 1663051)) (node (lf 3285391) (lf 111063828348996) (lf 3285391) (lf 3285391)) (lf 1116991674103791644))) (node (node (node (lf 581639) (lf 125359358771240) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 1053967672163516516) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061571270) (lf 7453232285785140805654) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3359035)) (node (node (lf 96766755176584) (lf 1053941275965325364) (lf 96766755176584) (lf 96766755176584)) (node (lf 105015777091735) (lf 7231862342004387381256) (lf 105015777091735) (lf 105015777091735)) (node (lf 6913024035) (lf 909831583300042784) (lf 6913024035) (lf 6913024035)) (lf 3252619)) (node (node (lf 120409073885339) (lf 1117019163639726134) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624729795) (lf 7231817308207136849932) (lf 13624729795) (lf 13624729795)) (node (lf 132507192058031) (lf 7969885243834116915238) (lf 132507192058031) (lf 132507192058031)) (lf 131955623551060)) (node (node (lf 30239724216359) (lf 136355146186824) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 7453178241490100633620) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3260687) (lf 1008923974744850460))) (node (node (node (lf 352267) (lf 1008905284120641580) (lf 352267) (lf 352267)) (node (lf 1369121227842879504) (lf 630578716770140168) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16711950553) (lf 882790193923620890) (lf 16711950553) (lf 16711950553)) (lf 3342663)) (node (node (lf 46732801187861) (lf 8412679166894570913844) (lf 46732801187861) (lf 46732801187861)) (node (lf 171527639564328) (lf 6789167505832317108232) (lf 171527639564328) (lf 171527639564328)) (node (lf 15369789637) (lf 8781397866791225835556) (lf 15369789637) (lf 15369789637)) (lf 136349911965724)) (node (node (lf 10537312397) (lf 8043744288718243676218) (lf 10537312397) (lf 10537312397)) (node (lf 125907840311429) (lf 6125057699778824273932) (lf 125907840311429) (lf 125907840311429)) (node (lf 2023603) (lf 7231952435987167510576) (lf 2023603) (lf 2023603)) (lf 126458870415371)) (node (node (lf 31339370061863) (lf 136354475901004) (lf 31339370061863) (lf 31339370061863)) (node (lf 7449862223) (lf 6125057704176870785044) (lf 7449862223) (lf 7449862223)) (lf 3440925) (lf 981879282806915112))))) (node (node (node (node (node (lf 286739) (lf 963869282075574312) (lf 286739) (lf 286739)) (node (lf 31338833158153) (lf 136355549642828) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040714439) (lf 90169885884436) (lf 16040714439) (lf 16040714439)) (lf 3244321)) (node (node (lf 1663115) (lf 1116992774689177644) (lf 1663115) (lf 1663115)) (node (lf 11879686289) (lf 6789032397843495747592) (lf 11879686289) (lf 11879686289)) (node (lf 1558297154224275482) (lf 6125057707475405668378) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457357)) (node (node (lf 14295408787) (lf 8486484157588052852788) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 7969759126551875895304) (lf 16711622839) (lf 16711622839)) (node (lf 61029808136231) (lf 7305703376888051138596) (lf 61029808136231) (lf 61029808136231)) (lf 126452897726504)) (node (node (lf 12819095703) (lf 8412697184591615311930) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276495052932) (lf 7231862344203410636812) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023543) (lf 7453367408067613327408) (lf 2023543) (lf 2023543)) (lf 16644833419))) (node (node (node (lf 1597603) (lf 116553870278696) (lf 1597603) (lf 1597603)) (node (lf 8633859947400709554314) (lf 1117019165652992084) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531272257522516036) (lf 101165002326036) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3244331)) (node (node (lf 385041) (lf 1117009267363840044) (lf 385041) (lf 385041)) (node (lf 12550824099) (lf 6124994647185017716744) (lf 12550824099) (lf 12550824099)) (node (lf 1843413) (lf 108861986488346) (lf 1843413) (lf 1843413)) (lf 3539291)) (node (node (lf 118209782145171) (lf 837769591081353270) (lf 118209782145171) (lf 118209782145171)) (node (lf 102816351084699) (lf 7969885227341442498568) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711999717) (lf 8781532974780047196196) (lf 16711999717) (lf 16711999717)) (lf 123157517230134)) (node (node (lf 15235080355) (lf 1053954470104891464) (lf 15235080355) (lf 15235080355)) (node (lf 127008023109831) (lf 7010591487311040937996) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905708208312) (lf 118759604551736) (lf 136905708208312) (lf 136905708208312)) (lf 1026906483658653724))) (node (node (node (lf 10000375941) (lf 1053958868151468072) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 1053965472737607770) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 909809593067241494) (lf 52232641372183) (lf 52232641372183)) (lf 3506485)) (node (node (lf 7600842271574581133446) (lf 1008906384169156660) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101167217803412) (lf 7305604282303086018568) (lf 101167217803412) (lf 101167217803412)) (node (lf 1008928926708973726) (lf 999890383049900064) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3457387)) (node (node (lf 972878684649324680) (lf 1008923976489680950) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1556664) (lf 8191020978444014092300) (lf 1556664) (lf 1556664)) (node (lf 130857656139978) (lf 7305739406784581795878) (lf 130857656139978) (lf 130857656139978)) (lf 126450682888203)) (node (node (lf 99517413499013) (lf 126458870415432) (lf 99517413499013) (lf 99517413499013)) (node (lf 113813212455107) (lf 8191327223218675843084) (lf 113813212455107) (lf 113813212455107)) (node (lf 3211529) (lf 118760544075846) (lf 3211529) (lf 3211529)) (lf 1116994972638724124))) (node (node (node (lf 40134925950981) (lf 1053967664244621352) (lf 40134925950981) (lf 40134925950981)) (node (lf 16040468655) (lf 136354878718054) (lf 16040468655) (lf 16040468655)) (node (lf 9076798001593970114710) (lf 101165136543766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522875)) (node (node (lf 10403094675) (lf 1008918478797242420) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 8191093033839028895752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15772475619) (lf 13556596768) (lf 15772475619) (lf 15772475619)) (lf 3359103)) (node (node (lf 8043618171440365453450) (lf 963872580610621498) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8338874188302428700867) (lf 8781343810401557757964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080995317913600174) (lf 118758396592166) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 123159664312331)) (node (node (lf 88859811084653856798556166) (lf 1117009269511323724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980293) (lf 738671705165398036) (lf 13758980293) (lf 13758980293)) (lf 3162391) (lf 1035951070067343388)))) (node (node (node (node (lf 1138821) (lf 1053941275965161512) (lf 1138821) (lf 1138821)) (node (lf 10920724715757726105608) (lf 8412697198885266473044) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5839167571) (lf 7231871355800711905300) (lf 5839167571) (lf 5839167571)) (lf 3227941)) (node (node (lf 81000833945388945089052676) (lf 963864884029227052) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1080961229026328720) (lf 5534689829625983565832) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14967070923) (lf 6789149501329412243482) (lf 14967070923) (lf 14967070923)) (lf 3391829)) (node (node (lf 14295408773) (lf 1035951071677956148) (lf 14295408773) (lf 14295408773)) (node (lf 16711622837) (lf 7453277314084833198088) (lf 16711622837) (lf 16711622837)) (node (lf 13208400242012120989734) (lf 7231952429390097743908) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 16644137000)) (node (node (lf 158331889221648) (lf 1026943872825851962) (lf 158331889221648) (lf 158331889221648)) (node (lf 43435608825923) (lf 8191093036038052151308) (lf 43435608825923) (lf 43435608825923)) (node (lf 7986798679) (lf 111062486171696) (lf 7986798679) (lf 7986798679)) (lf 136354743484427))) (node (node (node (lf 1409359877) (lf 126450682888232) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 8412697199984778100822) (lf 1417261) (lf 1417261)) (node (lf 14564368595) (lf 7305793440084505690132) (lf 14564368595) (lf 14564368595)) (lf 3440941)) (node (node (lf 1302673) (lf 8412697176895033917484) (lf 1302673) (lf 1302673)) (node (lf 29140480991253) (lf 7453160220494521352200) (lf 29140480991253) (lf 29140480991253)) (node (lf 1745053) (lf 747687700647411744) (lf 1745053) (lf 1745053)) (lf 3391845)) (node (node (lf 12416376981) (lf 123157516714038) (lf 12416376981) (lf 12416376981)) (node (lf 102816283967642) (lf 122054918258696) (lf 102816283967642) (lf 102816283967642)) (node (lf 16644882660) (lf 111061680865316) (lf 16644882660) (lf 16644882660)) (lf 136351656796214)) (node (node (lf 1351717) (lf 1035944469373550664) (lf 1351717) (lf 1351717)) (node (lf 1035945575865442438) (lf 101164465455116) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1720439936224313406) (lf 8781650079365475319864) (lf 1720439936224313406) (lf 1720439936224313406)) (lf 1008900885000323100))) (node (node (node (lf 13221666949) (lf 131955757334568) (lf 13221666949) (lf 13221666949)) (node (lf 96768634421388) (lf 1080989269525037146) (lf 96768634421388) (lf 96768634421388)) (node (lf 119311441748167) (lf 6493992586751244533782) (lf 119311441748167) (lf 119311441748167)) (lf 3424567)) (node (node (lf 3288473613) (lf 1008908583192444980) (lf 3288473613) (lf 3288473613)) (node (lf 31339772698647) (lf 891787497707929608) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101321433) (lf 909823886718533664) (lf 15101321433) (lf 15101321433)) (lf 3482023)) (node (node (lf 50029725442067) (lf 1117012566569861174) (lf 50029725442067) (lf 50029725442067)) (node (lf 1597507) (lf 7453160222693544607756) (lf 1597507) (lf 1597507)) (node (lf 1071985919098699946) (lf 8781478932684030279718) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1035940071326973963)) (node (node (lf 810742502000967812) (lf 1035953265466703944) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 129206509461699) (lf 82473304375316) (lf 129206509461699) (lf 129206509461699)) (node (lf 3178765) (lf 122059347443786) (lf 3178765) (lf 3178765)) (lf 1026906483658915868))) (node (node (node (lf 79791760605864921497911300) (lf 136354877718568) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819226791) (lf 1117021365750022244) (lf 12819226791) (lf 12819226791)) (node (lf 14564384981) (lf 111060741341206) (lf 14564384981) (lf 14564384981)) (lf 3350935)) (node (node (lf 12013723795) (lf 1008922876843819060) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 6789149491433807593480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772442787) (lf 6789149506826970382372) (lf 15772442787) (lf 15772442787)) (lf 85771235688476)) (node (node (lf 18143888236557) (lf 136351924682810) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505183301) (lf 828739301008474124) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175186096) (lf 7453313361573549899818) (lf 16175186096) (lf 16175186096)) (lf 1035947767908483083)) (node (node (lf 1035923583015338118) (lf 8486484170782192386124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713499443340) (lf 882786895388737556) (lf 112713499443340) (lf 112713499443340)) (lf 3293463) (lf 8634103132980131954716)))) (node (node (node (node (lf 1204359) (lf 123157516566568) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 1053965472334954580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430150867) (lf 6789167512429386874900) (lf 14430150867) (lf 14430150867)) (lf 3211559)) (node (node (lf 112711552868493) (lf 131952938647596) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959873587) (lf 6124985639985762959368) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 7453277323980437848090) (lf 122610245066907) (lf 122610245066907)) (lf 3539285)) (node (node (lf 1252030384766599174) (lf 8486529193584326639668) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 32439015923739) (lf 101164197019656) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577847527) (lf 8191183121224739258404) (lf 16577847527) (lf 16577847527)) (lf 136350985674796)) (node (node (lf 2885984291) (lf 8486529196882861523002) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 7453232280287582666764) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712130775) (lf 7305793459875714990136) (lf 16712130775) (lf 16712130775)) (lf 136355146186763))) (node (node (node (lf 2483134469) (lf 981896874993221672) (lf 2483134469) (lf 2483134469)) (node (lf 11068262641749675245580) (lf 1053965472469172310) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 119311307415701) (lf 108861583835156) (lf 119311307415701) (lf 119311307415701)) (lf 3211569)) (node (node (lf 1433739) (lf 1053965469650599980) (lf 1433739) (lf 1433739)) (node (lf 11363446580124630417428) (lf 8781325793804024987656) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 52232909938767) (lf 11006148640) (lf 52232909938767) (lf 52232909938767)) (lf 3539301)) (node (node (lf 14564139159) (lf 7822338321638029361206) (lf 14564139159) (lf 14564139159)) (node (lf 12819325111) (lf 6124985642184786214924) (lf 12819325111) (lf 12819325111)) (node (lf 61030076604459) (lf 130852890460196) (lf 61030076604459) (lf 61030076604459)) (lf 136351924568075)) (node (node (lf 55528894341157) (lf 1026938369496236104) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 7453367388276404027404) (lf 48933166964745) (lf 48933166964745)) (node (lf 3219847) (lf 111063425695806) (lf 3219847) (lf 3219847)) (lf 1008905283046899740))) (node (node (node (lf 73735) (lf 1035947767908483112) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 1117021365078933594) (lf 3154468903) (lf 3154468903)) (node (lf 122609976533143) (lf 90170020102166) (lf 122609976533143) (lf 122609976533143)) (lf 3227961)) (node (node (lf 9731940489) (lf 963869282075738164) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730988573316399126) (lf 6272631650169745866760) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7181475939) (lf 909828284765110304) (lf 7181475939) (lf 7181475939)) (lf 3473779)) (node (node (lf 10404369013426299748362) (lf 131956429209654) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 13624713411) (lf 6272586616372495335436) (lf 13624713411) (lf 13624713411)) (node (lf 132507192090831) (lf 107763280150566) (lf 132507192090831) (lf 132507192090831)) (lf 963886877550231636)) (node (node (lf 8412526040113556504708) (lf 131956831207496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634004080183119200394) (lf 7010456383720266088468) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3162383) (lf 1117004868243521564))) (node (node (node (lf 79174032212100) (lf 810742495758942252) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055115281) (lf 5460866824533992112136) (lf 26941055115281) (lf 26941055115281)) (node (lf 136904298930389) (lf 747682203089240090) (lf 136904298930389) (lf 136904298930389)) (lf 3211591)) (node (node (lf 1220629) (lf 1117009267900710964) (lf 1220629) (lf 1220629)) (node (lf 1405154423445291048) (lf 7969741112153366380552) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1603336999258325028) (lf 91270471270436) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 131951865454620)) (node (node (lf 1279039888305586188) (lf 8043735281518988918842) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 97926681115941660810297348) (lf 909804095509102604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1666396739890462770) (lf 108863060230186) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 125359358771211)) (node (node (lf 26940786663461) (lf 1035951073288568908) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 972858889278324756) (lf 7449731147) (lf 7449731147)) (lf 3244315) (lf 1117021360918183964)))) (node (node (node (node (lf 1335435) (lf 1053944574500093992) (lf 1335435) (lf 1335435)) (node (lf 102815948431523) (lf 8634103163766457532500) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569923) (lf 7453277320681902964756) (lf 14698569923) (lf 14698569923)) (lf 3408169)) (node (node (lf 7526974222789667537028) (lf 1117004869317263404) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170899) (lf 7453151213295266594824) (lf 12148170899) (lf 12148170899)) (node (lf 1843419) (lf 101165404979226) (lf 1843419) (lf 1843419)) (lf 3359067)) (node (node (lf 12282159251) (lf 1117019163505508404) (lf 12282159251) (lf 12282159251)) (node (lf 1414162721943142426) (lf 7305793433487435923464) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16577781927) (lf 7305793448880598712356) (lf 16577781927) (lf 16577781927)) (lf 1035926877187244043)) (node (node (lf 12013838499) (lf 136355549495354) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 7305676342096147333132) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577650871) (lf 8191246182614638837816) (lf 16577650871) (lf 16577650871)) (lf 16644964491))) (node (node (node (lf 9463472261) (lf 963886874261880872) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510409228) (lf 1117021364810498134) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 52232775721031) (lf 7453178242589612261398) (lf 52232775721031) (lf 52232775721031)) (lf 3375413)) (node (node (lf 1695879) (lf 1117018063456993324) (lf 1695879) (lf 1695879)) (node (lf 101716973625493) (lf 6272586614173472079880) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025162911) (lf 882796790993436704) (lf 123710025162911) (lf 123710025162911)) (lf 3457383)) (node (node (lf 14564139145) (lf 7896161326730020814902) (lf 14564139145) (lf 14564139145)) (node (lf 12819292319) (lf 7305577262904345001996) (lf 12819292319) (lf 12819292319)) (node (lf 1630361895557480490) (lf 6789194543922755797030) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 119856096297032)) (node (node (lf 88255274414894044227608580) (lf 136353803845704) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 58829979623499) (lf 111060070252556) (lf 58829979623499) (lf 58829979623499)) (node (lf 3293443) (lf 118760409858116) (lf 3293443) (lf 3293443)) (lf 7527091322972686172188))) (node (node (node (lf 1122439) (lf 126458870415400) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 131956697989220) (lf 7449468967) (lf 7449468967)) (node (lf 8191327264458147414166) (lf 91269531746326) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3391803)) (node (node (lf 1543675923) (lf 131953475518516) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 7305649318299359805448) (lf 105015642841255) (lf 105015642841255)) (node (lf 15504023779) (lf 13153894432) (lf 15504023779) (lf 15504023779)) (lf 3449251)) (node (node (lf 120409073868947) (lf 1117021362663014454) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 7305604284502109274124) (lf 14161600707) (lf 14161600707)) (node (lf 131407411994831) (lf 8191246172719034187814) (lf 131407411994831) (lf 131407411994831)) (lf 136353670029396)) (node (node (lf 56628540153895) (lf 16644964424) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 84672327663636) (lf 1679437) (lf 1679437)) (lf 3293455) (lf 1117010365801742364))) (node (node (node (lf 614411) (lf 8633886968994110799916) (lf 614411) (lf 614411)) (node (lf 1369121227842846736) (lf 6051162634893771505672) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1117015867454570708) (lf 891797393312579610) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3457353)) (node (node (lf 10182836931262867980292) (lf 8634040095779488186420) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12416639157) (lf 7231889363602151653384) (lf 12416639157) (lf 12416639157)) (node (lf 15369789605) (lf 6789167521225479897124) (lf 15369789605) (lf 15369789605)) (lf 9060286504)) (node (node (lf 86321998758028) (lf 1008923976758116410) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377182341) (lf 6272631652368769122316) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859795) (lf 7453313364872084783152) (lf 1859795) (lf 1859795)) (lf 16107962503)) (node (node (lf 26940786663433) (lf 8634103159368411021388) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198023) (lf 6493992585651732906004) (lf 13893198023) (lf 13893198023)) (lf 3490077) (lf 123156845396008))))))
set_option maxRecDepth 524288 in
private def p24887 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x325c2f78c3e83d3097403d8ef904ba3c446b6411d9e1e04740f48d431a7a2bcc6488b9704aa01f418a80d3005a08cc10c862b0d521754046839b82de330a0f4c2d11e1230fa08ecf0f0c2e3c3c03d811d1a8634f45798c5d172e095418a80570466086476d8626823b01ec02d825d1e262c3c6b68c63174a0c540cc80e3019600b410d86270c4a1b7437185b90bd618642ec800b023a07a4054834f073610f428283f11b160ec603283b09e27097403d8f131df30c540cc821b0c4a1b8c77c4f1384ba3c466308b030bdf07fc2f74f0f9aa236146518d75163a2ecc129807b033207fc06982331e1b09ec10b461799222b2464b8b61192a016c12e81ff00f208cc30b4f0b84363ae675c85f89e1301ec02d825d05a2318c5578c61169e07fc0698315033200b410d86270dba172403545ef81a617ba782c1fd1e093c1e16785ee9e0b08045874f039afe07fc58a4f019e0231741668d489e030b441658c648d070efc3eb466f8cde1a0a2f9c6e10be5045e06f81169dff00941c44ded808637b277ec19b03a5378e0428de29df709b42b5407780be010c03b4ef98cd20cd2766c05b1d993bde00c801300ed3bd633a85c48da71b4c35d407380ae01ca340c2571c9d19de33b86e30d013bce0428261018d0f6604383d89de30a2c06345dd8152177408c43dd810e0f72777c86d0aa621c2776c06304c6031a775c2d10bdd3ba610d800702a53b9e0ff827e9dcb3a343134ee381b20d322f0c5e101513b8602b81189dbf05bc0c64edd8b921b7431c827e8cd719ac19a46d38dca1b4c2bb4edb8dba17ac75e4ed981a2064276bced31dab172436e860703213b4e02b81fb006201aa768c259066b0c5419a4ecf8c4a1b8c30281909cfb3a3431c4e5383060d222f7c0570bde1aa430e81e5000e000c72945ef80ae17342f78e7c8cdb1b343364e4d815239340c84ecd81c601f418a82d102a63af42fbc63d0bed3b2e354862a9d930754763c19d049519f6337867c9d8b01241228ec3833a073a760c5d901513a3e747818c9ce7066c7394ebf80ae032c046806d1d1a174a75ec0e3022d391e0318e46842b01f410a465f8dca197a734c05701a239a275dc63d0c0d3ae636686289bd7017c0208dea9d6f179c370860303213ad631586a90ba93a1e04080d9048e3a1a759c26303d9188636786209d6304bc1a34e4784c6391a745c29503623a2a757c27506913ab631e86268bbf177c054468f8dca1a3a755c29505693aa614a831a8c2f066430b8e4e9d4f0a541594ea583060d02751c29706660c6a750c2dd06813a7e06b86789d3b054474b4e9b857e073a74cc30506813a5e14a8e8a9d2b0c2c0e74e65842e02a473286248c471b843114e938dba1862748c1911cda3a3e3038e8d8dba1722736c05b03fe39b2745c2b31c5a0c6a32ec6e90cb939ee061834084f7189473d827a8ba31b8c2e84e8989ea39462bb8e510d593a1e024809c9d0b01f402d81991cfe185e10b86171d071b8c3124e8180b639fa33cc081007e02722edc0a9073a176c2ebc6dd0cf116ce2d985d7015139fe0cc81e68b7b01642de4e7d80d6000408b4e7b8dc618da73cc059022d39de2ee80a88b7b16f4054463d8dba17aa2eec5eb0dba176a2dec5bd0bb9170605485df04fa170431e4e758dc2179a739c26f00c60b6c0f64e718d9a17e2737c16b031917b602f803f00ed16f62de85ed022d39b6017806a8c2b1b8430a4e6b860a0d32734c1171cb7396c2f34e678dc617d22dbc5d10b6e18140c646758dc219d2732c6e30bb1398e02d81fd03ca063430a86e10c05398606383f11cb93936726860282cb020c0b24e5f868209941a64e5d8152175c72dc5b31cb3180c0c74e57831a395630485bd0c7609fa729c11700d6179c37085c48bc71b8c2f14e518dd21b420ecc08503b11b0e37286c283b309ac11441d183a2004c0ec4169810605a2727c19903c905a607681689c9b1b842eb4e4b815e02c41a04e4980c609bc723c19b03d93916031826f033607ba721c0db0699390600a8027039d38fe06d828e9c7b020c0b44e2d9c5a19720d2c1a5034e161271dc12505d9190637286409c73163c1cb84489c6f0a641614e358b320c1c2d34e339bee00a2718c10b1c5d192e374864a9c5f0a6c18782c28dcf1b9c716c6e90c7d38ae14d8111058538a620884288dab0a4c0ef82d28d3f1b542bb45fd8bfa1a4636f86908b87170c34f84849c4f0d0c2b74e25890e0c6c711c6a50d561992710c68d1c3f1ba434f4e1d88921a3434cc6e90d31386e195832d054e089a70cc3110699190e36f86429c2f0c441a34e15851a0a140634e1384d60892708c269044d383e2358e0d881e109a705c011004a0e0a704c19f033a0cba703c32b065e3816042819d04d6089a701c08707fe0d741ee4e01815e02cc2644dff80ca0eac2cd83a88cf719ec6fec6cd0bd9144e289851d0b0937ee14d82c09bf302e405f80289bef067c0d085849beb01941ff83a89be710240634df181d6108a6f7c5790afe11826f6c05f1bd7036c03b4de980be01da263c105038200a2232c2670ad1117e232857b08bd131626380c30989379e20d841d0b060b046f2c1cd038a00a26f1c26d045137860d182249bbf0efc29e46af8dca1aba6eec5830af606040c182ea9bb70efc2454dd98dd21b9a6ebc0f502c537560d1826903e9) (q (ReplayFast.packedGroup 6 0x101c080c355075503fe0cc805b04a201f408b8231180a03842fa802f0b8a171c30a86230b62178c0f28e810436136c07f81010b220c5c75384130d7b16fc31f411781a6066412886d1042e045c602461b9b4206ec637460f8c36196417b45e5975a06ec5a7427b84a209ec10b42af83320aba1b5c1cf03421532005c19904a208c435e800b042d0abe01f80d700fa1b8c366400b833209443138e9303ca164430785e51d96016c03e800a83770b3c177400b8076002c0dc81bb0202136c157836b09e6104c7284c61822612b40524c5d8a020e1a34ec69d0d0116de73a8636811b16dc0464c1b8c12063a609c355070d2e5e76582168da3065c01886d0960705b4017866a8dd300dc0cb86e5811a3ad410b46e3845e3a7c370c4b101411b7e1ad83590b091b76325863e8db7034c12880310462065c368c2170da2189a36cc1970562085c0dc860f0c4d1b5e0b886ce8da33a3403546cf81c20cd2177c6690c3637f431b42e785ce15f417746cd84a23c32263c10d098d0cd612c83348d8f01e475f46bd84ae3a12358c04d1d3501ae02b806a80e3015c038406d80ae01b20a9c07b02a5079602d81e4812301e4048421780fa085a0aac07b02a9055e03d8156873b01741ce408d80f202321cfc05d073d079e02d81e68233016408c411b80b2046a1e1c07f0785023e03c808e812701e4049421b80fa086a1e2c07f07891a7e36f869e8d571b7c35e469b8dbe1a6a327c6df0c9d19c636f86b08c5b1b9431645b98dba16e232bc6dd0cad183e36e860e8bcb1b742f245b18dc216c2333c6710ccd192633886488c6b19c431a46018ce21802352c6ab0d491a76355869c8d2b1aac34a46898d561a222ffc6ab0bfd1b0636786c68d7f1b3c35f46878d9e1a1a33fc6cf0cfd1ace36786b28b7f1ba42df46b98dd21b02354c6e90d71196e354865a8c271aa430946598d9a1962304c6cd0c1116d637185b48ce71b8c339460d8dc618322bbc6db0aed1a0636c85768cf31b5c2bb45bf8da215da005c5bf001516ee2dd800a8b7316e400545b58b6a002a2d8c5b1001519ae06885c980ae1722334c05b0d0118de0718e788c63018c759462b810a3842312c0851c250f5604383d4814b020405240a1810202820f6c06303d90f5e04383d687b7021c1ed41f580c607d20f8c06303e107be03181ee83e7018c0f9422d810a08b2112c0850449089e042822684530214114461d810a3782115c08504550eae03283aa82570184095409f8102027a04ec0810139028e04080a28c33020c6eb41638106058a0b0c08302c1059e0418166875b01941d643af80ca0eba1d4c065075117ee1ae8df48bd7018c6ea406f80de36da2e4ce8f00d5045e31386dd0b9217d2037c5eb022e01bc64b8d431ada01ec18a825d0332086c313862b0dba1aa430c85fb0cd235fc667861d025e307a30ec07b01c205b40a9406f8bd6045c0378c951a7a2c0c665860b183604bc1a5461789da00a2305c0d302da3a3c73643918c8a02a6367863080df09542f58117072201bc5648c8101a602a45ee812f193a19a42ecc61d0d52182c0c8406f833201f412a8061062a01bc10d86270c4a1b7437186190c6e19a42ec812f19ae2c5478180d104fd176612a8a9f01a63b9a1c8c25515e6324466180d3062a19ac609812f1a92082412a80d3062a015c03e83910436000c76a806a8723082406982550c2d02a60698e9080df095403e8199062a086c31286e30bb2189c36e86190b9216e402d80e1066a05b456880d303fe00bc0548e7f001601bc1f88505069e0e441d58ce08cd705b408e466980b60b2c7828e4e8beb034c73645eb822e04cc1a545e78bce05bc0b68b408bcf2ddc0b88bf28bab335c0b68c24866b01f418a8f0b02a504760c6807d0c12181436686e30c5217d47744117823a045c6a88d85194635d4634825300f6066466e80d504322ecc119816f042e18ac35485d5011a00d461681391b2a0b3c7314219807e035c6f44117822e325c6a18d6d18c601ec18a825d0332179a08bc3350432045c64a8c611742033c665816f1cb607a208bc25500fa066408b8c3f169e0c540678233043618ac35485d50bf6311c0b7808d0002054a08bc19900fa016c12a82d10bd62d841198217022e189a2f5c19900fa095418a85e784360e6e31386dd0bd607a210cc2551a7a324462e8b9700fa0c540718233043218ac35485fb0736054a19acd61066a325463081e90bce1b843018ccb01aa064219ac335187e19a406a8c808cd30b440cc805b04aa320433481178dba186408b8e4f03fa3272334c07d01ae181c313818d042e05ac1178678822f016c2f581170bf304e45ee4335833201f412a83150436189c31286dd0dc617ac30c86050cd217e406a8c4705a20cd22fcc1e90bf2311c0c6816d02722f322fcc05b04aa3c0463281fd1c9d07a602d82d11d79047608e8db68327034c747411d823a07a46a18d3d15e6324462e807d062a034c071866b1e0217e40a98cc302da304c767804700fa095410d82190326065c1178e9b19e917e6069831500fa09542fa85f90dc61b343028629043608640c98197045e33d40248cc3031a05b474d8c128cd7015c12a8ebd0bd61b7433541e984ba07a41688c3f18c62abc630807b03fe034c18a81990436185e31286e30c6e09fa2f7c0e1179907a612e81e91592) (ReplayFast.packedGroup 6 0x1ba407085ba823b04740038d1a823b095c0cc83150436189c314863d1ce218240f4839507361ba407085bb062a04740978cd68b77063c5f9439b82d63a1c6898cb502da04bc602439598aa3a1c0b586e480033584128825703320004080821b062a2ecc016806b0b96182476f8cdc8203095c03e805b0c4e3a0c7468e931d8201ac0398e8107e200cc01683950a0a2edc0808bba8003002c6b082510002095c1cd8cdd160630b4023809d02d6095c03e805b031a19ac303860300663a3474985b31b6201cc74083f1072a14140808db28003095c0cc807d00b60c54000821b02d6189c7418e871d1a3a4c7608ed300d601cc74083f100660e542828d21020234a21cdc22f048e1b4468d42519ac2002c1cd82511592176461f8133193a16ec2ec8c3f030e036c02f826504ae066402d8c81025a2f742f186db02d605cc2f98b608bc72f74640808116c205fc0b986ec8bb317641a18c9d0b7707e42dd45d98686320464e82cf0bb1094612880db1651094659486110dc2094412b85e31bda34ba128c08904a11b8612b83430dc2178c6378ded196a344c72d82ee903f003c6f446e5831a311a0ddcc550376344a370c0890bce01046f446d7979a0bbc61246118c221b8437283430dae2eb2372c6e116ee061c02f826504a21b6c096817f0dd91b8602f818704ca020406383f1007e095c0cc807d00b617cc2ef8ecb042e08bc37046118c220d0c5d685e50daf07e46f68b8a8c230d0c36b8611103e319430786e4903f207c0c786070c7a0bbc6d0481f99ae183c0fc8cb48c230d0c13282570332016c0b582591d0e17cc117818b042e189c31e861118ca1b960fc8c548c23038c17786108db7095c03e805b1cc11b5e1a1861a8c23046466b8da5088205b46d1813b184917ce02f807d01023a7c063822f07e239921cdcd6104ae002c1cd80db01b22b2458e8ad115120c540b7811c87370e6c65445ed8cb218422ecc5d90cd116ee6f68c8a8737358412b800b073616ec2f682570bc617cc6f68d1a8be7066436b8ecd0be516ee0448257033205bc2f38ad119ba0c5410d86270c7a07a40968c468737358412b839b0b7617b658e86db15a116ee6b081990bda16ea2f9c5f3025a1b945f945f38dca311a2ddcbb3066a3b340708b4f025a2d021cdcd611652095c0cc839b0332095c0b58e9f045e085c313863d0b750e6e1cd8bb28b7736dc67381e902da31bc0968c388737179c18a812d04360e6c5a7425982d63a7c04e8ad1008e05b454f40079d0e01242dd4001800e1714035800100060cd2003c31504b217cc31186e9000e086a374c31502a51b9612c86db862a0472366c33b018d183e01f80db0bf33a1c2ddc2470dc1033e0c580ce896f139c2a6445b8c5204b43368f011da111562ab80c688630394095400b8016363a1ccc6df070d002e0058d7a871f00b40b7866a85df0b3c31b42af88120aba119c2e505c21612067c2731be501be270854c801735840cc806f0466033c03e800b05de32740fe86cc85df35840cc825300de08cc10b86290c12033c76f8ce680df32a40378bbe84a304b42f3406f99ce3584005806f043209440ff808101aa066403e8d3d008e0bbc366822f071e02b405880af016631bc0728399026237321ccc1ff0db634bc06a839900d601cc01983b71b7a370c28083551bfe304c01484311bed0e660cc825318d10e3e02381ff01aa094c04e816b1cad0bbe0ff81bb1b41094658a80d503fa32440c841558c1e19a2005c06f00160bbc6a18c971ada2e9412b8199199e05bc06685e31a120554587802d0b7608bc1288c1f057e0744280813d1b0e36441dc839900d9094612b819902de16ec117802d019a178c684807b00b6038472c8e750b6216cc1a783f104a2318c09b8d91073201b41c783b91b16361c1d4845b00a2140422a8ce087330334747425187e20d3c770843d073209420aac139174a325c667816f019a307c6a1825701c201ec02d8e591cea17cc2d98155096e04640998c62896f12041f8843d096e364c0c584cc8bc708d437445bb805a032c37242ef801635841298ce701aa0bbc64a8b61033208cc10b86271d1a16ec1298c9516c206642fc80d502e600d42f146b1852a0c62177cd7b04a6066406a8bbf046605bc17782168bc708cc37245bb959207fc18bc02d00d5002e0058d8e84f7009c0ea42518752362a0c9cdfd0b75002e0058d7a81ff08bc5cb400b9ac2086466580ff019235840cc821905e601bc198800b1592064c5ee86db04f6322c11782bf0d62067c0d0854d1c0e203c74b881e832703241288316801703fc67380c91ac2002c69e85e3045e011c36d8d2f057e1ac40e880230a0231846de816b0066064c03540ff9ac2086407f8ccb83fe2ca207fcca919ce3584179800b1996011c02480fe8bc703542f14ccb81aa0664665827a9a7b182c61c4ce19bee074a07fc6db01fe05b460244139d76046216ece09039d002e0378d6119ce002c09c8b28855f09cc2b4400b8332094400580d7153e05b4070841305b9002e06a819904a20abc54f816d01c2002c570804905de085c665c22f19871b8404e4ca3823217dc0aa42ef983618a2157c0d5055d0b7605780b106820b2416e82ef155d32461288e5498d3171430a862303ca086c16483130681178e0cc827a88270c4c0a98eb904350c5e76e85f4822f))) (q (ReplayFast.packedGroup 6 0x2d45eb837519020d0400e80b5025604540418c8b188e1bf43978297174e325418d86610c9e2d6c0968ac30b1a0b5c100870e992b05443b9849f0f0d2e9e0408083174e3262645c31119161bf2648c5110b09322e0978b5a99032f5c00e80b50256320423a8c8a99032f5c05a801d02563204645c3330e5d32061888c6498f71acc2794c6183662b225f6c0b701560a3a5b8c30b068d2d6e0408b5b18c22fb40b88b7096b702040418b5b18f5196e32d85cc955f0d4c5574c639bda0d325d6c69508511b1e36e82d486eb2f5c00e80b518c604ac257816b0102020c0bf80f7021604bc09684b1094a31943aa87730e5e1d8c392837505ea1c3a1bac411010e02040428eab0c8e1a54215836d06e60dd43c8806f0f320efc5d68b151ade084c3634c698102020c0bf4c658b2e169a631c081010604c40bf4b6382e605b45b14bd797ae02d400e812b188e1ce25ebc3110e712d6e5eb817316b531860b6816f16752dee0b88b7a988f165c23a85a6974f2e9c0b78cd0987f09a40d181ee9873098c33b48438096028241ac843106a0dbc4134c2d8cba0c620d4c1a90356161233bc19b03dd0f161f98353073e19dc1e245b180b606542d84c2581c617720dcc1fb032a06e260fc183064a0582609c407075d30161308547044d2fce130824117bb06741124bc380c22f0a5e6c4d709f12f1634886c49787019422f4bbf978a0fdc5df4ab7810a09ac0634aaf8b6a171a2fbcab70a6e2aba2eec0590bb9054e0a985f702312eee7728214976f066410a4bb389d216742c24ba5816602c42b34b97850e025c1254b77818a02cc77b81ee969f0604076812a88a3114420283ae8e8f0ffc3a34b419cee046a58ec5990606169a587c0d901412c0e19b82a106512b4613283409593135427a4a9f8d521ab2544c4d51d111e4e08582c28efb044418582c28edf039c0b046178f261df423e86168eb70c442d3474786ba0eaa30bc77d0e8e129c30b875a871713cc33886c487030e0400a838a8ed3012c1f4874f86ae0e0a38fc64905651bd62c085028c2f1e4c3be86170952127c25586a10e9e1dbc37a869106da1044707842b0ed203f42cb871f061e169a376c29b065d123625c848c8dd30c2c16346e5824a1b8e2cf84668dc3167c17546db882e10ea36cce2d1d551b5e2cf812505d51b4e110832e8da313842a346cf8b3e049423784608cdb1a8434884288cc71394271802885070a0c77846298152198a30dc0fd02e9185e03d807f093e129c3b785df0eb5184614483488c1f08842a445f984420ca22f9c2890add17be14a831e8bcf067411345e580fe01f42f1c4d70a7d177e208848a8bb309ac1928ea48bab01fc1fb85b28b7700440e744ef8da6142a24bc04b013d116e25483d887370afc02681d4872b139c2a3438f80660ed41ce8ef500d90d865e1850717750b361668ad101962dda166c0d1019a2a22165c03f013d096624b861884a30b3473c421b81e60a6c0b041e981b606ee0228de8823b13bc30b41019b9e0fe46e1403b86c20d7c2c24001800235ea005c6df07050006000800b01a2339a005cca9000235840058101037600ec5948139023a04b409c861a807700ec0ddcce7019a2efa01dc03b165104ce350848480770d0c01d811d9b4207e43078d2e80770d0c01f80a70192368461c860f1a5e00ec37186d8820304046b081990002029c08e8b1d062a086c314866d026606ec58a4133825e096208ec1391b6e0664053831508b6086a080cd610332000405380c90016040408e81331b6e066418a8335043603843148c250cda06ee1658ed0826704cc6db81991d9a17bc19a411d963a1b3c54f4101833205ac12885e702023a1c18a821b0c4e18f40f4811d037604cc1c7816d196a07e466b438f980a07e4612425983322c74557831503d23ab410d425184a2066408083150436189c749866905961752128c1990bce096411782170c4e18f408081e9023a04cc0ddca9f02da2b4208ecc4702da2f32080cc2d02da3372000c0011af500ae14c82c0800f0e4411c40019ac2002c1288001000e00ac5b08101005a099412b819900d6171430a86230cd2086c164831306863274167818f187d00ae003802b020308041a18c9c8057001c1a18c9d01b20204132802b0b8a180c7698c8b1d0e39bc640402b84ae01f402d86150b6619a41f882cf01fe30fa003c00704020d0c6d04007800e0d0c0cc82570202085c117821b0626099401585c50c2a19a4164811d031f061c1a0411d84ae17941c7811c805701ac0c7802b006600b40178bb7168214040e9802708720e1a0c7ced300d600b45c54007800e172c304818f03f608041a18d1319ae39bc743418f84ca020406c825700b601f400385c50b660fc407f81990c46085c11785cb0c1239d41a1811d031e2c0c36b418f81b2011c737809c823b311c7838cd681ff01840c380c6800f036476980ff04020d0c0038d1281ff3b4c06c826500d600ac1a185f90102095c0cc807d00b606ec65a8061030e031c36d83f102d6177c07f809c800332a41288d610016000406c8db704ae066418a821b0c4e18a4080863d1ce21824100818e800336dc0058d6104a200040fd8201023a095c0cc83150436189c314863d1ce218240c7c1e9072a0e6c2dd812f031e335a2ddc12f175a05bc66b439b969e3b7c62343958bce) (q (ReplayFast.packedGroup 6 0x5c24f84a9073612ac267816307aa337c6e08ca51b7a111c2418ca2964f108c2c2462382e605b45b245f5800a03dc6bd45c9803600341f68ab28b8b36bc6d285371ae510fe030814685a3111c08c425d84ba0194671425d84ba0b4421f800501a200bc03280631ab636340ff85c885a3097421f800500ca018c0308d9d1ab631b406f834305a239a212ec43f000a034405d80ad00ca018c00b800d02d605cc0b68d5b177a329c04e8161045e0c4c12e8e87048634ac6bb8ed3032a095c5dd425d802e02ec0b0831300c2019463680631ab6363412e85f503fe3bac2e28db50c46307c5db8d76956710cc1c1425d80ca005c129825d04ae360c60f8d6a951f2d7c002475784be095c6bc470383f6341a220c17308810916056800d048a02720ccc07d033216d2220c0cd011d10fe02f806516490e6e00d800d094e39ba0f1c05f15a50016002805f162e0e6c002813d1ca9046e030805f156100160f180050236375a002c00500ca374a0f1c3b5000a0e6c0328e61186100161cd801b001a00141c18437070a078c72b806100be140423c846f087e398c547443f80c601845e78c15180e111c3814005800a0e6c09e8e5703c60fe472a843f07da2d0a21fc063182a01845e783df0176015400b84b10946058c5fa800917bd078e0328c37000a046e09e839a8013034421f40058736001421b8c26800b017c72b806300c2015422083f9162e319c6a5844718ba345466c803103f6034403585c50cea39d408d8ee1000a00240f1839e8ba711d43c1444180ca367221fc0e30ba50e6e72b84b5178601947368c3b09a20e6c5938dc700ca018417d83b91b7231b421c84410ead0e6e25a84d11786017c1cd82fb076e10fc1d9875708722c8a1cdc4b51786018c030801915660ed46df8d6718e20e6c2238d350e0707ec3814c3b80ca395461b83b7187539b60328e6d1b3a0edc6d34ab3896a2f0c030805f1566398e2238764964f12d45e1806500c2017c5938aad08821d9272bce571cb2398c73b8e7f076a0edc7388dbe9d03325c27d4e7f9cae39647318e7700ca39fc1dc8e711b7139fe0328dc69cef398c72c8e5700ca017c592805f165a017c1d98b231ce3006c00684391cdf12a41c14e6d80be2c5a732cb2907c22a2a731ce591cae133c09e8da89cc304f46e94e5980e21e0a168c2d11b69395e6eb8e551cae0ed41db8c3118763964603843318b939660318c1503f61c1272bce55076a0edc0318c15186230ec5fa80d108f2317476b8c068ba705bc2e94e5580be2a82727c6450c42083a19ac199066938e62bf857908c538b6299853109be140a1cdc5010735375e0328c369ba736746e6c3b51b31317600d800d18b931fe21e847e96bf018402f80f70281174e03c802d011e174c2e78e8d0c7a16cc03581dd1cf12a4e5498c7f02e22dd2549c17302da2d7a548c0bb002e12c40b14a7d8226050253bca7d152629dc0b78a9094fb373453e8171157137360b9816d14f535a60db84fa9a830a241a641e39da617140f185b298e716641818dd68e3f018402f8148871f0d441c7444399e608146a042fb8e8211ac3b24071888601c417d46ff8e3e2b2217dc6ff017e02ec032806109960bec2644707852606d426a8ac90b22394237fc0bf0176165c265444380e2374c030844318e5196e393877b03be1c12221c0650cb6110c6e4465b80c201c4032845f0ec90bee20c846280e311d405f80bb00c6132c6b48071017602fc26585a500ca017c6d48b2f1b92080437f40718b4a02fc05d806500c6017c00d800d08f611d42658dcd1b522cbc6b48dc904021c1c1c38dc100660ed417d865b00e1373603180611b99384e1cb8aac9c23193c7554df58512073a6f9c1ff03f634126f0c1c90deb1bd41604dd780c6018414c82ec8dff1c0c1cb86fe9bab0e5c1b88d528d3b163c34e8e388e0f149c3834dcd9ad236a41678c729b6f12541ea4db3845a36c6150832a9b47097c0f34d959bf20eaa6c9c4070755363e29086768c4f02cc058856a87d30fa42dcc35707a9085e01b825b032e08d42dc8627042d362e0d281ec84a3037c1284d8788360d942c24d85815a02ac1ab804f0051328e071816d19451a8e36086a29aff1ae431f4d7b80c2017c0a14d7580c607bc00f80c69adf167c2c24d6d86e2358626b84f29aa30c0471b4d4986de13ca6a1c6890d6934f62cf845c8717135c1c585389a5f004477f4d298096029225bc087010a12da68dcd3b1a9214dc6a74d0989ae13d438fc71f0d6d338604080850392093266ec47b0b4d335e12d85dc99a3343c62982cf19e1333e0d984fa9997077c2774cb596a20f84635437586ea02dc05a8341068d32a62388c64993b11f42d346818d022fae34a842697ab10a434a868096732fac5ea816f1671104e209819086eb0c441ba4bad975a191a64cc4f5192f1acc3224c9581020214144824a99170a4c15a4b8b81160efc5c54b3597ce05bc59a4c878366320626b84f497af135c5d3c2130a752d6e1df848486eb0b5c39c837516b6325437e4b5b89561e1a29fc3bf0a7d2b0e21482b50c9f192434b43758c9e0dd4179870f06163a2c392464f86ea1cbc05b801f01062b0c0f6870f0c9e06c41858724958708bc007801f1d290dd6397871b06660dd2327cc8705a230f21bac2f30102021418587251d2e06bc12642d7816e) (ReplayFast.packedGroup 6 0x1f4c0cc85648de3127c3db467d843a1e846c387a30f4e1bc410883bd02d6044c6d980fd1be6127c59d89f906e622dc0db808b0cf937f632482b89be703f410883bd093e12546d78b3b0bc61b1432186711ba615946ebc1b5036e1ffa6e9c939113606dc6dec29305712cee04389f50eea22cc0458b470b5a16a459d8b4906720cec20180c69b6736cc6dac49f122136ce1de849f121a178c364868911ce0dcc1f1808b10f936be1508337065536960db85648f43008c01287a09b471a241f14d878f46361c013803586ca0d5c01a4d8787ae37e40d5819d1b070e0c2814d7b8092027a10ec4a3094a08746bd46dd85a61b746454d798d6a1adc32486951af20ae26bdc2891776092412583d70092009c04f80b10be615ac29281d49af315d42154c578d2a10b2548c5651a860f8a10ec21d152230d624f8a1a843b0874548c289177614a477d85f2843b08741448bbb1521087610e8bfb893e29aa10ec49f043e087425184a505122eec1eb8025002a044c48a8bfb185703f43f64bfb87ae0d5c10883bd14c227f426b85e306e61b1461985ad0b5230ac61a83211df60c9462b89590526163434f840f1476166c6c34be597ca2fec0b78b489aef06d45644d7386e638321ffc35d07fe0f5a29ec53d05120fac1254cb7865e31fe194818302c52f0e2ca85228a831b143388d608a7b128c2588bc31ae62f0c29e8211077a150449287f9133e32dc52c45418a7a2f0c2548211077a244c5348c7f0a4e150263fca5f0bc61b2c33389930fd629240a885ee978714f463f85f28a7b14f45e18d738952286229ec211178612a44898a6d14d20ef452487eb082203f429e84290f5a35ae51c846b139514f6349868d0d82387c29e8d358b521212683c01503a9339e20d80289997166c22e4cc388e2165c22e4b8d89b216245c64cb782a2177c71185ee994b1a5435a4c7f880609b463f4ca38d46122a642c4030be531fe116802707b931c6239845c98bb0bac076c18101da058a62bc3371b65312620185668a83309c5248a650fd6272c20884d90b12150407e8c418d8a1a44355842b08520ecc2844c3b8aa6275a613c55314c9305623588fa980f00a41548917883a1612464c4110bbe3884213480d901a241448b88c9082213645e7c5890aa6332a5e1c28917760f7400a83eb049e0a2410f8a9103a92eee201856e8ba7174c0a44bb7850e093a5c6cacb0a812dee1cb85088a8313642a9854096cb06742814b5f86e2383a5a8c3a90a452d061be81cb0a052b2e34f86c4956701645a04aaf860a0b9a548c56f04da14942b54a8f84da159a10bc079042d09160688244904b08046f941b9806206e20a9c0e302a5123620a848c807b061401e47b9862233723d8c29b065102b628a80ac8f5b0c446234259830a096230ec2690c391e9e37880a10f47004c00a87a1844e03141eb470380f601f42f746f1816202cc113802707ad1a2e13680c68cfb08f41f186350d1519ee0db823c8c5b19c427a423b8c5a08ea315c26303e5188e011801103a917d60cd81f083cb0b3c0f245f187aa01ba2f4c58305d9174e218814a83cb06540fc81e48b9310242dac18b099116c602681128acb0dcc5e645638c462dec64244eb865e0904703449986e60dc441242cb81ae0b2a221c19d03a511060c2876e873713ac0144393865e0d021a8c5191b250b460d1862a84bb110c0ff8702848b396c31b41e381a201aa0f0c4ed0796151a0ccc19903c21eb40da87b083c306c40d987b883331e843d381b70f45046e2b180c50ac902fe1108248815b15e42bf81a504c607ba02ac5071b45005e056800d19850016030825d002e001408d83b718e1001600b800500c23122002c01704ba00140cc802f03c607842518a91095a0f7c0318061017e317c5a88c4107ce317403c844101c231bc02a8c5683c7006c00681e28333005c12e801b001a06640f1cab3017d0666002801700c2017c0f18a7902e6066425886f083c7005c12e81e18b9202fa0ccc01704ba0e6c05fc06102360ed463540bb8822109a02ac5cf06a616c200bc017073617d42e9825d0eca111c72c403d8932058a01ac1cf0a05005e12e8017017e017c01a8b1104a62a3c0f180d5000a037c02a8b2306a200f416881e1017606340cc85b502d605cc58281951516091457142d180be01f403d8b0515960c142ec8348817717a405d8ec083c3181c301863d0b6602ee1c98118806b005c2fa8a8f000a017c0f185a503c202ec716822f048e2a2c01a8173011b033404641e180be005c591825d00be005c0028a8f0bea15b459883fb017e141c2d280df06a2078422382d10cf60e7a0f0c0170bea017c59784cf0f0502fe031805f15e902ee05e80ad051d005e002825d0bea2d7c1da802f01be018c02a801b001a005c66f8cc50866172462e838316f232dc1f3807901963b4c0ca8aaf19cd005e12e85f5000a037c00b84330b9202ec1688ee100e231fa05dc01b001a0e0c1ef80d1005e018c2f48dfd0ba2172c220806b173207ec62e8b8c802f09741da80050176005c05f84b10946058c652816d0de102fe2fa8a8f04ba0ed42d280631aae0344002802f01be02fc02a801b16ca129425783d508fe36f421e807f07e60d4c77085dd0bd217c42da867d03c20e7a5b2c25d076a0014056800d013e2ee40b986f096bf0ed405f80bb0036)))) (q (q (ReplayFast.packedGroup 6 0x361c36286c10ce21aac37588f30a1614242558cc30f66058c148832d0d3e0cc42d78445127e077c41f49ff83be33c2479ca131142318442048f1854216642c248e391e2238c47988d51b0e0dbc2a047f38bc608743f989ff14b522f645e822694b70f641ed84030be600d23f9c5e30fe627fe2548a1a93ef089c406c33b06511fce2f1821d07b20f6c0598403004e00542f981d7014223dc51189e7114e06dc50d84ab0fb6022c3f7cb8f0b522e423f4c40f0f770dc46b68beb0d691ece2558163065d1e860bd824c8cf339445e645e38f4214ac10e87e90f4219e42f18e03101a12a45ce84ab07b20f6c3dd87b30fde1f542018bbb004e00541ab81b706e618c40eb85291a3e349c67885070fe51fa63d0852b043a19e43d085e30fd212c41ed8357148e29744fb8dc109721eb451b49f786e60dc44d347a18bc619e43d084ab0fed22f62728b648f4329ac33cc6790952087433c88bd1c06021c1ec83db018a02cc0618403004a00541b18cc31bd217cc5ce84ab0256058c0898e1b1c4e050233cc8bd0bc60ef433c84b10a7a14ac3d0495585ea0aca3d0c7e503321e8233cc8bd043a0ef41ec83db0806009c00a83570a5614a44aa81d50be62e744ff84d70cf206dc27a86ad0d7214e46c385a913ee0dcc69249ff93ea19e442e8a5b138a06c42a9836d1a4d255648689550d5a35846b6837311a5255635c8c34917b178c10e88bd101a00d41ed84a909621fb245ec5e3043a203445e84a9117a0f641ed80c5004e089c4aa8b03095606643e187d70fc61fc42b282930b1a104426b8e5092ab12ac3de48bd8fda12c448a83d907b6100c013801506ae075c45d89fd14c20dcc0db887f9a4e16a4692462f80a20e1a2f1c21d0bc62034317803507b614ac2548a6a8c5f20342f1816b043a18bc5ce88bd10fe03f44aa84a907b20f6c05980c30806009c012801506ae028c0b181d702262f942d48c0b186606d424c4955916e25540db829310c20ae432286b318c214a4531487f82d621fc48884a907b20f6c47480b3004e00541ab83730116028c0eb8b870366203a45ec16b043a246445e8a5d01fa12a41ec83db13fe02cc2018025002a022c0518113169216a45a3462f843a178c406816b124603f44618a6f14d612a41ec83db140a02cc012801506ae0dcc04580a302262cf22f1c21d077a18bc07e8be30952178c292852b14ce292c4e684d90aa616246c384111881178e10e8be3101a12a431780fd077a315c5ce86790bc6135c0db8bfb06e227042088529125e20ac4e38293179d178e42e81b10a52178a33cc8ad110a22cc20882930b1a135c33c869f0d821a8469a853898af22ec53081b717f62fe61b889cc97c7203431780fd02d608741ec83db0166030c2018025002a028c0b1811317ca16a45fc8b4702de2f8a406c21d0a7a19f664283d88c5f087433e853d0c5e0ef42a8840307ba0d8c1b2803518ae135c29c86c50d921a942548915173a231c481858d0822121434f84b9052223ec2cb85848c5f15bc6da84f103a220345ce8529095218ac43e880b121e18bc46381b303be33f26dac80d0a56315e254890c901b12a448a467d82d6087470183d907b6031405980c30806009c012801506ca058c04f85f3006a089c0eb8daf065e07b4148857d0a46203425984d108fa23ac44088110cfa022c0d98b90986b361c48745e392a2296c14985e31b0d2fee07e8d7917992eb662b86b4973b0a8458183370b320c1c16882e889e70dcc2794b3b881e2eb23f3c2930b2216fa3d7c4d90aa62dea365c4d70a5213d43658a148f470a4c159421d8946087224dc49b0b091e8626b852909ea1f9c365c6ad0d72361a342c211160519f62a9891e8c5f154c487462d87c6350c27c45e38d8a190c15c421d894a178c3d085e30d96178c10e852b186908762f1821d077a1e8c59d84d70cfa06dc342808b0c5a18bc362823f0a7209d43d3c5510add1bc602480a48d0b127c4f0467d893e22822f1c4a50bc61e9c25285e30cfa14ac24f87ec8cfb087425285e30de20ef433e86850f5e135c0db83730aca1ab435c85390b522a460e883811a491ebe24f87e48d0b127c3e9467d893e1eba2f1c67d0bc614ac5fd45e3843a178c33e8db501fa0ef45488b9d01162c0c6e981b706e60f8c24f868512aa190c6de4dd3893e29725cec49f116d2a4624f89f88fff103c214467d82d6178c10e867d006a0f5c0598403014614942958bbb160618ac24f89fd1176022c4ac8a6710ca154c0ef8b9c8cfb19f407e85e3043a0ef43ff849f092a0cbc14882a11ba6022c5488a6112a237cc15a86450d82361c710c52914b537ce17a885c9ba727d46e981b70c8a1acc5e6889b86e2268a3ffc21d0bc619f407e889b093e12541978291054222cc4428df3056a19143598565036a1ffa6f9c2f50ffd226e24f889a952306dc1b98a908cfb19f4295849f122900d601380150069361e26c85530a7119f610e83bd093e243447384d706e621f4045867c8f6f022c1f1467d87c61a1433884f28bc719f42f184a50f43127c3ec45e38cfa08743d08d870f6e178c365c49f142d178e10883bd1676178c3658635093e22840db823d011627826d9c1b7011608f259dc49f14251ede33e87a3893e23ba33ec21d0f42361c10883bd0cfa12943d187a7893e1fa23d1c4a5093e1f942f186c50ce2) (q (ReplayFast.packedGroup 6 0x12ac09984e10a0601240e7817b1c11278605789e08dc3049471d86e11d7b09bc0f74ebb84e615aa75cc40507553636234845f14c5362605080b307a92c4627086d10a9a06747424335962236241da8d8c81c3038419a4eb58a0e0e3a759cbbb07b102f615480bd135d3ab60be814a9d37167473b8584817b37e405e856a9d2b0d5473f4b0b84563a14368482596162b6c4128cee9d2306c47534e8f85da03c42c24e8b9d1206c4439821310453a26468821312453a162a68559044939fe14e829f005139de1518e769cdf189c2b7418983120522585ce6f161539de15280289ce309c40f74e6f840a07dc5774e6d8b3e107415285849cd304ec0bf4e3b8b3e38ea731c12505cd398608582c685d3160c17446e58dca11fa72cca09097228326b5cd6b14312c2e69f88251615395e2d08584825304a437140e981d203ac2c24e31852a0a4c4944e218b4a36626dac86503be299a6d2c4a509620884270854d0a92100c04383d5003608846d286cd065a0564063828102f6092a366c3390d99369604a8287049534e62f387b09a673a041594d31836e06d44014d139a0634c429b8d3899ff33fc68c85371a2534861aa83ac98a70efc4f44be3800a1d2a548c4ab026522161b9888494bb193c05d4a478422150251bc3f3071d28ce2c5858d129127d6186834693c302cc266490388fa1d6a442c37113511a8e1b88cce8aef0dbc6674133895e04ca29cce150699122629c86a3091113a62cd8585073713a41cd4565860a0d1a1b2c02703a504ce099836514c204cc45d8b91122a06dc53584d7110a12945a3857712b236bc0a685648aef0a4c2c685770c920acc17a8864800f0844192834706920bcc13a8007056522de13a82388acb12c44fe8be31b6a1592222c41b09d21112456c41b176522160998a1a8a83150472a41338f5a12bc0998b9d06ca29744a88a3314be284c20784b113ea38c448684a514860efc25c84850d42396426c8e20826712bc3d681328d7b193c215467998a618fa2e1c6bd057104ce1b284b11c621294262813313f222dc50b8a371222291c1b981b709722a42099cb9d096238c425288ad026624e444288c7128e25041df8373036e12e420a85c3179904ce5ce84b11c62129445684d7098a04cc0eb83650b1a074448182931bae2784208889b0cf127864f08a09077e34ca481c38110fa239c4778e611a4122b626b88ad145a28344a589031b4a164c2078e568267244c5348a191492135c20889fb1472255c1df81329ca339442b24d2188220dcc1df8bcd0d5a387c24284b503ae0dcc1df81d11a4134ce25c8d329cc306dc0d9880a826712e4099489b86e6226a363c6c70565170e2e186ac9b4b240c6d289ea826739640994e5b8b7e1ab4640468186e21a02355c1b50d55396614985930d3d395e1498e509cab135c29d4e27836e35a411e86350d6d380e0ef850a9be7177c6edc6a30a71374e01384229b7b06dc3d14db59c3e1ab261ac373017610c665284fa86cb10c41b28b9185361e4a218c4af1a3e10c40ae814d173a12c418887ad069a0d1c5a782650a560c445348a49172210443508691051e036c0a0814901ee11a42144431973a12c425784a50a5629a450c8a490822149c18887ad069a0d1c132833b051e036c06c817f01ee10c40a4846908521a4c3608c349ac31184231840509912e465248b9113f534d61b68dbe95870a4c2088ac29a4f0b746ca83550a05238e01388e29a3f14ac50c4cf18b1e103c3404cc38166132a3c9c30b0f25321620083d898af106c2c24c539c3e121a4aac2930362255216dc2db065131062c489b8986b29244fd8a65077e361a1b2c4a506c9302e20083d697f70db470748f1833a23d21b2c91509622fac2578959168e292c535829313fa0efc2c68a6d0a4a299c478836497d70c145e74be393fa2d1c5258ddb14d52f3e19b8346972310446ed4b658026009c1c14b4986f2140a5a3ca4b0822286a59ec42b1435238e011842311c52b2e4d7832894c7286c4e6846b1475287e1308a1d81b20a3a4ffc32b065a02144d749e38106021419649b181b2210a4d7c2a7055200a249fc0c501660a3a47ac261044d23c626c8aca91c70a9c2728584914b06c415948a3880e0ea243fc3f9071d1ff668f844718a51fbe1ab83da8a7b011c04e41f59b8237241da8b2e83af075c0fa853d095a0f641ed80c30806009c01284af02c617cc365857d0f71075e0fa84a7122a14f43fe83d9080617cc0fa84af0a7a1ff41ed8015006a009c0eb83d9016602842018a6113fa1fb445d808b036e1fba3fec4ad03e91fce02380d901391bae25c8a3a8d970cbc195826b044d1aae0db87fc8cfb030c0b14671897228ca2f1c581065114f625081f48a1303dc64544458b3616121b2cd8714cd087636286ab0a1507d60fa85e3088a12a450b41f5843a0f6c28480350bc611144f28509114a23d410e83db06ae0d941b18015004e0f640628a1f03ae06dc51488f10a52250c51281f51362211c1b789fe8a13087433e44458fe614ac29e84450fe6178c28484a9077a228450981b70d9514f629e84448a1311142f184a911dd11163f985e3043a380c1de83d907b603142018027004a00541b1836506ae14a4478852b0be6089c0eb88e3080617cc29580c3077a111450e88a3135e278c0db836f10fd111626c85530b12) (ReplayFast.packedGroup 6 0x7543ba82ed036a1d042c186e308f61d943ac838706e21ff2689c6af0d862b2472a81af04220922685c60f0442178a681cd5103a9040625a8100993b16641848c9c8013016400441e7806601b2001c06b0006079a612c07b184934061438281018d33e60278382976f093c12682810459025604a8bb69973030406185668c3b152430e8522824f049c2318eb908c1323608f82ec81af035c0504c57882210aa629c6eb1495313e262840a988713945e44c3d88360d9a616c59f18ad30260e78c05833638ea5d9c2991765063e2ac818f0add08e61098238971b01340e7453b84263a446bf853a967b15542a44769833a1da248bc59b122d2b960418085065d2ade0438ab68f2739dc3c948c984c208a23c9c4191add1b963728d3c831f09841338548831b0984112415384260c62003c4ab095e001a05ec19d0455005e14d82c2800f063400b8007017a0a241258349066208446a082f3039206bc18285d902fe03dc48a895905260adc31f865d0d62265205ec8c914c611a4003818d002e02f41a3834d1bda0a140a48125031d02f62528793122a16ec23484b105e60c144ac8293017a0d2452e817f02123b0c0a98525185902f60d782b30c8e1a5425884a51bda2b9407b80bd168e2cf2572c17f0286060471e48c9800e129400b88c90f271e4c085830b053e05fc1a38a5d830638f2464c007096212940c688c902123b0c0a9852515c9232600b817f094a12c4003818d0b7638f40c1834705e606bc52e45bb804616ea003c4b1094a063400b8007192a36940e481cb0512070c6a0824b06920bcc1088e73066e0c84192817f0272040c09e88c914c62f8c01484e3083616142cd8b8c91930a242528da5096206340e48a5b14d627f44328a4b077e2322518ca3118a628fa464cd63165607fc6c84007831a005c4648b9114c611a409984b1094a06bc48a81531d860134021817f0286049445d800712b123265c8813309c212c4252818d002e054c761819d009a05fc0a68325069215b460283bd1436292c05e88c8956f0d5c014418d831a0c2c73049b187b6138c1ab8502831b12c42528017011214940c68347069a2adc4d88c0915cb29ac4ca88bb15ca2452604cc090da12ade25884a5026613840a9850304460c942b68c0502fe00d40278d82831b12c42528017011214940c689b1156e30f4604856d06923aec2e482730186101c7508d8c987b245404484a5096226c429286d1185b22ec535899515cb2d1c4fe8a671496084c14a8ae4981313847428bc98026009c6c14ab7802e022425284b1031a0bcc68149b194b600d427081531b060f540098769818a08920c6c01701121294258813302a613842818305031a0d242b686d1006a0e0c027817f122a256445d8d01000f0a4c003460b9082077c50a418d826612942588153044613842818e0b0a4a005c192832102fe013c097813d1b06349c01a86df0da216842e4845e82a713842a4854d0aae00d41ea40898512093a00bc1530112005c0c6442797760f7200bc1c9009202042588017014202c405780b301b214e41a482ff06810636044817d0dd1054e5c88088817b286c4fe836d1399022604484b1017a35041a689b11d7d02f605e8525011205ec6d784b1084e0ce40f9833b066205f425784a509560c4c10c816b05e60d0c60484e11b4a140c421804b0ed20e0c059854d06aa0d6426483210b0a161c0a989151b1a04544ac829305aa19343208d010565054e2d0843d02a604dc6808ab682030fd4080415382a634043058bc882a7054c5ef80df023218f43038d0103193026044817b096202f421383430a4a12bc25284ab026609241088c08831b31d455d80d10319182e6258c3d189e2a943058c42981336bc5c6c91512b20a4c5358b4713fa299c5258ae5877e2e3255bcc0915ca342c67c8cb90c163232213c32b0692160414480d91086140a05ec08902f636bc0be84af094a12ac2588219010201247628e09065e0cb40e785830b020ce419d80951b4a296c2928501084e050c23f80bd00360d9c1d086cc817b02f42f94427855216042c1806101fe04ac4d783a106cd0226257821901120bcc21384ab096205f40bd8d41068e0d3406c82851086028428180130b021384056822b1a3a3ab2213c08905e601242588ee31a820282044c08102d6362429284a5095612c40be817b01120da402587690706009c00d84e306aa3a2c04a82890492344c1a4821104d61b4419885570b922adc07f833f1b1a286c5a38995122a38c42138c2d0d193a2e58588430a9a036473740898a4a0864281858109c613942708d13045602241a3834d050a02b40a58d1d88fe38ec0a081230725344e144824906920386135822c81130f6c10c8089045603841a1822b0b0215bc75d827301860c141c940e1869215b405680e1028611a4681ca5d1a0322ec432823b83622452070c30504ea045409b80e1122a34044ac88bb0b1a0a4c16a8e8b04761932680c95906662652070c0e11a06340456b83b91399340e45d8a6b04262652070cd0319f2344c6048c8d01c234726c4c4ab02fa14940d78219094a12c46c4828906923b346a083050682061c0a1846914bb286c4fe8915139a292c4ca836d14ba3a9a766c2730be5362602481cf09ca3622765c36307a936267628049039e028401380d90ade36242a686269d7f))) (q (ReplayFast.packedGroup 6 0x154c53a44638b36118a180c3010e4e043471b450989b2154c285430f8a9a151c136856884ab16ec2d8420b8ff60c3c43b889111060a4c07b87110e260bd428486450c7e188435f864b112e14ac2948893112a06d426a81df0b22393c1058dd10a1a0b4c12a80d307f61702284c30f10ee224444182f50a112f5614a82b891233274448430f8bc20c3a444c2eb05da09bc0d2430f861e2224623888e9113220c6fd8889052e225c088888d01ee103c2c982c10afa169c234852b0a52224c44a84d517a93c1e1868edd858215f42d346d7866e0a8436b4c09824a390476e8e7718113c161f985e09e070c246234f019d92074277fc11d0a993a563d68a6c9a67129425585c890730a5469948358a361dd2032c0651d29126624c8835107100e6016803700722b721d4c03b075120d641a849906da20b277dc04f0731126624c883487bb128c1ee83ee9df30c2c1604ef78616005a1cfc3f9088e0e7a657ccaf16d608d465d4ce781d6339a77ac4bd09a132de1858d4082bf08840af8da5196d3bc607381629dd7011c04f4ee980760eb2773c421083e37921f4c54d049a100c1f44ee1836a3b8415d4ee5804600440e94e21844209326dfc1cd1d8916fe7108dbe8ab315542df44558ab21152771ce7f05891dfe3bf85e09dc3325c27b4edf88360e942314edd809a010c0a34d03805204146814edb85320c0471d4d09836a342276bce0b01ad143e1cb850e843b361c26c821c870b1b441c285468cf70a540db8e03042619ec0b882b8872303f4708842c846f08dc1c882b28633084c18c4ed58316132a768c2210a993b3e1e6854c8143036402480a109623a1a766c18302fd3b2e08d856908061532762c29b05890c0e14c8303058509861308ec48c2730e472385250f05173630985cc834b06940f7481f89c2140a21fc81f183908b602f843e835306a41164ec584820a3a760c1870255324628d8e70983b017c06d80c6983302c40598568878b111c1e246d98db23aa25acc51719212cb66df83b5165902360b7803701192ce66158a1a88a72d6459c4231980630641188c1c889f114c2278584979310545e841a7804e069c5e483888b7b037c2de4ebf808e044a75bc04f02253ab62c283210a9919b6208866d090903ce07981609c4b10542244ddb82a23892620c58b1881123e23e847509890f9e1f3848f08012f9604580fd02ed2d1607e8be48e67084c0438081010a020c0458ba116ae0efc0a887328ac7158c5a24afb95ca04cc2c08afa98eb003c00f81d497a30efc6ed848487cb022c1f24b35966a2f425f3cb6918ea05c45f34b3f82e22daa549ca93167d17de2fb8aa895f7021c042854c95d72bac29b8afa8ddb021404186ec9d43106424e4e4f9c9e0ada0afc4e1004a0884154860f00de0cbc201815f07a93a2e042808700dd3a0e11080bf1cf30934739c0d9013d37566fd8017009a3752056cc3f015a1522730c2f512b1388e179834c9c3b23dc1b988ea9baf202c48681b310f909ee028827b070d22ce6eb88b3036221726a1c3e51a8613ea615cc2b1229383604b824e8fcf13543f34ddf81fa23aa651c7ed01fa286a3d2c0fd0f49122624483bf1bbe15c46514489877e1222701c29504260c7a6eac2210446074a6e8c5911c053646149859103be0bd4452850b0d5218fa6c6c5231b160b7c2c24d8b84de362a6c4c21f065d35fe02380a49a6f10647654d2b83be0a5c169405980ae016263ec0d301aa2b4a02cc05900ba2ab2565cd2b07f634da00cc027003e00640098aca98f3105c5fbc59f024a118a06bc49f0956058a01fc03f01ad1b3e20b86ce97c338342078e1c86330ccc14b831896b710545ad449b89360cba5e9c4090acd2cf62738b3c96b32f4c5ac817118f12f6e2aa839497a705cc5ac4b5582e605b45aa42e98af60ba20f6c26f03d92dce136822c862b08440a68315065a25ea5aecb5d02e205b45b94b5d96ba05cc63e4b3f97b62cfa59bcbd3166d2d165a28be102de2fda5f4cbd902de2fba5edcbf102de2f6a5e9cbd302de2fa25accb6f02da2d626b7c5951205358e4358811036e200a6aec1b10366246a15fc2bf0699159e13985668c77182431d411981c6046269ec1a90449100620085b89a4f12040b1438586b60e12312c1a90c493476016806c98e703c40954a8f80222a3a602c29706352abe03e807b16ad2a3e01283848557009c01282ab0dbd09a675b8e788347068c13481ec8f07074477e877f85320bfc02682c28ef702b461c85028eeb09c40f9476581fa322a3acc12502911c9e73f8029020a0b0a1f9c301053230141f9471d88020f52370cbbb0aae151a337c33f0695178617f802a87eb014455b43f386021b821e1ce23090d0d4e1fa83fd1ba108561a983f300ba01fc2f08ec10cde3a0c2e883c3042a05440494669834a07c2114c2cf040219a20d5c229044a06ac2a347058a8a2a3a37fc4e10a91196e0da86fe8b7f139c307406380c6018455742fb8b0215e41764071852a16fa006ca9f0a190016382800d000a1d02006c78300ca018c038872705ea1c743d687410eca00342be85950efa1dec32d8759072e0bec2d18d5c801b1e0c03887ad0eca1dfc3a0806500c6006c00687b90a5214ac3ac83870ef6196c6ea877480e30bcc3c18071096a1dfc032806300c2006c006801918e614ac71a85990e3a) (q (ReplayFast.packedGroup 6 0x2f1c655816f19d13c7e61f8e710a913c462ab85b882430c1419f812105cd3bfe07e88fa824f167c0934c0b9816075a779cd7b0495051e0228146980b138c6024bd189b22f42261c671148506ae0d5854a82531064261812890131aac4044cc3815e330a73bc2491cee092a646c01101322972073c0e702cd3176150833718ba36ba33cc6791d550a961528c8c8c5308e431486b09dcf0cfc0634b2d881e03f459684289d47106c274466193be24d477389cd12de274c25387d10cc226ca39ac2f31a811986330849f1385198614b858d02a2104475186610cca1a7c35284d509ae1cd42ef4ee78956273239ac9d90e6a2772771c4110d7a3aaa74dc9c1097226d22b0c55f0ac2031a3a8c751072939fe1258df71cef01240ea42f181da0bc2732c28d0add39564aa882c9c67355c703467982a219e235cc6ad0d7239520acc159181938ae0d881b311b538565438afd046a2b6a6f3ce65164537965d78da107c236623fdc805036e1fea6e9cbe305d9373e2bf85831ae5355e0b18ef11dca3b12650c0d9014500160028ca09a0700147884421800a1082180c005060132d60028cb491ff001447f4107800a041a4ffc00513fd101e0028406981300146044d01800a3bfa67dc0051dc533e60028ee699cf00146814c33800a339a1cdc005073513a600284e888ab001422a43f5800a0fd2617c0051d35198e0028662980f00146034c0d800a3402393c0050e4d2ade0028ab68f2700143c946cd800a1b325ffc0051cfd2f8e0028e768a73001429c49af800a26ba5e5c0051de50a0e0028282819f00140674a99800a3852263c005098d22160028de48f3700146f340c7800a031a014c00500511e366178c33088e2f2a3b5c6bb1ba11d7e05180d90add1d462fd85228e830a641d44735877a2f6a30ec4e70c3919be06080af051e19ba390c72119011cae64e89ca8e43373c35b431b86620c6a38fc0231ba5178e11085e31da11c5e0528d290092207a385c9b3110a274a08ec00502391be60ad8e328deb0c940b2466b876a355a2bbc0310cd5018e103820119f501860fc8ae68037303454c81fb17fd001600d800480bf0ed4671401b97c60bcc78f870b0f362f8c179871f08d238ac78f875f00be01840a080f708e61dac20784290d2602a435987410036350438b80630e560bd4390810b09520d3437c875119f209d42bb808b0f1a08fc0d786f480c72f8c1798f1f1a821c5c38f84691c561d7c02f8061028203dc239876b081e10a434b864900c60cdc39a8f210e4206c45ea4f2197c60bcc78f8d410e2e1c7c2348e2b0ebe017c030814101ee11cc3b5840f08521a4c054810b005612a41a686f9035e1d4413a874b811608fa3a0c74117c60bcc3a58f1f88fa1c7a715c4790e3d2f8e5f1831100c2017c002847d0291376e24083d495b307f456c4dd78d5a1adc32e86350c9219ea193c585064e34f23bec4151bb508b618581110dd208b45b88e370efa11bc077834d19bb37b40a0422d8efa160c088830b1c6e38ac21d822d19ba0b5c1a681e9028d337608886e90efa160c21d8051053e15f43dc8cdd00520dec6eb4f1d8a8e15341368d3c84d709ac5574dd78dd20c2c6eb4f1b818a0d026ebc05103a635042994d438116350a66ec29d0ef92fd626a8cdc96a711cc26848b39166375a59acb53166905b60b6817102de2fd20b6cb4302da2de25f3c7e109721f725a9cbe702e605b45a94f198a8e2eda78bc33f068d3c5609281449bbb127c25384229b9f18d411c43fd81162d0a1fbc3fd07ee373a2e0c5c101fa2cb266dc9e109a12d8603c807f16c132860418ddd1e223bc25d0ccdb176205bc65045db8fc612e43ef43fb80fa01e403f8ba080bb01741fd85da9e2712742594cb5820e10ea180c087196a0c02788c5850843108420f8028996b0d8c5d94c6f996a31ba787c409099909a607182689e1b16c475b850299bb1acc33f86bf09ee0eec0fd850c86130c242cc8cdc9e170fb424b4f099da2100c3074e8f922a2f544ca4e4f872e2a4a71cc22104950c8e0c1832301e537be4978953072e251a602cc051bdd38ce081817e9c37061c1a3416982d205fa52ec17f094a29720b4c4a502d1384603e8079173d2dd606880cb16e9371e11086fe9b7313546a44d738752148a695c18502c9347601280150225301675c8e388787054420883c3180931ee07e8c7a9a13382c75b431781960c5a63dce111c510246066809098f316044444c47852a34225a8c37107212cb632782b8955f15f40d4c583035103be0778ec0943f14945364107820e043c01449e393c6386a284c5890a11248e1218a1e9243032c68e491d8512092248cc46f18f11c1620187048cdf0c14337418180f22aba0b4c18102d124461528e8e8f6716545a8468b893e1eca203c5470a9a101c34548ff809a38ca050c247014117a62bd85e8876723fc59683b707662c8a47fcdc71b720ee459248e98af21604774426f84de07ca46ec593072e13540ef850c9197164469545978b2e244244ac2891e020222448c5950eb5165e2cb8920901f11cc22f471386e61c4c6b945978b2e248a388c1df1a9d165e388859712051c4e63d86928e232374388852b12311c4647f8711095223a2388c529123a0e5c26a858f1a921ab4354850d101e077c64e88ca8b8303f4216456989ea325c5ea450b94e6) (ReplayFast.packedGroup 6 0x836103820119fa33ac29b8cf483cf00c4053c207014d018617982c10afa16042c18d8d0bf600ac6c583231e0e11a46fd8f1b093a079c4158e9b00c1079e7a987e900c3018c0308adc838f27d457f88690b8a0bcc5aa85950b4e149c1328b69057a04c4082810d038e1d141cd81e70a362e9465c82ed04c20a3c1c981c11a063bc20f3c2f316d2041408688690e8a0e6c0f380b3050e3bf40e980270f65079e1798b69020a04344348745073606bc41882bd04ca3a1c13a859504c20a3c0e081e7018e0cfc7248d7283cf0bcc5b4810d020a03dc2ca85a708d2141415680b901860fc46fc839b1a060d3c1d1816317860e4c0ed82c905f2194c32c86750b960e741cc8585081a1a3c30f820d12422dd40f38bb4838f17141798aff16d204340828b550a4e071c05580b3050e0e6c77e81d3004e2e943d941c78b8a0bcc5aa85950b4e2bfc5b48131057a0994130828f0382071c28a85110a360bb42c285670172030c68186190725145657f8265051e071c0e085c505e62da40828b550b2a169c09882bd01ee149c5dc82ed067e14546c788690b2a169c23483010d5e3bb43ae86810f111abe05c8d03189d1a3e357868f190210a45104bb984ca0a3c0e381c104c2392417985950b4e11a41cc8bb907522f0c1cd8087157219ac10087e8977302e46fc839b00763d3a5b4c2c301de05025aac5c505e62bfc4fa8b4b96962c745aa4b4b8a5a07140e681c904ca0a3c0558727004a02bc743886909fe14045a54aeb9d0e21a429681cd038a072427f850105e627d4132828f015602bc059872715d600945a5c5a31e4204ac0a082bd1e9a1614599c4b306c60fba595cbb9160f0804335c66b1ab52bfe71185c495e72c1c599853716552bae1d783b295bb2bac57941e595fe08d456e40a785fa194c32c86150b96078c0358317014e2da45a581e516d536b66368c6a97730bf432c85cb062e2ef41da8bb898db0ed46364d7185fa19642e58bff83c62de618b8b78965303340c84051809e01441634b059e0e04ec1634a7b97fe127253cc033170d0bbe53c8a8105de29ea55ccb31165214dc5824aa395462b341778ab89adb28f425c8a50979b36746e68b16975b36ac6d085371ae1250e6d7896e8f5f20f41df885a8d030dc45d68d6c8b8b171443487af13be2dc4185834d17a621a43fc8a4114563d1c207846b0b1603dc082810d128610a4349868d0d6602a432e8681179a29c25e9cbd309a11ebe3d785c49ad739cc1858de103920b145b28dfb16e60932613c213114d1ebe234886916e20cc4185834d13be1fe45208a2b1e8e103c07b8105021a10a4349868d0d6602a435f8dd90cba162c3d7868114e22f342a885af0972127c52c4bcd8f3e0e6c185834d04ea0b144628bcd0bc22f3c0d78239133d2f36462830b12c20c644cf829b1bf6381c69c80d6858b0c2c6f081c9058a0a1c1c183571e162d946fd8f188d030dc43408bcd052206bc77c47af9482162c4ef87af14e521a6185834d193a11f476e8ded1e9117162e28a6c8d03135c34045c586161714448811b184e35ac6d645c5861611a42e285e11aa20a642cc8131069a0bb461c85150a4e161420689cb14321eec52f45c58fd627d41858eeb0b2a3d44775830b0b2a3ce478d8e7b0ace21a4082810d069a2b4405a839b1e9e17ec29083a91b9e09ac24e8f530b8921a618588689ea728e425c8a489ea338bc376829b1bf60cec082810d07360d342c284eb0926058a7a7c5231b1a391c2c182c09dd70c2c7758e2f0dda0a6c6fd8105021a3c941a6833b09d6058c7a6c5a30a5a071427f8d029dd7046c296830b069a265c4348de103920b14143810d1dd613f41c18b6506ae3c6273dc0c51cf53c6e0c58f1b1da93cf6040808707dd3cde64f816f175d21a64fa8f4706991fa642488690fd2213a512cf370b2d250e2858f3c908f250c42381df14493cde79b8a751e9711a418587ad1c6a3c1c6318f4986162d545b84f379e6e29d27a3c017058e3ce474384529e6f0c2c6d3847d14d110c61b8843116bd3c8618585e11aa20a640e281311e4a3af41764bff88a20d9a4cbc34d068e2b441328f20930325ac4c087af132d0b161628ce103923784160810d17fd10ee2bf843a99f715c42154b49810a020412642c583920b1467d8581169133ee0e48ce1058a33ec2c08b408437086c79b4dd189b2154c6e84f45962a2c6c29b8afc9e8708640f4824e97ff0de45ff4f41836a1e8a3bac62b0eea15ba79fce4903461ec2557caaf04913cf608d8dac980b137c60241a78336069a309c2890c251bd60c186f49e7712fc5a94b6180f62d82135c32104d503be17080ee87d30fa42a44ce799ce075210ec55304390c561988314834f004c0d34a2f86da2fec05d8a2e989316042be858306ce31242914389809e0e2249bc371126d28761328a1c9de7062c5684b0f848e2c3a5aac1491d8203960a580e502912cfe779891c966f2cdc5aa8b3f18ed38ce6fd829b1c653ce619181831e6f1dbc1614f359c360d1c0c584669e67062c0c3845e9e6303041138f2f86761ec2796c57109f13cae77982489a73030419d8d389e530a5459645c1852a1702793c30b067614e2792c13d068d33a661f8ce8901f30341a440f181e20baa20ec125101d049e20e81269e470304790c0af051d33a60f78263049132ae2708e6c978f))))) (q (q (q (ReplayFast.packedGroup 6 0x3552016ce870bf60fbc15e8105009a018414482850bce0c2c15682c902422c0c10d802d02620d1c172803b05f237dc6ee8a631b4e359c0aa8af31bce16dc4f2402d859217ec1fd82ed0b3a0ebc1f8802d042e055466c8c9f18ce3cdc122421780b60154545819515a50556100815505ee19642e58317174500b60168acd15022a9c55e80cd04d100b66628ed90c0e18f4649863718bd00260308289009a085415e81050c263a1c2b6800106160ab41d9847f1e4a04c40f28009005908562808364805b00b45e641e58306035a016c3ed00b20a2414285e71c0e06041ba802d15160154569819507e22a640c5849f03ca2cc2016c3ed005a082e1678dac801301340308289050a179c3098e870ada000418582ad05922f3c79c8181001214bc28083ed179a0ecc02d847f0262133c24f802d151601545988ad3032a0fc40f2c45b07ed06560668e4c80ab095c12f8b088073194c32b8e750c0e2ca4551402d87da080413c8155019603445b64009851214942ce83650c1a0eca000c30b00c20ab443485290a5608e42f082c11bf60b1c78385830afa0a7c14e8375021a11a479281310cd200a46a0834d04d60c8c13a828d0ada027402a802d139201641a7803907020d5c1ef8001032a21840cb8cd900122aac57e8b1b150e2b0456d80e3042d00260fd8c5119122b2c0048b82832f07e41008ae2832b06546778cbd1a9e2e4c5778d3b1a8e323c0688235032e096c10a419590c22bd41038cf680730fb45e688470a222a2c01c8ae306e207e40f28800805b015407b802d041620ac0ca82291c2a09fe0fd8d14845308040fc8aa5059e0afa0cacaf50ace33bc5c982351a75015673d83ae805b01541ab8195175a00b428a85f704521a0416781f91029065656e802d1a3501561f68bcd005a1454571868103f20654422883f00aa384a11cc30b069a0184295830b05123b9411c8303092508e6030828910d208e47a5852b0a5201340e98365004e0eb44e4852b051201340e98027003e3b942948c3906160ecc1f68bcd0b461834423827f11fe12446f8427f851201340e98027003e03dc7728e87035e0fbc47f840d08521a4c35989f906da379c27d820110cd08e611c84690d1d08e61858609061608e41a6406b81a607fc13f8e7d00d508e6030852b0c3e0c2c11c85a30c1a3b94249c5ed068d0afe44189310e42249a11cc30b00c2168c29585290c3e18342e281af01ee013415e8f2503a60d9422182bf004e06842b68e87047234e47038e330926161211cc3ad04ea0ab473d83dd07ae161420686af047226b44b28721111908e62148c410d261acc05486bf1902260411c88928d5f2f345958ab88c3f0c2c6a0806087eb0c2c29b40618616018430f83f500c119ae51f8a2908d627721f6c66b15e9018603083ed0d1f0c2c304cb1d05a116de69a89f880c3018453a43ed8c120c2c6fd85e1132e182477c829d0b0215f41858dfb07da16da33ac47d139118e6054874a86cb0d941c3460980c2276c0308a750c120ab40308a250616149c575834c8c131824299852d0b2a0c2c31c8e2f053634e4703804d1c66074c2498df68c730c2c299852d0b2a18564cb860d8616354414c878302620bb2304c1c90b6f16dc29945ed9d82337228ec2bd020a14722e2ce471c920d122dbc47d00c229a21f6c503176e012c1f68f0b1ce6002c0588aae8a6f187c1fac30b18c50b36185834c83c70c2c163810d05820a746fd802b0bd906fe17b81550ca62aa42db8abe837b06f456e8229032a17dc7a28055859e0bdc0aa865316122c0430a8054837b2eb41fa82f7037e0b3c0f18031032a06f430685c717fd078e62c8c4d0a6e31520dfccf7006206fc18b81e316d506fe2e385cb0c1a18240df82cd195d0fd632b86590c0e172c1668b7884f32c1c17b8dad0cae181c3298e7507e9000e069825304f218e47468e9300050b360c88ed9019a0b3454685371505071e12088f080c317141798061038e187e16380411c8637a20e3c5c505e6318c030c5c505e6071c015806105e60b42030c5c505e6071c163810d00c214c42998dfb0056137c23f834d095235ac4cb45ed9c5a0de41ba8726838f071c57f451d8a3a147e01d8df907510be614c8741007637e20e3c0610b8a0bcc0e38533039214c426f8a6d16e209947028b69051e0af408280af01662e9417c868b132d0be62ce87410a450b460a48e1b0ba5071e7438533039a07140e485010a62137c17982ad0a42098c28f8e4705a20a3c1648299160602ac05780b301920be410d8d030ca6195c4f08e750c0e071c5b884a908b60b8c5038c6f07eb064431b8c82838f298c23f83b30fa23a6c5e340618b8a0bcc0e38060858b0fd41ab81c5070d071e6318b0480c3071c030852d02360b12104c209040e080467642c58b8a0bcc160802b1bf61604163810d069a0b144cb4567840e080467b4515805a00e41ab8add045206540fc82fd0caa194c3068e75037a00dc177422995c22ba429b8ad680732a2c57a803915c606540fc81bd0bda0bf2016c51106ae08346b882fd005a00c43298b4d16fe2df430a82288a232c1c6b8802d006229e2030c5c505e6071c1638f071bf600ac792839d00c1079e0f38cf704020bf46b88653005a19d45a68b89073e2e3a1cece7b0acd01862e282f3038e0b1c78382c11e4a09ac434852700c1) (q (ReplayFast.packedGroup 6 0x35041a68347009a04142b681bd010a06745f984430e4e3c9c01bc3cf0da100ce5f9856e800b00142f08f49000200dc2998e8b000a3be42be85830b020c2c6fd829d0dd2043414f881f156e3c7429886d1059a078c739822f00520d3c019847f16e2133c79c86e9026214c428d850506160ab443a806b03ce017201bc0050dd2043477c829d053e160c1858dfb0bc2000478388691e4a3ce401b852d06ea207c0148ab706f21b4425982af093900de0028ef90b02000401b85fb0a32151a01bc505000a1ba47838f25014e099477c829d0bc207b41858dfb1e7221a42be810d053e16042c180010a46157c76a8341132e02d41178029069e01642a6849d124612cc1ef803680db345c58c81fb1a9900de77c829d0bc21ba479281ed02620c2c156803700d7336458b80d11a96345476985cd037100de0f3805d05fa195432985d11cea2a8c1778091019a00dc049816f157501860fc8af880bb01740fc8ae280bb2b545668a81011a2af202cc705079639e201ccecb0a9100161858004806717ec28c86d0800b027403581c5039a13fc0df85310dda1c9c002803305a1001600b829b176616740028dae8067000403581bf0a62027414d81cd0dda071439380cb069e005c28e850509fe14040e484f1055a11a423f813109520d345b884cf093e02945e7806104c20c9406480391066079458b82ad0a0a0d3c01c801701ee0a6c105805916b20d9c1de893303ba0174019806d0b8e172c3398377041a2e8433687ca841b21fc64d8bab19aa05bc60d405d9752366c6cb807900b90166105834f007201641b1893503ba08340808da8841b2d841068cd3032a2ea2105cd471a9a21fc6a241e58a0a079457a8933059e270c4df84b91569079610082291982331c43f8cbe80732f341f681e504162a2c01c823905ed082e1f6820b04f107961f68b0715a62cbc0c886070bae18f411c8ab1073e18dc56341bf80d6149c4fa8b4b014d01ae04e829b000214d415685330a5a0c3428284e70b2a005c6ea85a70b0a01340748efb0f623cbc1978b0308d231cc12c816306723924251886900d6120424d841f014a029c2a788a3051e03240df882b03ca379c4d141e583ca08046d481010b7e08361c78d9c83cb07946ac8d5f146e35920f2c10103ca0e3c6ad41e59aa6316c1e28d54837f0fec5e683ed1656379c5458ad3165e06fc24c8059020206fc0f281dd0329079649b893a837f31ac58f83c5164106f62a4854b010e0472065c06f0dfe0d8c5ac40a7861a0d3204ec30b069a0c2c0008bf3013a029c299853100de071418082d0814f0c2c4fa8891169502765f9830b00020274299853100de07140e48301132d02765f9830b000227d42d1800916960af427385270b0a1854035c4e7096e131c1b1854c80c318c40f683488063094c035400986162da41a34001861614dc185834d061600242f082c705820a7c12b81490616002416382c1053e17840308257021a0a34144809d1bf6232414e86310ada0dd43938001055a11fc79284cf093e12a40f28e7b08b600c433088330a4a0ebc0538197019607ec58b40cb99fe344468c850713a9029e02c818115ea032c1038063041a312c6798447137500c60c0821b06aa0e0402c84f1006206f40cb80a719b22c6c5438055048906f60de8872814f065c13f403180b2060457a8cf70062029c065ccbd1a9e2e4c69d83f704b60652004c30b00120d32016c2cf037d002618580091c6e0b0c14f849280130004082800903ca04c4185834705a20cdc79c40098012018414482850bce184c2b68001061600b4098834705a20b9406585fb0e82101441984d114c627245798d6704022eb2065c061051200b4098830b05a20d1c1728e1b0012013410a8105050a179c3098e870ada000411a84d10952127c4198c85099a0fc410b80cb1bce26a210bc21715ba19ac57b42358512013410a82bd0c263a1c2b6874500e615fc291852f110a33e45994073809a37dc2c288ff09c6074a016c2bd00c20a247038009009a085414285e70c263a1c2b6800106160524016847f0bf612a4419849f04d201cc6f389a71116258c3e489a10426054455f421784523312016c2bd00c20a247038009009a085414285e70c263a1c2b680010616052423f802d046a20cc15f849f0302116c1f88216857f0c2c24f845b07e2032e10082bf019603445b742bf9b3236ac75a8d9c846b133c24f845b07e22bd40c08229198231dc6228cc719922dac65d80e3088e032c66b402d80c20004185814908fe12a41a3856d0512133c24f840b005a2a6419f8269106601cc6f389a715a608d45d6407380e6080466c407381a23b643038e8d00da01cc01982011b3109a6662822915ba379c4d3422981a23b643038e8d124201b40198b94805b1d2439d87310e2a1bbc399873e80130184144804d042a0414309856d0002002401682570452079618583470292079423f42579d823ac2114c00100c215b43098289009a085400485fb005a3a1c14285e706160ab410dc3fb07de052423f84cf093e086c02d822900aa379c569823516362a1c122c3f7032908d611a8239859e2ac211ac3fb042e1efc5df83f706a605bc656422984522ebc66c83ef1b3236845d68f3707c21f52114c3ef040205541678c6f1079086e1f78b99198a324c0b787f70fb61f5c3f1836d077e) (ReplayFast.packedGroup 6 0xb9a180c0070a610bf62538a6c85f3128420b846f0b3e04946b040e1866e038217bc4731e290bbe0a5847f024a050216dc0fd0d7a1d92167c1b117150b3611083e885933a0c0258e20858b30fc16d42c18146189c3af42bf93ce022c45342bd8dfe1b4411280c50b710abe27081cc853f28f45288a6f16b6280214ec36d17c106b633181ad1a050a66109826085033a2c442881e84ff11bc36d42798f5620f4045880284d3097457881f71619011e0238ec484cf139c3a842618d72320212dc29b065e20346ab425780922c3a11cc151091100362c881df001a3182115c3bd00dd087626b8d130ed5086e455808b13d1085650d837313f907360e6850283cb282c5138397136501ce039870a83c7030c0b2410b821629ba0f0c8a713ce022c3ed41d396ba2fa45a140479d06011c71041cd8dbe2c9a0e0c4550a9106e6204830e83130cbc4068ef080bf2b4c02f8cde830303044fb411793ba26a41df89c280cb1d1c08b854680ab1d1c032802700a905560c485d28217266410988be820b104451440ff9452309c4bd405589da0152065c5450455023673c824880e701cc0468a22814316042c185fb14f60eb2046c36d06e22802039c36f06e2279a032c3ab1b261d1c06281aa80ab3a142a34051956e3a141c24037844a00e2000c30b0a6e00045c8830b069a00041858037058e05040508168806f042c000402d8b1a077c10e4001806e00b4185800108e61d6201bc30b069a00dc046828d050a00b41858001068e11cc0a48ef501fd00de1858001005a32a4028803706160d34016830b00020154239814a80ab0144046802d0616000415e804d16e2099414780af00aa1e6c23981050292134422c807280ab110c772847304720e4a028c30b069a00b402a830b05820004654828116e214cc6f08ce108e6014479981b880ab0c2c6fd8996806f0724299402d80021eb401685e100aa07240e080370002167c14c877f045a0e6479e83f3053222b46734055800200b42f083f3005a00043bf85e114da149477e8eda805b0b3401680370616023402a874701960b1c1618e8700c9032e02a8a6d051200dc016822d0fe6032c0268747042a0fba065ca6d05121fcc02a802d0e8e023401b830b0582019602883ee80ab29b4046802d061600041d38a991c360554536830b051202340168001074e2a6470d859b006e1fcc02a804d057a078c0e9821b0291015600083a5074e166c144808d050a37ec160858300a234f459e83dc805b0c2c1a6808d14da0c2c000802d002e0b0c2c1857d00aa39ec1a340559e6a2a62016ca6d006e02340e681e50af20c2c2518289000201940268e870c560a1421e82ad0a5e071439383790ada30f40f083c7117a032c54c834701ce386c0c589cd0302015401641e5861629b401b84a3011a0734144800100ca14bc0f1c2bd0f3604140394065800237ec16382c10b0615f403283471e6a39ec26440cb8946032a0e6c001061607340f182c3058201342e28257004607942b6834c83c700042cd8581069a0d1c2b68f4e839b000401b830b03c60734161804d04ae071429941cd861600dc0f180010b06160414f829b0a6607342808885187a0f2c12d80010b3609846c6834a84c30e741a5425b8b0214cc2808c3d0796391c0f2826718910966066845283c7078c2994257857a30cc08284e8806f00043d6803680cb0194233402d876604c401640cd94ee080459b4037806e29b202ec05d17990196098845c806f00043d6830b00020b3414480370b3e17843ac8f050a4a183201bc30b068e033406182cd00020234142830b15a206e400b8037074e0e8408288850a5d00de18582cd0002023406680c315a2005c14281b9009a0a6c01b810504ae13040328ef1023a13aa12bc2cd019a00dc122c56d081500de18582cd019a030c5688017050a06e4026829b020a00dc1c984951de100de1468289006e38120f2c59b0736148a066c2cd011a0a34142830b018e386c066815599ba0b1a066c30b068e03341668285051a0a2404680c7045a0004366818b0306055469b835d048a37fc31240cd859a0a14146808d018e08b41858001068e062c0c180cd02ab3a8425940cd861600041448285011a0a340638d371e6a15f4160804d0b3618ac2bc8e1b194210f415686cd0316060c5f98181020a0b1412b8ebb02aa273402ac3ed179a024c10082cf15a62cbc02a8a8b019a07945594155906600b61f68bcd01260b3c0aa802c84af2fcc2b6854880cb030c20484c11de2151c275405180a20192122c3ff167a1d1a11cc4d1097e035a11ac4bf097a2a62053c0a714ed085e2c881df042d08a63d78872843706842274217877e08720dfca9314ee0ed45ae8b43037e05bc5ec420d922e3a8c014420b8e8e364c36841e798620ed461b41e587f22c920dfcbef076a2fc2004ca9503ee2a5a000c0010616002463182c68003042c00041b98bc237ec1a040098002042c0044001845a0002065c29b0d963cc477840c98aaa1872053cb3503f62cda04ec1a3106a1bfa049cc6b18da2ac2048c9e9097227ca046c6ed06e901ae7228c39068901761f681fd0669016661d89da80030fd40004005967a1bfc29740018616000400280591df21ba46fd829f053a04346a0834d0ada06340de403786160a242b681bd010a06742218bcb006e1c9a02cc30b0012))) (q (ReplayFast.packedGroup 6 0xa540a884870d421a9c321869b0d3e199c747844d09b6137475480f901f6064c12841278b3e1064092888905460c5c36b80551e3a3c7c09483d307a2398c54c8793067a0fdc03a82ee81b30c342378c08819b11a40928525180a049c7868144819713847208b1100720f5409080c501662f740e040639bc6150c0658b0a80a708041dd403983363c7a01bc0370a52149c1e44037806e00e429581d0807300dc0e8850109fe19bc2dd8e4105e638d42cc8bcf0f721eb423480531c8a0cf45ee803900c60d3449f828f01b20f741eb80cd094a297421188fe819b39041d685bb035e05842d88863019a07f45838de70fa5018e02181351ba5014e1798346806f38d42cc807105e600dc29580530f5a1ee45e78e6b0aca0a14252848f034a0a94031821902762972031c06310b9014e1798599006e14ac71a80710f5a1ee45e781d907020d1c1a6833f15323284029813b026a2ddc176832302b5014e038885d0b320bcc3f28053054a05840538d1d0ace0eb4571819707da080a0ecc2f3006e14ac03885990f7238d45e787ad068e0d3419f8a990fca128c038885d091e05940ec8e9f02762ddc0fccb3503f22cda0ecc07110ba0bcc03180539d7a0b8c009802314f900de1798599006e3c5c3d687b91cd6159449f833d099630742528052835b065c1f689ca80a7218c0d28f5300c100de17985990a5a1ee43378e23127e0d1c19e8c1d006e0c5c0a082071e1900de17987ad0b321ee471a8bcf0cde388c49f83470a5a0cf460e828f01b20fa401b81d905c204c408f82e3035a0f84029403789c200da1f4c4cb0b320bcc0b283e9062e05040748f0c87d304c41718863014e2f9c0304037903e128c5b28036840738ac449406389860186101806300c106960d281ee82b7056c59a87e4834b1c7c0d243e186d2244c50c89cb14ca28e44c98a6909b20a541f943c994be01c60008070828f0efc5e0407180e213c40a38083001e0074040870f0e4a31d40da83c909561bf459a84a702250f260388787028d06ae6bf814a828f051c03881ab05e60e666a08924828f01c40d58881028e0bcc40881b311c2129c47b83750862240217bcd7909f506ae0a3807105e606ac6a084a7069a21d451581b513be0bdc2188a408357051c03882f309560dd45f583c9089e16740648d3117d6129c0d5866b08a506ae64086b703560fa41cc83e112f50e6626b856907320ffa1f4c7df07d21f6a229c99d0fee28fc7948a28889f13c42974447933a1fdc51f8a57083f0a543be43c99a622fac4cf8875118a1fe42538a2b01fa2f5432286b3199e0dc44ef41ab8cce192431a87d11132277433d896e828f01c448a841f00e20bcc0a38e6b1e2e35045f58285051a2a642578d3104ea22ec50d8865132a1c84535845503560ef41e883c914962d1c10a89fd199e30d43568d7908d2387c07b84851e2a1baa0a3c41f00e20bcc6a08beb028d0fee2508a1a828f22ec3f688651a6226540a38a1b01fa2f5432286b317f2333a0a3c4f1028e22ec3f68995073229ac27883fa885b1fdc07e8a288857289c07e87f487f70fec2974303866e0c0c2ce8c5c883f01c4536440d81fa212a1ffc8a701fa1ed21fdc59d019101c664e807087f306d40d9887680e3000403887351e060c244318a191472244c4e583cf836a10c21e5c39716be2fd4349420991f610c4477417390121aac0d9887a80e3166471a84690f5a1ee4000817317d60f2c1048529094a0fe41e784d51592162435686b50d2a0fec4da88d900e225a21fdc371086202ec51643f992f2285450488ef1356283414a84d51cb20fe2104c7ad041105ce1e58beb1c6a00042cc87b90f5a11a4104852902e607f63e689b511b225a479489aa82e705cc1b884fb0d6a1a541b88b5f085a3bfc3ee417389e207443ec8979142a210450488ef114223cc26a8589072e0e6435686b70ad2285c354863500aa143465981fd02e608fa104c00104110f2e00084f1116508261e58a18840f166401181ef1221080e0318ae6833306641048ad915a9074e3fe8d248333080c0fc820715d9056e1c0819903a6056c59b43f9882a1a720f3c1e715410fde0638455177606aa1fac4771c69099e2af8266873306dc1cc43f388d633c21f4c40f08d61eea1f0c43113050f2e45c8a3912260f2c4e543cf938e243c51a88b5079706dc218435393d20e5c50141eb854607ac71d40c997b617ec0644147824a11bc48c852f06a60e941518be30672041c0a340c18182030c2b541b98372151a1e2ce5f068d0eae0138d0687431554297439f844217e47848b970d990e7614d82210da60d94406802502c5005e00b8dd5053606221cccdd719010e3e25c8bc8870b0dcc215437786de20e21bac2f706990d9e0db808b170d056e0fc8498801b1354006415985ea3d02093c025024d0476055880e817f0a2459f4095817e388404a8081013205643668f090b0204740ad86d286cb3b4478483d482b308842f1832d1a16100c0ac43638442183c406856100710d7664b8d6886ab30046bf8b8286a724642908e3a869f04945fb86e308e63802186c46f06190ce620b846f196909a6270854d1e221bfa038c40f00e1097612e826915bd0c5e2bf8c7886072c0c6d78c3f06050c3e69087ef08150c363678919024a3ae4602837b0a050bde09282f708e637ac0a4430381da) (q (ReplayFast.packedGroup 6 0x1fb207fc9b1103e14ac00385b90166125c0dd83570802044c292874713fe013c1bf832b0b0615f42958525096631c407f41138a56001c292874701da00f44d884e1103e16e4200835704d20314061812502c6186470583270b4210cc22f403d89fe044c092802502c6059c0578d7b024e00f40eb41279b8e08842b6824a824b0f6c1ea836503c5044e72085bb0cfa0f52085c1cb038600a207fc0ff10de20cc3d58e4f10a103fe05387c30f6a1ef43ef87d10fea06c41cb81df19e503ee07d850303d215ba07dcded0add03260cc882481730fe43fd406380c60af200bc30b002d02de52a894f03be216a041c02112b101c628c8c12806f06040b186ca8043000401b807100421494293879e804301c401b80b9016e02d40558021001e007c1798d75010604943d683751cc602342f4810b01fe16d42518e95192a073c6c14083806e01c474580831b5e02040078085003e032464a852b039e03ec25584a90eaa1ce439287990e1e1bf438d808b042606c45bf40fb80e200dc2958786819300dc0388e8b0192327425584a7024d0326536803700e202ac0438081001e0bcc71a830908d237a407d8b490a020fbc08984a50191044e05580b9001e37a405a80b71aea020400e8083022604b438082590ddd04b604080b900420ec404181bf0ded01c601b80710f2216644818778824f00740078113017202dc2b5808101061c943b1850b168a1bf2085c0b505f103fe010801d001e007c6ca86e481f702ac05c80b7016a35d4007801f0e120a3c0e7819881e321bc43984d9033500de000803681d71f6c0f280ff057e2e7a046c579062d00de04684ab05e600dc04680f1068e0cfc24f8beb02ca04b425484df0b3a0d34143810b1a82129c1ba8c9d02b603ec71681cb1bda091c120816101d6047c17180290746148c5e98131024d03ae26f81411a3a3c340758c2e82c3157c37f415b8b3a14045b281e9092e34245db814105c6099a096cd41193a14c2078c08d05e600dc6a08c9d00e229c2046c0f1011a04b450f408d811a04b418080f0825b3c0c09682f3006e3504536412d81e20234293852b1c6a11a425284af0962032650c89fb1ea6299451c89cb0b120322070cd410a59032e0b68c8302da2d8c5ef409b987e07bc3bd80b11e55023601b82f31a8200dc078812d01c2026c06580e1011a04b4078803705e6149c0ad8e2d18c6149c0b08d1d05dd05860e584df1cda00a20adcd090a02149c7a182ee8197032c04640e1811a04b4179803701e2032c0f580cb09be2d0429380e108360e9468e84a3069e37a417740e189be2d045f1820c81971eb4298409b96ca03ea046c08d01e2149c536408d825a026c68e80f109c60094013803705e62f3c065815b02420d1c0b0808d18c60d1c00a802709661084094408d89c60054013808d0a0603841ab835903723c4a0adc06b19d1032e179803701e2026c27183790a060d340858247078e0fba04dc531075a04b401b82f301e216645e7809b0196004c0e581931a12056a0c9cce9103e2edc10c81ad10c5056e1798bcf0022004c0e58ce902420584025804505e6218c12c87ea81972f8c1c1819281370bcc5e7803701e2032c00981cb06fa026c0ad40cb8b320bcc01b8be30196064e07d8029023e0a9475e82ea8197128c17984fd0a0216640e680cb067a081a0adc81f176d04b61848a6c82170d1c1a6833f181903ee27281c30a0503c61e482f31a8200da065c0f10b0903261cb829c806f00dc255803705e60dd401b80c90196137c07d82f30a4a129c0ad8e6b021638b41a38e410b7637b412a8ddd025308cc0a0412793be06fc3fc410b8a4a0bcc5e78d0903d2052c234836910ea24944628a2b133e1fe40d885c0819700dc1798375024e0bcc01b80c91cd6056c14284a7032e048454c80fb179e032c12a8d091a3a127c1a38503103e0eb4198856d05f6296c096813108160ecc25a89bf0fa223844b7841f1385032e09382f3006e03240948e6b02b60a14253819702422a640518bcf01f6127c0b280cb00ee37a40dd8193002a207c1d6856d14b6042c0d281f90fbe1f6c23587d0834b158c3ed87d11a6a1f5a065cbcf050a129c0cb8121093e0d1c54c814b0282133c08f82e505c23ba40658a5b0489066e428883d10b60e3c43940cb81960aba0cbc77b034e07ba0c9c077026a06ec5bb82fb0a05042e40187ab10de21cc08587af06c22cda028c4e11886360c281802500a1056e254803682530bcc09380af016614e2093c0fb0a61042e3d5808b1079032601b82f306ea049c2ce807105e603ec48d88bf10d606c45e789990a660324537810b069a0d1c13a83310c51049e29780fb993a00da07cc90b0f7a220447588d10b2e3a2411c40d9903e2772066ce9f035500de06680371399033601b807114c229b445d891505e6001c3f680f90b3e03ec53380d910ca12840d88a1b019a049436b80fd062e26547478e6d0c8a191c78686c10d2a049c2148a6b0ae2154c5d340fb806e01c42928a6081b300dc525807114c2001c3f688bb122a0bcc43283030362036450d80cd01fa38a43278e8e81f300dc536807114c2001c3f688bb122a0bcc51d852501f221940d884a11436298c5968295179e265207cc0371476292c20a8c5314da01c453080070b161fb448a88bb0f0a1e041798a67072e219418181b1132a) (ReplayFast.packedGroup 6 0xebc280833500720fb4129822f032218ec13e40638f56083412e40558ade00d600080630066138414480350a5614942b680ad00aa1bfc0098011031a2fac24f8ddd010e0c8472b405580c60004144803509c201542538d8280ab15b437f81251d8500ce019805500c715b43684055893e00cc0008055097a2d4a02ac4e107aa16e401a81250a0500ce01984ab00021384370806300aa127c1ea8015006a027c09340558a4a018c3a384e10dc2015401984ab000214ac05880af0ade1dd42a2849f01fe0f542dc811306620e4c01280350a06129c6a082910b62049c0d782f3059611cc0a183b3022a070c47089350b121b1a03ac33b0691018e3688e8b00c63cec22a4065802200942dd8d8280c73a2c270852b000200cc25580550dc2127c2a682230da23b4438b80dd00c602bc2a883490a720cc437a8ead027204fc2c384d1096a032c3da87c30f7a1eac2d786e712a9018e2bd841b00ea301a02acbeb00671384031850300aa00cc37f40558a4a0194270856d018a082c02a8c2d06920b646a040c589c2018c2b685570a4a019424f8cab0b3e140c01c8001021634dc2c280c505b20d32085c4e10a063a2c5888c3d0215019624f84e1031e3cec032411d962239041ea406589c2018c281852500720004745834101fe1b445888557023a1152031c4a709c2140424f818f04d214940328e8b1886018c5a984bf097a0a0c063824f0096360c1ac834f0682184211cc18b13c508de0e18851072e20ca115c02100022332110c30506e908363ef83970fa1080e07e87e4840331946f4801100823b040a240e181c2284c68f8a1a81c313c450d80e10a522862070ca1b04060804450830701c1081e61f80c88407080c4a0884105ea2504106860b0402228450d82070622352c2f5862b0491083650c85291435081e42089410c1617d450d83111a960bd4101c00111dd080650c8a1b04022104117800111de080c4a0802101da14a44bc8a151d22325c47942038402284c420800111de06cc4aa86450d6614a45648a14840314ac50d41fd900e06cc43c41f9922a3984432401d804a0074011872683ef102475d40598a5601620f7ca0b13060e4448041eb85ea1d920e1c1c314cd078e27c81cd8d2a33ea0e1c49f14aa12a450181cd0fea000448f81c312ba129c513841110de0bd416d836d13b1070e0e181cd8956299a0e1ca7317d6266c3fa81cd1406000448f829503d6078c31f865d0c8e17fc0e1815114aa127c53341eb8002247c21584a714cd078e0f188c117d6266c000891f052a0084452886e83c729cc0ecc2891cd5070e18d81c283af0844115848a839b12a453341c382ea022c30888c0838314041c041bf8a3609c433b41b98f8603f44a241ad942227cc1b689c2835703f417b41a785ea24020d2c481098906861ff8880833306646b1419b9a62064a0ccc1931aba34c4440419390d6357445f4165804224bc17a882a82b7277c02cc9cb00b211f408dc8910a5903b61838bce80b31cac08d893300b225b4188800111be149c4eb81650eb615e4418815b0c9a19043d18c8b1d2206bc07b889701da052a08dc11b1265016649980590237000446f82f51061016602c82751c31016608d89330002237c02c88970622149c4eb88310362077c682862b19dd059623e89ca82371eb418889cb08fa0d346f682d080b30c44499852713ae064c2e2883100b2077c0b28d3f023611942708f0882cb24cc188852702ca353a0c9c9330622149c4eb80590302046c6c0862b0e2220c20c0c4e11b4a088440f82cd1d9e0b220b2c1df13ad01662a88dc700b1036606c800111ad056e19988ca81b326fc4de80d90a5626da06cc0d9036a20a206cc0d902ca259c0ad89b902db135464c8ea682cb03640ad89b909aa05944dd8553105206d427a82610d5a08443548dd1160624b20b2c829137e26f427882ad02b626e439e8161111e318435b86491b7a26d464e892c82c30884144891d1c7239dc31183ab009206841538e091a023c241cf8db682b726fc6b789b481db3d0c28140d99052008417a892c813729fc54281f7150100f6295803d11c204c404d896f0a560ef441989a90a4a276400387d101b2184444c40d99d22022c32286870d820f8c6c3836901b1026e295803d11c2001c3e889a9106603b41ab809b1816226438b808b03622e142d683e7171d03b640f850309c6302a04dc3570592302a01ec0ed0a56001c29289cd0136127c01e80871b5e1dd204dc5010a56001c29281c30136127c01e8db101fd03b6295896f01da14ac0ad8131804204c20adc1af1d4e1914054852b1352001c3e88611113204b60458eaf047d03b629588e0818b1844043c0ff006a0f6c38e83d5060a02cc270808701860704062852b000e008417482e701da36c45ee82251a7a207c621859f0376129c4328c5300d904962b682410dfd03fe07f80b307aa184401a40ff81fe13fc28081af022614ac00385250e8e021c03b8d7b024a39041ed83d5018a030c20181c104223b0c5ee804d06560a441a382f30ade09d409680cb07da1f0c3fa81df0f5504c649a883305ea2382096c89911c226a43e8808b046d0496295800714b602fc14485450add03fe29580071362207c2dc80b3092e02244d8881f0a56001c2dc80b3037609a408980ff00c6310c21c85b90166125c2538865014e)))) (q (q (ReplayFast.packedGroup 6 0x25fc23d896900020384467806513220204494826f010b0bd40ef8d4a81031eb44bf805f12d22074188847b01c20004467806513220e5c2c784690042020425a845117c2308c1b680fd12e612c43e2408180c60cfc2cc80210f5a25fc02f8969103a0c4423d80e10002233c0328991072e02040428d9f097212944c24085875e0eb447480b3002a0d7c6f48128810325fc4b48991072e1f1407e8c231852348477484b901e602844c240638f5a25fc02f8969103a11ec0708001119e01942b2806280cb149c1e7898e80c7207400088cf12520bd4188899103be352c315834a80bf0c4440e8e350eb62244494857d13220b0c0ef88cf00bb0bd46a580558c5609bc1a5405184361f7a022cb5f194a36e201cc1a31c92092201bc02110e6017c2cb4033857e022c6ef4025893e0092016c52b000d009625385250a56011425480330386001c01287f70fae1f443ed87e300a20db46c386c50d2200e2012c52b006612a429284a70386015401b802d004a27741cb8a3f008a2d4a016c02d1422212c10b8944805b01740d6836d077e20cc016893480bb018c02e80b7129e142435d8641000207ac485405d8aa613641df805c80c7154c26c822910b601766c38df300c61b240b88da2806f14ac2928025071a129c0228037083a079201bc055006614ac29284a7004a070c00384a900ba154c26c80371386045c6f9814d02a2250a01bc0330a5614942538025038601542548045006e000452d8021071a0e5c1b68beb083a0c140f78a31076e2c52031c3bf18ae2f146c3405d8002008452b89dd1452165c1cb836d01fa3b8c51f899d0b3e0a846d7833718ba0b1417840558002129c254852b13ce27cc2088525038600cc502855309b220f42c488eb00aa24f40ef829309dd015629584a9004a14944d48353071a011420e4039817611a42684025808a009402e84d10952149402a803308e60eb41d78027002a026c01c405d8ade01560228b5300e1009602284a9006600941f883d902023722012c52b0a4a070c2538037008a12a401980250ada0154268806300fe045c1148065066a020402e83ed026e04f40ff825303be2ab42de8a9c810314940df8c431ce101962808b651ce20972031c0250ada12a40198eb31b8500962538525095200cc2b7806500c602046ad8085004a338a042c25f0eae37140e389b0804b034402b8dc313620f6c1ec81c704ae00940618bbd1c22035c72e816f194d020601b8b2480c700dc5928033095214ac1148117094e14942b78065006e011403181f51abe14040fd8d2c80c712a429280330a56372c02284d108e6070c2958a310972154c52b405580aa2b3c06a8b0c80ab034c0688ccc80a31fdc34187e2806f00cc292803700ee37b47374037808a134409f803703d20d3201bc04509a204ec09f82c7026a11cc25484a7188612ac292852b038600cc4d882190a06134c2c088e9011a02241a680db006e00446f4403791ea00dc075816700a2379409880cb06da176c1068dba80a320f4475889f127a024402a8d90808b01140288081008a3c3c2f9405183161842022c08100a2021c2958045031615bc1a18dab0042018c77940458a5614940e18051006612a404080f1000e0b040438001068e0bcc0428349050a278c0c28163008a008c47a4085896a34ac07c808509b2029c29d889f11560e3c45840a7930626345e48974810f02040198f0f0a4a0302040c081046a1494019834903ee15ba042ca0514ae26743fb88c3011605445b34081806612a4642852b000e02ac04280bf0102003c00f8001039e1dcc3aa87990e1e1c9437e82cf0e35014602885250a5600cc043409b800237d2043c7950aa61e62032c263032d014629587a7046a00cc2a880010f4e14940e1805109560a2414284b500aa018c0c2823880c7129c1448285095200cc031804513c63b5c45e40638a4a0a34144828500660d0c25384cf066e1684471822705a237a407d80110b021a2a02fc2f512bd01562a985ab088d01462a98596809706e4466404586520cb415480d6807326c4205830f11d2140a01ac4e30a0500ce2548039006600d4021804900a23a2c02a80dd08aa127c0434033806600d429284e10dc20ebc01c852b00263c7c0e18503008a001c031856f0096013c74580dd00be394c22a405f814e08dc5494051806a00e40e584e10a0600f6025824e807300e46f48033007a127c4f0403d807200d4268813f069900e60008051007214ac01a852509c2001c38b805f007a153461f8ec3106626a444c88e10fa2022c0d8809b16fa07fc5c0405f80a214ac01a80070e2e15bc01c852509c21b8474584a700ca3c3406e8455093e060c0568c4310661f4478f80a680a300e4255852b00a206bc0e4849f0c22350419882f300be1f444b788e11d3a270a02fc035094e01440e481af095600cc06c852b09c21b840af807505221334268846913661f4459688e080a312ac01980d90a56138428181810fa225bc24f89c304d2054425c84150422121c3538667000217bc4704039806a138425584a70072140c0288181049e3c2c1a48e6b1c9501462b78e8b0e2e014406e807508a900e601a856f0066127c255852509c21b841d78e8b0a020cd402f8c7d00721c5c06e808708a902b67208ec30be1021e27086e1000201d408e4039806a149401984e10dc2) (q (ReplayFast.packedGroup 6 0x3e40aa804101fd020e06e80fb010505c607d802103f203ec010802502b611ac253894482c7037407d802102c6251425380dd01f601920b1c0dd01f608ac010895b036a10c409840dd804211a40b187ad08f611f40b8818512a2026c070892f128e06d41b88b5f01ba1a4c3e086b309ee15cc596418582c611f40c0417182c611f40b8818185ea026a0b8c1630a5611f4010895682c701940b180c505ea008423c8473128a01f40b883cf12b505c6012806282c72454239807d08f204c417988f702c6009449241638a66246c6a081990861035e0b182f50002035c0b3c0fb08fa026a00ec0110039059609183c482c700844a7802101f611f44a5410b8432042a0afc905129a2934042885482b315141f7415384ea18e20a6c40d1021039e42d80d78042253c17a890a80ff0084475883d05ea24f2031c063124901f606b81a710a1018e031887480f731840e18b3d0aaa084445b856e80f323ac3de808b110100ae0a6802b008f11f407d402b829a05640158797029a1794364815f094e1d82015c02b0e320534386807900fa129c3b0815f0c6608f43ce81b3004a1e3a015c153029a129c3b0815f0cca00ac39b84a9093e1d4c37d807b00fe01e43b885df0d4e180430d8723073a011c26984e1035e1e3c1b9862c8057054c0a6807b00f201f41898703063a0c7c3918331052e1cb424f82ff0056354407383451d0e09045ab415f829a01ec03f86a50bbe127c3b841598f1e00943ce4153895605360a987850eda1eb43b3841500f601fc000848b01221a9c333870300be03b4394814d0f5a1d9a0a6c58d01f611a403d807f082a12e424686a10d221a6c23d84490e8603841cb8b5f0299054e03d80790f0a03ec00080910f5a11ec3b3874301c2129425186f30e9a186c2fe8bfa829b185c2938776828b0cf4773401b8036026a09fce7f049104e6763824e825b00a44d78d888253067c0ce8c7f1c11049e0ef8d5e824b0d746de40fb862203ea08ec4f30ae20e1201ec03d070d046e0da81b11139045e0da8373056e191432386b303c503c607881fd11f903c60da80f082270d442f9410b849e010c780406d88d61ffa030c06100d903fe4f08de881f305140a58b4f01f101760ef805c81f7319471a8e1705a20d3406d820081f308642b140f38c7e387c14f40f1836222a2075c02514e9006e755805e8013006c004820503fe2ff206ec0dd062231944a384af01c210c449740dd925e11ec23a80e10862251a06bc0211291007e14986dc801f007c00781ce81a713540ac81b51931034607e80cb836a0aec77081cd0c8d02fe05f8862818b0ab4098401d86160072061c3050dad030603c8194800707fc00140bf89561c243d488750f5a0c4464e890308fa224442788190afa15e443684a71092103c254849f069a0d1c41d885919b60cc413284b907860a3c410836310e23bbc5e840bb906602ec23e882a8177000440288331c6a204c149858d06221eb444880d9105e20c429580ab1056350405c8a89081e129c41340b782b600940b240ad804a2732055c0ab004224c400088db05ea20b2055c0ab12d602b4449800111b6274c07689311caa02ac4b589d313a202b4449800111b6271425489a50c7e192c32280a901da24c4149858d0a52273c41681df1c560b4c198812d09561f3a056c9d3062202b2055c0ab0002236a056cd4113a102ae05584ab138902ae3e789d301563a9c31f8295015a24c4325833313a214a44e788cb105902b64e28e3508d20c1c1fa8ca9135a2cb406c40ab855a02ac4498e2b105902ae05581af13a20a24044891d105a08640d18311019102ae0d789d1060e20b429481b11126029e1448089123a086410340a19b6a2562046c09b0a5614944ac8865038601942c8829303be184419882d30c9a194432f86bf011a140448e82110d62017c0c08dd114d5023629580650c22026c292852b038625642c8886503be0a4c19882d30c9a1b0c320808d005a1fb2046cc8b0eca1e8c04680e1035e292c256891d0a06207c4fe821109a614fc535409b922a0246489880b11b202ac48785890f5a23ec295890d0136024425688e6813703841b888fb182a0f2a048c4d51a921ab4354804511ba038418488c6801b244c056890f0136245443e852b121a236440584d518c21ab4354800d014e15342a3826d0aa202840488f0311f5029e48a852b121a22cc46c8579014d003605689150e8e14ac0e888b3001a236448783110f5a34441cb88fa815b2454055c5291225029e3d687b90411026e04d8912801b0084463891510fa202c294890f0f5a23ec46c8397001a029a04dc915013614a4487409b922a026c053c52b121902862c78b7a813713c42cb891510fa154c04d88c7173a017c45982988137165c43e880b18c22a7c6e84091918e13c4282880b116607440f981df19ed023607e83fa810f0a540db8ea70c8a18fc360865d17ae16ac0a94065804207e2031c02105ea258202fc995132614ac4ca806300be046a031c98f00c61664032408186de06d4740815880c7207400088cf132a14a4031899080cb017c3ad4063925238c417a865a80bf1eb44bf846908f625a4070806300be2644349858f072e2074032898f0a56264a032c37117e9017e23480e1081e10a407b805e80c70004467896901c2019440e405f903a0c443d6805f00c6) (ReplayFast.packedGroup 6 0x2e4477b8ef904b604342214119893e298207cc4ab14c1039e020886a81c711140e140dd94c212ac3f880d9144629842548a7110d62fac65b804112b6127c48d80450822036e03982da81b3129c53040c5866e256c14982ad0b1a0cc4189878b117e2984254886b0336280402089550c8a18fc32380a91c3e192c2ff80f905aa0b4c0e181dd09561fc4045874b047a09dc1088b3d14de03142538a22818b022c5f2861b01c6064430386050c0618f473380dd0232055c25d8b5a817303f436c40ab836e0aea048c4a3008901b61d9800c808b011402080b8808b0244055804501060382022c04500da02e60488852808b0244022894a80db01b4006836d084a0f7c00080ab008a0c441a680b907020314144852903a201540af81731a1d03160488a488173024405580450a4e01546a581df148901b603684ab00da12c44f5404580da12ac05580450a562922022c0b900da02ac000800d0962011448288e506de36e435a8695018a23b470787ad11f10316257806c808b02ac03684b101da03144c38971008a25dc1fa805e808b02ac07680b9001a01143d6897c818b02ac03684b101f611a4010800d018a27b406c8ea70c8e1a5406d8a0f0f5a28ba06dc0ab07ea290a06cc85501721414055852d060e06bc0d880d9115d0316055806d0172141429684b1060e008400680c5106e0dbc41c81af0d56036648e80db0111031605c8021036a05b205cc06d096202ac05c80ed0002008400680d90a522934483898910ae03144f740d9815602e40768001004200345278909131602fc4f880c5836a0dda05cc0ab0a56149c52940ab94960246255806c810f0dbc006406d810e0004048809b0122020c006806d01f611a407680210fc20384524805f0a562d445214091993a01b2043c08714b20764036408794b222c4000890b00da00845f5898d1496009452881b71d4e191435980a90122021c52b4091804a2944458807b10b501b6055809100da02e45288a4b00da031450840d380b206aa062c06d0fc603f44a7800101ce1d9432286470d661a5408e84a913e502ee1b98f2d070902e603684a7149502ae0368a5900da02aa048c001121601b607d847d01061eb4006800101221f844a580e1145a0a4c07e806d0d2e192415a804110a502ae0128a4a80fb1464297405986e2003603e804700fa003429489ca801b271c03e8059000202ac26a807d001a02e40628090817302ec05581b5015602e405d80411aee034c35b86491d4e056c03e40b9808e01f2006c07d01f6036405c847d001902e605580d902d202ec05c8d7701a61adc3248ea700fa03ec23e815b80be03b449740d982b60a2406c81710f4e058a06cc07d0176010464a80fb08d20f7c25884a9095a0584070805f01b21f3463d809082e301f433a80fa82c702ac144807d0176087402080fb02c602444978c4701da017a02ec50500b905a602080ba81b3268c25189c0818b01f407d847108ee031406c416388fa01f20a5c0411d2218fc32e8318818b01f407d84690002234c38988d4815b17ec20384e711d101f60ad807d17d6052c4e680ad015602ec0da8935052603142c6807d02c6270c25389b308221c1c0e1855913ba135c72d40c5815a02ac44c89350b1a058c4e1800111c20a4c0db80c513ba05a44d481711366129c4e6417189ae10447284169815a02ac44c80c513ba135c00088e1036e24d4149858d00fa058c4e184ad152226cc3e8841101fa170a062c0ad0156000447081b7126a0a4c05d80c5114a055632286b3015201ea03ec16900fa076444c407d92de0004470807d015a02ac0db815482d302b43304163893e27320aacea7010e19144ee86b3015201ec05d414b800223820a4c43308fd04e604d8ea700bd00f6317803c82630a2c706408d851239ac046409f9e562dcc009809f0271045610c8088811b0094000808c81ff28d402381c281f3010436a407780ee06ec28140e586f600d2015c02b0bb9037601585b281b7090c1a640d786e606d402081170ae615d427c8ca5070902de32e8e1f02a2075c2f7407d8042238405b866080a72194020c0530002127c020405380a6000403e8912819b0c940b4407d8002014c03e80cd02ce14ba066c5290082127c029891480fb000402980250135014e03e82ad008203ec17a80210f5a020c23e80e112ae0bd4010892f128e03ec234852912a637bc02984a31271014e2c5836d17f62f8434985a90cfe1afc029850e80fb0ab403182f5004201f439a888680fb008415681f905ea00844b081b1055a00944ad807d128a04c41b886a31af212ac0dc408388f603ea03ec22d0042129c0fc404181ba03ec04182f5122a037407d80cd00fa020c17a813101fe23dc23580d701b61ef42c9841500420bcc07c80f71c521a3434c84b9089604540a4804119b637a206dc08305ea036a066c0dd01f6020c17a80cd0f7a036e255809a819b033425480e4819b020c06e80fb00fe0bd409880ff11ee0db40b582f301ca036c1c0839900f203340e88199170d03fe25380e58302020e06e80fb004207e406e84d101ba03ec041807d097a12fc07d802105e61cbc29c802112c1036e17984ab004a056c26884bf097a036c0a5814901ca115c2538eb70765036e1a3834d04ca036c21f408381ba020c2688163010603741798171087a008425580fb0f86))) (q (q (ReplayFast.packedGroup 6 0x315c34986b301521a1c3db83bf022e00da05ac525002e066402c84fa811b037404680b5045a074204dc959010e026c09288ba816b12b405a40e9800622ea05ac131011a005c25780b5094e09fc088810f01ba02943f688bb122a27f4043836681bb023409880810a6502d60008369026212bc0468017094e1fb405a88bb122a27f40db8d42816b04c40408a6c812f03743e1408d82620bf4000812b094e14943ba808d0262025c28088bb12b221940e181df122a06c467b409784fe04ac21c8097016a140c01a858109ca03a416b810681d32b9419c40b5895e02e405a81430272129c098808d14d902d604b812f0256059204bc12b026210d4602813f0872140c25384170a62166c231809708c203a447f83a7016a040209fc4390a0602e4257808d027e04e40a1c023054e38240ce880d1a4d04fe21c8503095e12b404681af0172129c07b8139038a245445d89fd0fda04dc04586470bfe05d40a8805e827304445c6413785760ae40208293103504c623680fa8203040405c412b8d9e24642028305044202e478b81008253366458b800d1b39048e701803682431f1c07e897a81cf048400384b10956005c0738123055a2fac4ac84af042a0194092412389562e4448a4121895629b2014c029044606f42a6811d8806376a073c4ab01ce22ea075c4ab15f5039e255800314d901be0378da081bb221c045893c81b7016417b409d95360034611404b894e011c04e80db01fa012c51540db8002011c0258924813b12ac02387f90097129c2558001008e022402080250006005c0cc81a103a212a41c0807309f6343c35a86b7060a1a24324804b0f461ef41f288ea811305343d5406f9b52120c64f404f802e06d4044819880670094432401581b614ac0e184e1004a0374046800700de004400a820b009e02e40488f0d0e2e00cc3d58279029a2d0a019c71709c20044786809d01ce207c0218915006603ac4f3893d0fae077c07e8a97001a3042075c01d143500ce4ac81df181e00cc5ca40e78a02039c11d88ba81cf25640ef8bfd16fa00ce0d080330fd9013e00a80111b7e013c140406f89c20234037804501d6000405c80e705ba360a037c08d017202440378e0b103e00042dd406f8a563a2c27080db01ba023400386d100de024438b80b9044615b404e81c3004a00a40008d1d0692307c432895903be2cdc3f640dd8b3e037208cc8eb004a021c00b4117802e2204408819900f500361da800c80cf019c006406980d2003208ac3b9001904361cb800c8217120425941058902108a080c481099103e624083da81e7120471e4045879a0112075c3d30089039e24a804481c7057402240df893e011206dc4190089034e0108138818f008440d40af8082045a04fc041041d025e2cd8ede812701044524033845e00ca044c003124901fe475807f191501f64598cd0809333542d28ce4807b210c52e4039852a0a4c495402b9af2315c27c86970ae637f2001c00309521844046808100e6000c255849f00020a242b78273007202bc1a6802b123a092c02481d50c4604a474c402b851215bc2a8808d0056005a01cc2890ade1544046808100e6000c25580171e5600ae1088541074200da001c28900060d3473583490072023404084b10702129403a800d0ade01f4699852f08fe04f409b85550a3210f40f380931d660cd41f681f501be31f412981010055000e03a80810002023400b8289000601cc1c084b30ade01f42a8852f08fe155428b8419006e291c09f400380ea0a24046803d000601f201ec08100020a24046803d002a0eac44a81311e15000e03a800d011a005c00183710102286a03ac001011a036c08a4003810211fc21e800d011a005c64a8289045e128c022808907d6025c2b785510a5e14142ae8bdb0a32146c2ad80c7006e0cd41f680750242048c1c5800304a60d2463e8ea501260f046128ac48113128c0008289011a092c04483ab0ade0fbc0ac842680fb15bc03e806c8103076425384a1095e0a2404686110ade14bc2aa85190b920004256810b010202bc19d809e810312b4006808118a607d42198439151e04ac0a14081882e11bc665403781d629ac0008597006e12a450280d310e6038c040801681a7129c5354081811a29d201bc037008a128446180010b2e039c00b81b701d61fdc0698a28806f00042cb88c301ce005c0db8081133a00dc753863f1c3e03ac53587f702a23a5c2d68487094e041201bc001006d03ae2558a6a8103000404040e781d629aa040ca6b01d62a443fb8873002e165c4618a6b0952281404580810019038e514842d01ad0206040836f12be1a1471340dd8542161200cc1a303e209bc00c40db843237b40218ec881b3009448a40c5894a011205cc4a1008900761b6800c802f2984255801d002e26643f880d9144603f408c804502a2104407380b90b5a19e200ec0011235005e08c80170f22030c4ad80c505362e4400e8ef7061621ac77c8189021a010479f819d1a9600a40ef80e2818b011407c87f114c2246c25384a91446104451180170186256c07380da802f037445f80f317d6256c530849f14e212a42558a010fe221ac00b891b03262554062864502a60d22079c0dd01e62a443f840f381b2047448d81191ada288c07e8a6117d6039c254895b01e6322a0abc46b0019047608c80dd0536) (ReplayFast.packedGroup 6 0xc02380fb08d2352c0948dab00b6086412f80091756030402440138006385c02380010a56074407d85a3087a00341c085290026008478b80c5002a007c011801d0931008e0e888b31a1d007e01082df16ee3ba4094401d887a069415280f3002e12e40304017843239a200ac00300420d341468e170a5203ec1d78145025204ec634401380060d3470b8265008e10f4295800d070214a407d8055068239ec0c383af00260104094821902763b32009c00d000207441c0849900fa205a007c0030002059a006c083000500260d28507013a36a2003cb2f1b8200346e440058006165401d81050a25000e00184a714da000c2568003095e27f400280170012000c0408199000e03a404384fb0d6e245401e86491c4e1a1406940078012000c0408005002e2194020809b13f90016292802b0a5e0024001808d0026009400e80071c820eb44328041000a10dc09e813b02510016004852f0026000c003800f003a00b400f8b8d002a067402685bb0cc6023472083ad004601dc6f680b1016615bc2b580b9000a0daa011c50100d9007e2568002800f000c25680130a5e000c003808d01ca0eb400e8025038635fc51d810d001222ec4328915036200f45c4401d800602e400f852f00060074011843b0a05008e001808d0a5e004c01281a50dd6007c07283ad095a00b40e18d2910ca0104011830503861dd40148b9b03be2562014c003011a014404b810d024d0076001808d0a5e004c01281490039008e001808d1b3e2ec40868050803b000c2978013004a007c07284ad005a207c07c82c10039007e00480130a5e000c01281c3011a06bc720800f0b76140427f83ad0172007c01184ad17d600a42d0804300da2454001808d0dd61624234842f0b0a0a4402982b30c7e1a6451d810d1c49008e00f80030a5e004c05c80091c822c442568005823a376c3b48004803f000c2978013004a02e40048e41005a12b407c86f1003b00dc001808d034a1bac01e814713f900560a180b880270bf40014009845a000e00980330012039c01183050072018c00188bb10ca06c404986450d6602a400a8037000e01ec00b401581ce25640a5805e801300cc011800100c6000c00480f7060a095400988bb143600544328d7f13fa00f40d880d7002e310c29281f101422df2009c00100662452004c00100662ce40048013002b0244031800100662454001806512b1004e182802280130054022800100c6000c019802305e6245401e8013168600fc65086f106920cc419b8a3312b2007c0ed800910c9005600080331672018c0018015002700cc03180031176286c4fe803d168634a465080a501461bc400980b1044a007411840458066000459c403d91761fb404589fc806712ac2548063004a0004001802303a2066400b804b05e601cc1c08c031afe2e1c0f08079019609e2011c00100c6000c01181d1007a018c0018033002a030c0128beb12b2017429281c2807b008c0008063000600f412a8025006606bc044863f1176286c4328c2b0fda01040278b1100be02bc022871707fa27f2027c8bb006e02f405b8c16807b008c00080630006001c0e8403380c6000406c80630002008c00181d0804700040278915009e00cc0318003004606c445d4023807a12c4031803d009e00cc02080010006286c3f68c2b1802008c5c1809f196205bc644876f0882060c68b85ad1a19027e00a80910dd6069468b40239d3e14f43f98ebf1cca03240118c90807b013c01980410002018c001803d1176286c4fe87ed1856022c1aa403d80c600b4031804f13fa286c07380330082000c00b80d706e603dc1a683471a1e0a34697803c809f027c01980410002018c012804f0096300400b80ab095634742548e1d0712343a055c00100c600940278025002e012c06d409f806600040318025009e01040258003002e23dc45380ab0c8a1acc04f8c87006d027e01280170006229c025804102aa02aa019c0c3109600040318003006621940258811002a208c14a80170332027c41e84a910c9030e00080630006212c4288865004a012c0cc84ab02ae103c40887ab08522cb434b82930c92031c15d40b78426017a031ca6d0952018a057c65d0822054405b812280c70004536804b1456281c49284ab0ff2018c06f8411003a02bc16d899f17d6258205dc0f5020902d6214864f0035022605a80210082022409b40b59d4e048415d40af803a3b8a04ec4b901fd01fe04e8c208057000c298401581ce00542548101002a009400b80c301ba0ab4046804b01be00ac49e89e700fe1044322863f0d661f9c05a81c28057012c0128017011a00ac45380d7100500ae0258017011a06dc0578293128a0dcc01540af802e06dc025808d087a027c15c87db128a0afc322863f0c8e1634054864b0bfe36cc3a5817702ea09d406a8315029e388c20982d4813f0dcc15c8d790c8e1a5405d4015813e0234085808d1436027c06e80c30202256414988bb0fda21944fe80fd12aa02bc32280170d7e14940e180150142142401b409f81ba0234061810112b202446518065855a1fb407080650822322c56182db0c8a188402c88bb10ca045400b81b1013e1494050410181862584536808d1456037c20880dd0ff20ab403182db0952007450340dd8002023444087bd11ee249448a8025009612a406f88eb0232)) (q (ReplayFast.packedGroup 5 0xc023800111650026005852d001a001400081d10c4609ec1d580750b62044c004807e802301040058005001e000400681b50a5a004400a81d10c4609ec03a82890b623084589806b1afa00bc0188d4a802b010400781b51a2900461b480111a29004e00580a68023002c296800103a20eac03a81130251002e0018005001e00342948527017e010402380e10fd6297c02c80d08013012c007800d04060382003c04b000a003c00687a501c10016003801f000e02fc001834d000a37b458b806700d2015c2588257175e0d1c132816b0f5a002409485fb1bca36846c78071011e352c6d585cf04be1752004c4b1000a00340e040058006005c2588015069a0d1c00687ad0016090c04c80c502f605f40a0818701de0cbc0088005023e0f12002c00301de003407d8ec1004204a400280088023382c1c1835b06b208cc760400b80061eb400b84b1002a0d341438b49068e000400680fb00220064081800b002603140bc801d07022d941c1874f176e1b442d180cf05560084037401d80060d340628017000e0d1c132800d01f602fc0208129001201c42fd85a3000a0e540d44013849a0052005c015049a000c00a8095001a03b407d8347002e006408180110f5a12c45a4816b04d6176410f812d0b46002c28f80350252010424c8012803305fc0a080cd0f41005e001834d002a0a1c1a380fb027637a400b8c8d064a1e8200ac347069a09940038e3f00060034258801507020d340038347143a003c00087ad008e00640108129004617ec24c8de50236345200cc003000e0d1c1a684b1143a004402387ad127e09941478015003200341c08bed1c961be4099839b003a01c4094801f808202fa00ec0030b2a00741d485fb0642153a00ec0030b2a2f0c6c681a303da160c19780270176038a00cc0070a5900560038347069a287400a8003069a001c79184b1068e09941478527003200347058bed008e0044331874f003a04cc60c8546803b001c4cb4019800612c40068e0b16ca0d1c01080ed14ba361425580c50f5a330c079806e802b000c293834d000e24fc00a802102521eb41d74015903e000c00380470266265a009cb2319be15dc6914009825200243a3806e8023000c00883470f5a04240a08a5d01da3b02003c4b1000d00262288128800f001c00187ad008e0024020884c8013000c6a087ad008e14ac062800103a200341c081a5004612640788d1701c2226c33840079a82000c000852b03a210f400683810a52011c70b834d051a15b400980eb01da04cc19d86cd0032031405683f1034a00240208499002a12e400340158006003c07d813b026a1e3415881d28013) (ReplayFast.packedGroup 3 0x18311000600143d68047109a000c0008005001a011c005800f01f611a442f800701c2103c214868d0fce217429580be8003000c002800d008e03ec23480010012001c0708817081e008407680b48013000c00280470f5a2132002c003000a0044004852b008e255a002c00300260014020800d008e1eb4005800f01f611a404280ff01c22cec64540138022002c02a4011800a0024001852b01da010400680470f5a03ec234800101c2006c32386950852103c51c400580220024001852b008e0012008c003001214ac0068047001e03f450c4005800a1faa004c0110082002c2968009002600540048d14802b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24887 : (runProg 6 (evenMask 217) (s24887,get4 s24887 0) p24887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h15 h40 h63 h64 h76 h80 h84 h94 h96 h100 h104 h110 h116 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have good : Claims4 f s24887 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5069 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z978,(R Z5741 u60 60),Z978,Z978⟩,⟨(R u71 Z2018 71),Z7085,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3458⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5206 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 Z1210 96),Z6718,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2295,(R Z7301 u80 80),Z2295,Z2295⟩,Z3663⟩,⟨⟨(R Z462 u12 12),(R Z5388 u60 60),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1423 76),Z6822,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u116 Z2602 116),Z7504,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨(R u71 Z742 71),Z5553,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1759 u100 100),Z6948,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2962 121),Z7696,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4665 u48 48) u60 60)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5112 u56 56) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1058,(R Z5776 u56 56),Z1058,Z1058⟩,⟨(R u121 Z2128 121),Z7129,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3512⟩,⟨⟨Z296,(R Z5270 u48 48),Z296,Z296⟩,⟨(R u121 Z1274 121),(R (R Z6743 u40 40) u104 104),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7359,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3737⟩,⟨⟨(R u76 Z525 76),(R Z5412 u56 56),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1484,Z6857,Z1484,Z1484⟩,⟨(R u116 Z2649 116),Z7540,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4306 u60 60)⟩,⟨⟨(R u65 Z847 65),(R Z5655 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1802,Z6976,Z1802,Z1802⟩,⟨(R Z3069 u127 127),(R (R Z7754 u40 40) u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5150 u48 48) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R (R Z5814 u56 56) u60 60),Z1103,Z1103⟩,⟨Z2196,(R (R Z7183 u40 40) u104 104),Z2196,Z2196⟩,Z3564⟩,⟨⟨(R u71 Z330 71),(R Z5305 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6769,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2438,(R Z7416 u80 80),Z2438,Z2438⟩,Z3801⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5466 u48 48),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1605 u127 127),Z6895,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2745 u61 61),Z7581,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4486 u48 48) u100 100)⟩,⟨⟨Z895,(R (R Z5680 u48 48) u100 100),Z895,Z895⟩,⟨Z1885,Z7024,Z1885,Z1885⟩,⟨Z3326,(R (R Z7809 u40 40) u104 104),Z3326,Z3326⟩,(R Z4959 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5174 u48 48) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5841 u48 48) u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2238,Z7232,Z2238,Z2238⟩,Z3593⟩,⟨⟨(R u1 Z392 1),(R (R Z5361 u60 60) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,Z6800,Z1379,Z1379⟩,⟨(R u121 Z2538 121),(R Z7468 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3866⟩,⟨⟨Z646,(R (R Z5506 u56 56) u60 60),Z646,Z646⟩,⟨(R u65 Z1701 65),Z6926,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2864,(R (R Z7618 u40 40) u104 104),Z2864,Z2864⟩,(R Z4583 u60 60)⟩,⟨⟨Z930,(R Z5710 u48 48),Z930,Z930⟩,⟨Z1931,Z7064,Z1931,Z1931⟩,Z3390,(R Z5029 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5080 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z987,(R Z5754 u48 48),Z987,Z987⟩,⟨(R u71 Z2023 71),Z7091,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3472⟩,⟨⟨Z247,(R Z5223 u100 100),Z247,Z247⟩,⟨(R u96 Z1223 96),Z6725,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7310,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3677⟩,⟨⟨(R u76 Z477 76),(R Z5394 u56 56),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u76 Z1430 76),Z6828,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2634 u52 52),Z7516,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R Z4180 u56 56) u84 84)⟩,⟨⟨(R u71 Z749 71),Z5561,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1763,Z6952,Z1763,Z1763⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7707 u40 40) u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4684 u56 56)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5129 u84 84) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1073,(R Z5784 u60 60),Z1073,Z1073⟩,⟨(R (R Z2159 u46 46) u58 58),Z7134,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3522⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z5279,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u121 Z1280 121),Z6752,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R (R Z7383 u40 40) u104 104),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3756⟩,⟨⟨Z538,(R Z5424 u48 48),Z538,Z538⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z6869 u40 40) u104 104),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u116 Z2697 116),Z7546,(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4343 u48 48)⟩,⟨⟨(R u65 Z854 65),(R (R Z5661 u60 60) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u100 100),Z6993,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u64 (R u63 Z3219 63) 64),(R (R Z7760 u40 40) u104 104),(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩,(R (R Z4918 u56 56) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5154 u56 56) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5820 u48 48) u56 56),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2210,(R (R (R Z7197 u40 40) u80 80) u104 104),Z2210,Z2210⟩,Z3570⟩,⟨⟨Z334,Z5321,Z334,Z334⟩,⟨Z1341,Z6773,Z1341,Z1341⟩,⟨(R Z2451 u127 127),(R Z7422 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3808⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5479 u60 60),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z6900,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7591,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4500 u100 100)⟩,⟨⟨Z908,(R (R Z5689 u48 48) u100 100),Z908,Z908⟩,⟨Z1900,Z7039,Z1900,Z1900⟩,⟨Z3353,(R (R Z7824 u40 40) u104 104),Z3353,Z3353⟩,(R Z4991 u100 100)⟩⟩,⟨⟨⟨Z160,(R (R Z5180 u56 56) u84 84),Z160,Z160⟩,⟨(R u71 Z1167 71),(R (R Z5847 u48 48) u56 56),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,Z7259,Z2242,Z2242⟩,Z3608⟩,⟨⟨(R u65 Z421 65),Z5369,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,Z6805,Z1389,Z1389⟩,⟨(R u121 Z2547 121),(R Z7483 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3881⟩,⟨⟨Z651,(R (R Z5525 u48 48) u100 100),Z651,Z651⟩,⟨Z1712,(R Z6932 u80 80),Z1712,Z1712⟩,⟨(R Z2876 u127 127),(R (R Z7624 u40 40) u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4603⟩,⟨⟨Z943,(R Z5723 u60 60),Z943,Z943⟩,⟨Z1957,(R Z7069 u80 80),Z1957,Z1957⟩,Z3424,(R Z5038 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5086 u60 60) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z5766 u60 60),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z7100,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3493⟩,⟨⟨Z270,(R (R Z5251 u48 48) u100 100),Z270,Z270⟩,⟨Z1235,Z6732,Z1235,Z1235⟩,⟨(R u110 Z2326 110),Z7326,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3710⟩,⟨⟨(R u76 Z482 76),(R Z5399 u48 48),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R Z6834 u40 40) u104 104),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u116 Z2640 116),Z7524,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4205 u100 100)⟩,⟨⟨(R (R (R (R Z783 u12 12) u15 15) u32 32) u48 48),(R Z5567 u48 48),(R (R (R (R Z783 u12 12) u15 15) u32 32) u48 48),(R (R (R (R Z783 u12 12) u15 15) u32 32) u48 48)⟩,⟨Z1768,Z6958,Z1768,Z1768⟩,⟨(R u57 Z3033 57),Z7719,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4688 u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5135 u56 56) u84 84) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R Z5794 u60 60),Z1077,Z1077⟩,⟨Z2171,(R (R Z7147 u40 40) u104 104),Z2171,Z2171⟩,Z3531⟩,⟨⟨(R u71 Z321 71),(R Z5290 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1302,(R (R Z6759 u40 40) u104 104),Z1302,Z1302⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z7401 u80 80),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3778⟩,⟨⟨(R u76 Z576 76),(R Z5448 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1553,(R (R Z6877 u40 40) u104 104),Z1553,Z1553⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z7553,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,(R Z4376 u100 100)⟩,⟨⟨Z875,(R Z5668 u100 100),Z875,Z875⟩,⟨Z1817,Z6998,Z1817,Z1817⟩,⟨Z3317,Z7770,Z3317,Z3317⟩,Z4931⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5163 u60 60) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),(R Z5826 u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2220,Z7205,Z2220,Z2220⟩,Z3577⟩,⟨⟨(R u7 Z339 7),(R Z5338 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,(R Z6787 u80 80),Z1358,Z1358⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z7444 u80 80),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3833⟩,⟨⟨Z609,(R Z5488 u48 48),Z609,Z609⟩,⟨(R u1 Z1663 1),(R (R Z6912 u40 40) u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2825,Z7599,Z2825,Z2825⟩,(R Z4546 u60 60)⟩,⟨⟨(R Z912 u84 84),(R (R Z5695 u56 56) u100 100),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1911,Z7054,Z1911,Z1911⟩,⟨Z3373,(R (R Z7836 u40 40) u104 104),Z3373,Z3373⟩,(R (R Z5000 u60 60) u100 100)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5187 u56 56) u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u71 Z1174 71),(R (R Z5860 u56 56) u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2274,(R (R Z7283 u40 40) u104 104),Z2274,Z2274⟩,Z3620⟩,⟨⟨(R u65 Z428 65),Z5376,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,Z6811,Z1393,Z1393⟩,⟨Z2560,Z7493,Z2560,Z2560⟩,(R Z4094 u48 48)⟩,⟨⟨Z657,Z5534,Z657,Z657⟩,⟨Z1726,(R Z6937 u80 80),Z1726,Z1726⟩,⟨(R u57 Z2945 57),(R (R Z7647 u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4643 u60 60)⟩,⟨⟨(R Z967 u84 84),(R Z5729 u56 56),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,(R Z7075 u80 80),Z1977,Z1977⟩,Z3430,(R Z5045 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5099 u56 56) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1047,(R (R Z5771 u48 48) u56 56),Z1047,Z1047⟩,⟨(R u121 Z2121 121),Z7110,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3501⟩,⟨⟨Z290,(R (R Z5256 u60 60) u100 100),Z290,Z290⟩,⟨(R u121 Z1265 121),Z6737,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2336,Z7353,Z2336,Z2336⟩,Z3716⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z5404,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6845,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u116 Z2645 116),Z7530,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4247 u60 60)⟩,⟨⟨(R u1 Z823 1),(R Z5575 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1776,(R (R Z6966 u40 40) u104 104),Z1776,Z1776⟩,⟨(R u121 Z3048 121),(R (R Z7743 u40 40) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4716 u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5142 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5799 u48 48) u56 56),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u110 Z2180 110),(R (R Z7158 u40 40) u104 104),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3547⟩,⟨⟨(R u71 Z326 71),(R (R Z5295 u48 48) u56 56),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6764 u80 80),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u63 Z2413 63),(R Z7407 u80 80),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3784⟩,⟨⟨(R u76 Z586 76),(R Z5457 u48 48),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u96 Z1581 96),Z6891,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7563,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4416 u60 60)⟩,⟨⟨Z885,(R Z5675 u100 100),Z885,Z885⟩,⟨Z1833,(R (R Z7011 u40 40) u104 104),Z1833,Z1833⟩,⟨Z3321,(R (R Z7798 u40 40) u104 104),Z3321,Z3321⟩,Z4946⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5169 u56 56) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5835 u56 56) u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2234,Z7214,Z2234,Z2234⟩,Z3585⟩,⟨⟨(R u71 Z363 71),(R (R Z5356 u48 48) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1368,Z6795,Z1368,Z1368⟩,⟨(R u57 Z2518 57),(R (R (R Z7448 u40 40) u80 80) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3840⟩,⟨⟨Z628,(R (R Z5492 u48 48) u60 60),Z628,Z628⟩,⟨(R u65 Z1694 65),Z6922,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2855,Z7609,Z2855,Z2855⟩,(R Z4562 u48 48)⟩,⟨⟨(R Z916 u84 84),(R (R Z5700 u60 60) u100 100),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1921,Z7060,Z1921,Z1921⟩,Z3384,(R Z5014 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5199,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1203 u32 32),Z6714,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u76 Z2281 76),(R Z7297 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3645⟩,⟨⟨Z446,Z5382,Z446,Z446⟩,⟨(R (R (R Z1417 u12 12) u32 32) u60 60),Z6815,(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R (R Z1417 u12 12) u32 32) u60 60)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7497,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4114 u60 60)⟩,⟨⟨(R u110 Z685 110),(R Z5544 u48 48),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1744,(R (R (R Z6941 u40 40) u80 80) u104 104),Z1744,Z1744⟩,⟨(R u121 Z2955 121),Z7672,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4652 u48 48)⟩,⟨⟨Z972,(R Z5734 u48 48),Z972,Z972⟩,⟨(R u7 Z1995 7),(R Z7079 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3446,(R (R Z5054 u56 56) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5071 u60 60) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z981,(R Z5745 u60 60),Z981,Z981⟩,⟨(R u71 Z2019 71),Z7087,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3469⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5210 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1212,Z6719,Z1212,Z1212⟩,⟨Z2310,(R (R (R Z7302 u40 40) u80 80) u104 104),Z2310,Z2310⟩,Z3670⟩,⟨⟨(R u76 Z467 76),(R Z5390 u48 48),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1424,Z6823,Z1424,Z1424⟩,⟨(R (R Z2611 u118 118) u122 122),Z7508,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R Z4154 u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z5557 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1760 u100 100),Z6949,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2963 121),Z7698,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4666 u48 48) u60 60)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5113 u60 60) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1067,(R Z5777 u60 60),Z1067,Z1067⟩,⟨Z2131,Z7130,Z2131,Z2131⟩,Z3517⟩,⟨⟨Z297,Z5272,Z297,Z297⟩,⟨(R u121 Z1276 121),(R Z6749 u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7364,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3738⟩,⟨⟨(R u76 Z526 76),(R Z5413 u60 60),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1485,(R (R Z6858 u40 40) u104 104),Z1485,Z1485⟩,⟨Z2665,(R (R Z7541 u40 40) u104 104),Z2665,Z2665⟩,(R Z4307 u60 60)⟩,⟨⟨(R u65 Z849 65),(R (R Z5656 u48 48) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,(R (R Z6977 u40 40) u104 104),Z1803,Z1803⟩,⟨(R u116 Z3105 116),Z7755,(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4905 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5151 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R Z5817 u48 48),Z1105,Z1105⟩,⟨Z2198,(R Z7188 u80 80),Z2198,Z2198⟩,Z3566⟩,⟨⟨(R u71 Z331 71),(R Z5308 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6770,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2440,(R Z7417 u80 80),Z2440,Z2440⟩,Z3803⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5469,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u96 Z1637 96),(R (R Z6896 u40 40) u104 104),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2758,Z7582,Z2758,Z2758⟩,(R (R Z4487 u48 48) u100 100)⟩,⟨⟨Z897,(R (R Z5685 u60 60) u100 100),Z897,Z897⟩,⟨Z1893,Z7026,Z1893,Z1893⟩,⟨Z3341,(R (R Z7818 u40 40) u104 104),Z3341,Z3341⟩,(R Z4964 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5175 u48 48) u56 56) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5843 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2239,Z7242,Z2239,Z2239⟩,Z3594⟩,⟨⟨(R u1 Z398 1),Z5363,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,(R (R Z6801 u40 40) u104 104),Z1384,Z1384⟩,⟨(R u121 Z2541 121),(R (R (R Z7469 u40 40) u80 80) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3868⟩,⟨⟨Z647,(R Z5521 u100 100),Z647,Z647⟩,⟨(R u65 Z1703 65),(R (R Z6927 u40 40) u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2872 u127 127),Z7619,(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4584 u60 60)⟩,⟨⟨Z935,Z5712,Z935,Z935⟩,⟨(R (R Z1949 u46 46) u54 54),Z7065,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3413,(R Z5034 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5081 u48 48) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z992 u52 52),(R Z5759 u60 60),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R Z2024 u104 104),Z7092,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3473⟩,⟨⟨Z267,(R Z5247 u100 100),Z267,Z267⟩,⟨Z1224,(R (R Z6726 u40 40) u104 104),Z1224,Z1224⟩,⟨(R (R Z2320 u46 46) u61 61),Z7314,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3679⟩,⟨⟨(R u76 Z478 76),(R Z5395 u60 60),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z6829,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R Z2635 u52 52),Z7518,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4182 u60 60) u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z5563 u56 56),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1764 u100 100),Z6953,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7712,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4685 u60 60)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5131 u48 48) u84 84) u100 100),Z35,Z35⟩,⟨Z1074,(R (R Z5786 u56 56) u60 60),Z1074,Z1074⟩,⟨(R (R Z2161 u46 46) u58 58),Z7137,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3524⟩,⟨⟨(R u71 Z318 71),(R Z5283 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1282,Z6754,Z1282,Z1282⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7392,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3763⟩,⟨⟨Z545,(R Z5429 u60 60),Z545,Z545⟩,⟨(R (R Z1496 u94 94) u125 125),Z6870,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u116 Z2703 116),(R (R Z7547 u40 40) u104 104),(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R Z4362 u60 60)⟩,⟨⟨(R u65 Z856 65),(R (R Z5665 u48 48) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u100 100),Z6994,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u64 (R u63 Z3220 63) 64),(R (R Z7762 u40 40) u104 104),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩,(R (R Z4919 u60 60) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5155 u60 60) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5821 u48 48) u60 60),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2212,Z7202,Z2212,Z2212⟩,Z3572⟩,⟨⟨(R u7 Z335 7),Z5323,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1346,(R (R Z6774 u40 40) u104 104),Z1346,Z1346⟩,⟨(R Z2452 u127 127),(R Z7428 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3809⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5481 u48 48),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z6902 u80 80),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7592 u40 40) u104 104),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4506 u60 60) u100 100)⟩,⟨⟨Z909,(R (R (R Z5690 u48 48) u56 56) u100 100),Z909,Z909⟩,⟨Z1903,Z7045,Z1903,Z1903⟩,⟨Z3355,(R (R Z7826 u40 40) u104 104),Z3355,Z3355⟩,(R Z4994 u100 100)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5181 u60 60) u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1169 71),(R (R Z5848 u48 48) u60 60),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2244,(R (R Z7267 u40 40) u104 104),Z2244,Z2244⟩,Z3609⟩,⟨⟨(R u65 Z422 65),(R Z5371 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,Z6806,Z1390,Z1390⟩,⟨(R u121 Z2548 121),Z7489,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3884⟩,⟨⟨Z652,(R Z5526 u100 100),Z652,Z652⟩,⟨Z1720,(R Z6933 u80 80),Z1720,Z1720⟩,⟨(R Z2877 u127 127),Z7636,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4614 u60 60)⟩,⟨⟨Z958,(R Z5725 u48 48),Z958,Z958⟩,⟨(R u110 Z1959 110),(R Z7072 u80 80),(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3425,(R (R Z5039 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5090 u84 84) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R Z5768 u48 48),Z1032,Z1032⟩,⟨(R u57 Z2091 57),Z7101,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3495⟩,⟨⟨Z271,(R Z5252 u100 100),Z271,Z271⟩,⟨(R u57 Z1239 57),(R Z6733 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u110 Z2328 110),(R (R Z7327 u40 40) u104 104),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3712⟩,⟨⟨Z491,(R (R Z5400 u48 48) u56 56),Z491,Z491⟩,⟨Z1447,Z6840,Z1447,Z1447⟩,⟨(R u116 Z2642 116),Z7525,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4207 u100 100)⟩,⟨⟨Z811,(R (R Z5569 u48 48) u56 56),Z811,Z811⟩,⟨Z1770,Z6961,Z1770,Z1770⟩,⟨(R u57 Z3034 57),Z7720,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4703 u60 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5136 u60 60) u84 84) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R Z5796 u48 48),Z1079,Z1079⟩,⟨(R u110 Z2173 110),Z7149,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3533⟩,⟨⟨(R u71 Z322 71),(R Z5292 u48 48),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6760,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u110 Z2396 110),(R Z7404 u80 80),(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3780⟩,⟨⟨(R u76 Z580 76),(R (R Z5451 u56 56) u100 100),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u63 Z1566 63),Z6880,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z7554,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z4408⟩,⟨⟨Z877,(R (R Z5670 u60 60) u100 100),Z877,Z877⟩,⟨Z1820,Z7003,Z1820,Z1820⟩,⟨Z3318,Z7776,Z3318,Z3318⟩,Z4933⟩⟩,⟨⟨⟨Z87,(R (R Z5165 u48 48) u84 84),Z87,Z87⟩,⟨(R u7 Z1135 7),(R Z5829 u56 56),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2223,Z7207,Z2223,Z2223⟩,Z3581⟩,⟨⟨(R u7 Z340 7),(R Z5352 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1363,(R (R (R Z6788 u40 40) u80 80) u104 104),Z1363,Z1363⟩,⟨Z2507,(R Z7445 u80 80),Z2507,Z2507⟩,Z3835⟩,⟨⟨(R Z620 u15 15),(R Z5489 u48 48),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u1 Z1672 1),Z6918,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2836 63),Z7605,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4547 u60 60)⟩,⟨⟨(R Z913 u84 84),(R (R Z5696 u60 60) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1914,Z7055,Z1914,Z1914⟩,⟨Z3375,(R (R Z7843 u40 40) u104 104),Z3375,Z3375⟩,(R Z5005 u48 48)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5188 u60 60) u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1175 71),(R (R Z5866 u56 56) u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2275 76),(R (R Z7284 u40 40) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3633⟩,⟨⟨(R u65 Z430 65),Z5377,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1394,Z6812,Z1394,Z1394⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7494,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z4095 u48 48)⟩,⟨⟨Z663,(R Z5535 u48 48),Z663,Z663⟩,⟨Z1729,(R Z6938 u80 80),Z1729,Z1729⟩,⟨(R u57 Z2946 57),Z7649,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4644 u60 60)⟩,⟨⟨(R Z968 u84 84),(R Z5730 u60 60),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),(R Z7076 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3441,Z5047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5100 u60 60) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1049,(R (R Z5772 u48 48) u60 60),Z1049,Z1049⟩,⟨(R u121 Z2123 121),Z7112,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3503⟩,⟨⟨Z292,(R Z5261 u48 48),Z292,Z292⟩,⟨(R u121 Z1268 121),Z6738,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2339,Z7355,Z2339,Z2339⟩,Z3719⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z5406 u60 60),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6847,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 Z2646 116),Z7533,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4248 u60 60)⟩,⟨⟨(R u65 Z840 65),(R Z5579 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1777,Z6968,Z1777,Z1777⟩,⟨(R u121 Z3058 121),Z7747,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4722 u56 56) u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5145 u56 56) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5800 u48 48) u60 60),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2186 u122 122),(R (R Z7163 u40 40) u104 104),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3548⟩,⟨⟨(R u71 Z327 71),(R (R Z5296 u48 48) u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6765,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u63 Z2418 63),(R Z7411 u80 80),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3786⟩,⟨⟨(R u76 Z587 76),Z5458,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u96 Z1582 96),Z6892,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7568,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4472 u100 100)⟩,⟨⟨Z887,(R Z5676 u100 100),Z887,Z887⟩,⟨(R Z1842 u52 52),Z7016,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z3323,Z7800,Z3323,Z3323⟩,Z4948⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5170 u60 60) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5838 u48 48),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2235,Z7219,Z2235,Z2235⟩,Z3586⟩,⟨⟨(R u71 Z366 71),(R Z5357 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1372,Z6796,Z1372,Z1372⟩,⟨(R u57 Z2521 57),(R Z7450 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3841⟩,⟨⟨Z631,(R Z5497 u60 60),Z631,Z631⟩,⟨(R u65 Z1695 65),Z6923,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2857,(R (R Z7613 u40 40) u104 104),Z2857,Z2857⟩,Z4571⟩,⟨⟨Z917,(R (R Z5702 u56 56) u100 100),Z917,Z917⟩,⟨Z1922,Z7061,Z1922,Z1922⟩,Z3385,(R Z5019 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5200,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u56 56),Z6715,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u76 Z2284 76),(R Z7298 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3647⟩,⟨⟨Z457,(R Z5383 u48 48),Z457,Z457⟩,⟨(R (R (R Z1419 u12 12) u32 32) u60 60),Z6817,(R (R (R Z1419 u12 12) u32 32) u60 60),(R (R (R Z1419 u12 12) u32 32) u60 60)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7498,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4115 u60 60)⟩,⟨⟨(R u110 Z687 110),(R Z5549 u60 60),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1746,(R Z6942 u80 80),Z1746,Z1746⟩,⟨(R u121 Z2956 121),(R (R Z7673 u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4654 u48 48)⟩,⟨⟨Z973,(R (R Z5735 u48 48) u56 56),Z973,Z973⟩,⟨(R u7 Z1996 7),(R Z7081 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3447,(R (R Z5061 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5076 u84 84) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z982,(R Z5748 u60 60),Z982,Z982⟩,⟨(R u71 Z2021 71),Z7089,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3470⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5215 u48 48),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u96 Z1217 96),Z6720,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7303 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3674⟩,⟨⟨(R u76 Z469 76),Z5391,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R Z6824 u40 40) u104 104),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2613,Z7512,Z2613,Z2613⟩,(R (R Z4162 u48 48) u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z5559 u48 48),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1761 u100 100),Z6950,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7699,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4667 u48 48) u60 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5127 u84 84) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,Z5779,Z1070,Z1070⟩,⟨Z2136,Z7131,Z2136,Z2136⟩,Z3519⟩,⟨⟨Z298,Z5273,Z298,Z298⟩,⟨(R u121 Z1277 121),Z6750,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R (R Z7372 u40 40) u104 104),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3739⟩,⟨⟨(R u76 Z529 76),(R (R Z5415 u56 56) u60 60),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1487,(R (R Z6864 u40 40) u104 104),Z1487,Z1487⟩,⟨(R u116 Z2693 116),Z7543,(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4308 u60 60)⟩,⟨⟨(R u65 Z851 65),(R Z5657 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,Z6986,Z1805,Z1805⟩,⟨(R u116 Z3117 116),Z7756,(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R (R Z4914 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5152 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,(R Z5818 u48 48),Z1108,Z1108⟩,⟨Z2200,(R Z7189 u80 80),Z2200,Z2200⟩,Z3568⟩,⟨⟨(R u71 Z332 71),(R (R Z5310 u56 56) u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6771,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2448 u127 127),(R (R (R Z7418 u40 40) u80 80) u104 104),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3805⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5471 u60 60),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6897,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2761,Z7589,Z2761,Z2761⟩,(R (R Z4488 u48 48) u100 100)⟩,⟨⟨Z899,(R (R Z5687 u48 48) u100 100),Z899,Z899⟩,⟨Z1897,(R (R Z7030 u40 40) u104 104),Z1897,Z1897⟩,⟨Z3351,Z7822,Z3351,Z3351⟩,(R Z4972 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5176 u48 48) u60 60) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5844 u48 48) u56 56),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2240,Z7251,Z2240,Z2240⟩,Z3595⟩,⟨⟨(R u65 Z415 65),Z5365,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1386,Z6802,Z1386,Z1386⟩,⟨(R u121 Z2542 121),(R Z7470 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3875⟩,⟨⟨Z649,(R Z5522 u100 100),Z649,Z649⟩,⟨(R u65 Z1704 65),Z6928,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2873 u127 127),Z7620,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4594 u48 48)⟩,⟨⟨Z938,Z5713,Z938,Z938⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z7067,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z3415,(R Z5036 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5082 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z993 u52 52),(R Z5761 u48 48),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z2083,Z7096,Z2083,Z2083⟩,Z3489⟩,⟨⟨Z268,(R Z5248 u100 100),Z268,Z268⟩,⟨(R u96 Z1228 96),Z6730,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2321 u61 61),Z7316,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3707⟩,⟨⟨(R u76 Z480 76),(R Z5397 u48 48),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u96 Z1433 96),Z6832,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2637 u52 52),Z7522,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z4183 u60 60) u84 84)⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),(R Z5564 u60 60),(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨Z1765,(R (R Z6954 u40 40) u104 104),Z1765,Z1765⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7713 u40 40) u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4686 u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5132 u84 84) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1075,(R Z5789 u48 48),Z1075,Z1075⟩,⟨(R (R Z2162 u46 46) u58 58),Z7139,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3528⟩,⟨⟨(R u71 Z319 71),(R Z5285 u48 48),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1288,Z6757,Z1288,Z1288⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7396,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3775⟩,⟨⟨(R u76 Z574 76),(R Z5445 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z6874 u40 40) u104 104),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z7549,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,(R Z4363 u60 60)⟩,⟨⟨Z859,(R Z5666 u100 100),Z859,Z859⟩,⟨(R Z1815 u100 100),Z6995,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u64 (R u63 Z3221 63) 64),Z7765,(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩,Z4921⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5158 u48 48) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5823,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2215,Z7203,Z2215,Z2215⟩,Z3574⟩,⟨⟨(R u7 Z336 7),(R Z5325 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1347,(R Z6780 u80 80),Z1347,Z1347⟩,⟨(R Z2453 u127 127),(R Z7437 u80 80),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3823⟩,⟨⟨Z599,Z5482,Z599,Z599⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z6903,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7594,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4527 u48 48)⟩,⟨⟨Z910,(R (R (R Z5691 u48 48) u60 60) u100 100),Z910,Z910⟩,⟨Z1905,Z7047,Z1905,Z1905⟩,⟨Z3357,(R (R Z7833 u40 40) u104 104),Z3357,Z3357⟩,(R (R Z4995 u48 48) u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5184 u56 56) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1171 71),(R (R (R Z5850 u48 48) u56 56) u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2271,(R (R Z7273 u40 40) u104 104),Z2271,Z2271⟩,Z3610⟩,⟨⟨(R u65 Z424 65),Z5374,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,Z6807,Z1391,Z1391⟩,⟨(R u121 Z2550 121),Z7490,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4052 u84 84)⟩,⟨⟨Z653,(R (R Z5529 u56 56) u100 100),Z653,Z653⟩,⟨Z1723,(R Z6934 u80 80),Z1723,Z1723⟩,⟨(R u116 Z2911 116),Z7637,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4623 u48 48)⟩,⟨⟨(R Z964 u84 84),Z5726,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u110 Z1968 110),(R Z7073 u80 80),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3427,(R (R Z5040 u48 48) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5092 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,(R Z5769 u48 48),Z1044,Z1044⟩,⟨(R u57 Z2095 57),(R (R Z7102 u40 40) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3498⟩,⟨⟨Z287,(R Z5253 u100 100),Z287,Z287⟩,⟨(R u57 Z1242 57),Z6734,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u110 Z2330 110),Z7337,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3713⟩,⟨⟨Z493,(R (R Z5401 u48 48) u60 60),Z493,Z493⟩,⟨Z1461,Z6842,Z1461,Z1461⟩,⟨(R u116 Z2643 116),(R (R Z7526 u40 40) u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4208 u100 100)⟩,⟨⟨(R u1 Z814 1),(R (R Z5570 u48 48) u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,Z6963,Z1771,Z1771⟩,⟨(R u121 Z3046 121),Z7735,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4704 u60 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5138 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R Z5797 u48 48),Z1082,Z1082⟩,⟨(R u110 Z2175 110),Z7151,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3534⟩,⟨⟨(R u71 Z324 71),(R Z5293 u48 48),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6761,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2401,(R Z7405 u80 80),Z2401,Z2401⟩,Z3782⟩,⟨⟨(R u76 Z581 76),(R (R Z5452 u60 60) u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6887,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2719,(R (R Z7557 u40 40) u104 104),Z2719,Z2719⟩,(R Z4414 u60 60)⟩,⟨⟨Z879,(R (R Z5673 u48 48) u100 100),Z879,Z879⟩,⟨Z1822,Z7009,Z1822,Z1822⟩,⟨Z3319,(R (R Z7777 u40 40) u104 104),Z3319,Z3319⟩,(R Z4935 u60 60)⟩⟩,⟨⟨⟨Z88,(R Z5166 u84 84),Z88,Z88⟩,⟨(R u7 Z1137 7),(R Z5830 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2230,Z7209,Z2230,Z2230⟩,Z3582⟩,⟨⟨(R u7 Z342 7),(R Z5353 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1364,Z6793,Z1364,Z1364⟩,⟨(R u57 Z2509 57),(R Z7446 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3837⟩,⟨⟨(R Z621 u15 15),(R Z5490 u48 48),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1689 65),Z6919,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2852,Z7606,Z2852,Z2852⟩,(R Z4548 u60 60)⟩,⟨⟨(R Z914 u84 84),(R Z5698 u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1919,Z7058,Z1919,Z1919⟩,Z3378,Z5008⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z5190 u56 56) u60 60) u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1182,(R (R Z5869 u56 56) u60 60),Z1182,Z1182⟩,⟨(R u76 Z2278 76),(R Z7293 u80 80),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3642⟩,⟨⟨(R u65 Z431 65),Z5378,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1396,(R (R Z6813 u40 40) u104 104),Z1396,Z1396⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7495,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z4103⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5540 u60 60),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1730,(R Z6939 u80 80),Z1730,Z1730⟩,⟨(R u57 Z2947 57),Z7654,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4650 u48 48)⟩,⟨⟨Z969,(R Z5732 u48 48),Z969,Z969⟩,⟨(R u7 Z1992 7),(R (R (R Z7077 u40 40) u80 80) u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3443,(R Z5049 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5108 u48 48) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1051,Z5774,Z1051,Z1051⟩,⟨(R u121 Z2125 121),Z7120,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3505⟩,⟨⟨Z294,Z5262,Z294,Z294⟩,⟨(R u121 Z1270 121),Z6741,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2347 u125 125),Z7356,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3722⟩,⟨⟨(R Z519 u15 15),Z5408,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6850,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u116 Z2647 116),Z7535,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4286 u48 48)⟩,⟨⟨(R u65 Z843 65),(R Z5582 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z6970,Z1788,Z1788⟩,⟨(R u121 Z3059 121),(R (R Z7749 u40 40) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4723 u56 56) u60 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5146 u60 60) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5805 u60 60),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2189,Z7174,Z2189,Z2189⟩,Z3550⟩,⟨⟨(R u71 Z328 71),Z5299,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1322,Z6766,Z1322,Z1322⟩,⟨Z2432,(R Z7413 u80 80),Z2432,Z2432⟩,Z3787⟩,⟨⟨(R u76 Z588 76),(R Z5462 u60 60),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u96 Z1584 96),Z6893,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7572,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4480 u100 100)⟩,⟨⟨Z888,(R (R Z5677 u56 56) u100 100),Z888,Z888⟩,⟨Z1871,(R (R Z7017 u40 40) u104 104),Z1871,Z1871⟩,⟨Z3324,(R (R Z7803 u40 40) u104 104),Z3324,Z3324⟩,(R Z4950 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5172 u48 48) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5839 u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2236,Z7221,Z2236,Z2236⟩,Z3589⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5359 u100 100),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1373,Z6798,Z1373,Z1373⟩,⟨(R u57 Z2522 57),(R Z7455 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3854⟩,⟨⟨Z635,(R Z5501 u60 60),Z635,Z635⟩,⟨(R u65 Z1698 65),Z6924,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2858,Z7614,Z2858,Z2858⟩,(R Z4580 u56 56)⟩,⟨⟨Z922,(R (R Z5703 u60 60) u100 100),Z922,Z922⟩,⟨Z1923,Z7062,Z1923,Z1923⟩,Z3386,(R Z5022 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5201 u48 48),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z6716 u80 80),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u76 Z2287 76),(R Z7299 u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3651⟩,⟨⟨Z459,Z5384,Z459,Z459⟩,⟨(R (R (R Z1420 u12 12) u32 32) u60 60),Z6819,(R (R (R Z1420 u12 12) u32 32) u60 60),(R (R (R Z1420 u12 12) u32 32) u60 60)⟩,⟨(R u116 Z2589 116),Z7500,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4116 u60 60)⟩,⟨⟨(R u110 Z696 110),Z5551,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1757,Z6946,Z1757,Z1757⟩,⟨(R u121 Z2957 121),Z7689,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4655 u48 48)⟩,⟨⟨Z975,(R (R Z5736 u48 48) u60 60),Z975,Z975⟩,⟨(R u7 Z1997 7),Z7082,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3454,(R Z5065 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5079 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z984,(R (R Z5750 u56 56) u60 60),Z984,Z984⟩,⟨(R u71 Z2022 71),(R (R Z7090 u40 40) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3471⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5220 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 Z1222 96),Z6721,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7307,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3675⟩,⟨⟨(R u76 Z470 76),Z5392,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u96 Z1427 96),Z6825,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2632,Z7515,Z2632,Z2632⟩,(R Z4170 u84 84)⟩,⟨⟨(R u71 Z748 71),Z5560,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1762 u100 100),Z6951,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z3018,Z7706,Z3018,Z3018⟩,(R (R Z4668 u48 48) u60 60)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5128 u84 84) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1072,(R Z5781 u60 60),Z1072,Z1072⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7132 u40 40) u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3521⟩,⟨⟨(R u7 Z305 7),(R Z5275 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1279 121),Z6751,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R (R Z7378 u40 40) u104 104),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3741⟩,⟨⟨Z535,(R Z5419 u100 100),Z535,Z535⟩,⟨Z1490,Z6865,Z1490,Z1490⟩,⟨(R u116 Z2694 116),Z7545,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4342 u48 48)⟩,⟨⟨(R u65 Z853 65),(R Z5659 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1808,Z6992,Z1808,Z1808⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z7759 u40 40) u104 104),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5153 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R Z5819 u48 48),Z1114,Z1114⟩,⟨Z2207,(R Z7196 u80 80),Z2207,Z2207⟩,Z3569⟩,⟨⟨(R u71 Z333 71),(R Z5320 u48 48),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6772,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R Z2450 u127 127),(R Z7420 u80 80),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3806⟩,⟨⟨(R u76 Z596 76),(R Z5474 u48 48),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z6898,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7590,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4495 u100 100)⟩,⟨⟨Z907,(R (R Z5688 u48 48) u100 100),Z907,Z907⟩,⟨Z1898,Z7031,Z1898,Z1898⟩,⟨Z3352,(R (R Z7823 u40 40) u104 104),Z3352,Z3352⟩,(R Z4977 u60 60)⟩⟩,⟨⟨⟨Z157,(R Z5179 u84 84),Z157,Z157⟩,⟨(R u71 Z1165 71),(R (R Z5845 u48 48) u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2241,(R (R Z7252 u40 40) u104 104),Z2241,Z2241⟩,Z3596⟩,⟨⟨(R u65 Z418 65),(R Z5366 u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,Z6803,Z1388,Z1388⟩,⟨(R u121 Z2544 121),(R (R (R Z7474 u40 40) u80 80) u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3880⟩,⟨⟨Z650,(R Z5523 u100 100),Z650,Z650⟩,⟨Z1706,Z6931,Z1706,Z1706⟩,⟨(R Z2875 u127 127),(R (R Z7623 u40 40) u104 104),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4595 u48 48)⟩,⟨⟨Z940,(R Z5715 u60 60),Z940,Z940⟩,⟨(R u110 Z1955 110),(R Z7068 u80 80),(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z3422,(R Z5037 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5084 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z994 u52 52),Z5762,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u57 Z2086 57),Z7099,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3491⟩,⟨⟨Z269,(R Z5249 u100 100),Z269,Z269⟩,⟨(R Z1231 u84 84),Z6731,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u110 Z2323 110),Z7322,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3708⟩,⟨⟨(R u76 Z481 76),(R Z5398 u48 48),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1436 76),Z6833,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2638 u52 52),Z7523,(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R (R Z4184 u60 60) u84 84)⟩,⟨⟨(R (R (R Z780 u12 12) u15 15) u48 48),(R Z5566 u48 48),(R (R (R Z780 u12 12) u15 15) u48 48),(R (R (R Z780 u12 12) u15 15) u48 48)⟩,⟨Z1766,Z6956,Z1766,Z1766⟩,⟨(R u57 Z3032 57),(R (R Z7718 u40 40) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4687 u60 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5133 u84 84) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,Z5790,Z1076,Z1076⟩,⟨(R u110 Z2163 110),Z7145,(R u110 Z2163 110),(R u110 Z2163 110)⟩,Z3530⟩,⟨⟨(R u71 Z320 71),Z5286,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1296,Z6758,Z1296,Z1296⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7398 u80 80),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3776⟩,⟨⟨(R u76 Z575 76),(R (R Z5447 u48 48) u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z6875 u40 40) u104 104),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z7552 u40 40) u104 104),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R Z4364 u60 60)⟩,⟨⟨Z864,(R Z5667 u100 100),Z864,Z864⟩,⟨(R Z1816 u100 100),(R (R Z6996 u40 40) u104 104),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7767,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩,(R Z4930 u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5162 u56 56) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5825 u56 56),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2217,Z7204,Z2217,Z2217⟩,Z3575⟩,⟨⟨(R u7 Z337 7),(R Z5333 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1349,(R Z6786 u80 80),Z1349,Z1349⟩,⟨(R u110 Z2481 110),(R Z7438 u80 80),(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3830⟩,⟨⟨Z606,(R Z5486 u60 60),Z606,Z606⟩,⟨Z1659,Z6911,Z1659,Z1659⟩,⟨(R Z2771 u125 125),Z7596,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4535⟩,⟨⟨(R Z911 u84 84),(R Z5693 u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1909,(R (R Z7048 u40 40) u104 104),Z1909,Z1909⟩,⟨Z3372,(R (R Z7834 u40 40) u104 104),Z3372,Z3372⟩,(R Z4996 u100 100)⟩⟩,⟨⟨⟨Z164,(R (R Z5185 u60 60) u84 84),Z164,Z164⟩,⟨(R u71 Z1172 71),(R Z5858 u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2272 76),(R (R Z7278 u40 40) u104 104),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3613⟩,⟨⟨(R u65 Z427 65),(R Z5375 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,Z6808,Z1392,Z1392⟩,⟨(R u121 Z2551 121),Z7491,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4076 u100 100)⟩,⟨⟨Z654,(R (R Z5530 u60 60) u100 100),Z654,Z654⟩,⟨Z1724,(R Z6936 u80 80),Z1724,Z1724⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z7646,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,Z4631⟩,⟨⟨(R Z966 u84 84),Z5727,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7074 u80 80),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3428,Z5043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5095 u48 48) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,(R Z5770 u48 48),Z1046,Z1046⟩,⟨(R u121 Z2112 121),Z7108,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3500⟩,⟨⟨Z289,(R (R Z5255 u56 56) u100 100),Z289,Z289⟩,⟨(R u57 Z1248 57),Z6735,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,Z7347,Z2334,Z2334⟩,Z3715⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z5403,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1464,(R (R Z6843 u40 40) u104 104),Z1464,Z1464⟩,⟨(R u116 Z2644 116),Z7528,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4246 u60 60)⟩,⟨⟨(R u1 Z817 1),Z5572,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,Z6965,Z1773,Z1773⟩,⟨(R u121 Z3047 121),Z7741,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4715 u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5140 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1097 u30 30),(R Z5798 u48 48),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2177,(R (R Z7153 u40 40) u104 104),Z2177,Z2177⟩,Z3546⟩,⟨⟨(R u71 Z325 71),(R Z5294 u48 48),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1312 u58 58),Z6763,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2412,(R (R (R Z7406 u40 40) u80 80) u104 104),Z2412,Z2412⟩,Z3783⟩,⟨⟨(R u76 Z582 76),Z5454,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u96 Z1580 96),Z6888,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2735,(R (R Z7560 u40 40) u104 104),Z2735,Z2735⟩,(R Z4415 u60 60)⟩,⟨⟨Z882,(R Z5674 u100 100),Z882,Z882⟩,⟨Z1827,Z7010,Z1827,Z1827⟩,⟨Z3320,(R (R Z7782 u40 40) u104 104),Z3320,Z3320⟩,(R Z4945 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5167 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5833 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2233,(R (R Z7210 u40 40) u104 104),Z2233,Z2233⟩,Z3583⟩,⟨⟨(R u71 Z361 71),(R Z5354 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1367,Z6794,Z1367,Z1367⟩,⟨(R u57 Z2512 57),(R Z7447 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3839⟩,⟨⟨(R Z625 u15 15),(R (R Z5491 u48 48) u56 56),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u65 Z1692 65),Z6920,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2854,(R (R Z7607 u40 40) u104 104),Z2854,Z2854⟩,Z4554⟩,⟨⟨Z915,(R (R Z5699 u56 56) u100 100),Z915,Z915⟩,⟨Z1920,Z7059,Z1920,Z1920⟩,Z3382,(R Z5010 u60 60)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5196 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1194,Z6713,Z1194,Z1194⟩,⟨Z2280,(R Z7294 u80 80),Z2280,Z2280⟩,Z3644⟩,⟨⟨Z440,(R Z5380 u60 60),Z440,Z440⟩,⟨(R (R Z1415 u12 12) u32 32),Z6814,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z7496 u40 40) u104 104),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4112 u56 56)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5543,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1736,(R Z6940 u80 80),Z1736,Z1736⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7668 u40 40) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4651 u48 48)⟩,⟨⟨Z971,(R Z5733 u48 48),Z971,Z971⟩,⟨(R u7 Z1993 7),(R Z7078 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3445,(R Z5052 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5111 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1054,Z5775,Z1054,Z1054⟩,⟨(R u121 Z2126 121),Z7122,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3509⟩,⟨⟨Z295,(R Z5266 u60 60),Z295,Z295⟩,⟨(R u121 Z1271 121),Z6742,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R (R Z7357 u40 40) u104 104),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3733⟩,⟨⟨(R u76 Z522 76),(R Z5410 u60 60),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6856,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 Z2648 116),Z7539,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z4295⟩,⟨⟨(R u65 Z845 65),(R (R Z5584 u56 56) u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,Z6975,Z1791,Z1791⟩,⟨(R u121 Z3060 121),Z7751,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4724 u56 56) u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5148 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5812 u60 60),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2194,Z7182,Z2194,Z2194⟩,Z3563⟩,⟨⟨(R u71 Z329 71),(R Z5301 u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1328,Z6767,Z1328,Z1328⟩,⟨Z2434,(R Z7415 u80 80),Z2434,Z2434⟩,Z3789⟩,⟨⟨(R u76 Z592 76),Z5464,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u96 Z1585 96),Z6894,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7578,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4484 u100 100)⟩,⟨⟨Z890,(R (R Z5678 u60 60) u100 100),Z890,Z890⟩,⟨Z1879,(R (R Z7022 u40 40) u104 104),Z1879,Z1879⟩,⟨Z3325,(R (R Z7808 u40 40) u104 104),Z3325,Z3325⟩,Z4955⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5173 u48 48) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5840 u48 48) u56 56),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2237,(R (R Z7222 u40 40) u104 104),Z2237,Z2237⟩,Z3591⟩,⟨⟨(R u1 Z389 1),(R (R Z5360 u56 56) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,Z6799,Z1378,Z1378⟩,⟨(R u121 Z2535 121),(R (R (R Z7463 u40 40) u80 80) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3861⟩,⟨⟨Z644,(R Z5504 u60 60),Z644,Z644⟩,⟨(R u65 Z1700 65),Z6925,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2863,Z7615,Z2863,Z2863⟩,(R Z4582 u60 60)⟩,⟨⟨Z926,(R (R (R Z5705 u56 56) u60 60) u100 100),Z926,Z926⟩,⟨Z1924,(R (R Z7063 u40 40) u104 104),Z1924,Z1924⟩,Z3388,(R Z5027 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5204,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6717,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2289 u100 100),(R Z7300 u80 80),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3656⟩,⟨⟨(R Z461 u12 12),Z5386,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u96 Z1421 96),Z6821,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u116 Z2590 116),Z7502,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5552 u48 48),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1758,Z6947,Z1758,Z1758⟩,⟨(R u121 Z2961 121),Z7691,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4662 u48 48) u56 56)⟩,⟨⟨Z976,Z5739,Z976,Z976⟩,⟨(R u71 Z2016 71),Z7084,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3456,(R (R Z5066 u48 48) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24887 ok24887)
