import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s40896 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440941) (lf 828753601639006240) (lf 90117)) (node (lf 10625756950164884652048) (lf 119856096477274) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14295802051) (lf 1008922871206674490) (lf 14295802051) (lf 14295802051)) (node (lf 65428391780391) (lf 138004280049768) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 79174032212100) (lf 3391845) (lf 999900284157935664) (lf 79174032212100)) (node (lf 57727112241189) (lf 8412580074508629049372) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989319) (lf 9150639008433912496192) (lf 6375989319) (lf 6375989319)) (node (lf 58830516477995) (lf 7305649318299359805448) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5570256915) (lf 1116978478823964700) (lf 5570256915) (lf 5570256915)) (node (lf 11879702695) (lf 128649974579240) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348821) (lf 1117021358502314090) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056403) (lf 7305604284502109274124) (lf 2056403) (lf 2056403))) (node (node (lf 972878685320429704) (lf 105557411708939) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953526455) (lf 8265006136212335362102) (lf 12953526455) (lf 12953526455)) (node (lf 53332690001951) (lf 1130531059885998102) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260675) (lf 7969786154746709934100) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597573) (lf 3309887) (lf 8191327234213792120864) (lf 1597573)) (node (lf 1335331) (lf 126453166243942) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1053967664244621370) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 1130531064717836382) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9887652990688889487364) (lf 3309935) (lf 999907981276201030) (lf 9887652990688889487364)) (node (lf 129204227498147) (lf 9150539909450900865052) (lf 129204227498147) (lf 129204227498147)) (node (lf 14430134419) (lf 1053965465221333064) (lf 14430134419) (lf 14430134419)) (node (lf 7315742821) (lf 7305703361494888349704) (lf 7315742821) (lf 7315742821))) (node (node (lf 14295408787) (lf 128652189450280) (lf 14295408787) (lf 14295408787)) (node (lf 91882494649641645491159056) (lf 819749694074175532) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 136904298930391) (lf 1130496974085505032) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986798679) (lf 7453232280287582666764) (lf 7986798679) (lf 7986798679))) (node (node (lf 981870491076804746) (lf 128651921014842) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4362575917) (lf 8265096208204882935862) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517664) (lf 1130534358689366042) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293453) (lf 7231844335302459260950) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 7969786164642314584102) (lf 4630585349)) (node (lf 15235113123) (lf 7084324429206577840156) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 1116998268757803072) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498665) (lf 6493920521460625080328) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187979) (lf 3506553) (lf 8781560015069509140550) (lf 1187979)) (node (lf 59926672416805) (lf 94565516541992) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510330671253) (lf 8486511196778003169364) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211047) (lf 7453376393276635529224) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256777044239291965446) (lf 981879282806915083) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416606373) (lf 1053936877918699564) (lf 12416606373) (lf 12416606373)) (node (lf 12765570287955624935450) (lf 747674511809495052) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 136904835801273) (lf 972878683977744396) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88521223397525) (lf 1026926274868150283) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115288670369) (lf 8634085132875273601078) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 1130525563267301412) (lf 6913040483) (lf 6913040483)) (node (lf 3293463) (lf 7969876227838769135638) (lf 3293463) (lf 3293463)))) (node (node (node (lf 73735) (lf 3391835) (lf 8781559997477323096102) (lf 73735)) (node (lf 56628540153895) (lf 8633895967397272535068) (lf 56628540153895) (lf 56628540153895)) (node (lf 1810635) (lf 8486484164185122619456) (lf 1810635) (lf 1810635)) (node (lf 66527500509225) (lf 7305604282303086018568) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3288604689) (lf 100064886702087) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907620) (lf 7516667944) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610110881943) (lf 8486529214475047567450) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856913457) (lf 7231790286609372577804) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12416376969) (lf 100064886849590) (lf 12416376969) (lf 12416376969)) (node (lf 65424633159703) (lf 9150620983040286703660) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321693) (lf 1130512368053829652) (lf 6510321693) (lf 6510321693)) (node (lf 2105565) (lf 7969669061156398088212) (lf 2105565) (lf 2105565))) (node (node (lf 253979) (lf 126453166161992) (lf 253979) (lf 253979)) (node (lf 13624713411) (lf 1008911876090232890) (lf 13624713411) (lf 13624713411)) (node (lf 107598678058756990325784612) (lf 1130514568553513002) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277089) (lf 7969759136447480545306) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 155655) (lf 3178801) (lf 8781415878990712094752) (lf 155655)) (node (lf 106113677910173) (lf 1117015861950873696) (lf 106113677910173) (lf 106113677910173)) (node (lf 14295801989) (lf 1008923970718318650) (lf 14295801989) (lf 14295801989)) (node (lf 108203214782563847118798886) (lf 1130525565414785092) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 352267) (lf 3539301) (lf 7969885249331675054128) (lf 352267)) (node (lf 26940786647049) (lf 954848888547246108) (lf 26940786647049) (lf 26940786647049)) (node (lf 1835152) (lf 1008922871206674504) (lf 1835152) (lf 1835152)) (node (lf 13355929156955920744490) (lf 828753600028393480) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 14161191059) (lf 100064886702120) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 116555749425192) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769431) (lf 138000118751274) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 8559982881516640485388) (lf 1728691) (lf 1728691))) (node (node (lf 50031738724379) (lf 116553870163979) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711688377) (lf 864791191529979958) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 1130494776270176282) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3482023) (lf 7305793440084505690132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597575) (lf 3547567) (lf 8560054952304818077732) (lf 1597575)) (node (lf 6644080675) (lf 128652189499498) (lf 6644080675) (lf 6644080675)) (node (lf 117661100425350) (lf 126451354222650) (lf 117661100425350) (lf 117661100425350)) (node (lf 131407143297191) (lf 5903588682303826657288) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11611119757) (lf 3441009) (lf 999917876880851032) (lf 11611119757)) (node (lf 1053936882281627786) (lf 8486511165991677591580) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 51132995625029) (lf 1053968763756265544) (lf 51132995625029) (lf 51132995625029)) (node (lf 7315693613) (lf 8560081958509419560968) (lf 7315693613) (lf 7315693613))) (node (node (lf 14295474325) (lf 136348502523944) (lf 14295474325) (lf 14295474325)) (node (lf 97318457409680) (lf 8043600165833586163756) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101272277) (lf 1130512367248523272) (lf 15101272277) (lf 15101272277)) (node (lf 16712130743) (lf 7231889365801174908940) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236557) (lf 9329049658) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362559535) (lf 8043744286519220420662) (lf 4362559535) (lf 4362559535)) (node (lf 141302345490649) (lf 1130500274231050272) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244303) (lf 7305649325995941199894) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 972878685722574886) (lf 4630683653)) (node (lf 55528357437477) (lf 8412490002516081475612) (lf 55528357437477) (lf 55528357437477)) (node (lf 12101532535098123534344) (lf 8412670166292385923136) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66527500755017) (lf 7969660047360073564168) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302667) (lf 3391869) (lf 8560262138778398425162) (lf 1302667)) (node (lf 90673421238059478307651596) (lf 954863182198259752) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 990909030104334484) (lf 8486529211176512684116) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 61030076833871) (lf 8781541966586139164680) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12282224791) (lf 1053936877918584843) (lf 12282224791) (lf 12282224791)) (node (lf 12349489316) (lf 7896071249239915102252) (lf 12349489316) (lf 12349489316)) (node (lf 122610245001371) (lf 138001058463756) (lf 122610245001371) (lf 122610245001371)) (node (lf 1121531562716496056) (lf 7453376395475658784780) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 121506840682637) (lf 1053947873035026443) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115221553312) (lf 8634103147273783115830) (lf 106115221553312) (lf 106115221553312)) (node (lf 15772459235) (lf 138001058676774) (lf 15772459235) (lf 15772459235)) (node (lf 3244315) (lf 8191246163922941165590) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1122439) (lf 3539291) (lf 828759099868315690) (lf 1122439)) (node (lf 88859811120682653817520134) (lf 954848888547131420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624713357) (lf 8412724209487914467392) (lf 13624713357) (lf 13624713357)) (node (lf 136355080093924) (lf 6272613635771236352008) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1187981) (lf 85771235573788) (lf 1187981) (lf 1187981)) (node (lf 1433647) (lf 981890277923356712) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 1035947768579670106) (lf 118211661586583) (lf 118211661586583)) (node (lf 1657386792527921200) (lf 8191020978444014092300) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 12416458901) (lf 981884783653765174) (lf 12416458901) (lf 12416458901)) (node (lf 101717107859607) (lf 963870381587251254) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810651) (lf 1130488178931875862) (lf 1810651) (lf 1810651)) (node (lf 974943) (lf 8191048004439824875540) (lf 974943) (lf 974943))) (node (node (lf 778271) (lf 136348770959432) (lf 778271) (lf 778271)) (node (lf 14161600707) (lf 105560632983610) (lf 14161600707) (lf 14161600707)) (node (lf 130307497435301) (lf 1130534359763107882) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211559) (lf 7969786158045244817434) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 882806692772347936) (lf 286739)) (node (lf 123708011454623) (lf 1053967664244621323) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 1035947767908483130) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 1130525565549002822) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1400971) (lf 3309929) (lf 8191327243009885143088) (lf 1400971)) (node (lf 1400875) (lf 85769423749148) (lf 1400875) (lf 1400875)) (node (lf 5704933395) (lf 1117009263874179144) (lf 5704933395) (lf 5704933395)) (node (lf 129207851638955) (lf 7969741112153366380552) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013756563) (lf 105562444922920) (lf 12013756563) (lf 12013756563)) (node (lf 35737416622121) (lf 123152819290152) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426865737) (lf 138004682154094) (lf 66526426865737) (lf 66526426865737)) (node (lf 958549) (lf 7305631306099873546252) (lf 958549) (lf 958549))) (node (node (lf 85232590831888008332066826) (lf 119852807700491) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094124059) (lf 981884780365283382) (lf 4094124059) (lf 4094124059)) (node (lf 1008928926708973726) (lf 138001058578458) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227913) (lf 8191246162823429537812) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3342661) (lf 8560081973902582349860) (lf 1335443)) (node (lf 11208532131) (lf 774704900767809564) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575395639430) (lf 954868679756546112) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8781695141208057757862) (lf 828739306377019400) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 385041) (lf 3359091) (lf 1071984267011932264) (lf 385041)) (node (lf 33538393350187) (lf 8634112140179386712092) (lf 33538393350187) (lf 33538393350187)) (node (lf 102762974726248130400632900) (lf 136347495825480) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1941733) (lf 999900281473581064) (lf 1941733) (lf 1941733))) (node (node (lf 10537312389) (lf 94561892663307) (lf 10537312389) (lf 10537312389)) (node (lf 3959873587) (lf 8633895976193365557292) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 1130531058946473992) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 8560054939110678544396) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069837) (lf 105562444988480) (lf 51129237069837) (lf 51129237069837)) (node (lf 532511) (lf 9150548930943806783542) (lf 532511) (lf 532511)) (node (lf 141302345490593) (lf 1130525562998865952) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178773) (lf 7969741119849947774998) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074084997) (lf 3473749) (lf 7305793449980110340134) (lf 11074084997)) (node (lf 15369281699) (lf 7084369465202851627036) (lf 15369281699) (lf 15369281699)) (node (lf 12175256455500754599946) (lf 9150539929242110165056) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129454227529) (lf 828744803935240200) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1433759) (lf 3506557) (lf 1433759) (lf 1433759)) (node (lf 97318390292621) (lf 100063074762792) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775720983) (lf 9150621005030519259220) (lf 52232775720983) (lf 52232775720983)) (node (lf 131407411994799) (lf 5534689831825006821388) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7896026205551422750854) (lf 1116987274916986924) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12349374612) (lf 8486367059599694495788) (lf 12349374612) (lf 12349374612)) (node (lf 9224371956933029609626) (lf 1130525561656688652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 893021) (lf 8781541968785162420236) (lf 893021) (lf 893021))) (node (node (lf 990878240020267148) (lf 1116998269764829248) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027619828400288) (lf 1035927977370370102) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504007363) (lf 1130522264866586662) (lf 15504007363) (lf 15504007363)) (node (lf 3391773) (lf 7305631313796454940698) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3342687) (lf 999900283755282474) (lf 1122313)) (node (lf 127005875298467) (lf 1026906483658801180) (lf 127005875298467) (lf 127005875298467)) (node (lf 1613965) (lf 8486529200181396406336) (lf 1613965) (lf 1613965)) (node (lf 16644907236) (lf 7305631303900850290696) (lf 16644907236) (lf 16644907236))) (node (node (lf 11879587985) (lf 85771235688476) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 1053947873035026472) (lf 7449485359) (lf 7449485359)) (node (lf 135804116066455) (lf 9150621011627589025888) (lf 135804116066455) (lf 135804116066455)) (node (lf 811059) (lf 7453160222693544607756) (lf 811059) (lf 811059))) (node (node (lf 12416458889) (lf 1035927979182309430) (lf 12416458889) (lf 12416458889)) (node (lf 828762948696850582) (lf 1035927976698921014) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101304989) (lf 1130496975025029142) (lf 15101304989) (lf 15101304989)) (node (lf 17249018049) (lf 828753600833699860) (lf 17249018049) (lf 17249018049))) (node (node (lf 10671579287) (lf 981902375571374166) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 119852807815226) (lf 1613893) (lf 1613893)) (node (lf 1062975421309026468) (lf 1130514568956166192) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3326247) (lf 1044936278955327514) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 7969876233336327274528) (lf 1106053)) (node (lf 123708011454621) (lf 1117018061242564708) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630151028807) (lf 1035951066443415610) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805324288199) (lf 1130525565817438282) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 24740957921293) (lf 3457387) (lf 999906881764573252) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 8412670146501176623132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 1117010363385823304) (lf 14295916739) (lf 14295916739)) (node (lf 9224435015574619766954) (lf 6494019600652427411464) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1243008891726479364) (lf 119856096297000) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 62126769446953) (lf 126451354222632) (lf 62126769446953) (lf 62126769446953)) (node (lf 12691900407449987481672) (lf 1130488177992351752) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 8121147447) (lf 8560027917512914272268) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407060603027) (lf 125353654517818) (lf 120407060603027) (lf 120407060603027)) (node (lf 11584825526706189451290) (lf 100063074910262) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1843297) (lf 1130522264061280282) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 8560262109091584475156) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3260743) (lf 7969885242734605287460) (lf 1089541)) (node (lf 11476983971) (lf 954848888546983964) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745223) (lf 1026926274868215872) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 7969624018563054534664) (lf 1908841) (lf 1908841))) (node (node (lf 385055) (lf 3408249) (lf 7969903274725300846660) (lf 385055)) (node (lf 59926403964965) (lf 94562832187432) (lf 59926403964965) (lf 59926403964965)) (node (lf 102762974726248130400518164) (lf 8265123246295321624660) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856929895) (lf 7453367386077380771848) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 47832446984211) (lf 864785695783780396) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466531) (lf 954857684640153644) (lf 1466531) (lf 1466531)) (node (lf 52232909840411) (lf 1130485979237498892) (lf 52232909840411) (lf 52232909840411)) (node (lf 1693419988130267224) (lf 7453277316283856453644) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 85837127663781805736280084) (lf 963875879145439243) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 8634058111277509328950) (lf 1581121) (lf 1581121)) (node (lf 15101272225) (lf 1130500274499485732) (lf 15101272225) (lf 15101272225)) (node (lf 3162391) (lf 891813891356016662) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 7453376409769309945894) (lf 11074183301)) (node (lf 15369281669) (lf 8043600157037493141532) (lf 15369281669) (lf 15369281669)) (node (lf 15772246211) (lf 8486466149786613104704) (lf 15772246211) (lf 15772246211)) (node (lf 57731139051561) (lf 7969669054559328321544) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 2214731789) (lf 3408255) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577765) (lf 117653516009512) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151126) (lf 9150593984532266614870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16040935598) (lf 6124985642184786214924) (lf 16040935598) (lf 16040935598))) (node (node (lf 14563860629) (lf 100064886734902) (lf 14563860629) (lf 14563860629)) (node (lf 30239992635415) (lf 94565516771372) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321755) (lf 1130491477332590612) (lf 6510321755) (lf 6510321755)) (node (lf 2105595) (lf 8191327223218675843084) (lf 2105595) (lf 2105595))) (node (node (lf 2214846487) (lf 116557561364552) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 105557948629050) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1130500274902138922) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 828753601236353050) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760605864921497911300) (lf 3490145) (lf 7969903260431649685546) (lf 79791760605864921497911300)) (node (lf 1035927981531652230) (lf 7822284264148849655836) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062970471896088716) (lf 8634112159970596012096) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 59930564976683) (lf 6272631650169745866760) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1543675923) (lf 1008892087766876188) (lf 1543675923) (lf 1543675923)) (node (lf 385063) (lf 117653516124200) (lf 385063) (lf 385063)) (node (lf 9076770979996205891734) (lf 9150639028225121796196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023651) (lf 6125012663782550487052) (lf 2023651) (lf 2023651))) (node (node (lf 828750302433935496) (lf 1116992772206690358) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1107986125593821334) (lf 864791188845625398) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826911) (lf 1130512368188047382) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 8191102047635353419796) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 1117010364392734806) (lf 1318945) (lf 1318945)) (node (lf 55530236715013) (lf 128649974579258) (lf 55530236715013) (lf 55530236715013)) (node (lf 61029942616103) (lf 1130534360165761072) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260715) (lf 8781650062872800903194) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 7231871362397781671968) (lf 155653)) (node (lf 87046201075363972919820304) (lf 1117012563684425818) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369543875) (lf 1026937269984591930) (lf 15369543875) (lf 15369543875)) (node (lf 61029808136231) (lf 138004682702958) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1138699) (lf 3424613) (lf 1044936280431722544) (lf 1138699)) (node (lf 26940786663433) (lf 8486367050803601473564) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 1116998268758130752) (lf 7449731143) (lf 7449731143)) (node (lf 13355938164705535475786) (lf 7969732104954111623176) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 10134659219) (lf 94567060045864) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 7516782632) (lf 16040468655) (lf 16040468655)) (node (lf 48934106603593) (lf 137997837049864) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056371) (lf 7453178237092054122508) (lf 2056371) (lf 2056371))) (node (node (lf 972878685320413320) (lf 105562444922938) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 136902151184567) (lf 8412580088802280210486) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376087639) (lf 1130534358420930582) (lf 6376087639) (lf 6376087639)) (node (lf 3285391) (lf 891813891221798932) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138823) (lf 3350935) (lf 8560262115688654241824) (lf 1138823)) (node (lf 2617548835) (lf 1117019159478976523) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 125351842578490) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 127008828350631) (lf 1130534363252768862) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9887652997285959254020) (lf 3342703) (lf 1044943977549987910) (lf 9887652997285959254020)) (node (lf 783720904639398026) (lf 8265123215508996046876) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569923) (lf 1117015860944044104) (lf 14698569923) (lf 14698569923)) (node (lf 7315742765) (lf 7453277314084833198088) (lf 7315742765) (lf 7315742765))) (node (node (lf 10537312403) (lf 9060614184) (lf 10537312403) (lf 10537312403)) (node (lf 106114751783085) (lf 7084369473998944649260) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101272279) (lf 1130500272620437512) (lf 15101272279) (lf 15101272279)) (node (lf 7986798647) (lf 8191102043237306908684) (lf 7986798647) (lf 7986798647))) (node (node (lf 981871590588432522) (lf 128649974464523) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362575901) (lf 8412670160794827784246) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401323098144) (lf 1130493677161185312) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3326221) (lf 7305631311597431685142) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 882806693175001126) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 774704902646890524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259970569) (lf 7896161332227578953792) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 828743704423596040) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187975) (lf 3187075) (lf 8191327255104513048646) (lf 1187975)) (node (lf 90671650296583557193433100) (lf 100059450884136) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 990910679573217476) (lf 8634085149367948017748) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 62129856897071) (lf 7969885227341442498568) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 84023517546408279781031942) (lf 1008900880973791243) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416606357) (lf 94565516656684) (lf 12416606357) (lf 12416606357)) (node (lf 12765561280206010400794) (lf 1130494775330652172) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1153058410315186392) (lf 1044936278015803404) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 88521223397517) (lf 1026926277485690944) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197695665) (lf 1008906379606097974) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181475939) (lf 1130534359360454692) (lf 7181475939) (lf 7181475939)) (node (lf 3326231) (lf 8191237156723686408214) (lf 3326231) (lf 3326231)))) (node (node (node (lf 188423) (lf 3440987) (lf 8191327237512327004198) (lf 188423)) (node (lf 30239724199971) (lf 819740901605031964) (lf 30239724199971) (lf 30239724199971)) (node (lf 1941707) (lf 8634058116775067467840) (lf 1941707) (lf 1941707)) (node (lf 108807456308923179341512744) (lf 7969687068957837836296) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731940489) (lf 117656804573195) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907596) (lf 105557948629032) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804250415303) (lf 8634103167064992415834) (lf 135804250415303) (lf 135804250415303)) (node (lf 1657386792662171752) (lf 7305577262904345001996) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14563860617) (lf 954863185889493046) (lf 14563860617) (lf 14563860617)) (node (lf 11437512780695877238806) (lf 864791188308705334) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241820701) (lf 1130514567077117972) (lf 6241820701) (lf 6241820701)) (node (lf 1941725) (lf 8191029990041315360788) (lf 1941725) (lf 1941725))) (node (node (lf 6375596059) (lf 128652189450312) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 1026926274868150330) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304034852) (lf 1130522265135022122) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178789) (lf 8191120065332397817882) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3211569) (lf 7231916398394055458848) (lf 155659)) (node (lf 123705863954589) (lf 1117015862219309152) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369543813) (lf 1053959967663112250) (lf 15369543813) (lf 15369543813)) (node (lf 108203214755541699262988326) (lf 1130534361507938372) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 614411) (lf 3359079) (lf 8191246178216592326704) (lf 614411)) (node (lf 57727649128485) (lf 981870486714122268) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728595) (lf 1026937269984591944) (lf 1728595) (lf 1728595)) (node (lf 131407411962059) (lf 7231871349203642138632) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10403111059) (lf 3892641803) (lf 10403111059) (lf 10403111059)) (node (lf 1071953480082866342) (lf 981902372551442472) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 66526426882121) (lf 138000521404464) (lf 66526426882121) (lf 66526426882121)) (node (lf 1126035161941164210) (lf 8781343810401557757964) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 50031738740763) (lf 116557561364538) (lf 50031738740763) (lf 50031738740763)) (node (lf 2039993) (lf 9150449851752004452406) (lf 2039993) (lf 2039993)) (node (lf 123710025195735) (lf 765696606900404250) (lf 123710025195735) (lf 123710025195735)) (node (lf 3514795) (lf 7969876226739257507860) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3178821) (lf 828759099465662500) (lf 1204363)) (node (lf 2886000675) (lf 1117021359777448042) (lf 2886000675) (lf 2886000675)) (node (lf 126457193447558) (lf 1117019159478976570) (lf 126457193447558) (lf 126457193447558)) (node (lf 135805189808295) (lf 6124949611188743929864) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6346382602072256233604) (lf 3457393) (lf 1044953873154637912) (lf 6346382602072256233604)) (node (lf 1053937981793255562) (lf 8634085118581622439964) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51133264076869) (lf 126451354222664) (lf 51133264076869) (lf 51133264076869)) (node (lf 15906726117) (lf 882806691161735176) (lf 15906726117) (lf 15906726117))) (node (node (lf 1220741) (lf 136348770959400) (lf 1220741) (lf 1220741)) (node (lf 105564995960976) (lf 8264961094718503436332) (lf 105564995960976) (lf 105564995960976)) (node (lf 16711885013) (lf 1130514566271811592) (lf 16711885013) (lf 16711885013)) (node (lf 16577781975) (lf 7453250294686092181516) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537319477275) (lf 136347495383051) (lf 33537319477275) (lf 33537319477275)) (node (lf 532539) (lf 8265105215404137693238) (lf 532539) (lf 532539)) (node (lf 123710025179297) (lf 1130511269347491872) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260687) (lf 7969732112650693017622) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 999900283486847014) (lf 4630814725)) (node (lf 10773096719422698307588) (lf 8486276978811053899804) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663051) (lf 8486457142587358347328) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 8191020976244990836744) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1433739) (lf 3416479) (lf 1433739) (lf 1433739)) (node (lf 90673421238057828838834188) (lf 981884780365135912) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990910679573102740) (lf 1026937270790029396) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7449960527) (lf 7969903241739952013320) (lf 7449960527) (lf 7449960527))) (node (node (lf 14429708439) (lf 1053936880133685292) (lf 14429708439) (lf 14429708439)) (node (lf 12349489300) (lf 8043645201829859950636) (lf 12349489300) (lf 12349489300)) (node (lf 120410684874907) (lf 1130512367516958732) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058409375531192) (lf 7969885229540465754124) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 720662262378037388) (lf 1053947875249963072) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140750441873584) (lf 1026920778115612726) (lf 140750441873584) (lf 140750441873584)) (node (lf 15369789635) (lf 1130511269750145062) (lf 15369789635) (lf 15369789635)) (node (lf 3277083) (lf 8191327228716233981974) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1237127) (lf 3211615) (lf 8560081977201117233194) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 963856087936090140) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15906463885) (lf 8634085138372831739968) (lf 15906463885) (lf 15906463885)) (node (lf 15638249700) (lf 6493974564656153624584) (lf 15638249700) (lf 15638249700))) (node (node (lf 10805715081) (lf 864776894657298439) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 1008911876090232872) (lf 3288719403) (lf 3288719403)) (node (lf 135804653068487) (lf 9150621008329054142554) (lf 135804653068487) (lf 135804653068487)) (node (lf 974947) (lf 8559955859918876213260) (lf 974947) (lf 974947))) (node (node (lf 12416360585) (lf 1008906381418037302) (lf 12416360585) (lf 12416360585)) (node (lf 135802102669479) (lf 981884780365168694) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 1130491477466808342) (lf 14832853149) (lf 14832853149)) (node (lf 909407) (lf 8781343814799604269076) (lf 909407) (lf 909407))) (node (node (lf 10805829787) (lf 963886877550231636) (lf 10805829787) (lf 10805829787)) (node (lf 15235342531) (lf 1116998268757737530) (lf 15235342531) (lf 15235342531)) (node (lf 1062977070778040516) (lf 138001058758704) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3227943) (lf 909828290133966874) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 891813892027105312) (lf 548883)) (node (lf 10805813393) (lf 1053967666459263076) (lf 10805813393) (lf 10805813393)) (node (lf 47833655337027) (lf 1053962166686400570) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726957799) (lf 1130531063107223622) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1663115) (lf 3359083) (lf 8560262124484747264048) (lf 1663115)) (node (lf 58827026571307) (lf 1116978477548503068) (lf 58827026571307) (lf 58827026571307)) (node (lf 6107619411) (lf 981902372551442504) (lf 6107619411) (lf 6107619411)) (node (lf 9224444023324234498250) (lf 8191102041038283653128) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14161240211) (lf 9328721960) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 1035953265466703912) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769417) (lf 1130480481410842632) (lf 66526963769417) (lf 66526963769417)) (node (lf 991351) (lf 7969714092754625363980) (lf 991351) (lf 991351))) (node (node (lf 85232590957989897477251082) (lf 119856096297018) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3959840811) (lf 1008906378532159542) (lf 3959840811) (lf 3959840811)) (node (lf 123160269373598) (lf 1130511268944838682) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260681) (lf 8560181044298291658772) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3162439) (lf 891813892295540772) (lf 1597587)) (node (lf 11476967587) (lf 819740897712603164) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 963875879145504832) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076843046387410583718) (lf 7231754255613330292744) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 647185) (lf 3391859) (lf 7969885260326791331908) (lf 647185)) (node (lf 26941055131661) (lf 9150620974244193681436) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632852) (lf 8265105231896812109908) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15906676909) (lf 1044936277747367944) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295474325) (lf 94567328596012) (lf 14295474325) (lf 14295474325)) (node (lf 3959840803) (lf 819749697698054188) (lf 3959840803) (lf 3959840803)) (node (lf 52233044189259) (lf 1130534357481406472) (lf 52233044189259) (lf 52233044189259)) (node (lf 13872496543863466164312) (lf 8781415867995595816972) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18143888187405) (lf 954868679756480519) (lf 18143888187405) (lf 18143888187405)) (node (lf 3959873583) (lf 8265123229802647207990) (lf 3959873583) (lf 3959873583)) (node (lf 15101305049) (lf 1130534359092019232) (lf 15101305049) (lf 15101305049)) (node (lf 3195157) (lf 7305703369191469744150) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221568645) (lf 3490133) (lf 7969876236634862157862) (lf 13221568645)) (node (lf 11611185285) (lf 819740898920677404) (lf 11611185285) (lf 11611185285)) (node (lf 12175328513094792527882) (lf 8043744292016778559552) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129454227497) (lf 7231799291609604079624) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 783713206245867654) (lf 3539325) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 95119232770189) (lf 1116992771199516712) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 1053958868554301524) (lf 48934106488855) (lf 48934106488855)) (node (lf 16040935654) (lf 5682263784414951669772) (lf 16040935654) (lf 16040935654))) (node (node (lf 10805764245) (lf 100059450884103) (lf 10805764245) (lf 10805764245)) (node (lf 1499191) (lf 8633941012189639344172) (lf 1499191) (lf 1499191)) (node (lf 9224362949183415074970) (lf 1130534357749841932) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 892989) (lf 7969903243938975268876) (lf 892989) (lf 892989))) (node (node (lf 990879889489035404) (lf 1116998268757737483) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1597507) (lf 9150620988537844842550) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 1130525563401519142) (lf 15504007331) (lf 15504007331)) (node (lf 3440925) (lf 7969714100451206758426) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926016521) (lf 3375457) (lf 1044936280029069354) (lf 40134926016521)) (node (lf 819750800901554310) (lf 1053928081825677340) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1810573) (lf 8634103152771341254720) (lf 1810573) (lf 1810573)) (node (lf 1925227) (lf 7453205256490795139080) (lf 1925227) (lf 1925227))) (node (node (lf 1319057) (lf 954848891969896476) (lf 1319057) (lf 1319057)) (node (lf 3154468903) (lf 105560632983592) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571270) (lf 8634112179761805312100) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 679987) (lf 7969669056758351577100) (lf 679987) (lf 679987))) (node (node (lf 14563942537) (lf 1053942377691824182) (lf 14563942537) (lf 14563942537)) (node (lf 1107986675685277862) (lf 1053942375476838454) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1810645) (lf 1130500273559961622) (lf 1810645) (lf 1810645)) (node (lf 17248821441) (lf 7231871355800711905300) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966579355) (lf 1008923973335646294) (lf 14966579355) (lf 14966579355)) (node (lf 46734143692867) (lf 123151745351738) (lf 46734143692867) (lf 46734143692867)) (node (lf 1062977070777794724) (lf 1130522265537675312) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3162411) (lf 1071957876719599642) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3162431) (lf 8191237162221244547104) (lf 1138821)) (node (lf 15100813457) (lf 1053968763756265483) (lf 15100813457) (lf 15100813457)) (node (lf 56630687899719) (lf 1053965465221333050) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805324288167) (lf 1130534361910591562) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 24740957888517) (lf 3506539) (lf 1044942878038360132) (lf 24740957888517)) (node (lf 90068884532267570048622602) (lf 8486457122796149047324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916691) (lf 1008926169741606984) (lf 14295916691) (lf 14295916691)) (node (lf 9224444022773874507946) (lf 7305676339897124077576) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10182981046450943836164) (lf 125353654517800) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 91880723694654925561987088) (lf 1117019159478976552) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709622509781) (lf 1130491476527284232) (lf 123709622509781) (lf 123709622509781)) (node (lf 974951) (lf 828753600296828940) (lf 974951) (lf 974951))) (node (node (lf 711654513434574986) (lf 126450682773515) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362575931) (lf 1116992771199664182) (lf 4362575931) (lf 4362575931)) (node (lf 53332690018337) (lf 999883787524096026) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195149) (lf 8560289130689348747284) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3293511) (lf 8191327236412815376420) (lf 872488965)) (node (lf 12013854883) (lf 1008892084880736284) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 1035933474257174592) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454243941) (lf 8190984947447971807240) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647199) (lf 3424633) (lf 8191327254005001420868) (lf 647199)) (node (lf 33538124898317) (lf 981879282806915112) (lf 33538124898317) (lf 33538124898317)) (node (lf 119311307530437) (lf 8486484175180238897236) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584211051) (lf 7969876220142187741192) (lf 7584211051) (lf 7584211051))) (node (node (lf 10256632915856606773254) (lf 94567328710700) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466515) (lf 981879282807029804) (lf 1466515) (lf 1466515)) (node (lf 50033349713947) (lf 1130488178260787212) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956299961) (lf 8560081960708442816524) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 85837127663781805736280076) (lf 981890277923356683) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575921) (lf 981884781841825846) (lf 4362575921) (lf 4362575921)) (node (lf 17248821409) (lf 138001058660388) (lf 17248821409) (lf 17248821409)) (node (lf 3211543) (lf 972878684648833046) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221666949) (lf 3178841) (lf 7969885243834116915238) (lf 13221666949)) (node (lf 1026915284114751620) (lf 8264961085922410414108) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772377291) (lf 963875880890449984) (lf 15772377291) (lf 15772377291)) (node (lf 66528037642313) (lf 8191029983444245594120) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3288473613) (lf 3441023) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577741) (lf 119852807700520) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511405016791359471638) (lf 9150621006130030886998) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16040902830) (lf 6272559594774731063308) (lf 16040902830) (lf 16040902830))) (node (node (lf 10805764233) (lf 864791188308672523) (lf 10805764233) (lf 10805764233)) (node (lf 3691307031) (lf 1116987273641525292) (lf 3691307031) (lf 3691307031)) (node (lf 6241869909) (lf 1130494775867523092) (lf 6241869909) (lf 6241869909)) (node (lf 2056429) (lf 8781650055176219508748) (lf 2056429) (lf 2056429))) (node (node (lf 270367) (lf 117656804573256) (lf 270367) (lf 270367)) (node (lf 5570617411) (lf 954868679756480570) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 138001058709546) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178785) (lf 8191102050933888303130) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 891813893100847152) (lf 9740205152082650513412)) (node (lf 8486322024707295297670) (lf 7896071240443822080028) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 1035933474928508992) (lf 5302214727) (lf 5302214727)) (node (lf 61030076801099) (lf 6493992579054663139336) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1812111379) (lf 1035913683047514123) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 123151745351720) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061472918) (lf 1117018059967430756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023635) (lf 6272586616372495335436) (lf 2023635) (lf 2023635))) (node (node (lf 972865490509791368) (lf 1116992771199516683) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953526455) (lf 7822284278442500816950) (lf 12953526455) (lf 12953526455)) (node (lf 53332690034775) (lf 1130514567211335702) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195139) (lf 7969759133148945661972) (lf 3195139) (lf 3195139))) (node (node (lf 35736342732817) (lf 1035947770123173978) (lf 35736342732817) (lf 35736342732817)) (node (lf 11953868501719538221060) (lf 7516782650) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 57731273252903) (lf 107764488511556) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309867) (lf 6125057710773940551712) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3506477) (lf 7305658338692754096160) (lf 286725)) (node (lf 10625756967207516225552) (lf 1035951066443415563) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377182403) (lf 116555749425210) (lf 125908377182403) (lf 125908377182403)) (node (lf 65427854647335) (lf 1130512371275055172) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 106507) (lf 3457381) (lf 7305793455477668479024) (lf 106507)) (node (lf 57727649128487) (lf 8633941003393546321948) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449862223) (lf 963886874261880904) (lf 7449862223) (lf 7449862223)) (node (lf 13355938164705535475754) (lf 6272640657369000624136) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 10403094675) (lf 94560953106443) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 136347495497768) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882133) (lf 137999045009434) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859795) (lf 7969687071156861091852) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 9060286522) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 8486367065097252634678) (lf 16711622839) (lf 16711622839)) (node (lf 6376087631) (lf 1130491477735243802) (lf 6376087631) (lf 6376087631)) (node (lf 3293443) (lf 972878684514615316) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204359) (lf 3506497) (lf 828753601907441700) (lf 1204359)) (node (lf 2885984291) (lf 1117019160754192486) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 1117018059967332410) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 1130534363923857512) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293049477) (lf 3375473) (lf 999910180299456586) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 9150566931048665137180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569875) (lf 125351842578504) (lf 14698569875) (lf 14698569875)) (node (lf 7584194661) (lf 7969786148149640167432) (lf 7584194661) (lf 7584194661))) (node (node (lf 14295408787) (lf 7516520459) (lf 14295408787) (lf 14295408787)) (node (lf 864788446912544912) (lf 819749695013699628) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885015) (lf 138001058430984) (lf 16711885015) (lf 16711885015)) (node (lf 16712130791) (lf 8560036924712169029644) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 128652189450298) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 954863184077553718) (lf 4094009373) (lf 4094009373)) (node (lf 15101321437) (lf 1130494776672829472) (lf 15101321437) (lf 15101321437)) (node (lf 3162383) (lf 7969714098252183502870) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 891813892429758502) (lf 2483134469)) (node (lf 1351717) (lf 7822194192156302082076) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 8043735284817523802176) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243913) (lf 7231790284410349322248) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1302673) (lf 3219847) (lf 8560262136579375169606) (lf 1302673)) (node (lf 90673421238059478307651620) (lf 864791188308672552) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 990910679573217428) (lf 1008922872280514644) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7584211023) (lf 8191246156226359771144) (lf 7584211023) (lf 7584211023))) (node (node (lf 12282159251) (lf 1026915279751708683) (lf 12282159251) (lf 12282159251)) (node (lf 12013838485) (lf 864785691287486508) (lf 12013838485) (lf 12013838485)) (node (lf 12765570287405265141786) (lf 1130496974353940492) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1153058410315186360) (lf 7305793435686459179020) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 86322065875085) (lf 1035933474257109003) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197695649) (lf 9150593966940080570422) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181492323) (lf 1130496976098770982) (lf 7181492323) (lf 7181492323)) (node (lf 3162395) (lf 7453376400973216923670) (lf 3162395) (lf 3162395)))) (node (node (node (lf 319495) (lf 3473755) (lf 8560262118987189125158) (lf 319495)) (node (lf 88858040197222780681601030) (lf 864776894657544220) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663117) (lf 981890279399964736) (lf 1663117) (lf 1663117)) (node (lf 136904835916005) (lf 6051252706886319079432) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10805715085) (lf 819740903416971292) (lf 10805715085) (lf 10805715085)) (node (lf 1062944631225090188) (lf 954868679756480552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441649815) (lf 9150612001129799385178) (lf 119311441649815) (lf 119311441649815)) (node (lf 13577312605488510992432) (lf 7453151215494289850380) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14564139159) (lf 963870384875814966) (lf 14564139159) (lf 14564139159)) (node (lf 101717107957927) (lf 100060390441014) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 1130525562193559572) (lf 15101305051) (lf 15101305051)) (node (lf 140754267504860) (lf 828747003763834900) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 253975) (lf 9329049672) (lf 253975) (lf 253975)) (node (lf 15235326147) (lf 1035933474257109050) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425509) (lf 1130525563669954602) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195173) (lf 8781415875692177211418) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286731) (lf 3244337) (lf 7305703374689027883040) (lf 286731)) (node (lf 12953329823) (lf 1035953265466703883) (lf 12953329823) (lf 12953329823)) (node (lf 125908377182341) (lf 1008926169741606970) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777123) (lf 1130514570432561222) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1155211) (lf 3424615) (lf 8560181059691454447664) (lf 1155211)) (node (lf 57727112224777) (lf 1008892084880998428) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839167571) (lf 1053958868151468104) (lf 5839167571) (lf 5839167571)) (node (lf 131407411962027) (lf 7305658325498614562824) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013723795) (lf 9328607272) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 1008926169741606952) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 138002266234954) (lf 53332287332425) (lf 53332287332425)) (node (lf 991349) (lf 6125039685380314759180) (lf 991349) (lf 991349))) (node (node (lf 50031738707987) (lf 117653516009483) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711688377) (lf 954863182198407222) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162911) (lf 1130496975293464602) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178761) (lf 8191237155624174780436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3195205) (lf 7231916400593078714404) (lf 1335435)) (node (lf 3422871587) (lf 136348502524016) (lf 3422871587) (lf 3422871587)) (node (lf 1035945575395639430) (lf 128650377510970) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266394310) (lf 6272523563778688778248) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 139275) (lf 3482023) (lf 1044957171689521246) (lf 139275)) (node (lf 1417261) (lf 1008892085954936860) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 1117019159478976584) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941739) (lf 891813890416492552) (lf 1941739) (lf 1941739))) (node (node (lf 14295408773) (lf 819749693805658123) (lf 14295408773) (lf 14295408773)) (node (lf 105564995944592) (lf 8412535047308448284716) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711950553) (lf 1130522262853320712) (lf 16711950553) (lf 16711950553)) (node (lf 16577781943) (lf 7969759128750899150860) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 136348770959418) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362526767) (lf 8412679167994082541622) (lf 4362526767) (lf 4362526767)) (node (lf 17248821471) (lf 1130512368859136032) (lf 17248821471) (lf 17248821471)) (node (lf 3293455) (lf 828753600967917590) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 1044936279760633894) (lf 9463472261)) (node (lf 11611185315) (lf 774704905331245084) (lf 11611185315) (lf 11611185315)) (node (lf 58829979639883) (lf 8634031095177303195712) (lf 58829979639883) (lf 58829979639883)) (node (lf 57731273269289) (lf 8559955857719852957704) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1302663) (lf 3441021) (lf 1302663) (lf 1302663)) (node (lf 90673421238059478307602444) (lf 1008906378532012072) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1761367) (lf 8634112170965712289876) (lf 1761367) (lf 1761367)) (node (lf 7449927759) (lf 8191327221019652587528) (lf 7449927759) (lf 7449927759))) (node (node (lf 14429905047) (lf 94565516541963) (lf 14429905047) (lf 14429905047)) (node (lf 101167016476820) (lf 8265006130714777223212) (lf 101167016476820) (lf 101167016476820)) (node (lf 9224371956933029675210) (lf 1130514566540247052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056427) (lf 8191246158425383026700) (lf 2056427) (lf 2056427))) (node (node (lf 990879889489084564) (lf 105560632983563) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 140750441873568) (lf 9150611981338590085174) (lf 140750441873568) (lf 140750441873568)) (node (lf 15369789603) (lf 1130512369261789222) (lf 15369789603) (lf 15369789603)) (node (lf 3293467) (lf 8560262110191096102934) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1368199) (lf 3277151) (lf 891813892698193962) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 981870486714007580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1810629) (lf 1008911877164236864) (lf 1810629) (lf 1810629)) (node (lf 136355080093924) (lf 828750301493461000) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11879456905) (lf 864776894657298443) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 1026926274868150312) (lf 3288719399) (lf 3288719399)) (node (lf 122609976533143) (lf 1053962167089184858) (lf 122609976533143) (lf 122609976533143)) (node (lf 974931) (lf 8781316788803793485836) (lf 974931) (lf 974931))) (node (node (lf 14563844233) (lf 1026920779927552054) (lf 14563844233) (lf 14563844233)) (node (lf 135802102669463) (lf 1008906378532044854) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305045) (lf 1130493676490096662) (lf 15101305045) (lf 15101305045)) (node (lf 210014640652382) (lf 8191075026037589147668) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10805829783) (lf 1035944469373550603) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 116553870278714) (lf 14161633475) (lf 14161633475)) (node (lf 1062977070778040484) (lf 1130511270421233712) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3260711) (lf 972878684917268506) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548899) (lf 3359035) (lf 1044936279357980704) (lf 548899)) (node (lf 12953329821) (lf 125351842578443) (lf 12953329821) (lf 12953329821)) (node (lf 56629748359235) (lf 119854284357690) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407277777095) (lf 1130534361642156102) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155085) (lf 3391851) (lf 891820490707484740) (lf 1155085)) (node (lf 58827831877675) (lf 8043735265026314502172) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430150867) (lf 1008923970718318664) (lf 14430150867) (lf 14430150867)) (node (lf 9224444023324234498218) (lf 8560036922513145774088) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 7748434236364146507923) (lf 116553870016523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672361) (lf 125351842578472) (lf 62125695672361) (lf 62125695672361)) (node (lf 12691792317210438565960) (lf 1130484879457419272) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 8121147495) (lf 6125057699778824273932) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590957989897410068490) (lf 123154631229498) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3959840795) (lf 1026920777310076982) (lf 3959840795) (lf 3959840795)) (node (lf 123160269340830) (lf 1130512368456482842) (lf 123160269340830) (lf 123160269340830)) (node (lf 3293449) (lf 8191264177221939052564) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3211591) (lf 1044936279626416164) (lf 1597603)) (node (lf 12013838499) (lf 85765799608348) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 981890277923422272) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 7305541231908302716936) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 385035) (lf 3252619) (lf 8191246189211708604484) (lf 385035)) (node (lf 33538124898341) (lf 94561892663336) (lf 33538124898341) (lf 33538124898341)) (node (lf 102762974708232082422267924) (lf 8634040113371674230868) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1941677) (lf 1071957875511640072) (lf 1941677) (lf 1941677))) (node (node (lf 14295408773) (lf 864785690750451719) (lf 14295408773) (lf 14295408773)) (node (lf 3959840787) (lf 864785690750566444) (lf 3959840787) (lf 3959840787)) (node (lf 51133398212635) (lf 666609718516678668) (lf 51133398212635) (lf 51133398212635)) (node (lf 1693419988264583272) (lf 828759097855049740) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 33537319477269) (lf 954868679756480523) (lf 33537319477269) (lf 33537319477269)) (node (lf 483383) (lf 8412697182392592056374) (lf 483383) (lf 483383)) (node (lf 15101304993) (lf 1130494776941264932) (lf 15101304993) (lf 15101304993)) (node (lf 3227925) (lf 7969786155846221561878) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 8191237165519779430438) (lf 10000375941)) (node (lf 15369347237) (lf 7822239228152575868956) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385788735498) (lf 8265105220901695832128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500738633) (lf 7305586267904576503816) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 130303739125925) (lf 105557411708968) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232641372183) (lf 8412697199984778100822) (lf 52232641372183) (lf 52232641372183)) (node (lf 131407344877742) (lf 5903624713299868942348) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659209) (lf 100064618299446) (lf 10134659209) (lf 10134659209)) (node (lf 3691405351) (lf 864785693971841068) (lf 3691405351) (lf 3691405351)) (node (lf 9224371956382669815962) (lf 1130485979774369812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 761917) (lf 8191264172823892541452) (lf 761917) (lf 761917))) (node (node (lf 1302559) (lf 1116998270033264704) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 1053942375879884854) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 1130531060959739942) (lf 15772442819) (lf 15772442819)) (node (lf 3473693) (lf 8781370839695903424538) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740061023700435124228) (lf 3408225) (lf 1071957877793341482) (lf 9740061023700435124228)) (node (lf 1035923583015338118) (lf 85769423634460) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1941645) (lf 1026926275673751616) (lf 1941645) (lf 1941645)) (node (lf 61030211084363) (lf 7969714090555602108424) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1450129) (lf 954848892238331932) (lf 1450129) (lf 1450129)) (node (lf 385067) (lf 1116998268757737512) (lf 385067) (lf 385067)) (node (lf 8191327264458147414166) (lf 1035953266137808996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13651122103079349665842) (lf 8781325796003048243212) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14564139169) (lf 100063074762763) (lf 14564139169) (lf 14564139169)) (node (lf 1107986675685277846) (lf 100063074795574) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14832803997) (lf 138001058545686) (lf 14832803997) (lf 14832803997)) (node (lf 141303889002688) (lf 7305658332095684329492) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14966579351) (lf 1035945568885194763) (lf 14966579351) (lf 14966579351)) (node (lf 55530236715075) (lf 125351037042746) (lf 55530236715075) (lf 55530236715075)) (node (lf 1892455) (lf 1130525564072607792) (lf 1892455) (lf 1892455)) (node (lf 3195179) (lf 8191246166121964421146) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3244351) (lf 8560172043696106668064) (lf 1204357)) (node (lf 15101075617) (lf 1053968765970890854) (lf 15101075617) (lf 15101075617)) (node (lf 56630687883331) (lf 123152819290170) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608413863) (lf 1130525566756962392) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 80999653353768227677749252) (lf 3539307) (lf 909835988728627270) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 8634031075386093895708) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698602707) (lf 1026940568519524424) (lf 14698602707) (lf 14698602707)) (node (lf 1941613) (lf 828759097586614280) (lf 1941613) (lf 1941613))) (node (node (lf 1243039678052057092) (lf 126450682626059) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 91882494582086001678942224) (lf 128650377510952) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136903762043093) (lf 1130493675550572552) (lf 136903762043093) (lf 136903762043093)) (node (lf 974935) (lf 7231871351402665394188) (lf 974935) (lf 974935))) (node (node (lf 8043492070650799079562) (lf 126453166161978) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094124077) (lf 7896161326730020814902) (lf 4094124077) (lf 4094124077)) (node (lf 53332555800609) (lf 1130525562596212762) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244301) (lf 8781695095570539806740) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 828755801064947750) (lf 1409359877)) (node (lf 15235080355) (lf 6715389547731715719196) (lf 15235080355) (lf 15235080355)) (node (lf 57729259986953) (lf 1053947873035092032) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755045) (lf 5534689829625983565832) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647215) (lf 3449251) (lf 8560262135479863541828) (lf 647215)) (node (lf 33538393350181) (lf 1026915279751708712) (lf 33538393350181) (lf 33538393350181)) (node (lf 117112149942421) (lf 9150566961834990714964) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856929871) (lf 8191237149027105013768) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10256777031044682629126) (lf 954857684640038923) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388643) (lf 1008900880973905964) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287955625001034) (lf 1130491476795719692) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 141303956185305) (lf 891813890684928012) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85837127663780156267462668) (lf 981890281211904064) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362477601) (lf 9150566945342316298294) (lf 4362477601) (lf 4362477601)) (node (lf 9445746397716005191840) (lf 1130512369127571492) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227927) (lf 1044936278686892054) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221798021) (lf 3277145) (lf 8191246172719034187814) (lf 13221798021)) (node (lf 1368103) (lf 8412535038512355262492) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 8265123235300205346880) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528037642281) (lf 8559964864919107715080) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2214731785) (lf 3506559) (lf 2214731785) (lf 2214731785)) (node (lf 130303739076749) (lf 123151745237032) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441748167) (lf 8412724223781565628506) (lf 119311441748167) (lf 119311441748167)) (node (lf 131407344877742) (lf 6493920523659648335884) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12416458903) (lf 864791193341919286) (lf 12416458903) (lf 12416458903)) (node (lf 7986405415) (lf 8265096202707324796972) (lf 7986405415) (lf 7986405415)) (node (lf 6241869853) (lf 1130496974890811412) (lf 6241869853) (lf 6241869853)) (node (lf 2056413) (lf 7231799298206673846292) (lf 2056413) (lf 2056413))) (node (node (lf 6375612447) (lf 123154362794056) (lf 6375612447) (lf 6375612447)) (node (lf 6644359235) (lf 963875879145439290) (lf 6644359235) (lf 6644359235)) (node (lf 107598678076773038304280644) (lf 1130511270018580522) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211553) (lf 828755800259641370) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9740205152083120300038) (lf 3539297) (lf 909828291610361904) (lf 9740205152083120300038)) (node (lf 26940786663461) (lf 8043645193033766928412) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989323) (lf 9150620994035402981440) (lf 6375989323) (lf 6375989323)) (node (lf 61030076801067) (lf 828752500516749320) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1812127763) (lf 85769423388683) (lf 1812127763) (lf 1812127763)) (node (lf 909359) (lf 125351037042728) (lf 909359) (lf 909359)) (node (lf 9076798001593970114710) (lf 9150639029324633423974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 6493947545257412608012) (lf 2023603) (lf 2023603))) (node (node (lf 972878685320429716) (lf 1116992772475125814) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1515703) (lf 7896071254737473241142) (lf 1515703) (lf 1515703)) (node (lf 6510338139) (lf 1130522263792844822) (lf 6510338139) (lf 6510338139)) (node (lf 3227907) (lf 7231916391796985692180) (lf 3227907) (lf 3227907))) (node (node (lf 53330676293661) (lf 1035947767908483083) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953940559313576148996) (lf 136347495497786) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029808365607) (lf 138002266783818) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375405) (lf 6493992592248802672672) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 548869) (lf 3522861) (lf 8560036935707285307424) (lf 548869)) (node (lf 10805829789) (lf 123152819290123) (lf 10805829789) (lf 10805829789)) (node (lf 15369674949) (lf 981902372551442490) (lf 15369674949) (lf 15369674949)) (node (lf 108203214782563847118798918) (lf 1130522266879852612) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 221195) (lf 3506533) (lf 7969876242132420296752) (lf 221195)) (node (lf 57727112241161) (lf 864776897878818844) (lf 57727112241161) (lf 57727112241161)) (node (lf 1843345) (lf 981901273039798344) (lf 1843345) (lf 1843345)) (node (lf 13355938164705535279146) (lf 6494001586253917896712) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 12013707411) (lf 100059182333963) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 1008922871206674472) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348809) (lf 137999447662624) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859763) (lf 8191048000041778364428) (lf 1859763) (lf 1859763))) (node (node (lf 50029725442067) (lf 9328721978) (lf 50029725442067) (lf 50029725442067)) (node (lf 1581241) (lf 8633941017687197483062) (lf 1581241) (lf 1581241)) (node (lf 6376054863) (lf 1130493676758532122) (lf 6376054863) (lf 6376054863)) (node (lf 3318163) (lf 1044936278552674324) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 3522881) (lf 7969741127546529169444) (lf 1335431)) (node (lf 3422855203) (lf 128650377510923) (lf 3422855203) (lf 3422855203)) (node (lf 98531217821735768159698950) (lf 1053968763756265530) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 5460866824533992112136) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10537246853) (lf 3408241) (lf 1044946176573243466) (lf 10537246853)) (node (lf 1053937981860438154) (lf 8412724189696705167388) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1744981) (lf 1117018059967332424) (lf 1744981) (lf 1744981)) (node (lf 7584194605) (lf 8191147077034557440008) (lf 7584194605) (lf 7584194605))) (node (node (lf 1286293) (lf 9329049640) (lf 1286293) (lf 1286293)) (node (lf 105564995961004) (lf 7822239236948668891180) (lf 105564995961004) (lf 105564995961004)) (node (lf 136904298930389) (lf 1130511267736879112) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712130775) (lf 828755799320117260) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888236565) (lf 7516667915) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362559543) (lf 9150539923744552026166) (lf 4362559543) (lf 4362559543)) (node (lf 15101321433) (lf 1130496975696117792) (lf 15101321433) (lf 15101321433)) (node (lf 3211535) (lf 8560009908611962896406) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 909828290939273254) (lf 4630618117)) (node (lf 55528088969251) (lf 8264916049926136627228) (lf 55528088969251) (lf 55528088969251)) (node (lf 12101532535098123534404) (lf 8265096213702441074752) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129454243881) (lf 7305577260705321746440) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1433745) (lf 3375485) (lf 8191327257303536304202) (lf 1433745)) (node (lf 90673421184014633310388236) (lf 100060390408232) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 972894631594852500) (lf 9150593983432754987092) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7449960551) (lf 8560181037701221892104) (lf 7449960551) (lf 7449960551))) (node (node (lf 14429642899) (lf 1035922479140667403) (lf 14429642899) (lf 14429642899)) (node (lf 12416491669) (lf 7822284272944942678060) (lf 12416491669) (lf 12416491669)) (node (lf 122610245066955) (lf 1130500272888872972) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153058410315055288) (lf 7969876222341210996748) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 88521223348365) (lf 1035933476740448320) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197630113) (lf 8486529194683838267446) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504023779) (lf 1130500274633703462) (lf 15504023779) (lf 15504023779)) (node (lf 3195163) (lf 7969885235038023893014) (lf 3195163) (lf 3195163)))) (node (node (node (lf 581639) (lf 3490139) (lf 8560289140584953397286) (lf 581639)) (node (lf 88859811084653856798556166) (lf 85766739279900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906463941) (lf 9150566950839874437184) (lf 15906463941) (lf 15906463941)) (node (lf 136355080093924) (lf 6125039683181291503624) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11879456909) (lf 85765799510027) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693858444) (lf 963875879145439272) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609976631495) (lf 8634112174264247173210) (lf 122609976631495) (lf 122609976631495)) (node (lf 1657386792662138928) (lf 7969660049559096819724) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10805747849) (lf 963870385144250422) (lf 10805747849) (lf 10805747849)) (node (lf 101717107957911) (lf 954863182198292534) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853205) (lf 1130534358286712852) (lf 14832853205) (lf 14832853205)) (node (lf 974959) (lf 7969687075554907602964) (lf 974959) (lf 974959))) (node (node (lf 6375596055) (lf 136348502523976) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 1053947873035026490) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 1130531061228175402) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162407) (lf 828759098794573850) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548875) (lf 3260721) (lf 8560081971703559094304) (lf 548875)) (node (lf 15100813471) (lf 1035953267949748324) (lf 15100813471) (lf 15100813471)) (node (lf 1026937276495052932) (lf 1026940568519524410) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608643271) (lf 1130522267014070342) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1269899) (lf 3457383) (lf 7969903263730184568880) (lf 1269899)) (node (lf 57727649128457) (lf 1026906483658915868) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107603027) (lf 116555749425224) (lf 6107603027) (lf 6107603027)) (node (lf 131407411765419) (lf 7453232278088559411208) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161207443) (lf 105557411561483) (lf 14161207443) (lf 14161207443)) (node (lf 26941189365801) (lf 119854284357672) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526963769429) (lf 138003608412254) (lf 66526963769429) (lf 66526963769429)) (node (lf 958565) (lf 6493974566855176880140) (lf 958565) (lf 958565))) (node (node (lf 85231410240267290920763402) (lf 117657073008698) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124075) (lf 963870381587365942) (lf 4094124075) (lf 4094124075)) (node (lf 123160269373654) (lf 1130500273828397082) (lf 123160269373654) (lf 123160269373654)) (node (lf 3211529) (lf 8560172037099036901396) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3260741) (lf 7969786163542802956324) (lf 1597579)) (node (lf 6644097059) (lf 136348770959472) (lf 6644097059) (lf 6644097059)) (node (lf 126458200121478) (lf 1117021358502264890) (lf 126458200121478) (lf 126458200121478)) (node (lf 9076870068535266394278) (lf 6493884492663606050824) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 253969) (lf 3539313) (lf 1071978769453793374) (lf 253969)) (node (lf 26941055131685) (lf 9150593952646429409308) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995510293) (lf 128650377510984) (lf 51132995510293) (lf 51132995510293)) (node (lf 15906726061) (lf 972878683709308936) (lf 15906726061) (lf 15906726061))) (node (node (lf 1745045) (lf 819749699509993516) (lf 1745045) (lf 1745045)) (node (lf 1466419) (lf 8486322023603420708908) (lf 1466419) (lf 1466419)) (node (lf 1117015867454570708) (lf 1130525561388253192) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16577650871) (lf 8191120057635816423436) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537051025429) (lf 105562176553024) (lf 33537051025429) (lf 33537051025429)) (node (lf 532535) (lf 963870383332311094) (lf 532535) (lf 532535)) (node (lf 15101321377) (lf 1130514567882424352) (lf 15101321377) (lf 15101321377)) (node (lf 3326223) (lf 7305658333195195957270) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 1071957877524906022) (lf 10000343173)) (node (lf 125905692565667) (lf 819740897981153308) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979607107) (lf 954868681635692608) (lf 58829979607107) (lf 58829979607107)) (node (lf 66528037642341) (lf 5682272789415183171592) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433735) (lf 3473789) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 1026920777309929512) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721031) (lf 1035944470044786772) (lf 52232775721031) (lf 52232775721031)) (node (lf 110620845065368920025317422) (lf 8560262102494514708488) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118209782145171) (lf 94567329038380) (lf 118209782145171) (lf 118209782145171)) (node (lf 11946721428) (lf 8412580083304722071596) (lf 11946721428) (lf 11946721428)) (node (lf 9224371956933029675162) (lf 1130522263121756172) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056411) (lf 8560181039900245147660) (lf 2056411) (lf 2056411))) (node (node (lf 990879889489084556) (lf 105562445316160) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 140750441808032) (lf 8634112154473037873206) (lf 140750441808032) (lf 140750441808032)) (node (lf 15772475619) (lf 1130514568285077542) (lf 15772475619) (lf 15772475619)) (node (lf 3375389) (lf 828750302701420570) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1630343) (lf 3318163) (lf 972878685991010346) (lf 1630343)) (node (lf 127005338427555) (lf 1008892084880883740) (lf 127005338427555) (lf 127005338427555)) (node (lf 1941701) (lf 9150593972437638709312) (lf 1941701) (lf 1941701)) (node (lf 16644907238) (lf 7231844327605877866504) (lf 16644907238) (lf 16644907238))) (node (node (lf 1187977) (lf 85770967253020) (lf 1187977) (lf 1187977)) (node (lf 401455) (lf 1035933474257109032) (lf 401455) (lf 401455)) (node (lf 135804653068439) (lf 9150639022727563657306) (lf 135804653068439) (lf 135804653068439)) (node (lf 811091) (lf 7231799293808627335180) (lf 811091) (lf 811091))) (node (node (lf 14564139157) (lf 1035927976698888203) (lf 14564139157) (lf 14564139157)) (node (lf 135801968320663) (lf 1026920777309962294) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843421) (lf 1130494776001740822) (lf 1843421) (lf 1843421)) (node (lf 17249018081) (lf 8191093040436098662420) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966595743) (lf 1117009265149542484) (lf 14966595743) (lf 14966595743)) (node (lf 15235375299) (lf 117653516124218) (lf 15235375299) (lf 15235375299)) (node (lf 1044961022799544484) (lf 1130512369932877872) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3309863) (lf 999900282681540634) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 7305793446681575456800) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 125353654616164) (lf 15100813469) (lf 15100813469)) (node (lf 47834058006599) (lf 1026943867054456890) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777063) (lf 1130522267282505802) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 24740152582149) (lf 3441003) (lf 972885284000301124) (lf 24740152582149)) (node (lf 90067113590792198824411146) (lf 8265096193911231774748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698586323) (lf 1053959967663112264) (lf 14698586323) (lf 14698586323)) (node (lf 9224444023324234301610) (lf 8781397851398063046664) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 117656804573224) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 1117018059967332392) (lf 62126769446957) (lf 62126769446957)) (node (lf 12691900407449987498056) (lf 1130485978969063432) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121147479) (lf 6493992581253686394892) (lf 8121147479) (lf 8121147479))) (node (node (lf 87421711769747) (lf 125351036928011) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959775259) (lf 1053942375476953142) (lf 3959775259) (lf 3959775259)) (node (lf 122610177982622) (lf 1130514567479771162) (lf 122610177982622) (lf 122610177982622)) (node (lf 3326217) (lf 8191327227616722354196) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 1071957877390688292) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 864776894657396764) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 1008911876090298432) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870067985174806694) (lf 7453115184498247565320) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647179) (lf 3375481) (lf 8560181070686570725444) (lf 647179)) (node (lf 24741897609229) (lf 864785690750451752) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726246480931749908) (lf 9150548947436481200212) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1957999) (lf 7305793433487435923464) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 864785690750451723) (lf 1237015) (lf 1237015)) (node (lf 1499315) (lf 94562832302124) (lf 1499315) (lf 1499315)) (node (lf 52232909905995) (lf 1130484879725854732) (lf 52232909905995) (lf 52232909905995)) (node (lf 1693419988264583256) (lf 7231916387398939181068) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 33537050976269) (lf 963875882433953856) (lf 33537050976269) (lf 33537050976269)) (node (lf 11732417493144888000542) (lf 8486484158687564480566) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 17248821465) (lf 1130496975964553252) (lf 17248821465) (lf 17248821465)) (node (lf 3277077) (lf 882806692101259286) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 8560172046994641551398) (lf 11074117765)) (node (lf 125905692565637) (lf 7896026204447548293148) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698504387) (lf 8412679173491640680512) (lf 14698504387) (lf 14698504387)) (node (lf 66527500738601) (lf 7453160220494521352200) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1140957193) (lf 3383707) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 4832313384) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151174) (lf 8634085150467459645526) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 131407344877742) (lf 6051198665889813790732) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12416376981) (lf 100059450884107) (lf 12416376981) (lf 12416376981)) (node (lf 3691405335) (lf 1026915279751938092) (lf 3691405335) (lf 3691405335)) (node (lf 1810525) (lf 1130488178797658132) (lf 1810525) (lf 1810525)) (node (lf 1711431637323710524) (lf 8781559983183671934988) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 2214846491) (lf 116557292929096) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 9150639002936354357302) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 1130534359494672422) (lf 15772442787) (lf 15772442787)) (node (lf 3490077) (lf 7969732114849716273178) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205138888510980100) (lf 3440993) (lf 7969876238833885413418) (lf 9740205138888510980100)) (node (lf 1035927981061849222) (lf 864776895194464284) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906414733) (lf 9150611986836148224064) (lf 15906414733) (lf 15906414733)) (node (lf 61030211084331) (lf 8560009900915381501960) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1204243) (lf 963856091224653852) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 116553870278696) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061571222) (lf 9150621013826612281444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056439) (lf 5903651734897633214476) (lf 2056439) (lf 2056439))) (node (node (lf 14564139145) (lf 100064887177270) (lf 14564139145) (lf 14564139145)) (node (lf 1107986675685179542) (lf 1116992771199549494) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1810589) (lf 1130511268676403222) (lf 1810589) (lf 1810589)) (node (lf 3162371) (lf 7969741118750436147220) (lf 3162371) (lf 3162371))) (node (node (lf 999887088878043286) (lf 117656804786262) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 55531042054213) (lf 126450682888250) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 1130531061630828592) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244331) (lf 8191264180520473935898) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3277119) (lf 7969885240535582031904) (lf 1335429)) (node (lf 8265006124671624773776) (lf 126451354222603) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98530627489893313900199942) (lf 1117015860944044090) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 1130534362850115672) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887580933094851559428) (lf 3285391) (lf 972886383511928902) (lf 9887580933094851559428)) (node (lf 129204361732267) (lf 954848890426392604) (lf 129204361732267) (lf 129204361732267)) (node (lf 14430134467) (lf 1117012562409111624) (lf 14430134467) (lf 14430134467)) (node (lf 7584194667) (lf 7231916385199915925512) (lf 7584194667) (lf 7584194667))) (node (node (lf 1220755) (lf 126453166161960) (lf 1220755) (lf 1220755)) (node (lf 91882494649641645491191824) (lf 136347495825448) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14564384981) (lf 1130494775062216712) (lf 14564384981) (lf 14564384981)) (node (lf 974903) (lf 7305658327697637818380) (lf 974903) (lf 974903))) (node (node (lf 981871590655615114) (lf 128649974464519) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4094124061) (lf 8043735279319965663286) (lf 4094124061) (lf 4094124061)) (node (lf 1585320401457348696) (lf 1130531060154433562) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260685) (lf 6272586621870053474326) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3457353) (lf 828759099599880230) (lf 2483101701)) (node (lf 12013887651) (lf 774704901707366428) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745221) (lf 105560633049152) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273498697) (lf 5903624711100845686792) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81605370723245044590002182) (lf 3473785) (lf 8560289157077627813956) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 1053936877918584872) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 8412724220483030745172) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856929839) (lf 8560172030501967134728) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10256777044238822162438) (lf 963864887317676076) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12282388627) (lf 1026915279751823404) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287955625000986) (lf 1130493675819008012) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 141303956185273) (lf 909828289194442764) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85837127663781805736230924) (lf 1008911876090232843) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1441187618913386528) (lf 8412724203990356328502) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1859683) (lf 1130514568150859812) (lf 1859683) (lf 1859683)) (node (lf 3277079) (lf 7305793441184017317910) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3359067) (lf 8560181054193896308774) (lf 1105927)) (node (lf 30239724216359) (lf 8486322014807327686684) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663173) (lf 8412697187890150195264) (lf 1663173) (lf 1663173)) (node (lf 62129453998121) (lf 6125012661583527231496) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3288473609) (lf 85770966892555) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 128649974464552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610110881991) (lf 1008926170815397978) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856946281) (lf 828743704692031500) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14563942551) (lf 100064618414134) (lf 14563942551) (lf 14563942551)) (node (lf 7986405399) (lf 981879284283686956) (lf 7986405399) (lf 7986405399)) (node (lf 6510321749) (lf 1130500273425743892) (lf 6510321749) (lf 6510321749)) (node (lf 2105581) (lf 7305586274501646270484) (lf 2105581) (lf 2105581))) (node (node (lf 2080595991) (lf 126450682888203) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 981890277923356730) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 1130512369530224682) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244321) (lf 7453250302382673575962) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9731907717) (lf 3375461) (lf 972878686393663536) (lf 9731907717)) (node (lf 22542605918217) (lf 8265006121918684200988) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731147) (lf 1053947873438023744) (lf 7449731147) (lf 7449731147)) (node (lf 61030076604459) (lf 7231862342004387381256) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3422773267) (lf 1116978478555529244) (lf 3422773267) (lf 3422773267)) (node (lf 11879702699) (lf 126450682888232) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 1117019159479058534) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 828747003226963980) (lf 2056419) (lf 2056419))) (node (node (lf 972878684649324680) (lf 105557411708935) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 16711622839) (lf 8043645207327418089526) (lf 16711622839) (lf 16711622839)) (node (lf 6510338135) (lf 1130525562327777302) (lf 6510338135) (lf 6510338135)) (node (lf 3252619) (lf 7305703368091958116372) (lf 3252619) (lf 3252619))) (node (node (lf 10625612834976808796176) (lf 1053962168901124186) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11953940565910847266820) (lf 963886874261880890) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 56631493189671) (lf 138003608961118) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391789) (lf 6494001599448057430048) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p40896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3462938c74f220d49be17582ed1b89491e240847d248d49b61448db4a3170314064918aa4d749ac9368d37034e34ea936c1b30352355a935cd591b0a06b469e5269868e345236ac74d0da9499e09d80fd01f2355a366c0650f561fb405f86cd04d9471605f91c50fe9494646187f29a7f494469f8d44a4cb169c27c5263890611fc034923b1a9a4986026917aa4bf48ec01d8074a4bb1d3c3a68de12292377a92dd23b0076027a92cc22b0c0609b292bc8b50fd5495606f80db1a25494e13e82831a39494615f82b31b6d493e3ef924d916a1e4291bc065050648da920c0e124823692925c67f1b9d49263a7874d08fe120c923cdcf22923732922c2170b25490e03180bf23da050a920c0df02e2347a91fc74f099a13542cb8dd2902b235c40a523d8bf2180c709523b8e9e1d348a484651a9548e607080df1a3531ee3a68c790d8231ea405c7f510160c7269fc2af1a7d48de01e8074a46b373c3018e0ca3eb47d40505233918a1e6a8c8d191063948c63a7874d1b12365c30191491b2943f637a875721fa22c2917cd4b240a35428d3c5df0dea469c43f522d81d2015e02b80aaa43f47a490f522b802a1142914c08900ca08ac90782990fd2489e46287f4a3d747ac3f5522580ca483a911c1d7035202fc04f92218f4a230c3cc521f811a0134055521d8e9a1aec61351e98eba056c0aa81cc8f0f11fc2418e0c8ef31f9c3f787790f0e1e3441d91e88eff1dfc90dc7a9017d486605f87a50f521de43bf878d106e47a68f48078a42f22d441b52158fde21bc41d521380ca019c6e6521184420aaa907c22b04cd48366f7920b8c060f64213520987b2135421352058e9e4812903d1d31b5148162768596a4071d3c3a6847f090648066f891491bdd46560479194a3ff452470851fd8f7a04ea8fdcd952292365a8fcc075000604ea8fbc051223d0c7e18f80bea3eb1e6c405c8c5101547ce04980d2a3e347b405f47838f0602fa8f7c8b50f7931ee3a68c7f0d8e31ea578c74d15e21aec57951ed8f7a47ae45a87a88f071e0c3d5431f8f5a0c7c408c787102147a60038420a3cf19fc6bd51e5810e02246c651e3811a071c8c551e191861ee28efc063007e03748eec075231f02fc8c7878c8f97227c3e551db844a022423884651c16386c02583d7002d47661dc81fea3af1fb43c1c7830f7e04ea8d6d1ad0fcd46763a79193231246728eac1df0275474e0e191baa3a3230c3f351cf918a1f1a8e6c2e7239708cc15551c9918620ca8e3c0bf0f8e471646287a6a3871f6c10051c181c246fe0ff91bd817e463c3ed51bb8e9e46e6047819ea31b46340d4808d1aa546de0628324a36b1de43c68074a3671efc44f87eca36304ec03a91af8f7246b6461878ca3571f748d4c8c50f65469e46b88b0a34b024c22e51a38f0e1fba8d0c8cb1129467e3f780bf0f0e1eb28cac74f232946768838e22a3371e743bf87b5023146660479194a32f08ac13251958216068a8c9c31b232302fc404918f91861e928c6c1a5034e06a46b38d532317015405551898e9e1d34240847d230f38548a48e1aa30b370c8c1c23104e546061bf874491571b943c4c789115545fe3ad86ff00a2014c2f8517d80a644228bdc0e3010145e63a79177811e068a8a9c5130cb6454a8bac23b047a1c2a3c5c78b118145ce10981d2a2e31c8420d84d6a2df0cdc1a5516d86fe1d1a8b5c7290ee20e0c3a35169846a00da8b3c23300ae096a8aec4950a3a4572409c8d7102545961c5834aa2c7167c42688cb10e9458624a851f22bf15d48aec1290989456e1c3812f06951cde3868736a2b315a43b251578e4e14948aac77111ab0e243a3484f917a213a42fc8d710bd215646b8854914b1db437188d511ae22928a9c73322a3167c8a7c8bb117a21da8a6c7110a061234258514b89da139c08a514981260f9c22e474b8ede1d2a8a3c76f0ce1451646188089037230c40d514380de10ac3958428a28320e489fc89f0f7d1866215860f8c1e1864385513d8d4a44ee38785e3046f1d5c44188bd119908d611a82370e1513d639584f5227301bc215513780de10a289ac6f90e0a13da899c1ef0b2144c63928748a25f0d14385512d8a62441c886512b8186033410f51298d6a1d92893c5af09114496068821ea24719c433587250e8e1d64385512180d203b4040511f80d2020288ec0f122370f041955119823e093401b511786061b6a605c6f709ee302a27dc4fb0df613d288ac5bb0b6a1d92889c5ad0b4a1d92888c489221f03142c9510d9a5614e46974c0b8e9a302a885c06f07be10aa884c06901de0202883c1ef0b5e164a882c0690855440e12c8251006d44062bb8764a1ff14f43ab885f21fb235c46350fb860e0a9a87cc239054543de38687350bbe43d645c888191962202879c2c50eae200c45688cea1e31c04877c6b521db15bc3b250eb8c524342874c5590a7d439e46b88d4a1cb1bec871c76f070a43862968746a1bf044c0ce50dd8e1a1c6439b50dba1b60e6c1d18a74a1b72a1c1cf8be8a1b30e8c1d28b54949b2a1c1d08a4ca1af126424d8036963b435c3518b1ca1af095456050d58d7a1afc05f50d38d4e0c5c37450d184720c1413d50cf8ab215ec249853ca19b4334284850b186d4336619851318a92eae8668b8f0a262eaa866c5090a162e4a865c3170d4e0b12399c70d0e65) (ReplayFast.packedGroup 6 0x350c9738dc7077a0bbc1449192875b1e9c3ee80bf075a07fa992c25d248e49e40c292bd03aa0344030874d01120bd405f87a9116a20dc9928dcf0cfe4cb636c8dd6a65700ec01e8d4324ea356a993c0610082110c03b532584ba491c95480c900c21d3c3a6914908ba37341e983e109aa107c21b8dcaa48f1d3c3a69246a63b03443a6931d263f121436c9188a63b4c9401f931d106e22d43d4883311861e3496c81eb03aa01849938da701ba01d4146931f1bce022c90880bf26530bf46f45327a63a20dc45a87a9030a4af40f581d501a201843a6808905ea02fc06e931f260719fc9815325a63a20dc45a87a906a607ac0ea806123064c846d1808905ea037405f5323877a0c82990d2d9230636da98ed31d263f4b641a981eb03aa034406680c900c21d3c3a68273006200d40d0845d034a36bc6f080dd01120bd405f87a511861f6c1d781fea63b4b641a992a9030a4af40f581d501a20334030808b263a19fc6d382fd230636dc8ef828d04f2379c2fa861d2412377a8c1c0d1019a460a98ec353255203440668061263a4c7c99085f52412461431491831b7946161a980d1019a4612990c0d1019a1d3413d86dd0462370a98fc08b25b24aa40f581d501a21d3499086dd01164b6403085f5241218a46d6931f1bbd4c866d98de9263f0bd48ef531d81a20334030827304f208c42fa92091c2638546e1861d051a3892709c629242236f41468e12a63710dc21053078bea09d2980c3b906554846068874d0c2e1b728ebc0d101921d348cb8265242235c212ed2a903d601c48eb825d25eb037491c8da884bb475c98091950e061bdc12e8379030a4af40f581f303aa03440309307050609fc6fa8da91b724bd444f87bf0fc24c4498b92faa60f4c040ea82f923614c1606880c90e9a465c13292111b4d46c603091f910de1fbc1328011000a46c28ebd30103e6075406880c900c21d3498382f923ae4c148fc886f0fde465c13292111bc947e603087950f8247e28ebd30705f24c040f581d501a2018406e80d71a7a49d49738d591b4e03e48eb9196a60b4c1c17c930103aa0344030874d260a227c3d587ed04ca09ac00685f5017e1b7498cc48523114c16980931926224c128f5d1eb04d54c160f580d10e9a4c1298cd3072602465438186f704ba0de43a78acaa62f1d3c98ac3ab16d54c4e6d791491b594c463f087bf03aa0324030874f0276050407b857b03420694100530781a2031419581eb04fe4c240f980d10e9a0ee498393111b821b643b58dc2a62307cc96b8de525ae03443a686d9261f1dac6f4530d913e207a985cda725ae368a984c0c501a2037406b8da31a7a0b5c1945307a602061495e81eb03e6075406880610e9a4bd444f87bf0fc24bec6d893058ed64c0e36c8db2a5f7075406480610e9e04ec0ff80f725f54c061ad92a8a5ff0ed44c052a981a24aa297ec6d91b054bee0d281a0a5f30d6c6b951d983aa0314068875b05ca368c8ec8324a5eb0bcc11580890e9a1eac3f680bf04da17d436486dd25e94bde06a80dd01ae361469d83c105ae0cb297ad1891c454bce07e81df01120e5c1ad818f259a47bc3e451cba28a2f9a3fdc86f0ff536e63a68db91bb202448e552f18e9a08ac97883b7072e1dac9718da0a5e31d3440e8821116a21bc3f587ad04da02fc2fa848523120c0c36e52eda5da368296bc23325ad4bbe22e8dbea5db0e5c6f452eb88ba37c241ec82310794ba617492e705ea3712973c08d0e9a0b4415352e58e9a49246eb92e386061b62970c86f0f99488691080bea5bf1e9c05f527981ba035c6d292791a854b7607d80f91b1246546b752db872e376296cc09125554b5e3a68091059e0aa296ad24f03fd4b4e1cb818ea5a3037406b8da91b46015c69e52cfa49a1e72966c0fd02754b2e1cb8296a5931564249857b0a7d4b1607892c4a58f01b494d52c5a32a1c0c37b837925870c0419552c181120a5a950d2a1017d4a5e3869296833f023c3ae874f06020c9406280e7033e45e408281d2a57f0bfc15552ab8e9a4aaa95ecbc1255e0df48ca87030dee0dd240bc8cb102d4aee03080dd03b207fc09d92b9a3de1f7a95bc7fb256b21bc3d052b39b0e4ac607382d706494abe5e0837d1b21015e04680e705ae015a956c245069d4aae11c830505551e163fd801710de1e12954d1950e9a07cc36c92a79afe1dac6c152a5860209ca949c73525171d5c45c88cb11912f065e083b525252f068a292870e9e1d345dc897325160854106821d033e2f042be91071b394a8e00e804d03a60682945d145250e1d6494551bda37a080a950c89f0f554a7e3ac816702d60f3294ec15702a60f32949c74d134a451494383870e9e1d646c8929307991e2e3c58852a5370c048c15299a29e168294bc7130e6921864658860a52b47bc3fb529383d608540cf48bb917a22ea948c7ad017d4a3e42c887b11b92136465884ca51b049c1a5528b870e0f32941c585248545161dc874d250a4a0a3f9c7f3228a0c6a943c74d250d4a263a68b4107562d4a943cbe7250b0ed43a683ab170d4a0e1d78b72a5030a743fb88b50fd649fe907927d8bea1b4a93dc08f0e9a0aa4153803101a245e2933d2671ad149e60f591d2a4ef18f487b519583e2465293ac08f0e9e04140e281a0a3c703948f147b38f6623143c752739b1a19fc6cb510da21a)) (q (ReplayFast.packedGroup 6 0x4ad43f7531f87562b0a98bc0c501a20a0c1958df48527021c1ad82f903aa0314068806103de4b343df889f0fda1fe4982828304fe36a4985832504560a4a988c2ad052d4c0e45a87bd25994bee6ce81ef1b094bd61ad8137027215e40fb931707564ba62be820f16d92da61d78b68a5cb0ebc98b4d5b81a21d346ad932ca4df1d3c5bf83b517bd356e12e8da503de0ece3b58dd284d3018413f803f00e909766ad81d50766037417c91b104fe4acc09b87030dee0de412e813901a21d3c37f874d04d24af46c78d8725ae363436c8da124e619fc8a492310c6e2f4635d8bd084d3075406e82f9236209fc0fc80d100c21d3c3ac874d010e03f496692bb0f7e1ef444f88b504d21eac40e83cf017e0edc36c8397031247645dccbb90d7a2eea6adc3b303f204dc09c81f704ba03740ea80d100c2362407e92cd24de4aec3de8d43034a069c45a8d5b103a462c9728dc505ea1e461cb83b6876707e409b813903ee097406e81d501a201841ad8d89010e03f46e4926f1a860ecc0d281a71ab6462c15692e51b8a0bd41cb92e900ae36d40b7803f044a374414b87f70fea22d446287910f7a1f7403b813d0a0e0812974cd5b1b921d6c1a382e0a5cb0ab403092e705a6371c6da82ef051200fc18d8075101f493440643b3a4de350c09c8d8904ba03740ea80d1019201843a681ff23fa1f841d98397113e371440782ab054e4b9c11982ad1b8e36d4144831aa4df04e46c4808704ba03740ea80d1019201843a681a903fe47f43f08397113e37143cf82a7055a00ec04e51fd81fa021c0c783ad8e9e1f243e388b5118a1ef43ee813d040213342cc858e84bb0ebc1dc80dd0272075406280d100c209741348d89010e4b343dc87bf1186227c3cc878d0f560eb405f926f1b6a00fc03a82891b8e0c9497482ad23fa350a937c0dd018a032403092e500ea00e401d8d4300ae02ac6e382d324dd4b9609c8d89010e0ee406e80c501a20c446e38057064a350c15692dd807647f21d6c3bd25ca371a134c13903aa031406892b304d20cac6c7426983aa4acc13480dd00c2021c96687b90f7e230c44f878d0f561fb493c8d47075a00ec13f8074a567037414182ed23614aa62fa86dca4f30314068832aa3fb06a404e51d99bd24b5c6e14293855a4b2a134c0dd03aa031406880610526021c96687b90f7e230c44f878d0f561fb4134828304fe0cac1d6c1d501a21d346dc822b05e602fc13692030bea0ea636e8df884bb0ee40fc81390eba073c12e8293010e1d740fc8139039e01840ea8293259a1ee4461878d0f7e227c3f6826904fe0a0c3de88b50f9203f40d280d1031e0ea46dc829125b50ea606892e725624bcc6db426981ba075406880610e9a46c403a82ed05e60bec002803f1b7209a497385f50dba37a2149c0dd02720754068829323620bb41798d8f25ce3632149c13901a20a0c13f92b31b1d09763ae81f90272073c0d280dd026e07540308d89010e03f496687bf0f7a227c45a87ab0f92063c0c8825d08ca373a12ec08703aa1c0c37b8379228a0ea422680be8273075406880c90e9e1c0c37b874d232a07cc0f5825d255204e4149837924f2374c6d2932b264a371493d82ab055a00c401a81a108ba06946e7808b075a0ef498b8dc726224b9c44f8d430f3e02721d6d32b24f207fc95d87e125ba227c6ad879f24ea02746a1429381a21d3496c83ad23b24c7c14951d9811202140458e219a8a35662328de085274b6409c92a903d6075403082931b4e037471080bf0f52356445a800323f9388696c80d10e9a0bf436c8de89ab34aa40f592d91b4e03741d6813903aa031406880c900c21d3c3d287a9118622d43cc87db0f7a04ec97d80f707720ef40d08dd9034a0c946ac82ad01390a4e8ec813925520754030829300063882149d1d902724aa40ea80c900c21d3c14981a101ee388609d87bf113e1eac71051d981ae4762149c1eb00e20a4c97a829305ea06941d68139255207ac0ea8061017e1e943d48d59118622d499987db0f7a0acc0a093031b510a4e0d283ad03aa018414991d91c42356609c92a903d6075403087a50f52230c45a87db0f7a04ec0a080f91ab24c0e2bf82009ab334f493a8d58a3b3061495e81eb01a21d3406e8d3d08ca4c0c6d74293834a4b640c292bd03d60754030875d0eb2025406b81d326660ab414982b7017e1e9446187db033e47641a383cca667035c0ea8061013a1e6c46287a71c430bd405f43ada5b204e495481eb03e6075406280d1019201843a78db11bca037404482f5075a02fc3d287a9118622d43cc87db0f7a4bec09d83b9077a03dc00180f91bea06846b28325034a49d4156809d1aa10eb60f980d10e9e1d349988e192292384424186d91c4504e6954825d03d607cc0ea80d1019a0324030874f0e9a0d4c1d68dd31b624b6406e8de501120bd48c18dc1007e089471091df00ea1e3446188330eee4cc470c914908ba384401a83d307c209ec00b8e090bea04e421b8422a66303443a6847b08fe3844711932f8c521b72710c3ad03e60d4c12e8dd32306370496c8de5030a4af406880cd01921d3c3a6828d04e6388401a921108ba388c98ec67f1c310eb612e81eb03aa034406480610e9e1d3498e92791b4a491c99593251b8a49ec15582ad006200d411981a108ba36d40d28dcf01160eb4462879b013a) (q (ReplayFast.packedGroup 6 0xd5e1af835721f947fe20185f08d8b479495786c523f7369c8ebc1ef15e31dac6f246c583aa1d3c3a683970ed61b1457887f5118a1e9c05f92b5233f120c0f78d5aa33b452470c4af18e9a0a6c1898ade8d8b11fc05f87a7118a1fd4421829d002a114a0c6c3bd04161d3406886d90eb207e41e7818d15e24b6417781390eb61b146d08de91b760b84118820b25b204e49768da103aa0344066806104e6380c1a98369076e360c981881c8d8b04e410592d923ca075406880cd019201843a7874d0d8a464c144919d04e64c849438035046219fc977519d8272082c96c91e503aa018436280bf0f56227c40f87a511861f6c3a7874d06a60edc35d92af18c606240ff4af1862a0c5c56a8315062e1d3406886d90272082c96c8af125d906363ac81f904161d3406886d9079e4b6409c874f233a0ef46328be918fe0a546f48d8d0ed606340c483b51bca07d495d8d70a33b082c96c874d01a21b64177875903f20f3c09c81d500c20ef48f2874d063e2fa463f86cb25d91e1e3c38e1508f6386a86ac7a5017d36ee1de83971669082e068874d0db2082a3f1d1e51b1a08ac12e47ad8e9e1d3423e848123f51b266fb86151bdd082e105821185fa0be46eb420b8d92082c0f682110272075406880c900c21d343d68dd71b4236cc7119189010e02fc3d288c30fc636ec6f482ab054e088411982ad1b8609fc01f824a9b7704e46d0808703aa01848c480bf0f4e23143fa87c7018a0e5c1158297055a46340c78193000614e470d922318f711946a947ad8d92084409c874f0e9a1dac6e98d9d0f5a37941cb8c7b08fe120c6add1ff1c3131ee3d68de5045604e46ce808703aa0324030874f0e9a02fc3d387a9118a22d43fa8837053a19fc70c914908ba38441e983e10c062b0e98d8e088f5b04e46ce808703aa034406680c900c21d3c3a682ab006a0884119845d1b82386413f847f04ba17d4301842b1c210a4e3a7874d05251e8633f8c128d93082c0f68211027203443a7874d01ba037c06b8d851b6236cc6d48d3d25ce11946d382939b5e0e5c33f8539182509768cf82668417082c068874d25fa082c108876b1afd084610581390e061bdc3a681f506f235a46b78211050609fc6b98d6d25ae35c41cb93331b06097413086c716e5097610581f51ade08441418d73266604e46b4827f1ada4b5c6b883970526021c17c81ef1ad603740ea806104ba360c3a786ff0dee1d3414e8c270fea18dc46291490f4e35ec23f80be84bb07d41058d6f04220a0c6b993331b0604e46b4827f1ada4b5c6b8839704ba1aec614425d8e9e1bfc37b874d1b0618dc33f91491af5084610581f51ade07bc6b587030dee0de4068874d0422451497292fd052604e46b4808705f203740ea806104ba1fbc43787ad0f2a02fc226848324be35ea12ec2f9075e0992108c20b03ea35bc14981391ad2021c17c81ef1ad6037438186f706f2075406880610e9e1d3410882670bea1b2436e8d731b06180c6bc91491af611fc05f87a50f4e230c46287990fea09746b883970cfe0a72364c293027235a404381d50eb20c341e792872666360c3648c7a85270344064874d044208ac1558d708423018410581f5027235a46b781ef1ad60374108808705f21c0c37b837903aa03443ac874d0fde1f9c43788c30f5a202414992f9079e0c8494390d525f90a4e0fa820b03de35ac06e81391ad2021c6b782f903aa01843f7886f0f5a02fc3f588b50fee1e84068874d04ba35c41158397053a1b2c97e425d827207d46b4808703de35ac06e80d101921d3415392e7055a4b7469c4211810e0be40ea80d101921d3c3a691d70fde1fac43788b50f5a207405f83b7072e35c4155803508ba35ec23f92fc8417075406880610e061bdc09b825d1ab64bd417c835b06f2082c6dd8ac325ee035c10881ef05264c1469e87eb25ce22d46d3881d0f2108461ad8137027207dc8ce80fd06b60be406880c900c21d349748397042209ac13285f504421b74155930e842307543a787ef10de1f040a1857f0b0649bc1088bb2a5ef07541ad82f9041646c295ac74f0e9a11fc2419312a33b04e40fb8dff1bea0f0493792b516c52b0e12e8d5b25ea0d6c09b87030dee0de41058dbb00c20c3406f9333233a0a4c5618e22852736ec3ac81ef079e0a4a561c08705f24bdc6f2839715854bde0ea80d101921d3c3a682ab054e00d4156845d232611fc70c519d80c20be41ad820b01be4ccc6dd80870272075406880c9264a4ba43b5874d233a4bb4978c2ad054d36ee09c80d10e9a4bec3b586d91b4136e606886d884170d6c17c813903aa0184141827f0416361497d8d911b1e361c1e092d725ee256c9788d8c841709fc141835b05f2075406880610e9a021c1058da926124c2c1158397076e207440f88b5113e1fac366826d255236ca105c27f05060d6c0f7820b262e37fc1e08df48417034497483971b7236ec1e0926f031215f4528820b170136ee6ed92d71b754ba63a792e916d531ee17d806101be02fc3d287a9118622d440487eb0642099c35c85f518f54cce068932d8e9a1b62459c8cb11661bd2992c06103aa4c143f7886f0f824b3297ac3b91ab6097409b81390e061bdc1ad837925ea4bec1499317263d4ad604382f901a20324030874d072e06246f282ab054e4b9c11082ad1aa2099406b803b013a) (ReplayFast.packedGroup 6 0x2fc3d388c50f8e1fd46df91492306384c8c5818f002203f414e91e71b05462e6b281ab072e384e3d488b50f7a1e9446187db04164b649778da69b7f35e46ef80fd25a506ae6b281f503564ccc6df835f86be36ca6dfc20b25b2091c33e80bd030e06240d2818d027247940ea80c5019a01840d381a91c2611fc91d8d7b1ac635347068057231636fc156803f044a0a5c3fb88b50efa1ef400b8ac307a610a626684289c2706a405e81870312461c8c68d53089a0ab416b829b1b86476c3fb8de7916a1df233ed25d08fe37a20d5cd6503ea082c96c8e131aee35940fa8e1303120694123818d0272082c96c91e503aa01843a7874d017e1e943d387a91186231445a87db0f8e1fd442187bd1b6e35848a481ab1b6636bc1abcdf723f506ae0c3855d031206940fa8247031a04e410592d923ca0754030874f0356069c0d48de715864b34266849306a6163c2cc820523ae451433b867d0cfe34341ab51d786a634448c391450d0219e41ab4de79aaa34e402b92dc9ac306946d681a7035235846a580572316475c6de4db78272082c96c91e503aa018405f87a9116a1ef43d288c30fb6091c0c680d1019a377c6d38d711bd24bdc02b92cd1b6e0d4c8ef828d04f218746f34e13834a091c0c6813904164b648f281d501a21d3436e91831b5a35e46ef81a905ea352c02b8e1323be36f26b2c20b048e4c4c96c930b027247940ea80610e9e1d341cb82f5017e35943d388c50f8e1fd4999818f00220a749888e111c46452498e5311848e4c42989c0d10e9e1d3499693191c224cc48ce4d65834a082c96c824726160bd41cb813923ca0754030874f0e9a02fc3d388c50fea4ccc9888e111c4636c48a481a7035238646b28d510cfe462c156829aa62314e43b591878e9e1d348c3530ba4ba14e46f252a7a3ca4c2c0ca80fd254d4c2e976839715e14c265788de8a6034a6c1a38374a5bb35c469c8d6d2316475e11293109587018409e42478272082c96c91e525ba075403093331aee02fc3d488b50f7a1e9446187db15864c1c9808de91bc2475c6d392f7048e4bbc578424787b21e9c46288430ef61e94461882b0f1a4b740c6813904164b648f28061034a015c6db803f08e2377421b845107fa01e40c38247002d4c069998ac3260e04e410592d923ca4b740ea80611aee02fc3d388c50fea0e5c9808297055a4c22980d33315864c1c1cb813904164b648f292dd03aa01846bb80bf0f56227c40f818d018a0344066822125b235dc139835326020eda984c18d018a0344194530784164b6409c9305a57a49cc6d053038cfe115297ec395072243f2977c13904164b646c681d500c24bba97bc20b25b2369c09c8d8d03aa01846a281a90ed63794977c1f51ae24b348fe92eb874e07fa6bbc2f526512b0e96e93330272082c96c91e503aa034406680c900c21d3c3a6844b08ba117c2328ac31bd2377417e8d77017d2b0e01a92dd266604e410592d923ca075406880cd00c20bd405f8ac31aee1dac7054d778f5222d441b83d3006a018421b930708412b0e09c820b25b2479496e81d500c20bd405f87a9116a20dc06880cd1aee07bc9838ac29aef04e410592d923ca4b740ea806105ea02fc3d288c30f1a35dc9778daa9aef0bd496e813904164b648f280611aee07d46ce8e0925ee35426bbc2f525ba04e410592d923ca01849758d771a7235a497bc04124454bae09c820b25b2479496e81d500c20bd405f87a9116a1ef43d288c30f1a034406692eb25eb364c977c041086e01da975d2cd25d30d4c13952dda666104410592d902720754030848309021e1c6d08de91c4611940f781f51aa60e5c6d98d83035247f292fc4cd243303f409e43a988ba37820c6c18d01a21d341d492030db237e2908c1a914cd0ea610592d9031a376417a81391b1e47940ea80d100c21d3c3a680bf0f4e23143e387f510860ea46f791491be237dc8c18df923f719fc22951838e9a4cba6fbc2f5072e004c00a8195089e0a721d4c13904164b648f2818d1bb20bd40ea8061017e1ea445a883701921d3c3a691831bee10f41d4842107a60f6497543a981a21d342fa85f70751460e3d488b50f7a04e40c68d8f04164b646ec839703aa01843ad92111bf247ec6d4876b1bea07d46b980fd027647f41a981a5034e06a46af8d4723060b848c551fb83de467e3b58df4831b03443a686d903194626147843d0d8b018490c418d8d8a082c96c82ef031a04e48f281d500c21d643a6918906be02fc8fd87a91b0a369c1e788b5072e2f9c41b867f233d0d7e23f835ea3f707bc0c6820b25b20bbc3629189027247940ea8061017e1e943d588c3113e202440f876b25f637941cb83b706a6460c8fd8dc0a31304e410592d923ca07540308db31bd24bb40f78e23231202fc3d287ab1186227c404881f076e46148fdc289055e0c6a362c20b25b20bbc0c6813923ca075406480610e9e1d343628da11b664bb40f681ef1b06388c07e9189017e1e9c3d488c5116a1f1c41b81950a72386c8a4845d1c2a0f4c1f084d5083e10dc70546c580c204e4105818d25b20bbc8f281d50d8a47ec33f835f017e1ea445a8837233f0d7c06480610e9e1d343b586c7158607bc6d7914908ba36b41e983e1084210dc6d54ac3819201843a7874d1c32452422e8e1107a60f84561435f8e9e1d3495a8485233d)))) (q (q (ReplayFast.packedGroup 6 0xea422e4ab18e9a1aec360921d03122ac2940d1db0126062c98c81e3010e01843a7875b0e9a4a04174845d006a00841e983e126024b64180930b1bba3764020843701be0eb405f80950f4a0b8c4618799105602841fe8d3f0bb2096a980d1db25020ba498082ff26264c6e23292dca627062c3a6874f23b64524049845d07c24c640f1808700c202fc3d288c30f1a1dac983c0611bae38546fc8e0b0506010421b8078a603062c9875281a3b6062c968928125b24c3a968c09302721d3406a80d7075a0aac01380d2a503062c10891db2632078c0438061017e1e9446187990ed64a02958c03b01414a0604980870e9a37a415382ab055a08cc6e18465007e02846a951db831614e42c2c76b1c35062e04380610e9e1d340c5858523b6024c8a48c0708ba38446f283e11c12010421b84651aa2035c99682e906060c246fa8dd3056608ac141829700f249343fb51db8b0a062c04380610e9a386499682e906060c241838df51ba6379406f822b050607848ed844d2501476e030874d231349f412e477f81be11ec8c44585a65a0c1c184830305d2032c29c81e3010e1d3c3a692b12292119422f845d07a6476c96e80610e9a1b4c2fa877f1b9a16146f7477f80c212043bf92d0a5bb037c06b8d46a5a3018441b87eb084210dc6e58ded04560a0c13351db8a72078c0438061075a376492e8dc51bba035c01d84810506476a958c30706120c0c17480611bc237c46e780df0b0b0a0c115874d0da617d42c2825ca3b710dc0c6c18d017d4616141825c98171d3404882ab004e302a709cd4d05c636de1598dba98171d6c3a68091054e0aac0698233181536ae00180768317062c6d543a98052034a0c5c5390e9e1d341cb818b004e008c01480cf05560ea26d5c74d072e06ac6f2418b8e9a0e5c0c581ab2615302e07482e6980f02443a68307055600d43a7845c83170e5c29c81890316021c09c80610902301c079820b1bc20eb404980d70076034c04f82e92441301e240808700c21d341058da7075a037401d9223048f0ba436c420b8e9a06ae18386d8831b1ea4926807882731d340688139031a035c0d58d3b08ca1b6498341ab831a035c068874f0e9a091c0f781ab2476302c9968dab0416386471183970f41082e3b58c0b0e9e384c068932d048e07b46c1820b180e13442bf8e1f0b723032105c1d50272082c96c91e51816091c0f68dab01a24cb46db87c9116a1ef46c180fd00c23876266813c9c270e5c6d5c0d104164cb412381ef185f4b649844c0b831a035c0d5923b048e07bc068932d1aca47f40d5824703de0344105932d1aca4b64985839703da1c0c37b874d0e0214e433f8dab1c3a302c106820f17ce306c8a2850906ea0e146174dab818a1e162dc84888357091c0f781ed031a035c10592d90e9e1bdc3a68701082213f499981ab26120e5c6098c071b7e19fc6d587849b7f388c26a8d8283574ccc12381ef031a035c06f8dab0f0a14e40d58df49b5731ec3b58d5988ca35423c2d1fd1c3506ae10592d9031a035c12381ef075a0e5c0f6878501fa4ccc058813923ca03441ec85391c46354433f81ab1b82015c10492b08f0b462c2328d38875b37946a285391ab10a4e26a8c06848f063406e80d71a7a11946d7824707ae11c46d54247831a037406b8d3d08ca36bc10592d91b4e4ccc6d9867f01be36a4058813923ca03343ae87030dee0a4c1cb8db103ea35ac07e81ab25a2368c98081cc8357018401f82250f0a0a720c6c20b027203443a7874d048e06346ca914923064c1a0c6c2470272082c96c91e503aa034403081ab031a07b40f791d7262602fc3d388c50f8e1fd442183ad23061d343a783ad22924c2498e8db7a636360a1d6cd792636377a0c6c1ab048e04e410592d923ca075406880610e9e1d3496e81f523ae4ccc0c683ad229236dc70987c7118a1e9c05f91fb072e304c6df86cb1b65384e1cb81929b6f0344105824723ae04e496c91e503aa018433e8e13017d063699992dd03ea06ac123813904164b648f281d500c21d3c3a681a51b6e06346b0914923f603f41cb8c13032a1b2c3e48db3116a06a43be87bd1aa64b348ed91849ac336b43c381a9247506360d28db726660344105824725ba475c0fa81ab031a04e496c91e503aa0314030874f0e9a02fc3d388c50f8e1fd4421918d1ac2452498ed2f7263703f498bc39703294c460038076a5ef35ec977cdf7260535861cb8d609b6f4ccc068820b048e4b748eb81f525b219f46db52dd84164b74068824723ad4b76999820b031a091c98981ab02724b648f281d500c202fc3d388c50fea1f1c8f281d525ba064c1cb9308a5bb07540629309231a1d3c3a683971ac2304c8a492d38ed64c728c6cdb3231a0e5c156819500220a5a3d7c7af017d06ae123813904164b648f281d501a201843a7874d035607bc8eb930b262602fc3d388c50f8e1fd4421933306be45246b2835723fb1dac70c518b9afe14e46bd4d659c4614e48c3435f9c2a1dac70841ab848e082c0ea80d10e9e1d346b281f50356475c8c591e7075a45248c1839723f636fc1af51fb9b0611fc6bd4dbf80c247f21d6c1f5048e04e410592d923ca07540308dad1af236fc07e83aca3cf4b646ef91830cf9475e17a92d91bbe460c6bb518b835635940fa82470272082c96c91e503aa0344030874f0e9a) (q (ReplayFast.packedGroup 6 0x372c17a808703c2018405f87a9116a20dc3d388c50fea1f1c0c58df723e94b8e3a6934325c6386a9a1cdcb05ea021c0f08061017e1ea445a88370f4e23143fa87c7031604e43a78df723ea165c2c98303267f133420f85a7265310ec70f51f5827201843a7874d0b2e164c266841f084e10ec2fa86dd0b4e387a6e5c1e10316021c3a7874d2652112c049914908ba00d41f08dcb23b64aac60382ab05520bfc156933f230e37346f78e050506010491d91f526894cfe3a6874f2292120c7058c7b260e010496780a0a3b7024c3a7874d08ba0f8422581850eba1d6492e8ddd090610dc6f48465265a441c6a281cf0606369c1e781a91bb20ef453b4dcb8e9e04e42cb84cd01261d3422e83e107a600d48a4806123b64aac60382ab04220bfc05f87a50f52230c45a878d106e4c1c6e593471b99372e030841f084e10dc3018dcaa3b71d3c049874d08ba0f4c225806124ba476c41b88b50f5202fc174932d1aed4ca60f0818b02721d3c9409329267e120c3c3847f0cfa01bc9028091255647ec883924906b636bc9598df105fe4cea99fd32905fa07840c58087027201843a780bf0f5222d441b87bd267e4b646f093411bbe481492f8d70a6834b641ec91db827201843a785970b26133420f843b23b54cfe994818b266a4cfc9a0818b03c20bf40438061017e1ea445a87bd26864d3609c80610e9e37349028d6f24bf497c2cb534381220bf403080bf0f5222d43de87a51186202409c874f0e061bdc3a69343019e165c2669347240a0de49a48283269a0aa4156831b063a1aec8a2534d8f5222d43f58061006a0884133934b8bea10aa9a4c06125f205046b9534781221e9446188090f1a1d346f78283268a0ab4154823304d236f29a2c2fd0e9e0c6c1de91071b594d0e09c8c0aa6830bf404381e100c202fc3d488b50fd61e94461878d08224d046e792351be20a0c133800500e94d060438061017e1ea445a883702721d3c1ec93390b2e164c266841f087637462d38dd0a6730f6403080bf0f5222d441b81390e9e4ce299fc09102721d3499ec2ff0556009c99dc0f501a54cd617e808703c2018405f87a9116a20dc09c874f1bc2371499d8ddf240a4cd46b8533b827201843a783d92673180c99bd325084d4ca60c5928102721d3c38186f70e9a37a470d80912556375c9948787089a48141bc8d83220e451407e835b1b662dcc0c492baa65337a404892ab1bae08440f08087027201843a780bf0f5222d441b93291c2a48146c193358b2e03f41ad9331899a490a994c1390e9e0f64994843b1c3e4cbe2d38592a65304e4030874f083e4c962668596a3b31e94461878d1bd202449558dd704d24762940c74d25024c8618486d8a50304e40f08dc125524a049899205261637146ec8d71263b0a0c98dc35b23614c4e980820b1bbd4c0623d8e08a5530bbc17c8dc6a50304e46e081e1010e01843a680bf0f5222d441b87eb25024c446ef9301060e4aa2988c74f0b2e13340f08087240a4c2c6e282c11ae14c2e1838c0aa60301843a68dcd1bbe37bc048830705560a0c1108266a5031d3c09c8597099a164c030874d1c120f64213841f0bea10ec36e830723b7169c6f14e09841637826e0c74d25c50b0607e835b2485062e0c591db058237046accd59010e07847044d5981ae3562704ce2305ee1d343a791491c22120c03080bf0f4a230c3cc8e091bea11949898d509c131d343a791491c12388c708848305ee018405f87a511861e343d488b5106e4a0409c92d186020ea2940ce231c22120c0308dd30c064c442104dc18316476c711874d0e9e0b048a48e110906024c0438de52556374c17d8603250207846e05281a3b6379416080df25a20bfc6fa4dc181264aac6e98e090e9a1d3c8a48e111b821b141418df49c131d343a791491c2210dc22f8e089b8304e417f83a88583062c8ed8e23010e386416080dd01be035c6d88df51aa20eec6f2867f072e4a046e052e78bee309a940c301223a37fa6e0c74d01be37d406b8d51077637940588e231ba608ac14e87f7116a1fac6e086c11859370605880610e9a483c0398bf88c03374c71186ff0dee1d3470886370bfb180c61343bb85fe4b9a160d1db1c32062c8ed8e2308fe021c03081e105fa02fc3d388c50f8e1fd442182c125b20d5c6f242c18316476c711847f010e078403082fd017e1e9c46287f51ba60b046f2867f072e08ac14e42c1a3b6374c0c58e2308fe021c0f0806105fa02fc29a853b250237d414182c108fe02fc3d388c510861aec3608453002a0972160c09105fa02fc3d488b50fd61e9446188091a1e1d34190919107760ab41548221046609741328dc10c0217f41aa82c121f94a0604887a511861e648ed80870e9a0bfc97382a71aa20ab495851db8316476c940930b03c6021c980830126364c041809320a6034c7498093218ed64c6417a8061017e1e9446187991bf231ec989c2b325614c2e8ed818b2616024c3a7874d08ba0f841e982e922924c640f1808700c24c4c05f931d81ae1dac63d53138ed61ea445a88372632018470a8e0b086e160c20f43a981261d3c3a683a8a617062c8ed928103c6021c1cb876b2616035c63d530b9bae08ac17a874d0e9e452498c8061017e1e943d388c3118a1e343fa8297260237e498382b308d2354a980c74d0e9e024c09c83a981ea) (ReplayFast.packedGroup 6 0x49241ad8bb88f731d3c9a391070f7236cc46193509a971d3c09c8593030e06143ae878708ca117c88385a7039e38146b08e0f08822a2a688c74f0272164c0c381850822120c3c383a908be169c17f8c7b25da2fc2080c74f0e9a370498c8e23090611fc8ce835e81ff0784043806101fe370410880bf0f5222d441b87bd0202372c9a680ff03c2021c0308139030e370410880bf0f5222d441b87bd0202372c3d288c30fb61e343a785930b32165c26687030dee0b048838d11240a0de46b592e5040934466d6820104d206940d48dbd00ae352a080c74f0272165c266859300c24d1c2d3932926ad03fe6e0935b03c2021c0308dc1042202fc0c3874f0e9a03fc2089149020234441cb92d31825344603781390bff1dac6f281b181ea4d7a080c1e1010e018405f87a7118a210c3fa87c7030e47646fb918681ff08440c3874f0dfe1bdc3a6863706be03fc3018ce70d7633a207fc7a7118a1fd43e381e1030e021c3a7874d1c4634448ec80f5072e08ac6098193032a0a5c6088769231a03ec08080ff055a0e9435185ff21fa359c0d891e31aa537de6fb8450a6c720d49b0c8c510854d7e04882ff01a536ae6d58194a6bb018405f87a511861e3403c800504b94d6e6e9876b1bad4d666e283bb1a854d5e208841f084a0f4c1ec8dd1246a386a9aac8c5108611429a9c1e1030e021c00983d9032a0e5c70453518fb608128f6c0bf23da04f2908c0bf0f4a1ea446188b50f1a20dc03b8007083d091e3a682469b97120c208874f0272165c266859300c2372c1e983d91ba248d487f84249ba31d3c3a691a49b97120c3a781390b2e13342c98061083e109c21d86031ba130a6360818ba43a30a20c3c18b02721d3c38186f70e9a061c06a80dd01be035c5588357072e48440468dcb24b648ec8838daf1b5a36949028dc106f235ac6d9934f86b6497e33f8b729b97062c0c380dd01ae484404680df15620d5c1cb80d50272496c2328dcaa4b701b418080d2a4231d3c8838d3c9b9710443a786ff0dee1d346e08637220e36bc6d98da50cfe17f2558c74f220e36a21abc74f220e369c1dd8d3c861737a41dd8d5285371f1c3fa884306ad061e0c581390e9e1d346e583970536112c8a4818706162ac496892e324be1b2c8c34ab18e9e1d340c59149052206143ae875b156237046f7923b012a0acc88382e31b5a073c0d48a3e95631d343a79149089606143ae86ff0dee461c31b923b012a441c6b081cf156229d2185c18703160a6c6e5839709060c2c4d0c0930e9e1d3422e83e10272164c1cb82910eb21d6c6e08465220e169c17183cf134231ec5fd8b37062e2f6263dc43b086e381a4d0c75d030a073c6f68d471b5210dc908430b81261d3c3a6818b08ba0f840c2875d1c16119463d8437220e36cc0e79210830f1d3c0c581390536164c2cb84cd01261d3422e83e107a645246e582f503c2021c03080bf0f4a1ea446188b50f3220dc3de830b1c0a01040c3934d25a237bc91d82b30141061e14d80930e9e1d340c5845d07c2452409c859307a6165c2668dcb05ea021c0f08061017e1e9446187a9116a20dc1858e0500821e9c462877b0f3208ac00b818724b50c2e030841f087610dc2d38e068537372c1cb81e10316021c09c80610e9e0c2c2cb8593099a1664302829b1c1a01bc9028d7b01fa04f43dc87bf0f7a230c44f88b50fb61fe43e4818f1342441c6d7820503520ef46a68df1011a0c0499d51838612460a4d0cd7b05ea373c115835b053a46c436582831c3637046f8429b8316372c18586050e9e04e42c98599072e0bd40f080870e9a11fc22689a1134a4d3c97193470f721efc88384871186227c6d98c2d01a61f6c3fc8301040a0a6c18b8df8a69f1d343a781390b261c0c37b934f1b821e1c6868dd7240a0d6c1bc8b72a69f04e438186f70eb21d3492f920506f245145f3821d079d497e3a787590e9a37bc8838dad079e493e1de8be68c0b1d3c09c85930b320784030841108f61e1c87f9107265a36bc18183091be2373c14183bd00fa493c102430b9b960bd40f0818b010e04e4030874f017e1e9c3d488c5116a1f1c3fa88430f7a0c2c30283571c1a481492f8d7a8c0b0c2c6e582f5010e078403080bf0f5222d43de818b268e4b8c30253478e9e04e42cb84cd00c2486468646058e9e062c09c8597099a372c17a808703c2018405f87a9116a1ef41cb874d269a08ac1608d0d0c0a4d0e369933f80c217d412e8283050e1b22302c3030c09343670a92051b050b060f080870581181609c87030dee4cb470a806f240a4cec1bc8d8306b62562185cdcb05ea021c0f08061017e1ea445a88370f4e231442187f50f8e0e5c0c5857902721d3c18583571a1a165c2c984cd21fe181420f50ff8876169c70b46058fea1f1c0438013002a0f6c0c7829d052e15741d2867721fd0d5e0f0808706ad0c2e18586051c364b8e184932c8c0b372c17a808703c2018405f87a9116a20dc3d388c50fea1f1c0c581390e9e37dc9a183090b2e4cfc2c9430ba5c6372c17a808703c2018405f87a9116a1fac3d388c50fea0e5c0c585790616373c6f8822b05060a7414b920f0d4617143418605112b2254465934591b21db2185cdcb05ea021c0f08061017e1ea445a88370f4e23143fa87c70522062c09c874f0e9a37dc8fa85970616133493e8426a687))) (q (ReplayFast.packedGroup 6 0x2b6c07f81870e9e01cc5f841939be211f46fa40ff832603fc0c3874f0eb21d34123860526320ecc1cb8c130d96388c88383cf1b6619f61de8bde8c0b4b8c302867d048e03fc0c381390e9e1c0c37b8759072e268488383cf1a222f7c1bc83bd240a36b24d0c9a10e9e061c12383970cfa374c1418ada9343064c33e92470506091c1cb81870e9e2b6a302c67d048e064c240847b01fe061c1cb8d59134218126acc2910e9e1d6c70c846505c635446a5c2b3167519f697180ff048e064c0c381390e9e1c0c37b87590cfa37bc8fa847d1bea441c90283cf06f23446972926e8cfb064c07f847b090237c44d08df4848f064c07f818702721d3c38186f70eb2091c98c83b30f8e120c23f867d01224aac42191071a960f3c95a920506f22ee61de926e90871d3c3a68d5a8f8f1d3c3ac8de91c46024495591071bae0f3c6d98283077a2ba21d9d2031bf1091e0c980ff02724c2c123925d089611f49408de4848f120498091db1bc9082e9858dd883272ee40c38087027201840f0820b25b20bbc05f87a7118a1f1c3fa8843048e0ecc6ac82ef03c2021c3a7874d072e304c4c981950326004407d80fd034a0a5c15682b3055e48ec68892f70ed619fc3d092051c1935661d9824703c2021c0308bb904164b6417780bf0f5222d441b87a7118a210c3fa87c7030e04e43a7874d072e304c4c981950326004c00880fb034a0a5c15682b3055e34443b586c7266e3562688cd671aa6370c02c8d608767082c96c83b31bb5339e036861d085d0ece10592d9048e07840438061177203fc17780bf0f4e23143e38187030a04e43a7875907664b9493783cf220e057495343b3a5b2021c3a7835306d24c246b8859701fa4cc2123d2e3041707845dc808700c2082c10880bf0f4a1e9c46188c50f1a1f1c3fa8ce7048e061c10881e1010e1d3c3a68397182606540088297056648ec1d9924b1bad0ece0f08087030e0e5c0ca800300c20a0c03a424799ce078404380610416084405f87a9116a1ef41238dd7269a0eca123cce703c2021c030820b042202fc3d288c310122ee40c382831a22091c6d580cf0bea372c3a7874d0d8e1b0460983ab0641372e5dc8283010e018405f87a511861e348c38e1523ce442c03c8e0b088210bc8f58e1e9a23339c10581871bd2497422593351a2136ae04880bf0f4a230c404874d0f7209741a9822125ca0aa4156831a848f02445dc874d048d358607480aa99d30aa4156919099cf082c0f0808700c2084405f87a9116a20dc6738dd71b960eca673c20b03c2084437b86ff082218dc0c3874f0e9a35843018ce719d135860c380ff0822021c03080bf0f4e231442187a511861e34983845f1ac2386a123c2ab1b560a9a105c1e10416091c17a808700c202fc3d388c50fea1f1c5dc80ff030e1d3c1cb8993032a064c00881a5052e0ab415982af1bee38263a69342848f07841058bb901fe0bbc8eb925d1b8a021c03080bf0f4e231442180ff030e1d34369922b267d082e10582f51772061c04380610e9e02fc3d388c50f8e1fd41238397132606540c98011034a0a5c15682b3055e37de6a1922d1b69091e3d488b50fd601843a6828324fd082e5dc8187010e0184105824703c202fc8c687a7086e23146ee87c71086117c9a984511c1136ae11082ad23c52ee607f8187010e01840f08bb91bf20bf405f87a70f52231445a87c70fea210c3de8dab1bde47d46fb92d925de37626fbcdf903c2467c6e34dab81fe07840438061177237e417e80bf0f5222d441b87a7118a210c09c874f1bee4b646ec8dab1c2210ec6ac932f1be537de6fc8dcb23392ee697180ff03c2061c043813900c24aa405f87a7118a1f1c3fa8843177247d49858df71bb12ee607f81e1030e021c1058dd925b636ac0ca843b01f603f45dc5201872e0d6c5b551f58e9e1d3490051eb899a13941608d82a3cf021c03080bf0f4e23144218187000e11428f1c08700c202fc3d488b50fd6061c141919304ca0d4c972519fa33e04e43a7859709da13349a451d782724c2a673c6bb19cd46768cf8df89b57021c03080ff05ea02fc3d388c50f8e1e94461878d0522061c96d8daaa31b021c3a68dc5050649f49ae4ced9bea13546b94ce98e9e1d3467686c719d138463b58df8977335cc6f981591abd03fe09c80ff00da0c045dc8e1123ce061c09c918c9c230c0420883a91b821e1a5dcc1e1177203fc18092d900da061c043813900c24cb48eb80bf0f5222d43de8e11261e46363a7919c9a231dac3d04bb981fe0c0496c8187010e04e4030874f1b8235dc05f87a70f52231445a8843106e2ee48c68d590b264b4468890ff07b238148fa4bb9810e018407f92d9060237046bb80bf00da061c09c874f233a2ee28ecc0bf26aa1e9a708c30125b201b40c381390e9e1e842cb8e11233b0e5c4c9933a9c2313340308ddf09da48646b847a18e9e1d347088de51c4645241cb87a11c3146363d488b5106e1e9c46288430f8e03fc96c8187010e04e4030874f1ab2165c26692d1083e344400993169ab3061c0438e231bca35647028e189c1f4ae41024e0587b24c0a6dec4d5027935861ec84509a231ea445a883725b24d046f04bb98ed647623dcd1eb017d0406179919681ff061c09c874f0e061bdc3a681e101fe04042c98dc10b3234446a59149240a0de48fd92e50f72) (q (ReplayFast.packedGroup 6 0x1ef470e85968c0b0ef40ff43a99b961d3c0478139034603dc8ca84110f0e03fc95e80610752022c05f87a9116a1ef421586050cfe36fc09e460580c236f46f2442b985e360a1d4c0611bc235ec70c808909aa47b21afcdf11bb219fc6fc435d8822064c0d8821106be46546ae81b1032608441af874f02721bdc8ca84110e0220cc0c9821103620d7c04791951a0a1d3c09c81a301ee10443c380610c0a02fc3d488b50f7a35540c981b104220d7c8ca86050e9e023c09c81a301ee3414208878706ba0ea493d82ad0855181638086f7082213f437f86370116386c6bd8e19246a13544fa442b8506104437b86ff0c6e01846fb91932322180c90e83a70f710ea66f892f91ae633b4045924286bb0d7c68284110f0e0184457930906ba37c4044822b246a46121afc4110f0e03fc3a78da11b2e36241d4808b01fe363c06f93390c09064e07f81390e9e0d7c0c9806d0612460c6ca808f2376068c06981051c21064e1af81b101fe1d3c7049195032607940ed8187220e35aa0c9c1b106be38240479195027246ec682874f034600940829197060e03dc95480610326165c266842b1b8a35bc6e78089027a1efc44f87ab230e02fa215c74d0da61d3c09c81930b2e13340d8835f1c12023c8ca91bb1a0a068c0128105232e0c1c07b92a900c217d421582832312483c044822b0fde4cfc43787c1230e35ec8cec35b0285461e38186f706f206c407f92bd0e9e1d642268d11220e0f3a215c1b125f235cc36482872361064e0d8835f1c12023c09c91bb1a0a1d3c0d18025020a465c1838033255201840c98dc71b8a37349958dd3011210ac9238615017e37543d2828f2369064e0d8835f1c12023c8ca8139237634143a781a3004a04148cb830701ee00cc9548193050646248ce842b230e4c6c6bd519da63635e28c3c22b011201842fa933f241e11f43f78d7f10de0d6c8fc4193836237c46f792f91ae6064c0459243230e1334218519782723844069518da63a35e2708c75d1c21462698d8d70a30f37640c9822b267d382695480ff02721d3c6c78d971b2a362406f82831c12165c2768d691c17079498d4e0981fe04e49858d8d0456022c6c780df030e36743d68e088a6714dc29990fc86bf04e43ae874f06be023c8dd81a3004a0414705830901a6384607980e903a5382e208835f232a35740d88d0525524cb418388af1be2357e6e7931d1af5357607f81390e9e1bdc38081e503b6061c6b585970b2616ac27c4d058272037406f920725b922be1ec847b01164aa43a7808f0272068c07b919500c202fc3d287a70f52230c46288b50f1a1dec3de87eb115e34146aacd6f247e04f2682c74f011e04e40d1810501ee4654030822b002e00f46af8d5505060d6c8cb48af8e9e023c09c81a3020a37646ae92371b8920ce2cb8e0b0b250d7e0d880ff0e9e1d346c78d9705de022c1af83090dba17d430b8d9f0efe0ea60ed8187220e36121afc3d908f606c407f8d8f01be04e43a78d8905060d7c2c983a90b4e36621d4c74f0272165c26680610876107c41988c30f1a01f21afc0ff1b120a0c99683071b1a08ac23d808b05de037c030874d030e46221aac2f505de37620d8cdc1027206c496c830106be0ea20d8c0ff02721d3c3a683550362024c8a4882788ba365401981a283630d546e0821101fe4af409c80610e9e06c4047919503460d7c012803301ee0bfc4138597099a27ec682867f1b9e38346bd822b06b622bc09f4d05a32a37846b881e5092127ee0308d831bd2375c70a81e506b608ac6ad88af8f7e227c3f6934b04d9209e17f80ff030e0d7442184918e9e023c09c81a301ee465407f92bd00c2022c23f867f1b8a35c41ad813b0f7e227c3d580bf01ba035c6d391d31a890d7607f81870e9e023c09c81a301ee46540308de91c46356c04493190f7e227c3d589fb017d06c607f81391b2a372c03781b086ab370410880ff027201843a7874d104e165c26688af0896024c22e803500660f4c1f091791b2636846c49231008210dc2418427106620d441d88c3118a21bc415877b0fde0ff41fd92bf01fe4af435085c31a0a01848f28d8d0456483c92c8017050e09fc1ae83550922469a457c74f0272209c2cb84cd0b2610446e082110dee1c0445791951c17148c27c48af88221e1c07f80611b4236246cb8dcb0c060f6496b84271b0e20ec111827f10de1fbc13348279b8203fc09c874f0e9a22bc049845d006645e441348af9b82104410880ff257a04e43c388af06be0bfc984808925a637de3a7808f0272068c07b919501fe061c6c18dbf1bae0d6c92189fb81ba035c4fd435f8eba1d3c1af4dcb81fe4c126d5c08924850ea607f92bd027236841d4927290871dac4214d6186b61e0a6adc0611b062ac46eb4d5983ca360c6bd8c2f8cfe35c2558c35b027527ee6d991d31aa526866f486031b8922be07f88279b4218163b58d9c8bff0bd417c8dc486bf023c8dd81a3004a041406980e701e2074a1abc41f048f47243c6418783ca07a46bf91951b3903fe3a78187048e03fa185c8af1052209c1df420b82ba0de207fc0ff01be082c06e830b15624672185c0ff01ae082c06e8357185e03fc06b935901ba0d5c105830b0272061c302835f00de17fa302c74f0dfe1bdc20886030c6e27ec2ff420b81fe037c0c381390e9e37041058247872e) (ReplayFast.packedGroup 6 0x37346e98dd50a7217dc5db43958e021bdc27e874f072a2edc5d4923d1b7e38521cac74d0a7214ec29a8e231a1e48f45e78b710cf619d41c8c39507221d9c87e45ff81fe34cc299c76b1a5d12466f3879c831748840504097812e37040f09304812f47940c58dc1260a14cc24887030dee0de42ff874f0e9a0e5c04b8dcf1af6386c032822b01fa0d6c5b9876b0d8e386413685970fde133443787c10285025e1cb87030dee0de42ff874f0e9a180407680970f8e304c215867f06b6375a3e3c3970c0203b404b874f0f02165c26687c71bae35bc924829b00c603f446287bb02791f1e076839700de1d34032835b1b0610ac8fd8d75053645144628be70f4e0f0405f8d6b01b202040268d388f431e043d08d110ed60f0470147818a72462c1ad8dd2812f0e5c3a7874d12a625645b58b73089a14e4215867f089e03f46eb8e230456165c26682c102861efc3de889f116a1e043fc87c9002e0a5c0c78039012e0ab40d280ab1aa5124637b8dc10dfe18dc29993050e06062c1bc83970922373c6bd8e1b246a0d6c5b844918a663704982818b09221d3c37b870110651da652783af14c917f63a6835b1af2360c21585fc8c0303fc3a68d1f1a2e4d3c699449186ba01a424845339b824c140c585ff01fe1d3c6908de11b8a35c46f4806901da11fc5788597099a0b048838da701b23514216c04d01010ea66f48d090e9e1bfc37b874d1bbe18dc4d08b71176e2f3c1c9c395072214ec29a87670cf619d487e438f8ed20e3c1c9853286bb1c0c37b837901fe1d3c68f8d17221a48020c5c35d1b824c14216815b06ba3704982818b085a17fc9028411260a47943008843072e48143a7874d08fe19fc4cf8c130a720a6c6d888c50f4e02fc06c83a91aa118061cb920508221d3c6d98d6523d20ea453681a91aa5062e21686f70dfe18dc1cb86011b9e383470d8603031518061cb86f70dfe18dc076806b0e9e1d34248859709c21174300867f184e48f46e685f71ba9180637b86ff0c6e375c70a8e1f1c4a10e42fd8bf689230e5c248867f0ed61802248c6f70dfe18dc0768e151c4614e422e84908f6f05846fe44918e9e0e5c3b58c111bae17ec712445d8cd645fc040442d81fe1d3c37f86f70e9a347c6958d33072e19fc609910d240a18dc2fe8d28885305846ff435d81fe34840ad8de11b8237a423f8dc500ca03fc69085ff23ca369c1ae80bf01b235141d4c04d01da01ac040435d9bd211fc6e280650e9e1ea445a8837261248142cb8ddf099a0f644d0842686af37f40d8c5391bfd064e44f87b68273018405f80610f5222d43de92e9027503fe0d880ff02721d3c3a6819322920d5c96c835525c60d740ed81870b2635748ca85af1b090d763a6874f2292024c07f8139104e1d343a7809302720d741d480ff027201843a78d8f1ad247946d080df090602fc3d488b5106e37441e983e11b2610dc20f84cd09aa165c6ce435d81fe01848ca8d8f23ca368406f8483017e1e94461878d1ba20f8497a43578e9a1d3c0c99149036203fc09c806106ba02bc05d81870b2e37446ae84cd07a60f848ca84e11b26363c6ca8d8918f60104141835700f10d760d892a90e9a1d3c0c99149089603fc1ae91f51b2a373406f919523190d760d881930e9a1d3c049813906ba0ea60d1803308b90d76954835d089603fc0308da11b1e3624918848301be0a0c6e883e11b2610dc9ae8779001a099a1aec74d0e9e452407f813900c2301c6e8803307c245e46c98d8f1b2a36246c68041086e037c14180790f1a230c3f3927e832703fc95e819307524b646e591951ab2064c1d492d91b961d3c04781390346041407b8033036234148ca8d7706ba0184038842d1c1a35ec6f08089085202fc98c84911c3110a603680610f5222d43de8428885b064c1d492d91b961d3c04781390346041407b8033036234148ca80ff257a0d7c6bb835d00c201c4045842d017e1e1c23e847f1c4612462cb910709be05ea216c0ff257a4b64215806d00c21ea445a87bd085a19fc6ef8429885204f2216c7a9116a1ef43d288c30f1a01b40308d671c2a00f403a813d051e1334712861d08590ea61ae8193036203fc09c874f04220ea48ca91bb092207940ed8187248a35aa248c1b103260d7410883a91a0a46542488d5f23e912460c9821103620d741d480ff257a124414887eb076611f423f844d0f8d1fae93d82ad01161d3c0478139034603dc8dd81a51a0a465403080bf0f4a1ea446188b50f321e343de8d5b115e1fac995809d1a8601d4169926c8fd7022c03080bf0f5222d43f587a5118620243cc82ad01fe4af4141831d0d720974135800504460d6c0508d6d05a634e2457c0611ae62ac46e344918e9e023c09c81a301ee00cc0129195092227ea1d4c0ff027236846e58d8f1b2e36546c4808b08fe0ea40f28187240a35a21d4c28301be024407f92bd00c21d3405f87a50f52230c45a878d0fd60ea46b4835b0f72099435c822119d10ea614180df01fe0ea408192371aad0ea6037809101fe018413480751b0e00e40208233006e0f7c6c9435d832606c407f92bd06ba4b646e591951a0a35646e5874f011e04e40d181051aee10443c38061075222bc6f08d63011200f405f87a511861e3403b90ff0b2522be3a7808f0272068c07b91951aee03fc95e8061011610ac05f87a9116a))))) (q (q (q (ReplayFast.packedGroup 6 0x1eac05f8063242648146b7420381c20ef40f080870e9e0194364847f040602fa364c06501c20ef40f080870e9e164c2cb84cd0cfa1f7c3f088b5113e1ef43d580bf08f6343407e919c8cfb166410243bb8af24aa40f080870eba1d3c0e785930b2e166426683bb1b4a36cc95a8d3d00ca036c05f82c10f5235ac45a9205106e482c6d643bb83c2021c1de80e10cfa350c0d488eb077519f60f0808700ca0eec0d48d5308fe0b0405f8d390f5248bc45a83d90c0620dc21343bb8e9e1d341dd435d812e06ac1ae85ff0727038c22e435d8eb20f3c3ae81cf0bfe0d746d9876b1b610d763a7874d077a19f41ae8d0f1aa206a453e8a6507262a1233ec74f1c46354c29c81a914f90ece3ac83cf255203fc6918dc71b520ecc6fc806906ba37d4930806503c2021c3a78d4701b202fc3d488b5106e165c26682c11ae6481490645fd81221d6c3a691cd054d0d7638186f70bf9084607f874d1a66348468d867f072e493a0fdc35d1a5506ae3a681ab0e9a36e404b80ff03f634ac108835d82e237f2108c0ff1a5601a43ac83cf1b5e498410842978c8a2292108cde11be21d6c70941fb812e07ec14b835d04221d3c8838539092305c46ff44298eb205c41e5435d8e9e441c04b80ff06ba44340ae81b0875303fc3a7910d1a96344a14bc74f220e379429c81b101fe05c469041fb812e4aa40f080870e9e1d643a683cf03f637146e38da5072e0ef4070897f17ce2f7c2268539017e374c101c7a50b26230c2cc935083f71d6404b83cf25521d3c03283a90b26165c2cc84cd085203a4101839703f60a5c22ec04d223d0a5e2d380ff0e9e1d3468d8d2d24720ef45f38bdf089a0b042388d171a4e2f6490284331a5107ee04b806507524aa43ac83cf0e9e165c2c985990852080c1cb80e9099a169c07f8d231b5237cc22e8491052e19f40fd8deb25e605846b9467d8e9a11c46f686d317b210fc21986c889231c0c37b874d08f611346f78be7240a0de48a2429781fe348c115839700ca078404380bf05821e9c6b988c50fea0a5c156921e84071d3c2c985a70b32165c3ac83cf25521d346ec8da71bc60ef4070845d04062f9c226931108e2377c6ee843317b1117638186f71a2205341bc420383c2021c38186f70312080c3f0889f0f5602fc2269313250a48141bc4429899a01940f080870eba1d6c3a682e3039e10a41cb822b08ba124433e8d3d0566036c5a08297089a471233ec67d072e12443ae81cf0e9a0ef40708dbb17ce2994159844d24d60b040aa8d388cfb03fc68d8db71a2511761cb84cd0e9e1d346d48d4701b206a45398a6d14ca11341d782c1149e05346b9442983c2021c3a7874d1bb235146d381a901b60ef41ddc203150a29f43f0844d25410eb63d580be875301943ac8097079e4aa40f080870e9a0ea41dd83ad072e180422e85391b620ef40708be7089a02fc3d5889f103e1e44214878088bb1d641e787030dee1172300c7030dee37d42fec53908bb06c422e8d10875b02543ac83cf0e061bdc6ec8da7075a2ee40d8845d82c20de21ddc75d0eb60b8c0e783bb072e117424885391b6236dc6a844918e9e2f7c59d83bd056634f222ec74f1b52351c6fa81a90a7229b21ddc74f1bb235146d38de503520ef429c8a7c875303fc3a78d211a46346c88683970cf908460b881b18e061bdc3ac83730796344204bc74d012e032406881d50362365c6c4808b00ca0be46e093051b424b5c1dd82a708fe361c69d82ad008a062c06c876b25f506c604b80d1019203fc38186f70e9a37040d88d2b1b9e08441bc8d7b06b60ea46f0876705550ea670d874d072e2dcc1cac6bb16e908460d880ff0f6e34aa0d8cdc10422025c06880c90e9a0e540f781b125ae0eec1558767010e03fc68f8d331a363474689806508fe011406c92228363025c1ca81ef0e061bdc0d883791b8203140668601085a1c0c37b83790c021d743a681cf07520e5c22e867f228a29cc5f3929f24d511766eb8db31aa6360c1ad81a9149d0ea63a7874d1bd234246e28d451ae2369c1ad81a914b2293c1c98a60872b1c0c37b81b106f237041ca8411012e0344064874d03ee0ea415587670bfd0ea698483970f421d3c3a68b7316d619fc6b243958dee025c6e086ff0c6e1c0c3a687e7012e370410886f70dfe18dc3c39213010e075406280d1019a03243ae87030e9a06c41bc839503de1fac1d4829125ae0eec15382ab039e0ab411085fd08ba37346b78da526b236d41ec80fd0352011406c80170922027222ec0ff06b6345c6bc8d6b1ada34e422e860301b23604140825c8bfb03fc41385fd1b9a347c2fb845d1ba917f641385fd08ba48f2413c74f16e22edc0c48a5e8bfb03fc6948d131a36180c0d48a5e87531bdc37f86370e9a18041d4845d0bfa37346e28dd5072e19fc97347eb8dee1bfc31b80ff0eba1d3c6998dd71b06385422e835b1c4a17ec5b88bb725da06241dd81cf14bd0e5638186f703620de404b8dc10dfe18dc06280cd0bfe07dc22e83950f02083468841b18dee025c6e087030eb207b40fa85ff02c20dcc1e681b11a211f9e6e78e1b246a1f9c1bc8d7b06b62f445e747e783ea47f22fec35b0bfa0e5c6b843a98e9a0ea43e3c39724bd180607f8d21072e18023b3c0ed004e1d9a04bc0970e9a024499e4767803e02021cac6f70dfe18dc3a783951bae) (q (ReplayFast.packedGroup 6 0x3541ab80be86bf013404b91950e061bdc1bc8759079e067c104911e86af46540d5808f0e9e46ec0d181a501ee07943d287a9118622d43ed87bd02760d6c6e38da524821812149d1951ad635cc0ed80e1077a02fc3d288c30fb608140ff8d7d0b3606946bf81f32375067e68881851782113404592a9232a06ac07f8d1f1a4648e468b8d1b06b607941de80bf158a1ea492988b50f7a49a4073c0f90275025e04b806d009a4654047874f0e061bdc07381eb034600c4952837507824b12073c09725b201b40269195030a1c0c37b87590eb60d5c1e68375033e2f0494d92a505ca0a4c00f80e701010d5e04b806d009a06141be8bc1254a007c0189179018a0204149c09725b20a4a14dc08f03e64cea04bc04d011e1d3c04b81eb034600c414d874d257d0a6e0268097232a1c0c37b837903d646ec0e0818517821c0c14d834a8407080c6ba42c181fe349214dc171052703fc6958d210cfe370469942119bb619fc7014097809a465438186f706f2025c03480ed01020826027808f0eba1d3c951420386b637220d5c06300ca35ba04bc1851782023c07f874d1a563704699867f1a420bfc155803122f207cc299404d812e4b640268d97260a460c6ca847b07b206ac10192d923ca36140ed91831b2a019c6c682f51b1e038405f87a9116a1ef441b87a511861f6c1de8759079e0c2407f8d1900da1c0c37b821104620824139827506ea17d410281630842109c2838d988423363c18492d91b1a1d6c6c382e1055e2adc36a828b0c2e367a104d1831b2a019c18480ff1a3201b4118827302d605841a992668357013404b92d91b824c12026c1ab041201340b8815b0e061bdc1ba8d1124e20d5a026c1ab04120134214420984220e5c02681ab012e4b6407f874f0eb6348c14d820905822b6c5ef831316763494170823105250b0607f912c8413025c3ac83cb0526007c104429b81fe1d3c69991070581082696c829b01ca0234036875b06120a4c11882e101560824069429381fe460c694830900da1d3c37b870104e60da49388d17221a34bc27e8292853703fc691874f0eb60b8c88383a8809b025c03681ab1b824b64108835f05361d6c1c882e5009a03c4040439181e20c04194435f872e0c0403680ff0e9a34ac69982c10cfe07bc4d2933a853705c414d431f83da034a14dc06d0e061bdc94d815b06e9084604b81ab01fe4b6469081711bb506ae3ac81ab079e025c96c874d042237c46d78de1077a0e5c5f392e31c361aec5f44211812e06ac3ac83cf04220a6c077806d01010b5e118825a85371d743ad82d684234b6407f874d1a464c8410841ab812e03fc14d81ab1a550a6e6e0831f012e4b648f2829b035703b418081aa85af013402984788537078496c8d77060201b407f874d1a66348468d847f0cfe0e5c4d2899f053623143d38835017e035406c933b1a2607d468b835f1a5203fc96c8d21072e19fc180874d185a30a430e8d310e9a30b437f875b15be0ca432982d70bda30821afc47f07b21d344cf80ff0e9e30b4360842709a644442d38d2c863f025c1808dc10bfe03b40d5c32b01da0c0496c87590eb60f340d5831f05ca0ca218fc0ed00da10b2105d1c5053906ae03683812535025e04b81ab0407364407f81711a31025e0d58d8900ca365c04580972552363c95787590e9a0f3c6c281db077a0384101831f260a3684048847f017e1e9446188090416464c99182ad0d720aa4110825c863f362495787030dee0c7c23d844d1b2a2ee41bc933324090c7e07081db04160c7a1aec09121f5080e04b81ab1b124aa46c78d8501c2076c6ce87ad01fe3464105831f260a0244101431f80ca1d3436c86d3060e17d43f1420b81fe3464077827d23ee361a101c0ef00d21d6c3a691f70102007c02682e7055106ae3a78203220e06aa0fdcbe9076a2e220d8c3ab16e906ae10181ab01fe07ea0d5c1ab0406025c07f81b1092234ba0d8c7030dee14e40d8820b1a210b0607f853283571d6404b83cb040606ac0b885fe840706ac04b92a903c2021c38186f70eb21d341e78203019203441608dcf1be2386c6d78065077a03842c28e1903ea0de46bd928706b62d8c1cb86cb0d763784978831e8583080c06880c90eb2025c1e781ab0e061bdc3a6835d03ea0de416082a70bfa0b4c1c88da51a0e36a46d98d6b1b460d6c13e931f06bd0e4615687030dee0de468892a903c2021c1c883bd01c24a1c2268395077635bc03183b287774a1c03283b38d760c7a1cacdd71b86019413e919287231c0c37b83791b8e342c6fc92f906be45141d5839486bf344429a853b07224a1a160c7030dee0de43ac83cf25521d341af82c11b4a369c6d98d6b06b61f1a160cd110a6a14ec0f08087077a0384943844d0856018c05f87ab113e207c1d9867f0cf619d46848dc506b60b045b1871d25f90ece0f08dd71bd20d6c3c8435f8e9a0d7c96d91ca86bb1d6404b83cf01fe0d743008d2284071d6404b83cf03564aa40f0808701fe1d3c1018d2b1b9e37c470d8daf00ca0ef407085851c320ecc04a85930cfa1f8444f87ab24c602fa1d9cdf11b5e0384043875d0e9e1d346a681cf03522a142c986cb0b3246f2101c759012e0f3c0d580ff07660d741dd82030726346a1c8c67b0cea0e445b14203a5520784043874f077a03841018dd72492164c33e87e1113e) (ReplayFast.packedGroup 6 0x29363da879c93f713a446b411991a20462457d24d0f6a47bc457807693431e3c4cfd233013d25fe2b984c492a700ec03a4377827a46cc13640e581ca0dda16ec2dd0ec923ae40a87bc91af08d412d48d3827a23468f087b0919f13540a148cd9082470a465c4ad0235232626685f506a9227e44f87f687670ecc10f480b85d6202c14c48c78d4a1efa462c6ad0ec9230e2f3840e917b493403e48b587be103a458c7fb053114ce04482af044a14ca457c11b0a0604f2456c3e507c61c2a451c075235e1eaa450c7c5107e167a44fd257020122661cb829c86ef0ecc244437186e21bf41bb4893a42a108209cc06d02710d5e0f483568a670bac299418b810a062a12ec06504b91ee603287b88d9b0bec366461980de18623bfc08b0efd1de60338778912307648ef44f589ea13da447c12b2231223604492ca91170bbc991488581163812441c06724b121ee23e920881cf0764073408180de020243cc06f267521c60ec8ac290df0764959486d810a4ac2433c2f32451217607f910c80f3018403c407580c201d203dc06100f501de030807680fb018403e45e18e1e17820c7c087031d099603282648143021405040a3810a028a14cc089053106460438190832b021c0ca442380ce108a210c06708410276042809c88a7022c229441f80ce107a213c067084d1096033842484db0194136426780ca099a135c06504d5050e0318142827b018c09e413f80c604fa0a0c063028104ee031813a88a3022c228409f810a027a25ac711096912e638884b8896f1c4425b44b38e2212ca14ec0890539115604584548e6b1c3439a47398e1a1ce2258c7110961216686c8a4c90af0e8486545e38e1e178a2eec70f0bb9177e38785de90a722f44464849917a215a421c8bd11051efe46587be8fff232c3ff47d191961f4200bc8b5002d1ed645a87b49083230c86a477791861dda414c8c3108120664148818900f20a440347d990521f6241fc87b10f120de43d8866906721ec42c483190f6214a3ebc87b0fad20b64568898904f22b44474823915a20fa410c8ad11091bd646b86f4903f235c449480991ae222a401c82311451fd641188708fe7208c41847ef90de22823f5c86f11211f9e44f886c8fcb227c42e47e1913e1f823bdc8c50ef51f8e462882c8f8f23143f2475791a61d5a3e2c8d10ead1efe46487568f7b231c3ab47b7919e1d5a3bec8cd0ead1bd645886f4802f1df400b477b8ef6005a3bbc777002d10c606e806108611eb61cb81e105ea0eda080c06502011eae07e806323a910b60eb842c8f5301b495247a78aea45723d2c0f3224d1e8603690ea84e701b413946958e9a1a5213dc06d04f509de036827684eb01b413a427980da09e2155c09105550a8e04882a2854b024415242a781220a9a3cdc09121f10aa604882a88a9f1d3c2a746998e9a1a622a8c74f0aa1154e3a785528a9b1d3c2a6415180d60542055c08d01551a5e3a686968d371d3434d46938e9a1a4a3c8c08f21bd0676047819c8337023c0cd41a1811e06822aac74f0aa910be037842e8f0f112c026478187ce44da3b3c05122411d7607791f68dab01b486846c981fe34ba340c0ff1a5919f607f8d2a8cf703fc694467981fe349a300c0ff1a4517fe07f8d1e8bfb03fc68b458581fe345229dc0ff1a2514d607f8d308a671fcc14c44918d621d92218d2d500e910b604380fb034e063a215c5d5006d10a645688028777037c91b43b388ea44521d4c3c50eca1ac412d439585de03841de831a87231dcc877438f83c201941ad92cc86bf069408c43578b064a0a1aac06f08610a4e0f7859684230afc12542098b26165424e855284071abc17141ab90de20820d1d2e10fdd067e5b583ab16fd061e0aa834a817f208c424409791861f12026c19f1bfa01348ca819f041207ac0c287030dee0dd45e0809725b21d3c04781a3004a00c413983090421025e02681850e061bdc8ca819f06ea2f043ac809707963444226820905261d3c04781eb034603dc8dd91d301161c040d582032552441c0b981870e8e13dc10b8d7502761efc44f87ab017e0d5406d8d4886ab37d46f984d117562ec2104c19f058201341048069072201341048069011e1d743a791bb034604141ab419f812e013407f819f02e234ac149c08b03d646ec0e081a523a6465407f874f1a46345c92a8d131a2a0bbc03181e500860a4c04e879b118a1e9c05f847d220e34ba149c0ff055a0acc93d8d20833f067c0368759012e0f3c026919501fe1d7437b8701052634ac6f88daf1af605ac1de81771c2e0d540f98e190b7a13dc268859b18a90d5607f8d2b04120d7a149c097033e4b641aa806d0eb20f3c0268293041205ac1c78391818a02021c7c04d012e1d641e792d906aa0a4c104806d06bf1d748dd8357a2f6074a149c08b232a03fc69192391a2e346c03181e5077a0a4c68a80f906ae07cc697847d017e1e943d488c3116a1f6c3de8205027604f41a9857b1a210d5e07f91951a2e018c045874f237606940ff87df0fc222d444f87bd0f5604f405f84cd08fa165c697429381fe34846918d030e9e1d6c93a81051a260b8c8bc82b325122d2c0f98b350cf21a041c78d2e833f013407f819f1a560824884419f809a465438186f706f21d6404b83cf1a224aa40c28bc10356022c226819f02ee0a4c0f2835f018a))) (q (ReplayFast.packedGroup 6 0x287c32786a52342218444086670e2615145028d8113da36bc26484c507e213fc2ee87330b7e22fc6b587890dc61adc22f86929b03364c506864f0d4a218433387130e1a021c045855f0a1e35743df873313fa35fc460845b128e20fc6c088fb0b3e168c2bc81b51b5a15323e9c84d1102177437784b08a8b364c5068a1f0c9e1a948d088611102199c043808b1ad61f4c4f68daf099213141f8851b0bba27d42df86ef0a8a27f46edc45b1b9b379434c4daf810e022c2458497092a27f44fa85458b0615123e9cd93141a2184043808b1aba27f422d87d31b262834327808b10c2021c6ae89fd1a2e27d4282848d0d4a213440b8881011212c42ee87550de236ba6c9c667011602246e688b910c246846c98a051aea370c6ef8a1f1bb627f46e08a1b0b92116c52f8de58d260c1c36d4dc18d3e37026edc087011635742a189ed0916376a6efcdc31aea37946ef87649bcf125c2644ddf8e9e377c4fe84070ab627b26f2c773133727141d5899a9b87022c044869d0d56370c50f4de384aa0d3a6efc08701161c043a784c913fa35744f64d938116373445c8861010e199c6c989ed1aba27f42af850f118220fc2b48ddf1afe251c6df8d81815236026efcdcd117221843338d9313da157c38687bf1bbe251c6f0c6a7143d377e0458dcd1172218404386671b2627b46ae89fd0ad2157c460883f109a205c3e880891bbe23ec0548d8313361bcc1cc4ddf9ace271412a8ddd870e0d426eac5690e26172422d854d1baa1a4a6c9c087011637746c98d9913fa159c6ed4ddd8aae15644fe84971bb7101c2644dcd93be1c4c6e68a050a261cda343c6a30f7a207c3434dd98e5e0dd26ebc65d252d375635b85790ed9374e3db882d0d11373e24a84c49b9b199c2b78d8709fe277c28889ed1b63101c2654877866e0d323e9c3f713bd199e3e9866713da158c47d855f1b622812333c87713fa125c3e985570e2604cc33387350e6e13fc261840713be1954506466791f6199c45c4d77880e17c2333c7d323421584502887713fa125c2ab87510e62022c0448a1f1b8235dc50d852908b6130c68b840713be199c4fa850b2191371e6b18a1a90ef1f4c2ae855b1b8d1f4e08b8087010a21dc3a987d3037a37326e2c72f029a0dd23e9c7d3117635ee3898d7b143d21de43b81271b7f23ec1cf899a90ef21dc4fe81170e1a021c04580850f7a1f1442f87d71aba06f46e34dbd874a373243bc8771b8a287a43bcdbd10ee28142b2874f022e36fc3b28773138a0e8c6e6c12711f536fe38687c50fae021c0428dbe9b8b36f4389870d011602246e687bd0efa207c45d8dc49b9b36f404580890d5a286c35d8dc12342229c371864f141a1acc6e5cd7f128d371e47d813313d937166e08a1b0d56283432787349b87286c6e0c6bb0d0d36fe0de88fb1b6336c44cd4dbd90ee281434e85650e9e36ee4cd83ab1abe27126dbc5c90d2536d61d789c49b630ed44b783ab138a0dec6c7c77304320f3243bc12f13da143c08b8877022e04bc4f6850f1b5a36444fe808b0112167c2bc8d8f1172205c42691a109661bbc3798db10ea61a2450d8db38ad2116c2a64db1810e02246d7c3991335363e0978d8f13d936b66c889fd0916127425989f51b5321342bf8da790ea167a6d2d14f0e6d368e2e680369b3f04a447d4d9d93fa36662be85409b27021c045848b092e150c4fe4d91810e022c6ae848f10c6213c2594d8f8a1e361e389873690ef21d443b884d117612cc37687369b0b17342e580369acf15846b34d838a1e12cc08b8d8183a607e42d14d5d8ab635726bfc39d133535f6099834e9af735dc39a4d79862e0b226bbc65b13bd35d6043808b0aae15942b689fd1aba27b26b9c7d90ead35c694587329adf15cc4f64d6d84660a926b5c6ad0d62286c5068d63811602246b142cb8596092448e4d699176225a6b3c087010a0e8c0fe81ba9acb22ec39b4d638b861a226afc7730ec9357624785429ab7019441d92172346356690d800d04cd355e045847f108135562b485529aa70f7c89b4bc181e62f026a8c3d9087a352e210824700f135260f78d4781e6034a6a1c06309aa21ec8a081429a7b47843cc4d3b8366027269cc2ef077a0eda699c04101be0a3c22180789a63173c3494d0f81b6343a697c57103a534b60208437084234ae12380769a53349c84484412109349e21b843b210d34960f8810b0335348e35a84789a43173c36c4ab1813a2ac41004d1f8222066a68ec0ed1a37014c88f4d1983ca0d6c09d4d17893a15942c5854c9a2b096c19c834a9a270f7c688c4ed226d343e02380a094bf1aac52f4d0d833646e4089854c90170abc112880a913f0bcc115839706b6227a685c5b70ec910ae2eb842a9a13187c312870a9a0f02340e84d0587d60fa4385420b81120bd41cb820a9a070d6c1c791b304c90f1e1e3876499db0f0c3b24ce9a52a0a7244fc89f053931ee1118269235a0992617c337069130b607a832a985306a40ff4c278352027a610c6ad0d31304e8f091c2982317242f5499f933e1eea5fbc30306492f461818328863f01ac18f4bc18b5e087a5dcc5730ec92ec61cb81e1031d2d0636d86d91677173c34c4af187aa107a56fc6af05c9200e40187f095b70804561c09f156348cc3ee4a85915a103a539c2ed0bf21b843674a6189da10ba52fc5c90d31) (q (ReplayFast.packedGroup 6 0x36648ac89fc90fb15142968a2288d728346a789ed0e2211ac4ef87c488d721f416542d1941a11ac47d85451446021c04281bd022e0b444cdc6fd22c921f62a28a2313361d4c506846b11f615145118087010a21f46b381bb138a07e43b8886290fb13fc506854514461f6443e89f58a4a27d46b1c57f0b3d353e2a28a230a560b2a506c46b11f6151451185630ac227b450285270595277e6df846b88d60b2a4b7c69d1ad511ae23589fd0a8a288c4b7899b8a5a28124b7c4ff010e022c2ac857d1b32251e4308da688d7049c235491d892e130a333c51d1b0111ae2a28a230cce11ac502855f13da14ac6c0446b8cce15ac3a78545144611ac4f68dbb13bd199e2b5874f0a8a288c33387650ee2266a333c6b1141a1c3c6bf446b8a4e3602168c5451446359c8aa89c485971514511808b0112277c168811708d60b2c3af87590ede281450f866713da157c2868dad123a21d442691a1096612e46e0848d07ee286c4fa8a0d0b921c9c89785f0923b151451182cb0ede281433389ed0abe0b4408b89df0a1a36444fe8dad0ec2167c2bc857f0a9a27d439384f30ffb0f9c89c466793be151451182cb0ede28143b0846b0986125c24a8daf13fa27d443085590afa141c6d342cb93be0b2c6da8d6e859711ac2a28a230596251c33389ed09861bec38087430eca1a1e359866a8ccf0b2c4a389df0d0e27f43a7912885971ff4235866713da130c165870109222832333c7fd0cce2814168811713be1c443438de10abe27f46a787b70e9e0fdc41687651b8628323fecdbd05a1199e2a28a230ffa251c33383a5074223ec4e2821910c70e241e647fd93be35cc23587fd141a1acc3b288630e02130c4f647fd93be35cc3fe91288ccf277c6b9846b0a8a288c3338a0d0e1e1aa43fe82cb13da36ec1fb891d1be225ba165c4c31b5e219421482ca923b15141c58a228ffb11ac4ef87011ac6130c1fb89ec8ccf277c6b9808b010a022450f891d0d4e0c5416487fd103e370c3334d738ada36d44f6446b85a2151451183f108d6251c35a8d7313da13042038a0d1b3e1dbc3b28d638a8a358c5114d9f9ae627b42038a0d05a2130423589470d6a0fc42a28a231b3e1d946b1c74d0dee286c3a186a10b86358c31c85dd112f210c44b4d9f940a35cc4f68407141a11ac4a383f105a2277c2a28a230ee2271450f86511b8e372c2b08d9e9b971a9438786b50f8a44f43df87d7048a229c6b386e911f60c3405482e69b8f0e8c6cf4d7388d6251c35a83f105a2045c4ef808b0112218c502855f0a1a364425c8def13fa214422d882d1436370450f48639b6a1514511876f0d0e27f43a787648d0f021c04588631ab911ae168846b13da37846de845f0d0d25be8a687470e4e27d2343c3f113be1514511868712de140c6f2496f93be0b4408b8db51a9e2814388808b1c2e36ec4b74d4f8e22157c286896f9be212e2343c54514461dbc502850d1bdd11ae2a28a230982101c2358a0d0e1e1aa409988fb0d0e1dbc3b88a05138a15846b98d668d0f1aa416587fd0d0e207c3a68dc685971aa4042808905951a1e3fe881f1bd111ae1d28d9e85a337d44ef896f13da372c502846b0a1a36d42a28a230116022434383f7141a1ac46a78e1720f2348c3b282d10ee2423c4e28a1f063224726a7c9df12de27b46da8dcb140a143434383f7141a1ac42a28a23010a11946a787650ee2271424480f303a63c4c0fe88fa8d0f277c4b789ed1b962814286808b010a42e42328f4688d7277c4b789ed1b962814286855f1b6a1c442a28a23011602144a38687141a0fdc3548df51c0e42e47a3846b0eca1dc44e28a1f07420c5c328889d8f6e1e24374468793be25bc4f68dcb140a251c2af8db50e221ac4343889d1bee37d42f54df7810a022431c8a1f123a1a9c18a86e9058e1ffc453489d8a8a288c04580890b7e1bfc2e4876514361dc43518689138a287c44e880710ad37d64ef896f13da372c502850d08be37be045808508e23d4a343c5451446022c04482451bea17b46f785c90ee2286c4e283a10d0e1aec50f4df5848a15145118351069e1cfc38187649bdf1d0c37c85ec9b97277c4b789ed1b6a1514511808701161dbc6e58d5d13fa1d3c6f787649be71c1c2f84df190621f126f7c9df12de27b46da808b010e372c6ae89fd0e9e36ec3888d7f8d3a1ad46b58947105a35fc3db4dbb8ea236ec3568d6b0d62287c50d8897141a170c421865107ee17726f6c76f0ec9372e2a28a230ede25bc4f68db50e222194416886313fa1d3c6e587511bd335ac3b24dcb90ca20b441b854514461dbc0458089143e37046f48a1b0d3a1abc6e587c490c721944168db510c60fdc5068dc3143e37a6432882d01160224333cdc10cce286a431c55b10c6213c2a28de9144536d66da856f140937a68a68de593ea1c9c6efc38b0e8d36d6043808b1b6a35746ef48d58e4e23526dacdb51bbf15a44fe4db590c221d428685571b3b15f42cf496f8ae636044fe808b010a132c262849513ea160c6ce896f0b1e431c2348f5892df1bec2a2896f1445367637d85451446141c502896f8ede43943a3896f071a36d26c9c5590b4136062b38497098935ee22d8d168a8b151445c8d7a8a8b364c50691a10a8a286c6bac6a11ac5199e3a687648a8b2184043808b0a8a155c6ba8a050ad236722a2cd93141a) (ReplayFast.packedGroup 6 0x22e43df86a91fe5449e28785610e1a25744b687bf11721ce432a8960a1bb024c0488a5f0a1e15841ce870d224e44b486e80930122297c4b9829520e619744bb512d873a1c3431c912d12ba44be3df88b90e7144b6049809114be0e7438690dda1ba22e44a787bea24f1584287839d0e1a449c3df88b921ba2422893c0930122297c3518920a2430e7438688c10f8a43744ae5119876a24ba888c40f08f13f4e04680910d663f4a7b5cf6b12194436046808f21ff15d409981d09e8302340478f40a1ab024c04886a30d52269452f8998a11f15b428d8dce9fe70ed44b64fdf8e321c544b84d659aca1df27eac0c90126023c87d85950aa13dee3868f7a9f9f170c2ef4f85812601327bdd28b1ed7197439a4f418ae208640e74d8b891e12ca4dec4b3091e25a247ac093011e159c24b85529033194c495460d8c1a1c2a0dccf8511ea06e47c2802b019205444de88190a4a19da4dec7710ced20667c280c9005605440dc881891f31edc475c7890dc52356048808f0732362c47548ab91561eda40cc8d50cef0ed44be45418f6e20842ee41b98a823e1484781b91e820e7c2ab87630cee3dec7e788f9076a206247cc0c900560544049808f031223e240cc70d01260244497890912ba1edc3ab882110320e6414a90ff14be1a642e7896d12e218f412489f48cef23d47c24675905a1a122a0c1b90ec602447c2908f1e820e7c2ab870d0196024c0478b410d2e43542b489bd21fe3dac33a8fdf0cee1f1441b876b0a8119d633a867f0f8a1d5c41b881907321bcc3b5853e9ed7023c7ea8f6b02ae3fca7eac08f011a3c2c0d98fd502ba3fca87fc3b512e54356064802b02a23e1484781b91e82024c047818921aa3dec47cc9bd21fe23e424e84e10aa943fe0498d170ace0ed486c50df85c63fb60658feca1ab06e40658763012202341718fed81820caa6a8c47b1aa13f4e12a82e49f9f0e1c86a494f929e28a4353894a929f1a7c351894e9ef71d8494e4f678cae193c4934a1394261a943508a289427284c34f8a168373423c7c281b91e830ed447241b99f0a06e40ac81651e82057c7e74f41805603240a890fb137a3e120dccf8503720324015815121f626f61da896891f3023404883971e5a06b47bd41b99f0a06e447ac3b5221906e6064802b02a206e46e7908f1f0a23d410e83b511ca258c0c489bd0a22258247ac0c9005605440dc8dcf211e3e14046808f1ece057447a83b521b23d0247ac8f911ea143c7f64f67819200ac0a881b91b9e423c7c283b511ca43640c489bd811a023c4de8f669f9f06247b2c08d011e3f3c77f81b31ec926f67e981b31e09257604980910d461aa486f8972837343fc049804d02a6055c3b283cd0d3a04bc064802b02a243ec4de8153022e1c348478f85076a23944b1895d073e15740c4848f0f8a1f5c41b81b90a7e07f42bc85bd12d526f64de8968a1ff43fc88849bd875e26f2888cf85076a25ac3b9910d8756257287fc02b0192045c0a890fb211e3e1409783b511ca258c4b485610312123c28784b31096217c87ec57d0a7d43ee049808f21f312742a950eb807601dc967886ca1cb085486850df94be25b286cc9630a1e25aa837c08d011e15c410b81ce9fdb02440478fed072e41ba847c08d011e43640a9908ea1b3023404790d1824e072a7c2cf8511d2049c7c288e9011a023c847c57703a1421e39387469f0b423c7c290d1210e057c1e650d5865e0d2a843d08f1f0a421c868c0cb0192024c048808f0ebe1d643b08773135208245a089950aa21a5c4c989a50afa1aec85750cb8f121eda864cdf1096135c63868d70a10f03240158151211e3e1486389ad011a023c1e6821d02a626548438f40a18f1c9c29287710e8d423e4ac8387075e260a843c513130d3e164c183af12b13d067c28fed035a3d02842c305047209d283cd3271ea746bc09d4f138602388a11fc23f04821c2a712c08905d64a42711c23104e9387e2d585949c3b019411187769c3711fc1ec8603084d386607e8d729c2f46942b4846a9c27022c23e88409c230a3c8264e0d85f207a490d4e0981b603847144e0782560d42233c56f08ce1d92702c3c1064d380e17f8dff859e37f611982a29bf31a944fa4df78c9e178c6fad0f50e6937860358de09bdf01745424de98dca37963c488be9a5734ac20f4de180de13ea6e5c53908a1371e159809d256e4b026e1c62904f536fe3e58dbd8f3e027a6ddc83f0f89232e02488ca9b6b45246d7c6ad0d2936b622f8ee48f67110425687b300ed367e07c80fd1da51ece3d9811a9b2304448bb4d7f8ef61e3a6b9c06323d935be02e80369ad71744396870a9a9f0bac11282af0531288e24185f70841287e0f8810b02a1286e26f842e90cb07648f88140865b20dc46e8865105a1aec34186eb0ed90c9e19680c7064d28362bb80a903a5277e1c689de940b14b43a549fd94d20e8c5ed49f58b82177a4f6c48d0a0212ca4efc21d0ee20f324e2c83f11b925be29685710b7923ee231876491370e2c946487d843a0f322a7c7710ec915162b684c288d712742a742d1820a066a165c2d10596226a168c545144611ac4ef88fb0ede21f41688a0491f723ec50f42cb859621f6506883f0a8a288c27f887d13ea281247dc8fb05950b463eb82d091f7283423580870112022c6e08a1b0e9a20dc43e8a0512de)))) (q (q (ReplayFast.packedGroup 6 0x146a543358d520cd241bc0cd0b290e0e3948383106d44863598764a2331234258511186320efa696c3d51a5943fe4db831913ed27764ee85010a1a276a4eec9dd0a0627ca872c27d04fe3a92848cc2d212143763f183faa1b301bc03580691d9a396c2698ec4a1ab01ac034835b1cb534863198d210c69431e036806b06e141a623687649fe7458c2584fdf850609fc8154f9f8d6609546f983489f0b01bc0348ead050641ea439c48d22e2167c42a88729ed7030c2444f658d1e1a443164d3983b634e26fcc2ed04b91de63bc82669be30f54219841e9b8f088c6ddc2fb04cd366e0108029005e00d486b84c69677173c34d4a138c3a388a4efc0fb035a06424dec2f101b6486a4d2d17504e5263e1cb82b3134a063c0018011131d26963e687cb0ff61e7c44680050139264e29c8194931f0bac6e3498b83be03f40a143ef87de1c2a4b9c2f304d925b60358069043a05ea4b4c06d04ea00b406949638e5e1c2a4aec3f7112b170c2ee468386fa45ba196c69f0afa0cb437786ed112a1a0a196c57d0d3e0cb4490495988b611e2497c33b024a0d3a490c5590afa14f2404c6b501520b8a166c6a90742092418982cc8cef14a46c0444f8126024459d43cb870e026433b8921089e20244b8895912da0f2c046809112ba37e21e5c387013219dc490844f101225644b686a512e224bc3b88881114e0e1c1e5830d0dc925667e9809890ff3a248218437208920261da82ba889f25dc7e98809089e19ac41b4809942e288404680911426202443f895d13e920265108a290b8a1c8c493826110121b1c3044921813224847e98668924319dc065802d04e60e1c4908977124e256451049218cee02641c38093011a02444b189691242297c357869912360b8c17286970b7e1a9418682450d6e1b944b385de9243247c06589210dae1ae485849699fbe19dc04c83870196024c048896920e6429c39a88b9110225cc36b8a1d0cfe42c24b9c093011a024452f86af0d32283c17285bf0d4a09142ef49698cee032c016827301320e1c049809112b225cc36b8a5f12d21a944b64973819600b41398959125e42c24b4c92f012602340488a5f0d5e25b417182e5061a09143728df912cf210c454492f8126024435b86b9125e25ca4b1c677019600b41398387144a25f4495895984c24132497c6af0d2d24265128647125519de33b8909124e288432689e4921319dc484891f0c8a244a484c65f0c8e278233bc2bb125e1c944ac86770cba0ed44844959876a25da497c63901320e1c41b892f145e249c32b8fd3142d24be04c892f0c9e19747e9891a925f0e1c31c8837013224ac3298fd31431238639288378ee21d1215dc099135223844ac8387106e045c097898b121a3f4c4cc86a50576194c4d689df218e26544c789ed10a2208449782450bc60fdc4c3492f811a024449742bb9fa62664046809105762576122892f8d6a0b9215dc64f0d4a1c6415d85bf21ed20de04c838706960d44383824504aa20dc48648e98ee214ac3a34837813226a44cc895901820aec4d689df09110aee32986a50126024438c90f70b86269435a86988133026441b89ad13520e1c4ac87191ed62384386893321aa22e43df89a91266032c060808d0122243419483151e6a0aec83448e1925e26547a088e90aba158c470492f8abe1564470c98b11ea264a46ad0731e860acc841483793be20ce06084888aab1ac4207444f8196024c04886f90e4a43721e6c56f0ee6231219ac2490bc502661da80988667032c04dc02d04e5026604c83870126023c4be892f073a257404d896b066625a447a89630e22157c3e2883122ae259c19a89ed0af2045c2aa870906950cd64ae839d0abe1c443e28831011a023c280848d079a07e42598117039623940d38f6486670234047833311ca43fc19a43cd9b76168219ac33311ca25ac2ac892f12ba0e74046808f12c61c4486389670aee074408b8df113d90cce0c490c712d61564298892f12ba0e74064808f0b22259c964857b106e366c3e2409b813225f41c38f85013615bc3b88f4111ca06247f9892e839f1484843409b8ee20e1c0648093011e25a42b28d170aa2154c37d87471c3e0f3204cc3871f0a06e4049808f0e1a44641ce81cf137a0ed44ae88e512d643644b18563013225a42b28d170aa2154c4b3857909161bec38287170a0a44843de87bf1066439c45c84d70eda1ccc20885f70d6e18e431689708133258c2b1895d073a1c340c4848f0f7a217c40f8d5d0a7e11f40c489630ac62574470839d011a020c048808f0ade25dc7f48973052a113c77d8f9f11aa026404d81e70de20cd419986850ef61afc96f50d98ee623d42b6896903123fce048808f1fba0a54462897290fb1dcc1c3887c9fd3024c0488a5f011a00bc00d86ad22213f863778351022e12da7ebc70704b60d224b0c8310961073e88c8961076a073a4dec08d011e43920e7c599073a1c34046808f12ba239488690d912c6157c3e28831042a073c0e5856b022e26f24b0d119073a1c341c38f850372024404785611fe60ed44ae89630f7a23d442f896903124b244b389610a3e3f5c7f0829512e53f5e0468091011e147c7828fe105660adc7f48fd70ae61ab41e38767030125862898960a24f07e40be50dd8db61a6a7f9c56122320e7438683870a1e437489387190e6e) (q (ReplayFast.packedGroup 6 0x3aac23786c91ed50ea67b58169009615e46f080cf00de01ac0348019004e14d43408ea51d86396426a85a50ebe1ad435684750b7a3a9c49f82a5075238e22d2cde100d21a046af9115136e0ef473a4535809615e471e81691bc201a433c8ea9181611bc2d284cf087214d46af8f588b4b01bc03580690cf63954763876509a21dbc2d24c0b80de01a473f873f887210fc75b46798af23784067806f00d601a400c80270cf219ec7508e5509a21cfc3b285bd0d6a1ab423a893f1d4e0a941d48e348cf315e46f08069099e10cc4fb86011d3e19e439fc7731eb119e603486791bc2033c00c80270eca16f435a86ad08ea24fc75382a51c660ea61d48e788c03033c066806908de0d1c23882e7127e1cfc3b28c0b1a7e180239fc6390e7e1dcc4fc89b721a6379494b4e3d82d2012c2bc8de100de01ac03485851c82391c71e8e4909aa10cc722846f1e8e3d6687f89169e8f030c7ac4169819e030c03780690f0e05a47a38e471c9210cc7228c2d08de3d666af84889e8f05a43c380cf1e8e10dc21d8f8b1ed630b42378d5e9e8f033c037806b00d23e0c88e817a82d31e1c061806f00d601a40b48f591d5a3abc2198eab1e8e12227acc787018601bc035806909123d6484f84411e8e42527acc06b00d210dc21d90971e8f11bc364d115030105a60258169078638fa2d2c9f70cb627e212fc25f2166111485b425f8882110c862422f886e10f421d90bc82d315e40b485bd1ed5012e1178f6b04be012c2b785a50ade1b2407f8e4b819e030c7b645a5809616941178f6b04be392a740c22b04b9392e364843b086e03fc067806d00d6017c013876508de42ec7e090531a4e16bc23180df05da406485c81d90d6a1ab423a847b054a3d1c72590769c870bcc91245a58096097c03785a51ed608bc72185af203e0374036905b213e46347ac82691d013d66035806f1f8e16bc80f81d901ba033c3c987e1040a0ee461683bd211131ee13f8c7a8b4b012c2208f6b045e097c72185af0b4a1b2407f80cf018601bc7ac90171ec634a47b6d12906513d8e037806b1f7e01b475c90509c9700ec7254f599ed608bc12f804b1c8616943648ebf88de3ac275ec2bf10da4b3c03a4eb181fe1d92721c6c901fe01bc8618441216a11b472146c9819e01bc3b986c91d6216b4616908a9d631dcc067843b0b5a4242364c06d00d6017c06f86c9086e10ec75882830b5a42a485d8fcb068e16ec81d902108e200fc0ec84191eb13ae61ad886e9d6316b483146c980de01b436485ad20b91b2617682830d92037c7054e81868e40e2364c06f00d616b47e4404b845e3dac12f86c900d601a42d7804b030139fe037806912073b1c2198ebe80973dac117825f0d923ac4025441985da088c15f818b014210643ce925704cd012e1a385af0b5a16947b180cf018601bc035806900be009c4818ec31cb239d47418ebb03b2012c3b284630d6a1ab423a8ecb06520a9471c847b1d4a3af406c8e790315240e1a385af0b5a16947b18e7f222601a40378e8100da3a3406780c3004e1ad4356847506520a9471a8ea11cf209f44814e7f819e030c036806b00d210cc21c8e8b1ca639bc73f8ebf044607643b284630d621ad423a8eb90cd60ca4719808b08f617d474f80d91ed309f46fc4ea980de01a47544f63819a01bc03587010dee1d3c27c85969d533aa475084391d493af6036806905da0bac7424eb1845e11bc22f8f6b04be1b2402691129cf30acc15f8e789d4f27dc4db8317127d1b26067806f00d23b347588ec51bc243642198ebd068e11b4364875f0ee630b44db89f71d4e11c418b82e7127d1b26034806f1d8a3b342198ebd0d92390e237876484bf3dac117806904be169c7214e4b8566062a721c16f1d6138fe06780c3065527ce3b2878780d200a46e887870cf920de2ad8d8a84bf3dac117825f086e01bc2d3883684bf3dac11785a704bd155601480190aa9097e037825f106f05bc850425f887a16cc2db852901fe097c85f909909771d04248c76507b71ac4338425f81fe00a400c8491081d08be034806f045e3e4403583db1ed508be061822f087a10ec12f8f991f360f762d3848884bf3dac117843708760f74034858500da01ac02f8f971ef23d8c7c685b90b6616dc7b680dd08de117c12f8f951ed211ec1ec913d0a62153422884bb108a230c92682691edd097e07e81d901ba117c2388f951dd211ec0d4825e87bb01a403583db8b4e16bc0bd422f80d2392c41b8f6b00d601a42d7852302f508b6117822d0de90d8630182fb2436485c213801307ba0f6c921836106b21ccc37a88b6906f01a4725806b1c7a390c8c688371c7e05d472484d30b5e27ca41bc0691c9601ac0fc817b0b4e01a441b8e4aa327166424451919072485c89f921b001604f28c6c5991ed5462e2e186a10bbd46262e385ec92f30d6c4bc51878ce219bc2e385f0a30b033c06186710d660ca237cd3610fd118d617c931a8c6318d437c86309fa315cc6e748c380520064461425f810a00ec04f879d0f3249348f7884100ea097c09d4a4d83662932780cf011fa206b47884f018366069c78051838f1a45fe8f08d18a2f71c4c3b6517188b61a4a8aec35b05f221928abc35b028145562a48592a29f022c1ec91d8a28b12ec2974e1983be386289ec0cd004a44040ce4a4d813e293408d512d802a) (ReplayFast.packedGroup 6 0x1a402f8d2f08d2237c0bd84ff0a52148c29688f311ee23fc388848d0e2e198439988bf116e208c42a844709b60fcc07c84770ef608b478f46018b3205bc06e820108d303340d2802500de012c0b781c91e0206742b281b31e7a045c234846f1e8a11042218f4b18163d3a234c06b00de01a433d87650b6e05ea0e4c06f00d219ec2b7811700d601a433c817a82df01bc034867b009601ac7568e5501f205bc0e48ec308d239c40ec813d23de1f7c7b585b30e02036430047018b661664034806f00d639540ec867b040206cc300c6791c6911de0d984768b63030c00c82d301551556044822b0ef511de06c809e88d301bc03481c902ea3b0a1e2c72f06f10726034806f019a030c27f81c9094e143425685111d6e11a423b83c50ade087c1c68a08878b1554034806f0cf61d941e2912b0b621dbc6f089f888d30724253806f00d212b475b85550aee11c4234811703a511a627f806900de19ec3b284690af2378410b89dc88d301bc0348ec50b623daa0e4c06900de01ac27f8117019a00942ff86011c6a0724730819d038605ea0e4c06900de01ac72a81170bfe180471a84ff01f219ec061801903be04f43dd91cf039202ac35a84770e0211cc42e89eb13e2132c0c484691d82264c3b28ec50b6244ca42ec6b500de01ac27d8765078a16c4895470191ee3f44479447780d201ac27f811702f50726034806f00d6395407c81df027a1eec8d491cf0c0238d427f8117034a046c0c880491d6e11a476085391d8a05ec23b806900de19ec06681c90eca16c42c9460180d201bc0358e5501f2180473081df11a613f2300c04300d201bc0358e5501f201b474680cd004a06740d2811b22fe1ec22ffc4ff00de01ac6c089eb09f6162c7b544fd808606b408d44918f6a1f221edd1ef1a310d860d98ada82df3dac025811702de0d84296806f00d23b1c1ed86610cb6248a1edc06f00d23b1c516865f125105be025806900d63dac0b7811707b605ea224c04301b229321edc63900d201bc75680cf09fe1d042248823117e1ce451683db070224a461689d106323a821edc06900de1d040358e5500da25e4746436182de062e034806b02f505be034806f00d639542d785b91d8a134476141698e0a1322025cf6b06c218040b4804b00de01a40c583db02de05d4738416f80d212440b78e44892301a42dc84351cee1d042db84fd0b6612421edc18b06c205a403485b91cd9062e2ff83610c0205a4025806f00d207740c582c11d5a3aac24083d50b660f6c38086791c611c0602f808501b20be43d743db80d201bc756806b1ca2135424080cf107a109c2fa86030db63ad20c5c5ff06c218040b4804b00de01a42d983db03163ada33cc5b70cf1062e03780690cf616dc0c58e350cf311d43b2418b80d201bc2db867b03ba03640238765019e030c037806900be009c35a86ad08c60a947608e9b08fa0bcc0c582b306523a821edc1690c020d842d9867900d2245c72284351c9a14b41ed467982d2012c68584fd8af20334037806b00d200a401287010dee1d3c2fe8dd122f213f426a885d13e112ee03580690bfa394c21a8e5d0b6616dc25d45ff86c218040b4806f00da01a47468e891d1610d474a85b30b6e1d04034806d0bfe12421b0c16900de01b41b08679208a05bc7ba467982d219e47b585b70b663ac269fc577099127de39584fc8cf319e4221836102d227dc48b806f1f26302e3a083da93ef19e4020836102d2012c06780c300de01ac02f80271f72118c37381e7213a404c35a86ad08ea11f406e82a51e7a41b4179818b05660ca483d48e3857e0282373c5b91ed519e61b0860102d201bc84a816f1f1116162e385ea86c310f421b804b0c0205a406186790b0a122403690431bf613540f3848109fe017c2dc90110a4614b406e89f711c616f44fc83610e7237943734585809605a43008437087a19e4036816f1ee63e3c7b587410ade148c2c285bd1ef919e60358fb702de3d72300c67902d205bc0b486011ed516160348585230a24fa300c56f00d21614300493f99da38fa48bc16f02d1181e36086068d931e2c39c467988da01a416081691ed618062378d0a8b4b1c2437e84fc8a6b14d47568441212914d621d84331d5505a60b4856f1ed5106638b873687530d6c132416982d2012c035805f075203fc29a8f6b0cf210dc21e843b0d9216947b08fb51f82037c141846f068e44547d58fa5007e11c40ee84191de516960258169075214d47b58679086e10f421d86c90af237842d285bd21251696025867909aa05a41d485351ed610dc21e843b0d9215e46f086010b4a3e02300c4d50af237844fb86010b4a349a364c5791bc201b40358f771f62414c83284d50d9119e60258169075214d47b585791bc201bc036806b0cf2416c7ba8faf0882111426890510d92417a33cc04b02d20ea429a8f6b01fe01bc035805f0cf23f1c7af8fb30882037c14182ed1f7e11bc1a391151f523e8c22f803f03ba3f1403a8e130f1919e60258169075214d47b585791bc201bc33c8f7f1a52422422284d1211a1b2630089f68cf30bb41d4828301be012c0f3931a8a6b0ea40378169009615e46f0806d00d614d484f8fbb209241fc2dec4d50b4b0a0c48b453580de012c2bc8de100da01ac21d8fb9208a3e142688916875301bc035806907520b047568eaf0866))) (q (ReplayFast.packedGroup 6 0x70e00b816f0096070c21b803d0b66169c2db85b90b3201ac03485fd0eca0fcc2378fa11f863bbc06e81dd06c1070e0358069002e17f4234816f07b611bc25d40ff8ae61322051c1c30339017e09e87bb23520472014c55b091e12c2013c04306c100661118f68802f028c025846902de0064014822701fe05d4013804301f201b40348017045a399a00bc09500d2017c00b8e6b1ce63824176847b03ca017c04280f91ac1005e021808501f2076406c801708ed03fe0ba80f9019a01b4034805f08e238dc7148e2b011611ec1ec81d9004e38bc07082ed05ba03fc26684d526c238ec228835f8b4e14c42c8422788be00a200bc79d246647bc07f813d017a104c00b40b98a920672014c0a30172118c0148dd10186062e1ed8488817305bc0518019044e02e42348175009603e4036806900be0eec23d83d903163a2c7378e9f05da07640708d60831703e4036806900be01240c58e671cd60bb40f28d1906b61e0c3dd8e0923521dec2aa82231cd20d7c732418b809203e4036806900be07640c58e871a320d6c17c87bb0f0646a43bd855501b2088c74c8e2f1cf60d7e1af85b08317076421a80f9022e0334036806900be038420b8e950e820ef417782dd0316133426a820503fe3a4c2cc81b30a5e164471584731bcd105e07081d901f2033402f82ed0f060b7426684d521aa10562d38594877701b4034805f1ce63a3c75181d901c20bb41de818b231a081216ec1d901c235ca113c0690052022c1138dd10cf9089e11380c304530fcc24442278116021406180690a7638dc23084631a16122207fc7bb01fe4b7a0c5c7df0fb647bc42080ff882e04f205cc0a3004f030c24486010b6616dc35a89f28033028c234817502de012c06180ff086e006401384710172402c23a818b127d02e60368471200603e406183bb0f1a47840e483dd2035009e00c816f087a10dc025803d01fe028c234817501f201b405c900720063c3401380d71ff61b9c7ff82891d7902e600c816f087a10dc07f80a308d205d406780c30172089c80e8741185a461424485b319d9089e07f846f08da24fa05cc019014611a40ba816f0096089c05c80d701be3c3a05cc175045210f401e80f900be3c3c80780b9004e3ff2114c0f90cf1089e00c816f086e012c051846902ea03e433c900a8033028c0618019031716cc244401982de10f421b804b0146030c02f8227031612240ec80dd007a03e406785990b6e14a400c822906c2346406e80cf018647bc89f87df0f26081413483b906563cec4618f168453076407c8d1923de1f7c100820503660ee46168f36803316640ec80dd01fe033c061801908e234648f7913f0fbe1e4c100820504d206941dc80ab06560b74816422783b203740b7843d086e012c01e80a301f201b47b585a70b6e14a4291852d044e08a40e4847120a908a62cc80dd01fe030c036801923de1f7c10081a5015611d4238905705ba461a113c0a30b4e16640ec804b01f205bc03682271e3a41540d98c130391089e05185a70b32076427f804b01f205bc036805f08be10542de88c306c235047908f231e2a11ec1ec84d5039227e43dd87c30e724d843bd883d11721144114822710f614dc38a88b28b7b03e4792906708ee34f40e445b5899a21c220ac08501163c820c5c1d901ba03e41dd828305da1e3492691e123a221c420d84171ab102e60428223017209a42098d7e804f035c01e8019004e179c380825b0f6a0ab43ce886c8173088c13f808501ae09a43c691e123a2387409e84150172099a051c04b022e01ac034817b03163dac2d78de10b6a16ec051816f086e10ec07f806d20a642ec72585bd1a4d062e7b585b50b763afc051c04b014605bc2698469022e01b4035818b1ed616d42d7896d1bc226dc1c589f90a2227ac26286fb0e120de41d7896484c722ec94b418b822e062a051c04b022e01ac034817b08d20e1c061804b02de098c03480f9019e033410f81a50d0238e402187f50f7648cc051809f055a036c1928ea48feb01a40368d191d211a06034868101c9098e07c80cd00d200942cc85af1bc23b340f3848109aa07243e182170fea23dc2c48531033a398c0d685391c72119476540178086021407c81d908ee03643ce879923de005c420826302751b9e23780cf018630b4244846d1abd11a623480c30f0a1b9a411d0af214a19fc83846e780d2012c08b806b02fd0f6e2db85b30ec907260f384d5027905be0e486e7009601ac0b78069022e05fa0b7c16f039211bc03780690cf60f6a380c8c3094e047204ec2bf013905be0e4816f0e0201bc036806b02ea34a406f885d08823efc411905090bb037c037806d00d63f1c82d882385060bb47054701878238fa1edc0c305b7445424441c982de012c03781c920261c0480683db0c020b6c03780690cf611cc49f4601819e030c19443db80de00f478880d710460f6c3ce809d055a033c061860087b701bc0358fa301f201b41ed9004904701bc0668025034a066c7804701809601bc03581c91f4603e4036900502de19e68c183ba8c030e1c19244698096045c223c06b00d205e20e4c1c903b201ac03781dd1f92012c03481171ed6169c0bd41c981860724244422d8366466c23b41c9809618040e4822c87e716cc33c422d82de012c06e803d0fbe493403a87dd2466045c037806d00d6) (q (ReplayFast.packedGroup 6 0x229c40f86e5055e3a4a158c2b1114e22048d08fcf056a3a4a74fc2491d3e1ce2750c7331d3f43d47e74897910221347e7889709651f9e1d687e70b113a6609880a7044d3a560c281cc912f045c95642d780b20b5a28ec6ed21d10af62ba851c8563170c37282b1057a225c749c5c30d090c2e18586e88ceb1edc2e186749d17171439186b90c1309843044e8780de034a73fcd0506a939ee18489a49cf3049c1a74e77893e440a73ac317062a2b92739c319168939c618b831515d139be18a86e49cdb127c385477b8cba0c543bd4e6b8d7638fa734c37f22dd399e42f853e9ccb04c412c834e9b5314346d4914c9cc715fc6944e5d86322aea72dc3850e91396618b86e49cab1efc9a24e3b893a38ea729c30904e539361198e4c8bdf171c2f74737a2a21cda66cc48f21d10f160a683c4996f1aec3714cb3891e43f2651c31505892f165e2850d17351b2636484b49913311c2898c30990b2e842888b92949b32245268c85196d32266448cd9194532266598cc70a16322266cc5050a223252651cca30a06336265bccb70a0e32426b2c70d1ac9341e0478d0681c7084c0e980e302f5394638c871716f9393e23c80e90911393617f82a49c97046c8d582009c6b15d471a4e498af6251c8674e478d461a7c5994e458afe14246cb917a914b1c4c3608643114939062c1917a9c7f37a494b451d892a14742614e3d8d82190c3714e3ba26e18ca71cc1850a8538d62958e348c0f106c30340ab80aa02aa71ac12909952ef65de83af18cd174e39685d30e1538ce32a8ae29c6329f42ac8a7e9c5f4a6439b4e2b87e21322706d0f50e6532e63508e0c952f159c24b805d00b2132254aca950ab2157454b4a959972158454a4df5a2a21ce24b0c6a11bea22524aec6a90f7d221e1fb895d12c2221a551c563154538a613986369547156c2af8aa29c3f092487b4e1d8a1e2efa706c6a3169d382e393870a9c133b8c26a8ee88fd71fac41d4dfb803e1ea26f0c57f0ed937562af8a5a8e2b170438a92769b4717cc2f6840b1b45374e41f8d629b871c448644dbb8caa25721f7c3ed07dd36de07a83249b4343d439c4d998b861a8411bc2370bbd365e4e2859e93cf005c4f349af802e26ba6cac033234935660688d589a771a9469d4d838a1e360c39c4d8d806245da1dfc30d077d362610380d29b0715dc45c88c1109a20fc6c144f38e5613ca69ec5c50e2a22cc69e4d7f9062221a6b0c3071ab30aac01a91a484c7098c46d4d4383e2042c0ce4d4181e6122269ec8b90e6934ee327912e9a5719942e38c7e8b0b19942c24d298e361b043b64cd389fe45aa666cccd19a531fe392862c98f331fc3608c78999b1b046664d278d761b1c6554863841a218a667c6bb0d8e333a642c5090a26321268cc4a10e15342e3508c68984b0eac6124d0387ee4532657d1370c6d16c62d88cae999714342808c9684af102c12b85f0996b07ac0694cad8f7e22e494b486580c62192654c38106e1329e3528756912f225c2ef4c998a1a143c5494c138d3e33ea605c2ff065523be00b88ee980f35a46e049d7802e275a504c70f14112f062838cb4956308e418282aa949b143428785011931087e0f5821e945b1a7c3508cca94131a842e18dd2927f34043528cf88f0f1e1c49f498f85de263a4fec0d9156127e63568dd484170784105409d81c20272013c0d9004d181e38d8606937b02144de49f580ca38324f9c0dd040127c60f38d4291c70be468144db8e2e136a27ec0fb09f9097e02288e2845f08bc12f432d8d760cb24c9c1e313252576350895c92b315a44ac496f842e25ba4f6c1ef1c3d27ae07a832893bb010c69d49d18ab23662446c2f51119222e070888a910b11ec442488385ee220a43dc06710f5230e11d88c2936f07cc8aa40b983e602e223bc04308ed23a62b78fe8871b0e3447449798612370a4b9c55f13d923fe0f78bc081cf018c073408181da0202436c0d710d91bfe043874d0e9e022c6cb91491b2a02246c692d91b12301c6d086ff0dee23fa4b6c74f034200cc3a691a5009925963558db6839f1dbc0e74929824e1a0a3cdc3050f35248e301867c922f0c1c06948ff8c0618dc16548f789be354a479c23104e5237e32082490d5227d2469d2110002003c69548c386ca09da42ec23104ed1fd62e486ab0bd91dee3748de50e711de606f867c8e030f5421146e7855e0e52340c3070d1e1b5a33ed12d0ef119e611589728c0327f41cd839f14f117fe1cd839f14f517f685390b10cfe41ca26dc505091a136a2dec56d098912ee32884ba8b671cbc39683548b631b0435d8ca88aab1cb42e3862c8a7714ec321865d15fd14ee5828647195914de25d8ca70cba2bf225dc65f0cb62c5a239d1b3028111b611182f904c911a6119825a882f07cc16844138ba600da1ddc61522710dbe3478e1685ab179c02e825b0ce20b5439e906886c3044c2a59176845b1ab42ea84590d25070e318862d06de1cac0a8416f860209d2025c6031b75005e06184890386005c0b7804b00d601a408b817b045a10ec03584371f8211bc03485fd222908b603580690bfa045c72c84331ca6117c2378e571ed615bc1168de11cb6133c1b08ded13f10d8603580691cb2033401285110bfe27c40bd8539042e0674727422d80d601a42fe9112844f15dc0e941c383863daa04ec1b30139) (ReplayFast.packedGroup 6 0x3e40ec8e4aa15f2e6c1f0804ca14b36ec2888e0ca143423c2b6851b00b6130a125c7e90f8e092a2f9c6b10be5351e04883071a8d2f9617c826a978b1bec5e24b8597ca0ed45c249238906248a830c307055514762be90e710be14743b650598ae6132a7cec7110ac61efa6f2cde520b217dc8304de58bf617e48604cfb8bf6180c7ce4cf5a26e008488f4b1b88660f54115848311252c5e21984ad151118f631e8cfb162e2c7c31d8b1a96273794374463d99ea18f458a8643162518f631e864f163133d632586570cba33d267dd0a119f6191c67b50a18c82194c67f509d8cb233ea452c9e513c222944f4409b8136034a836c03f20d94266147807ca12b0a0c7d7509181fa04f2846c0fd0321422e11f82a29d8b3b1429c8ec0a11310ec21e8f98a0ef08e430b8274901f203c18d50718c221c2a836c28900e941a601d807696af1a9c3528b56a0cf07cc0cd4efb8112021c77d45339dba3b5c2998eda913f3b447698ed9113e3b6a707c1d91c1e04ea832c2eb0641418e3578f10a0bf171c33285eca0bb08e41828272a0b70f9c1aa5057866e0dec02c834aa0ab356c2109053801e005412e4fc78d563f1a1b1c06300ca0d8a828c45b1aa940ee1848278a07304bc1a84d938af6364a290c76f0a4140b67a28037023e0d2a6e2c3371b8940862c48191239e21aa80fc381042a0f2280ec37b22dd406e2ae839f0f7d40661bd8c2e85c3170c410882d05c2177a80bc6bb079e0c3471f50138e9e45627ddc05d1eb137161be8dc48ceb1c3c33a4d878a0a3eec6c34c6f80e23b3463750118a723f623bcc2ed0ef1403e0f5808f1a8d403635a8326831b01840c6500b8c3a442a803c03d01f6069c06e81911f4a01da802c8c306aa39fc01a836b04ed400e0f384d119093ffe2408df09ffb0f9c8a48db50b9e0d527fdc091060a034a7f4c47b07b2107a7efc0fb03ae06427e7c59b03ba27ca7e5c10b01711ece01e87b2919f079c4674fc987aa10cc25683fa9f8f172434a4fc581be01e24aac3ab12a93f0e241822311253f062258692995301b40358ca89f7f06249644e2f8abe143c7174de59bca1cd2551c32f0de90b86551824505220b827ddc8b91f73213488c48eb91d622fa7c0c65d062a1a9c71f48638c522faa3b8c77110c50276021809c8a431c9c2904f0f8ad63e02749c0a91e1d2a8e3508e92952b2a8c54a42578d6a095a6b0c68f1ac1225635088949aef1ac46bb425f81b6097a4acc6ad12b125be3b7896e93bb03644ee4f958aca3e527d1c6b31f4524762b3891c9f6f1ca48714e158e9e1d3470a914900990ece07483b29f6b01948ae478380c61e0a7d9c0632321224e301889300953ec60ec8c849f5f1fb43c98075000a099a70cc0871c312576387895c8a4314843a145bd8a5216f2767c1fd0ac21682761c08d012611e275dc22f1d763b0c7674da98abe36a27d5cf251e9d3ea637d86fd0229263e06d898e9f4b473c3c74ba78c4e1c2a289c513174d3e8e2e6824f0bd93e860f591769f370cfc8bb4e6d8e5e39b2450c57f11413e5e19b8d6a858b0a541624ec79d8e14142888c329f2b162c2354f93a06a3d0c15b90729f23447c0bd4e498ab239227c7c4050932132268cc72b1a3136366c682a29f1b2f641da8b789eb3024c7ac4f8b824e45ca7c4c3af07562c827c2c55f0b453e0e06080cb06493e06091819903a138ee37d8e3a9eff18c475f878092c712744b14f7d85fe0c0c34a4f7981a246da7b7c23305513d661f080369ba337445f98511180137462878f58990b03e409e42998cfe0a625cdcdd10099144e6428513173539de73b8f6e9ebb0e847ae4e779e9e39da7bbceaf20fe0a0c8244f75818a165a1bcc37302ca0de27b9c70d225d3dbe19b89629d8710d47614f6d894204525cdcb8d1726143c5cd4b8b8e5a3c943854b7796ee2e2a7b4cb9b076a2ff27b1c3af1ec30eac5b24b7387562dca7afcc4107562ff279ec3df1e892b1679e931f15893c7678e8e7d1fbe40927aec31305853d662898bec9e9f1cbc68c4f4b8bda1c1c2e585cd069e3d1e09180369e8b0ce419d80369e4b0cf47a24d3d8e1a34f278ecf251e393d1619f80369e7b0ebc1da8ad497d70c2413a4b8b97d60ed45c54f37925e0d3c19c80369e4b0a2413e8e8899133acc637d08305064132103c1d303a2081c8bb42638af2098a628c12706a12f16384837296d30eac5b44ba7978a2e9a61bcc37188231442868c6e986f3224288850f186d3c7e2888bee9e3b40fc7ef8e9c91a7019c4694b77875e0eac5bb4f1796f63c561da8bda9e2315c46f64d89820e0424385421384263622766cecd207e0a1c74e4f0f8aee348a786c53b160632ac3258cb09e031d840e64ef38ad61532777c30306553b36142828f1d11098e131917a9d971c4c255c70f12c212ac6564ec79862142c6214ebf8e5618ba75eca1f03991a26148844b0d113ade1ef83549d6b195432b864f16053ac632b8af29d5b123c2468c529bd31aec6f487389ccf399c3de44d98e3a13643b644b5822e12d2755c48701a53aa61d78c5e9d4f1cac38584138ba2104a752c7191b313a8e20084c89d4300d412d44d9a51e1362158c6bb056136662e186a11b3136866d085de9c3f1a847504d998cae387a29ec44b0a79229e24f8d6a8563193c15842b590521e62158c6a90e1e0ac43df87bd1b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b9a4f4c1db13d127be06e89e982ba3b524f2c0212211278e27689e18ed63ba24ecc1611dbd275630183d50906109a306c6130c19273e6128c76938f31241d58c02935326a45c183b517c526a61d783ab16dd26765c283af07562dc24cccf89130f2c8c1da8b349307139c275917492fb2e044b8c3b517c1253e06e81fe927713c4385492b829605fa493c1d909a6050248dc021227119ee044867a923335cc7d989018026107a478c8f1206a413413f8eb291e323c414382811cf923c6812828d1d1123867668c88914b0eac40fc3af16d920662af8561147120561d1839b14cd1a161d58ad68ceb0e841d18a42831f03f43ce87990f3e47bc04b87e10f564bac0c74643803e00d420744298756261a011c0230cea44b401184291452196c4f14429885224040114429a25a3f4c4a789091032008c32d88a511c2246c4c386390046196c3218919048a2064386839d052a02643de87b7102a207c21482c5061a1b8434286f10732062480f88f09237206448480230cb623847e988a50c861974896894f0e1a18e44d8831707421edc4868429058a091448cc6b123122782470c55b13b12296011865b127521de1be88769033206401188e1012602440478d550ad21c142a88c210af2253c04780930aa61c1437d90f900461cc4065802f0c7244dc36c862d114a192432d8a209223123428284b292131ac42b984071d8524064f28661124d2386500865d123120660118fd30ceb19d448d865d142d19d67b38022837302340488202804706e4011802f226e148628f812f1fa106e601181b9005e14842e791388a43024c0488c20837314840dc86750ad23f5233aca2b01961b644f78a03091e282c2be80c90b26157c4d688e10312240440c869d0d6a1ac4517895114321aec14a839d0ce920662bb88190a1a27a2470c0930122023c7f18ff90cfe3fda40cc55f1d860fc47f94521804600bc89c8023005e18e439291370a4a148233dc2f50f0514861c587488373008c01786390372148489b45558e2239521c1c5650ec906e648481b912a2155451583830ee628bc011841101961b6435d8e1521da28bc359881914311556357844e83730e0c4d68555037228aa2aacf41120228bc065808d0122023c33982950d761b647f28f3303520874804438393aa0eac4d642e38d6a44020dcc2e31255026e0498091167500b637e87070c59008e0dc863912e20e0c011802d0e52032c060808d01220dfc195867b0e8900b604d80230e520e0c06580c10126006c048802d0c720c9419b837f06921d144be825b0ebe09d45a0855481370e0c47040238716008c06480c10196026c1c1891092fb18e463749118c72032c060832b18de238648883ab12190e0e31c8383070e23841e54971925628bc32f89e885c744b44ff8a188413035c87541b98372082431c89090e5220cc3b79180837308240dc86390aaa44b406586d8841306e431c8209225a032c06480230182026c36c8630841308241718fd3037124264848a2e85c7032c06083cb064908260dc82e312fa06e448f82e3019600b44b889a904f6271c4c1899d0bf608224b8c1b9123e26a44b880cb037244b436e802d04f626645074971875e25c24d4d12d01961b64695499d8122023c74d83971cc126662fd8de492fb25f44ea42e3811a024404c86b305c525f64be83a7135906e648f81b88bb73b5c2ed8ee0923f030400d911e866716542b28552841302440478e85072e397a0dcc333123e06e431c82090c8218ec4958383139e0eac4d44209943226641c183ab138506e619982091bca17ec72b899d037228724cec0930122267272bc0cb0db5379606586db019600b413d80931d1e024472b8e970bee28744cec6ad0d2d06e60dc80cb005a09ec04886730dba379472b85fb12e20ed44ce4e579d0a19fc74b4de5819600b413d80931cae3a3c6f2835b12e134860d4820098ff12fc20743339d1a18e463f872501960ccc6904c7f8e4a032c0608093011a006c048802d0c720e0c1bf87450ebe2d041958c7f05c63f5a746ca19125627fe3298a2e8cf71d7c17142099d1a08240478e6101223a6c1cb89ac8413023c73080911d36024c760867b0196032431c872507161d143af87610ede113c5a082091d923b142a889fe9d1b247c74686410c76249a746ca170c8e246a4ffc67f13fd283e76485f91d19247e48f8a0f0cb227826d1c6b11b453e0635d8f80a2e71ac42f541698ae6101c0b48d76a2bb195438b8e0c94d34574537855f14d145762b085631801419e01984a30a9b3554833854ca2b3311c2b08a789c1b383444a51558caa42928a8c6bb0c9e1c4c3a887331bd20b8445f4aaf9542157c557513d8ac2157c54c5133a26630342b08a6ca26715742ac8a6e9c6338c42b0855d18b944be24b84010b6e1512896c0910126297a895c69f1ac943fe1d285610f7d43f63528d70a1eb03e40f3813ca1d315248994df78d4a37da42dd1c910b5438e1238fe8a1b30bb413350d5a46611da869c1dd004d433e3c68074a193079464250c5872605ea7e4c0491f911c8e35785cf0d291826391860885c30c3417050c389be1e022a3c3ed0a8e4692860cd55082f105c2a642c5873a0b1285fc339069142ee19390b98d6609548c450b78d6617b285ac573080e130a7d5cfab006d203e8368289101d42ce2be917a9c97) (ReplayFast.packedGroup 6 0xa3477586171dda187477184831c4e10940098ee903de01ca212ce27018a034413982311dae0a2476e832b0477389c76f82891dba0f04039c23b1da9004e77184d51dda17d40ea835302821f0c41e8425084e01cc007801305fa1e0a146ce27018a0344146828f1dae3b7c76e88f306d23b440fb911b1da9052606882750c2e218c77181490e0140160fa81ef1da207dc76a41499dd6034413981491da2401426a8ee903de3b5451781f6a00b034413981491da23bac1a982750bea07540a087c3227e20f43c98a2f1c4e10f403d800708451c0606882750c2e3bac4318ee304e60d4c2fa81d51dce10e40a48ed109a605043e1913f107a1e4c2118701000e3b8403d917d1c4d35463808ee08db33bac36c8edc95bf120c242847f1dc63ba48618ee4884b135421243c386a608f60688c8904e508ee0fb8eeb1c4e03140688d3715be0d4c479827304f23b7c76b823d0476186c144870b1dba30b41e1832921e2122256fc1f71dd6389c06e80d11a6e0e5476b82891dba3b7c36c8eed05fa189c771861d04ea42148028edb099a260c0448ee9090a219236cc0c501a2185c5e886d7210a2b7a313c1d505fa120c2a384d51dd207cc7698d9f010e1e0a2a3cfb310ca02240078edb084e17d4842439581a21a0c47941f79c4e03740ea80d103ee3bb41ca8547051a3b5c4798f1323760d4c2fa8ee3087a46d477481f31da6367c3d590790f8644fc770883d0f2601dc003842108f636b22a3c39503ee3bb471380dd03aa03440308d370db20d4c9638ed7007e40ec139905d00ea17d4313862904423b6c3c6924d22ea3b8c17a8ecd24a235442408ee51dd2151c0f9867311323b4a36cc1f71dda389c06e81d50db23b5c01f88a300ea3b4c3c681f323c23ba40a084cd09aa3b8c314842e8db307dc7768e2701ba46ec771843d236a01f4774878d03e64784601439583ee3bb471380dd03aa034476e83bd051e0a941a991f90356204469c8395055a1e6c36d86d91db618a433983971dc614cc76991b503e63ba2152ce27051e0ef417780dd11e63b5c01f880f055a0abc76d82390f421b541528ee30bea1a3c6a88ee483ef389c06e81f71da607cc4f051c3a0da3b5a8ded05d01123b6a8ddc0d10c52388a8dac0dd03aa0314068843d09aa120446982ef05ea3b7476d8891859e0ca20fbc2fd03aa389c04381f71dc617dc241843d0d8a46f414682311dad07de0fc8137030a07dc04382fd0d6e389c69b91bb006a08f4118823913063b5c1aa828d0c5622448ba847f236a3b928ddc0fd05fa034471391bd08fe3b948e191baa38b1b8419051c387ce075406880cd0046389c69b88f306a641e4770805d22163d6479286231e9e44da8dec0fd010e07540688138a3773b5c01f828d114646e61a98272a36f0974867c841000a433a8dacdaf0a8d46be07a8edca35b467c82e51ab85d63b748d3c0f524b5467e1808edf01da0e0419546639dc20f54331519d86b604043f8883d09a61c028cdc443232f44e41ef8ee0a32b0c1476d808906023b741848eed00c60ba442087db01a21dac77485950b3216bc76a9191877a08128c6c1e500c60d6c1bb921b2486495c008826c86ef002c0068376a30b0ba41808ed904560d6c8c1c26d2366262a8c0ceed018e120c242847f1dc63ba477291810b9e36ba8c0d14922ff162c244517b85be0abc1448ab89fef0ef442087db252206ac1a983690f5a3b447698783129e03dc7c44e1b83b62102112c22505e609fc1334de5899a13546f24dc7899a03bc70d8ee31fee371c2fa910593ca44127fbcff70fd9371e6e39157a3ee3b5a876c013002a04f48d982669c37133417d860320ee386c4ea90eb94423b9283bc839107644fc8d1813d203f00441335009899a3b440ec8ff3a2fa3b84077911f1fe63b8c4ea88391fef44fc8ab4ff380a23b5c4ec8ed11dbe05c476a81d905023bac111802107763bb417d9139226e17d4266835b08e609b27f2c61d22713f8e03480ed01a53f5e21d85a71dcd3e260d2819a9ecf49344fa8ed89e83076c17788409d9b022417a921a95eb3b1457a8ec982ba3b7a762c1651dbd3a6e0b1815b15eb3b540a68ee71d3603d40778edd1c4e060c1de836907020e1476c828315ea2b9c2858ae29d3705340a4806b06a63b9c69b89d91c4e060c1b4836d06ce3b6474d8ee31d83341489b4e9b816602f421d847b09063b94776809301a60c1c1818edb1dba08ac14182651d2f46b403e4e8f84fe3a3676f83691db135be4568d6e9d0b01b469b906d00ea3b5c01c8231008200dc4568ee09d03079473ecedf06d23b42730c9d91da1397e06386da9caf0ba417582ed05e23b6c76c90771dd938560af8ee69bf70abc76d4de582a23b42644c23104760d3a55ecedb1dae3b7416f82af05162af2511cdf122fa3b823f5c3691dbd198e2fb8ee10bb610d451187eb0cc531de6fd911e98df23cc76b4c259cfe3b8a601c7ab1da5115603287af04ba02fc00a8454970b02247404b4183aa07740ec8ee91da2169c27085948f7309ac3dc91d10002433a59dc1711dbd2b5e13e82831dae1d747134a438c06120c90b9257084200540254a399dce28be0bb8ede945310dc510c45f1dc128762a49148943316bc2ca4a17a6363b42507c2271f95282e0f08ed29007200c1334a0385123b5a500cedf13ff05840b28e270876)) (q (ReplayFast.packedGroup 6 0xefe16c82da87233b642fa8edf223a381417f82ad1db6219c58d867f21d50e3e3f891d1107a1e34210800700f50a6617b8298851b421476c41f7947203bc13c8ee316763b540348005071e3bac011843901a60e4476e80e1077e0c241838ed91db6076c1de828d0bf6390c3f687e103ed0efe76e8eeb01de3b8c77686e122fa47dc76b828b0cc50e4603480ef000a3bac01180d31dc6496c1818ed919f618c41468afe871f03bc13c8ee316763b5403480050eba3b5c1c78edd1a3a247c77080d324b60f5421983031db23bb40ed8fc313b23b442698ff2871f45f43ae80ef04f23b8c03480051dc20f5421983911dca024c0698edf1cae2cec76a80e1061a3b5c0b08ed103b2134c1df84831dda0c241838ed91db60b7c13e838e877f3ecc20f439184f23b8c77084331cae2cec76a80e1011611ec76f81611da207642698918871f0abc55c427993ca44e413c8ed90c3a3bac0118069000a03bc8be91f71ff6496c2f785db15790ae61ad847317c90a3614082851dae1d9c76e427996763b5489b84ed1da2076426691390bea01a400280ef03aa3bb41dd8eeb00460d6c0698141060e1f0476d826da34619e20eacb3b1daa3b440ec90091b8d032617c8ed8802701dc0038420800b004c76c80c5000a389c0ea8eeb01920a048ab426993b2389a064c0051c4e031488f8021003a47dc0ea8eeb22fa176c77080cd019212246d18afd162a10fc25d852d1dcd07560028e2716763b540098ed91a6e088476e82ed01c20752110c0c501a20ca46168391091107560098ed904da3ba40a481d5010e002c76981f11da209a41ad822084db09b40fa8ed084db07cc76980131db20d6c1c78221a36608820a4c48102923b8a110c0131db20014713875d1dae088c068846d04da09f42fa8edd185a1dc433741d5800a389c0098ed900ca07541d6913f13b23b441108ee903e60e3c7694221800a389c59d8ed500263b641108fb484d3001471381d5027a08862688a38831701048ee4149890a11f477682691dc900160028eeb00263b640ea80c501a20be40a48ed103e207d40f68ed31dd23b5404380dd03163b7411082790fb607da13cc0131db201940ea8e1310823b9424284811dda3b8c134c3e7077508861dc8c2c8317052476881ed1daa03740098ed903aa031414183bd031607de8c982048317052476881ed1daa03740f88ed3010e07d477480131db20be403281d50fba1f6c3f0922710823ebc15c84810bea3bb413c8ee28293004c76c835b05f2075406280d11a6e07dc1c7814902823b4c76a81f301ba3ae47748c7b1dba134476b89eb1dce0b640c541f780263b641ad81d501a21f0489f91a303ee09fc1418ed71dba3b7c4f5911d059e3b5476d80dd011208ac33c86cd0bea445c77641f780263b641ad81d501a218d4236810101be3b5c76d8dff1db900160098ed9050e088406e8ed503da07ac7688ed306b6052447187c1227e00148d1879303ee17d45f242218442004c76c828703aa09a477185fb087a0be482a4269877e3b9404580131db20a1c1468ee904420754313932704d201d47708ed7000a442c2fa825d1bf20bcc76e862f9c063b6a313c08b00263d9a1dfc3e700263b64143863901a234dc3fe8781228617d422f8ee10082110c03c878d23a2390c76d83bf22921274212c23f05550efe2e7868f0c5d08860098ed9050e02cc1468ee908fa3b9411084431441088615c8eed01660a3477484811dc608843c6807c851b004c76c81d505190ae605980bd00263b640ea84851dd207d450b4221a3a202f40098ed9057217d4721826704d63b6c11083bf07870d6c76843bf81a207d4774847d072b3b941b7c68f05550ae692880b300263b640ea82791dd20a360fa86351da109e605980bd00263b640ea857908fa3b941f3905b142e07c47698e1706de19cc76d822b113108f607080df1daa2cec713423b85e24712107c0df20d907de03d8443087a06fe770910b1dc505260f681eb18063b42009c0130fd608f2009c1bf07863b4400981d501a2389c0a480dd03ee3b9c13c8141227e1e4c03e8075088a10ec01f8eeb1dc6284c76b41bf945e08ea0a4ced503de3ba400981bf029208363b58eec837f3b540f58ed30026034406680c91a6a08c411c8ed71db60e5c1078213041a2b7451a8ad50ac20e8c0df87d90fae1d5c41282b9156a0efc16f41f79c4e004c06e828d1dda052411882391dae3b6c01f80750f2a20440fb86e70db10a367138adf051a00fc1ca8ed6851b004c1e180dd03aa0a3403a800b1ea50a36030801303aa037417e91dc84f3389c00980d11dce13442698ee91dc607cc0f790051da63b5477580dd14260f0c451803f1dad08ee768823d06a62cec76a801303aa34dc0be836506d608ec6448d0502923f947768eeb233e0bf476e80e10dc20ef4190880d23de3b04266814084772cec7738ed1047a0d4c76a8ee309a6249c3dd87c10f86473c0d5883d04763ba42408a2284773b8c11e835316763b5400981f31b3e08ec11c814904f23bb211dc1f31da63b6c1cb87ad17622b640fe858d15b9004e11d80d104e6007c062911f002509e61a98b3b1daa034431380e11dbe3b741c08c2c84770df476f407389063bb2009c0d11c4e004c71182791dae0a247478edd1da208ec6164013851a3bac30b8eed00263b440fa89e08027) (q (ReplayFast.packedGroup 6 0x185477584ef2361012e0098ed103ca022403180c901ee00cc0258ed303463b941328ed906b6019440e921b076e34e423e83b91daa3ba447f8199220d099669b804b1da6044408982f3041700cc89c41a380963b4c0898111006634dc0d18ed905e644e20d1c04b1da6004c76881e50112018c06480f7006608ac1ad80650fee207490d829d25820edc3398313143a040477487ed0b0e44fc09f4065a3de495c0a188c90cf1012e0098ed103ca0a4403180f70066061403281950a62012c76c822b04ca3b948a48673113e082c14281a307763baa132c0f700263b440f28065032a0324044853100963b641ad83571dd208ac019826506aa1334921898b089a33a2132c5f50cf21fb43d2930d1a723b52025c0890192004c76881e500c60a440c28265075a44fc71287ef006600c40258eed065a17d4311861d1b6a3bac77286e10cfe1b3a196c0131da2079406480f7006600c41aa84cd248609a61a9827680970c24314804a84cb004c0198031034625e4314833f1eda0d520d1ceed090a11fc7748ee51ffa36d4383914a80cb004c76881e50522022403180c900661f243e591ef075a006476c806522720c24019810da30244da032c0131da203dc01980250056001406980f310ce3b5489b85b51c4d012e13d835506a613344c540198f9a06ac3fd87c924ae08ac1ad888d04ca0c4c3d64013819203dc0198d37021604340878ed3010e004c19980191dda0c0c18383091dba3b6c76c823d072e019402581a31dc61fac774868b1dca264c23e91c68347004c00c8eed06063b741848ed9034601940858ed3060e3b6c1cb822b047a0ccc04380c901ee3b7c0b08e2713fe057403e8ed50f1a1e4c3ca83bd24a2025c42087e110220c84102829d032a11ec19641a3850609a2025c01300323bb41848ed9060e3b6c11583031dba08f40858ed3021e04340648d370bea34243068ee31dd60a1444c81a304cd0066199801302163b4c043810f021a032469b80191dba0bfc1808edb1db2012c3f484550bea390c4ec8e27050e3bac1c8860f1dc50e4676c806509064b7c06e8ed50722385222ac04b0026006476e83011db201940858ed30666021c064870125be276476f89ef1c4d012e0858ed30026006476e82ff1db60e5c1808ed904560ccc06480f70066489c8e7829d032a19cc33f8531234a3b9200cc10f021a00cc0188d3700323b640258ee305e60d540a782768097006476c823d13b2389c2418031021a043c0258edf02163b4c1998087019200c41b482770bea27fc362404b9a6e0a3c7758edf06d209dc30d907080332b5c11e83330026042c76980870066115477484850096389c3318ee3003217d489c4019847a031c00c91568cc708f430180190eba3b5a025c33300ca042c769808701924a448d186631dc6433c02546638066051c89b4455806611542418d111dc5115611e833300ca042c76980870192486c0198d111dc6280452143338216282a009c7710f96004c10d810b1da607843318ed9010e043c08680c9005600c40028d370ff217d4684860d1dc63bac27788991db60aac19986730d1e3ba477284810a72115244cc1e1019203dc019822b072e2e14721819508f61fa42988ee5244e4694339829c89df001414282871dba3f8c713433385561a34347870b0e560ccc27785968ff31b6c009468b86aa1a2c49d47eb89da0d523b8c033021a043c009810b1da6078404380c90cc63b64032821b075a00ac012800501a61fb4018933b01de3b7471382830ee23b8c23d8ee50db617d4721836f1db51dc669b87579a1244e210dc0250056001410d4013804a00ac00280130437035406940139dda086c0a3870100660d547718edf0cc63b64301806502163b4c04380c903c2486c926921702c227fc0098e268e0304340858485090611fc7748ee31dca452c82d421b9dda198c76c8065021600cc380872b0436120c89b8ee284373bb476981e1010e03241d687cb0fc21dac77481e101ee0094015800501a6165c2ca85310b32086c0ca8ed507560812380ceed02163b4c0f086631db20194043810f021a032407b8033006234dc38585cf05563b6c11583970e020a7433f8ee50eae0eb43e581950a6246923abc10d021600cc24284831dd23b8c8a591368e03021c06480f70ff2489c3e592df032a120c23f85311dc6452477246638fd61d5a179c6230c561c2a064c2e90062032417982728c4303d40778edd1c4e10f484c42f385fa3bb43b88ee30cc6032407b802b000a34dc1a9833f113217d431087011e9e043c2528ed10b2e3ba44f88ee50d1e0bcc76d489981920ba401882748ee31dc419f8663019200cc69b82fd05ea3bb476d86290d1a3d3c1aa4867804a00ac3e1c0ef01a51dc606482e90eaf00c4139466385d200c415586628e0318845d342f3a3560bcc76c468b8d16385a36cc2fb09aa180c8c146cd890611fc7718ee5012621e2218c1d901ee000c6cf8f890861198e17a8eda8c4f07944f48ed088e70a0c7e24081800a0c0c7f1801b010111b607a81f71dd20014034891f041a0c0c06940df87aa120c21985f5084220f43cb804108723b5406f8ed907222b5c76e40df80820f5424184330bea108441e879708da3b7406f807688db10cc02084391daa0c0488e443981ba01da1c8cb3b1c4e03d469b8ed9072209fc76f8ed71c0a) (ReplayFast.packedGroup 6 0x10f41c7407b9c4e037476a8ec91da208f476e83011db20d6c14383031dda17e417f8edb1c8647443c687ed227e02bc15c813b099a000c03d84431aa63b82061c02301a502f6002806d0f2a20443c680610046034c92d83091dba3bb411e828f1aae0ec411d404b83ba384a012c59b2321006676a8e27004a006476e806f1dc611ec77280b3017a01b476c8edf019e030c1ad8c7b1dae0ca416c84610f0d0096015800500ca0092015c02f0126008c7728eeb08f60eec771401980da0062012ced51c4e3b7401280b301763ae476c83bd00960d4c01585990b4e383c10286db00061f7c3148617249a3b8c844843880570d4c76a83bd1c4e009405d80051a6e16542c9802b099a1cbc24e8ed3028245d43e081ab0f5a3b6c155868d12c60d9476f404b877a389c01280b3017a0a944798eeb1dae185c40786d51bf500ae0028d370b2a26dc772847b1dc618a44c18274804b0c2400cceb91db1004e002802b004a004c768804b1dc6006476980c90906120423d8eed1dd23b942a49107136e3b54755830906063b6476e81f71d72389a064c0191da6004c76880c901ee00940158005032a3ba40d1814302723bb419680d301e60a6c76a82dd1db904e60a181a300263b4409c8ed904360324025820d1dc5050e0d181391db2012c77180131da203240a1820b1dda0836301918c8287068c09c8ed900963b8c0098ed101ee02bc11e8edd06660c0c17f81431dda3b6c3e0860304d9082e0d181391db2004c76880c901ee0c1c76d81e506b636aa0d1c1391db20654774804b1dc6004c7688005099a134c773820b047a086c76e85a706660c0c17f85911dda3b6c30186790df2068a105c04b1dc6004c76884d31dce13340ca8ee9041607644f68ed48417004c76884cd02723b641ad81951dd2006476980050416022c77285490b2d082e009820b1da104e609c81951dd20c1476d83091dda022406483011dba08f40098ed100c607943d780bf034603dc00293251ae5068e00c8ed300963b8c2988549110a3b9209cc1951dd2086c00c8ed300963b8c0098ed1019203dc012802b006200146a48ed501a607640778e27034613342698ee70b4e16442a48ee5011604e20d1c04b1dc6004c76880c901ee35cc469808b086e43aa0cac1951db2068c11e8edd0602086a0d1c04b1dc603dc0098ed10346233c8f781951db2079c26a80630192490c7668edb060a0cb410641a3832a3b640d18edd047a0d4c0098ed103ce012c2bc80191da6044c018827704e627dc8ca419580263b441ad81951dba012c771833f1dda180c13280131da2079c26a80c901ee086c1bb924284cb012c77180131da203dc17f8edb06b60994467433f832a3b740098ed103ce012c77184d5019203dc181821b1ae60cb6018808901160e5476d419580263b440f3804b1dc6135406480f7047a0cb47768d7300620652196c23d00263b440f3804b1dc61354064827b8c062b5c08641958112022c76d8ee5060e0dba086cd5b20a6109a00cc10d00323b72086c10d1dda0094015816f800a0196181933a803300640328ed900263b44012802b000a034c07780f31c4e3ae476a4019847a043477680651db2004c0c28fa91da2077c0258ee3019203dc00283071db60d6c1cb8019065a065424085311dd2165c2c984a124c904360328ed900263b440b78edd047a04320b7c16f00963b8c0328ed90c06004c76881df01ee001417f8edb045646141cb835b0db2133426988831dd23b9c3f491cf06be06520b7c21b00263b440328ed9021b0d6c02583551dc501960188065021a08f40b78edc821b0614032810d006209a419641158b4e1642086c04b1dc6004c012802b0062001424184811dda3ba4184827b01a60cfc08a84a509423dd2032c013030a3ea40188065047a3b743d4830108da30b419f83751c4e0f0406e8ed480cb17d40328eeb0c22185c086804b1dc63bb41aac483065b004c768808703be082e07b80c90f0504360258ee31dda120c0098ed103be021c03180c901ee00cc002835303463b7411e905d25be1ebc76d91cf107a0e5c0ca85311b5e469477283d91326109c9928ee880cb06140258ee300263b44012802b000a18e403283090436034c079862101ea03bc76a878d1dba47843d58353054901967d4802d0c5a1c1408a404b80ca004c768832d06aa389c086820b00ca0d4c0098ed100c600c4314861d0f5241747768eeb1dba3b6c370823d051e07940258e25074e20448324355802600cc13c91372286128451784f6821b082c032835300263b44019803106b63b64314905d021a09ca199c0131da200ac00280f524b60cb61ad8ed880cb007403291091c4d01960328edd006644dc25084cd2272004c76880f7065a137c77481e7028644fc11e85f500263b440648d37212a3b64179862902223bb476984851c310cb60328edd047a00cc89c85f5226e0324773832d227e1e4c84a8ed90c3a3bac2229098865b004c76880f7099a04fa032c0131da203dc019806506020bfc76c8edb226e44e426685f5027e09968d9867880cb00ac0028878809702240098ed1019203dc018800503ca012c76e80651db20c040d187830d9a3bb4314827483470c0401891b880cb004c768835b0456012c76e81e50112018c06480f7006600ac03287f724360a7433986cb1dda0c0c04086dd1c4e)))) (q (q (ReplayFast.packedGroup 6 0x1ff488583270272348a0b7c1dd03ce3b540af8ed08293032476c85f500f63bac0a48bd11dda180c771910b0cd61ff409c86b108f105260648ed900f60c8c2fa800502023bb43018ee310f200bc89c40c98bea01ec77583011e264214194868705c901ee011814900f6008c00285f90bf63bb477183031d0d01ee03d80811c4e01b476c828700d6032417c820c80f7008c0408e27000a01ec143925b1db101ee0b78eed004618e40408e27000a075412e8ed90c624d7c0698edb00f60224721925723a21e3403e80811c4e110c2228ee11dce23dc56f89f51dd10976011800524b5075601181d50293052476c41f79cfa37920eac16f1dda008c0408e27000a0bec9af80d31db601ec72191d10f1a07547718483038507560408e272336020403e8e26838710f433e416f804605ba040c1f701de0a2c2fa80811dc6070c77681d51dd6008c59d8ed500d2004c002823d22fa034c77082e906120c1c21a83d51db23b6c5178285011208ac72181db1dce09743f8919d107a3b4421184cd04d10a2e07780811dc60754775828b1db217ec0e18eed00462cec76a8069000a11b476e828522fa034c7708307086a3b6c51783bd1dce2bbc8ce829b07910a2e0e18eed03aa3bac0118069000a0c243e1408181de070c77680811dba0754775802316763b54034800501a60ba418483071db23b6c142822b220a17d41339257101a1b9c8ab41c383aa3bac0e185f50bee44147714281855e0c7213cc91b223d070e13c8ee309060754775917d1dc210d41ea84211076468c0e18ed905f60a9407781d51dd609ac33c828505023b6c76e8ed705fe22420e1c1c3059609e4771848303aa3bac8be8ee1086a0f54210883d01de019c59d8ed5210a3b6c17b81db0f5e08f476e83011e2609d41558fa30651070e13c8ee309060754775917d1dc210d41ea8421242e019c35b802316763b540348013000a18c41458051046200dc2e8862d03861cb476892c720ba076476e8edb047a3b32145c6b703aa09e43188ee309063bac8be8ee1086a0f54210921700ce2cec76a8ed70bde0aac8d68edd047a1b84145892503b60bc490d42ab83aa3bac8be85db01de008c002925b157909e63b582791dd10a961ad8e608537058476842699d3605420eac1d503ef11b476e41d583ee18e40808eed13b203bc88f8021226e3f940ea41f79cae08f431c81011dda27647688b3b1daa07dc774848503b23b8c88484d5003e014c7d98ee113aa0f5476c84270bea09a42a3428d83ba3b520a4c005234d00ae76f81491dba0c0417a808903b603741a9806d000a0da4768802b10ca19ec6cf808f053621e4704402b81ea0c0400286cd24b600ac776414985ea0a4404481db01ba0d4c0368061002600141868265051e0a2476f8eeb1dae3fdc118828d055601dc0a48ee100ba0a92155c06d002600e40208ee1054b3d648058ee508f63b8a146c3bd0519052621b844102923b8c7738ee90c3a286a146c013000a1e343c9881b0fc21eb4136c94f1f123b4a132c1db06a63b7411e8013000a0ef41328edf06d20dac1b28ed11d0a10c47a942659db6023c76983971219091e0638e231dae1e5440882651da20da412342658f1a031c7118ed70f2a20448f08d3703ca091c1a9836b06ca050426684d31849091e36a8edb01e61b9c76a421b850608f445e420d9da2079450b414389063b9c178823d0876050c76d8089041a3b6456b8922841b3b9c21d885d06d23b4426981e51231050e178823d0286421410d41bf887611040df41d583aa3b620d1c5c90be101e601f82f1047a248c03c8ed90f1a01b492881a284173b6c0ed8ecc834700141788d4f12463b6c7fd8ed8828710ec491828c8203068c0778e2702863b747758edf0202082c76c828305da08f412385f50c2a3b8c1068ee70e8219c4132867d086e3b842f38ed70446099c8e8878d20d909960a48ee900320992106ceeb0c2a3b8c2fa81a301de389c0a18edd1dbe04041058ed905060bb476a823d0d6e34d4106807d1f5e1de43ca87e1017620441de826c848f397c0d1420b818e185c36d41a39dd6001410581431dba0bb477581a31dbe040476a823d048e3b9c3a084890cde169c2fa86151dd23b8c0a481dd021a1354132c1651da1091e7758edf02863b740d182471c4e040476a823d041a01f43c987e104c909b618d8321040a07fc35383a50b3a23e2132c23d091216640ed9190848f44240bb8d1b00423b9c0b08ee107763b440fb8ee309f610cc2698af8834700140d1821b95ae3b62080c005167603cc71381010506082e76c81a38612185c4b4410184763b9c079823d0416086c76d878d24a2040476c8309034508ee079878484372cec713807d041b110421d8ee1032a3b8a080d1d1020205741e1420b9676389c079800501220c1c6a3831f00de005c7688ee302ea3b9c269807d048e3fa47728681035717d422f8d508347001403686171ff6388c36b8edb1dae19cc6a7419587be0eea0a1cd3701ea0c0c09c813b9dbe03d46168ced0d6a0ca209cc56f09110326011823d1dba0014038807b10f23b8c06e8ed51da203242698ee7019f05d476f40c99da2008c11e8edd000a01c403d88791dc610f405980af01624cec0368ed909de17ec8769077084101ee713823d1dba02cc181830105fe3bb476c8edb0bf20a1c721807b1dc6) (q (ReplayFast.packedGroup 6 0x3b540c18edd06d20db41b38ed91cfe0a0c17681db0bea1ee2015c5090a1e310a003c06d000e3b8c037807b00563b6417680811c4e0a0c11e8061000a01e4080802301a60c1c76d80890186486c5c2924d0bea34cc8cb40c3800e030c7714079800e3b8c06180791dca022c064807b00563b64176823d00f23b9404580811c4e018403680071dc60a0c2fa910b03163b82064c06d00f600ac76c82ed0102389c141823d00c246da061c00503ca07a40ed8ed11dd23b542768a1880f3001c77187fd0bea3bb40038ee30f0201b403d823d00563b6417684cd231a278c768406d80f600ac76c82ed0102389c141823d041a02ec0038ee30102389c03d802b1db208f4009800515ea054427284ed1dce3ba42428eed0202111410d87df1dbe05740128ed4800f004c0028007017601b403c84cd15ea0542003c02b1db202f403d82ed0102389c141823d0026001433e843b1dce030c003835301923b440a884e102be0a3477440c981860204713807b00563b6414182ed017a08f433e843b1dce07640678ed4800f00ac76c80bd0102389c03d828305da09ac8e8878d0fe220f4061823d0cfa10ec7738075000e2d042138ed5099a057c76881e713da3ba2061c02b1db202f403d82ed0102389c141823d002600140368079099a05441a987b8817b180c05e407980da01ac061847b00f23b92061c07b00563b6417680811c4e0a0c11e810d04f602f62fd81011dd901e60408e27000a47cc514807b00563b6417680811c4e0a0c11e89231dda040418385fb1db6390c3f891d1107a1e34211800708e501b603d802b1db20bb40408e27050608f47688edf00da17d403c8eed020210f40e184811dd2006405e828306b62f943f691d1227e1e3409f800308e502f626981751dcd01e60408e2700f600ac76c8ed105da0a0c11e80051246120c13d843b099a135477384151dd101b603d802b1db20bb40408e27050608f4030806d1dda180c24182cb236d01b603d802b1db20bb40408e27050608f408085fb087a1dfc77286811db63a5c721402b81860c1476d83091dda01ec11e80811c4e00ac775828f0dc201b476b880b019219fc4068ee5249a117c6998ee080db01ec06183091dda00ac77586e10102389c147806d002608c403c8fbb1dc2110c5814079846201ec0408e27051e030c1828edb06123bb417480cb00da004c772867f017a34cc770805d006e0f7c1f28ee30d3610f4580402b81860c1476d83091dda01ec69b802b1dc6187467391390ffa0fac772869b0cfe01e442e8e6d11863b7a03ccedb061a02047138ed705be0a240a4402b805636b406183051db60c24776867f0056037c065807b047a0c340408e27027204ec76b853300f20ef412e8ed48277179c42e8e690cd904e603680811c4e004c69b82891dae3b7c118885d06d604e2015c0811c4e3b8421b80df01860c1476d807b061a00ac42e917b1dad00ae0408e271dc210dc02080df01860c247768483060a3b6c04482e900f600ac76a813b05123b5c76f8175028504ee11e80811c4e3a040c640df81860c247768483060a3b6c04482e9019601b403d823d0102389c2fa861b0c2209bc09d8ee508be3b8402083d5086e037c6a5413b9dda3b6c044830d0102389c225867f07b21a6c06f8b01086e3b8409d8ed705be05261578abe8277004c69b81391dbd037e2fa8483047a02047138061002634dc1448ed71dbe04e4770843701be1084773921702ca486c0f28ed082730d046b740c380da01ec11e80811c4e01840028d3723e63b9404581391dc6030c23d83d9051e0a2477581011dae3b7c7768e2311e60da41b2836b05e217d43088ed10e16079490d92170842109c43d843b086e13347748ee71dc23f5c3a09144827301b400280d3005e008c7f28eea818701b400280c31dd2034c0408e2709123f5c48940c380f6020471380c3087a10ec0808ee71dda05bc17883d908f6022c11e80811c4e018400980052436485c09c887b03ee109a09cc2f1047a020471380611aae1e342fa8e232385030e23d808b00da01ec11e80811c4e030c0808eed05e207a4362818d0bea00fc7118ed68187001406140c985d60a0203dcedd000a01ec775813b03aa3b640a4806f26be3b6c11584890272040477680c9064e4034156820b0fd2489c14c888d1dca3b4c3fe8eed0e4628744f0420b864e02047138d37044a3b5c6f682550ce10756180861d12d1052603d813b02023bb4002806f26be3b6c17b8139019208ac0a4846308de3b94770847f0cfe0f5c2298845108e495c3fd8679076a0a7209dc0c900f634dc77181011dda075409c820b0276120c0408e2705fe3b6c0a4846308de3b94770867f086e114c9b1842084170f641ea90ea83ab07549618ed883ab3b8c0408e2703aa3b9422f8ee1086e3b8c03d81d51dca117c77083d502023bb424180c90102389c030842104d2485c143832b1daa0bfc06e820a850f02047138d3704fe0c9c1df8ed683ab3b8c03d81011dda120c06480811c4e0f640ea80dd1daa09742108835244e0cac19382ff055a3b6c115829884d3120c4498fc3045618bc76b425d8102389c21d84890b723b9a0eac08b00f6040477682fb1dc6120c0408e2700c20cac1938edf05fe0ab43138edb252219fc11588b0829334dc6768ede8193032476c85f502923bbc77686031dc6) (ReplayFast.packedGroup 6 0x193c32d8bf5073e2a3a202c11103410f9628f9136825b048409680368647075c19143d18d4e396217bc50305ed0f160eb900687871c746f043c188ae419a162c6a305890d5e3828356877f07844c743b785063842105c74d04150ec635a901287530b4c8b340ed81da31da1cbc0f517ed0e562b98ea287231d34831438f81ae41a21bbc4cf1ffd0dbe0d38fde86db1aac608436b810a3bea1b4c49521410d9e0f8919885ab1a84765423384660b521afc0f9115d0d6e3928cae86af128c71d43558d4e1dea1a6c74f12c50d062ad8cb2867b0cf42e9433f992615fc64d43338d26245c34c432d93be124427e40cf8a92033a194c05922d10c8e06c8d208643077c848431f860e1a3c6b6431d825e020218dc30d0dd10c16295916c86034a6420c42fb8466418217bc55f1ba50aae1fb82ab1a050bb62ae81891ccd0b662478d8b0a7e045c74a42d78d4e0ae63868cac855f170430442ab9afe1772152c74f092e2a5c46b42a38d4e328a14ec69f1bd1092e1258cff0d8e3402125c6bb0d8233f2022c27d04460afc022824a85371a843548b5285330df4816812b22dd0a3e38787111915030e36080c2851b016c63f428b8c8e3a2a143c39720790a061bf8c2e84f70cdc73b426f8ac229120d1c6ab034509b642988a90dc509ae19888b284d345bc133c2d7185d0996292908684bb076410042478c2e40ea11ec23d14820e6c51f423d87420e745324239874a0e8c5a6406f80de3cf2115c4810b36133c20f885b0a2902ce41a878f083e02cc03b422588fa166c2c4421b81f61eca106c47d1b95082e357854e83ef105c87c41e99b0a095403c41e5820a067203ec2550ec601f46f9834e83ab1294251910283873d145cd870a837f2da45be41ab8d5a45c20c6c03505460aa4183822c8317143c6b8416f8bae00520b2c04701b206a46df819082bb00c400e825a82933d141a74143881203fa0a0d057203104fe19b837d02560d3209dc37d185d04e619b83c4821b41cc1cb8ff082030e8c1cd8a6c81bf158c5454005800a3cec78c82af1e61033e0f9859081932fac34a40c38d4a18ec2e086e312ce177205ec0f50911020628f8dce80fb101420684c11e6d01ee19d81231bc501e635985f080e71adc7e3406d8ce23dfa01fcf0107a100661d0895c802b116c610400f84a604d41a74007955e158c2b08cc6800b001483582b72061001615f82b32051000e3568d308003000403c82ef1db90006003800301e60002001c0791dba02047138283000a3b62000c001010200547728ed5007e3b8c0078ed11c4e01b476c80030f1a47848e887810ffa13342fa901f10e100560078ed1010211fc23e801880073b540368ed9001e3b440408e2700f2001c76e8001007e3b8c06a8075002a000c770910b1aa617d42669095227e21c2036c06d000e031c63780811c4e01e476e800701aa41b43ca881100e61b9c76d40738f2a204403c8edd00da000401f8ee30daa1e8430e8eed00e63baa002c0791dba00040408e27000a280a036c00106a601b476c800f1da2001c0408e2701e603d476a886f1db901b61a9803f1dc602ec0078ed1000e03540408e2700da3b5c07980f51daa3b74144906d23f209943c68811047247840a084cd19ce3bac03d88631dd901ee00380f51dba03cc76a80738dc2222a036c007018e00fc7718231001e020413a86291dda2b7c079817a807f003c76880070102120c24080f300333bb400c8ee8800b08c400380c70102389c13a80791dba0a3c7758a130c2e01cc7714001800e46bc00280811c4e0004144828300da3b5c1188ed88003001c06a80811c4e003c76881e5000218d476c4001800a02047138001007e3b5c1188007004b031c1394001801e3b440f280811c4e018400380d50002477200ac0811c4e01040124001800a003c7688007018e0224000800d1db6005476b823300da00943c691d1075223cc76c406d800e031c0408e27050609cc76c4025800e035404080751c4d0056002800f1da202047138289002a3b641ad8906802b00148de40138b5643a2002c007235e00540438ed300160d4c0078ed1000e02047138013000a03cc76a83bd1f124aea00ac353001e3b440f2800701aa020471380611082486c3ed91ef001e3b440f280070102389c009800501e603d476a8edd0f560ef4136400f800e03d4036800f1dc613947738edd00f63b6417680811c4e0a0c00380d5004a00540df87e10bea3eba012c0811c4e3b7403d8ed904361f7c00ac06d001e3b8c2768ee909ca3b9c76e800701aa03cc76a81dd0049003e76e807b1db20bb40408e27050601b4266807d0f1a47248e8800f017a099c00a8422801f01f43c68edd00f63b64176806d099a0204713843b1dce02f4270800f1dd101f60408e271dba01ec76c8283000e0354500807c80f701b400380c71a6e053403d8ee309d213c44d2407b80da053476e800701aa031c0408e2700f61e348368c6e80f701b40a68edd099a001c06a80c70102389c8e48edf13fe05944798fe91dce3b5c772828920da06ac123400f8902472400380d50102389c0308427001e03cc146884080db004c00281511d1a01b477180bd00f23b7417680811c4e0a0c0368ee3002600140a88af5000e0354500867c80f303d4003406d9d8a004c002815115ea0d4c00380d50102389c69b80f301ea))) (q (ReplayFast.packedGroup 6 0x1f0c1da87cd90fa37423e1c87d0a251f063e083b510c221343aa875317da2fec5f887d3091e20dc1f881170aee19ec59b82b117f21d343568d5f1b3a2fca33dc5770cf51f06430884d0eaa1d4c5c68b6517221f4c1ce848f106e15dc1f88b25022e19ea3dccbf50f530ed45ca40df81be1ea454447ad8d4a3dca3d5cb8d0ab62e4234cc69916ae32923d4c5630aba321a3d0cf631f191e562b882171a5e07341c9836702f51a363468d30847f08fc15445418e1e15023c5c56104f11e1e1be877e8f0704bc43b477f825e45ba3bdc143006d1de6529855d1721132626485ab09361264129824d006d1a1e40a868717b11dc681c834b04a6093438483950dc91da606391248aeb15d46c084c50936081a33bc0a9040d176e33b8bfc802f005c2ed4121802e0482252c0170949128e00b84a28c63005c31844c7802e131a182c01706090ca600b8328825b005c0964333802e0cca14cc017053101f600b807c8293005c0a441d5802e07520f4c01703d1104e00b84128ec7005c75341c3802e070a3adc01723e5019600b80648e03005c5c546f9802e3612373c017201d1b9600b902c8427005c10946e1802e3d2a36ec0171eb109ee00b827a8db3005c7a246d1802e3aaa367c0171e491b3600b8da28d97005c9af46c5802e223a35ec0172205034e00b80d2806f005c01b469b802e435a311d18b048a188a33ac67514ee0e945a246998d521a945ac42c586260b12346c7810c6d1a2e1ce8d648d0f0e6c1cf8a768d031ab422d85691c9d19fe14a82a28aa334342a8467d824e283233dc0a91d2607442258e3881bf156c06f405380a6462a33bcbf50c9e2fea329cb2505c6294a172c6b501520b92170c7890d4a0b843724633852a215a315c55b1a75188e05e84f480a7014c444442b802e10aa223c569118901ce148807288331ab48094389802e04c47a3406981e2302a00bc447002e3dac1c4806885771a947ce406b9b4a358a00bc9e71ed6005c223821d13ae01ac20c4017888e005c15d8ca912bd0aee22383b5057516ae2d5834e8bfb04cc6be87091a7d01ae1c3844680d314b4223806b00d208740c045678ace379a2d5c709099112ee3578764888f12ec1be84468603142418045378e3209e227ac0a90d6a0b9a057c0af00ed0e362b1838c85b3156c16c44bba18e111e4d783af12a910662238117002e01ac0348181024e13fc29188ef13b6158c20c878b12210f962b18d86879f40cc301903687971a8444b438d8a0a4462144c2891d210d960978676860b0d941c6915b06761c24182812f1bba0e1c2b984c900ba00dc7c78d1486cb0e348ad833b0e120c140978ddd04a60d92016c7070dfa1c0c38486331cf600b21c6c3cf22b61bf41c687070e061c24097838722de00bc065809907ca26941e58fd30ce218ca1e7d15b0e1204bc4bf43bf8d261a64183908a8577456c384812f01fe04bc6ee805d070e45bc15d915b06760c141e78037002e0efa1e7c12f22b61c241ca43bf930a00da1b2c395006d0c1619c915a85bf1e044b242758e520c12139c6bd0dc5072e2ba84ca82ef173411885ec800b03bc002813f809e447a002c005004a0d42090c08f196903b60d483be813704fc88f407f9e8606cc80a4005804a05ac0028709069d014e40382c480a3014475a8537194a198458a405180a232c484e8b1e80a312ec29b86531609001600292d920ba0d94179400580a205dc1c981710c56009413a85ef00a61d6c3af82f30e860d9407682df079e266400285ab16ed014e0bb910900fe058431186290d2a014c3c0914922fe13d2029c3932212007c00e817702c205c40b5862b009a0bcc1b2827301a244dc27b809b03a615ac029409b86ca09cc068804d1a3e444c6aa859280a745dc0e5405184ea009402983df00a205ac0bb91390cf644da028c3df00a601a4028910b013609c488f80c1028a00da04dc0ed0136442a028c3df22720144076809b80a609d4012806907be19e43158629226e125428f867b024242bc8ba80371eb20244046802301360b7c00285fd129519ee7e88679881e1ac48c4405180a6447c1ef85b300a601a40608f2506e900961188051004a447c0638e230c420144118861d0049198e042808b1e05191e3dd87e307f918ee1d184a08c6b0224042808b1e5518c67368faa8c5f437441a462788c223ea310c72d0c35131e09684c68c3b0554341461b86fa0cdc1ba44a58e9e1c2c251c4a5094600da1f6c3ed1f2d18361c383c88c1331d47588c8289df17242778dcc8bf70dbc7d280748baf1abc2eb82a10d2909e6386929284eb3f9430e803504f2031c13a45f7a26a3afa2edc091122d174e26883208ba3031424445b583ba079c7d345ab9d6a26a2012c025223d167624e84f6819b347c20280cd0ad20f047a24075807a037403a459781120bac90d4591959a2b4c2878ac884870a84121458988b6000a2c3cf7d185911ae23588b88a8f143c41b40eb81d647da29fc6a1057114ce29986570cc230e2299ce3315d91456532855d17bd13be3688d30898313043ef44a189421da2260d1ef064112861d583b514a111ce06b895288db12542a2446b909a20da22ac8170731113606c80a0886b10c41d58a68886345642b1855f14fd108e6858c6a88432f2c3508bd4883f1a4438542f585f20bd481e4417893a11ac69284f4882b) (q (ReplayFast.packedGroup 6 0x2f721e5c48d15460f2a438cb47074a29e2437c9a90d52266237acd710a6e2eaa1b4c495211e0da4092876289531c342e1896109521bd2433cbc30abe2e92432c74f21f612743b148639986158454e45e3848a0d1c71585e290b7157413c485390a6158c2ad8a5890a72e7c2ae8a54908f2a042b08c68908729742ae8bb490772a042ae8c5e903b2e8c2af8bbe903728f42b08b2a82870ce409681430db120666218f9d14f51c5e5938f9d14791bae386877d04f2210c37587170e3217745d6481591ca15844b547fb8ff629c41d18be2901f315c4888c488ff70e6c1cf8a808bfb1aec1e1449b826617f469f82590935124e2ae8bba85db124c2c182ec8c1318241d787fa901b20342af85631551203666085611535202e10e8182900f2efc2b08a5c8ff7192c5e5865715a11fe63fc8a9f0ac233123fcc55f0ac62ab23e1c8070f851f36634855f18910e9e3e683a715011fde4068a37074228c23f7c7ef14960e8454147ef87460e945a847ed873a2f82098c34906a204c436c477387121b641a5469d8d3a0e841cd8b208d3b2d8c1ce8b228ca729442b18b7a8c93202c5d0856114a9176e2ed8b2d0d422cc22edc6a30d522f2214dc29b197231ca29dd13d0bb632fa299c80f10322c1a037c06f0a750c762b6831c8937094434d430589361af2037c06f0c72192432983050a66192c5ca86570fed195635a8bb88ca718e4329864900dd194e32a83050ff1020609680808c93171c3f743a7874a2d3a182c30500df18e432990b900de0e9c647865d15ed0e9e03786610cb62c22037c3a700de192c3f68649075e2e62324c65d0c961fec3f6406f8ca601bc12c8251070e171c01186390fe21b92037c64b070e01bc32943a78c96198432d864915e62b441d38ae08d171a2c1cd83a116851a2e5aa839d17d1192632d86610ca619243b98ac115c20e74345855b161e1ac4809468b8c96196c330865315a21c6431c869d0a223592324c65b0cc2192431c86530cc2196c34e85110c962b045688ae10e321a2a037c6390bde008c1a4835100b601bc016469d8d3a2c748c4481198da2f0c1d38c1c901f158c2af8a3a901b0e941d18ab69017158c6ea480787360e8459f47f98ff214ce1d785328ff70ebc56347f98c962b3c3308b948fef192c5638655159d1fc62019172821f043c1ba47ef880e45ca311c5610c45130e34d84c28fd73bcc69247d38b961f4a325c7eb0a751926588855f161114ee32487310a762c0c3258caa8c93198432d864916311fb6571865d187d1fae32985c7004618e435891732312100c14c40c9a10a0322015c02b18aa1414623429984a20a623f4c57f1d9d1f4e2e6812c8f9b0e841d18a488f872d3c1ce8be28d030f84096423d847a1a041cf83a516691f0601a802104b51efe0a983708f7303142ca47ad874629aa3d5cfb911b11ea61f891188ecf0e8459e426784ce0d2a36fc5730d321314261840102591a662b984990d3604b420484ca8d0f346c0bd4681874608f233dc3ab15c1194e39880508c571cb41b946238afe1c346d386230f7d05160a280368c471b7c72245dba27a158c5534575866e1a0c1be86c5069115965bc8a53171a146e1d18f9c88db127c3b1444787e209142fe441784a600da20ac51b08d90cfe3a785651abd0aee19f857d0b063252148c0a921a108663ba9100835f02a42ba403f807e0c143d0403f9ed201440d78291007e086415d8653007e06bc1488219057614141da84ff0a262e3c2b282b0857713fc5f68dd10a0a15945f782b19f2a162c68b84171a4a0f9c27d421984321ea4329873911720ed45cc82bb14a508665fa8bed17f6299c35285631ee506be028803f0ad606bc27f87a1042a049c1c381d30726060a0d7c1af007e0a443d087a904320ed45cc42198ca61a947b9855f076a1d3c5c982190ee6405c2238b96835f0a4401f8bf517da2fec2ed867b16ca1c7c352874f1ae2157c5f981af0f410a46158829117fa0e7c5494291856210541588291007e0ed434387550ea62fd45f68bfb14ce1f341d28739166e22e445f83b10d6a1f4c3b983f10d022fe4170c6bb05c10ac61588bfd073a2d6c1cd8c41042a19f2158c051007e0ac41cd86230c560ed41c387c08c573b1c3158c368c471ea43118653876a2e32311c739117222041ce839b0eaa1d4c3e983f1076a06943a78b79164a194c054877312b2188c5cb42b197ea2fb4158867b8a0a37445f7862b842e049c68b84651a5d0ac65fd87550ea61ce445c88810fa60fc43d0862b0d022fe41588623166d18ae3a9874f035f08643b99017088e2fe201fcf6900a206bc01f80df0cf60ed43d0803f035e1f0c315467b97ea2fec35282b88c57037c3158719076a2fd487e8bfa835f00fc0d784158bb610541cf8a90835f00fc3d081af0f9a0e7c5448c9910fa2a320d7c03f05220ed401f82910e321ccc45c884d0f422fb45338bf1106e045c0d78387069610143388ff085232d941cf8a52807f014401f8f68851f1adc1488dae807f1ee43d0828f070e00fa315cb99172a1eac3d6428f851e1d9c38c87330cf60ed45f68bfb0c562fc233dc8b910c221346458c9d0ab6123c41b80291ee6045c1f8867b0d311d9e1478b99172a1eac69d403f89fe08540938c51030605f43b38367007d1f066c785128f733da43d092971172230441f87b90f82) (ReplayFast.packedGroup 6 0x12d40a4428b98b60a2c573426b8a5215b40978db084c30ed4532418584aa22fc41388b9109a1c640c28563071a24441f8811704c201e211cc26b18ae08e4624806f0e32141439988bf0f120b6645e8c7484d7170c350823900561c64037873512c243dc45c830505b2136c1b184af04d50d8e42689110ac62322182c71900de1cd445f82390d6a00fc8aa82f785c2313a11cc06b005614a4097856d098a132c1b2871907e21264097806f12c2270c41d84090d3201f414d83a704f101f6126814880d74334015871900de1c3439988b9118201ac03e8431060a1f4c11c88b304f108e6438823905ee19d2182c02b0e324334035807d08620c141acc5ff2256316a198c3f103d10c16035825500561c6403790cd00fa10c4398830522562a1c62783e507e2111a182c2550862433439988b9109a0c146f187070c021ea403c43058862433439988b9109a045c488860084c31c1c6f141859862312c1308ae480fb04bc182807d00de061437a43059c62101c2b3407d80fa1a8c49c81b5880e05a41ca830501fd061611e807d80fa3f4c12a888f1bc63e3c20686d880d701bc38c90cd06621ccc45c888100d630cc62b8dbb188501ae0158331086201bc38c90cd030a1bd40358422830b1c648668431030a1ccc45c884d036a10c439988b711721c341e5806b188d0cc638c802b060301bc0978359219a0c0419843599c62159c1f88961108d0cc603786f50d4226a2180c12f0ff61d4c2e189611b420fc412285730b5509ae11e8278836b31a440781b50afe0c020c2c735116e22e43868a7b15020f2c53c412994ee29ec53c8359150500ae0158571042e1c64037826b030a04a409381d3039a287c1c9817b141a22cc13c855b0be61602164c4030db109ce3f886bd0d99072e3a785710d6609546f18765014a052437091870e1216a41f08ef2825304a42b882170e32049c0e980951d8e1ccc1398c4f117222cc5a387ff1cea22bc16441858e3201bc0c284a71d8e1ccc45c8881007e36ec4d4418584d600ac2b882170e3201bc09381cd030a287c13980e31d8e1ccc5ed88af11720cc422a40e38ae2085c29481cb01c61a1a16ccb471d4a2b92139c217141909ae0158571042e1c6403787550e6a22e4426826b025209cc763812703a6073450f839302f60d8c16c8c5b16923e0457342d98ae222e4430884d0be6126c2c182d88be71ac43a783da8b032d2c5748f8118c9111e35891870be50d8e2b8807b1bc602940f487090e060ce41f886dd224212c42d48ef31d590c6e122831a84e73c54094c571042e04a429481cd0396287c20680e31f2109ae037802b042e09ac13981271d8e00fc50688870f8509ce037802b0e321cd445c826b234231247638899111109ae2b88217025214a40e98471039500ae4b8826b00de1c64223802b04e60d8c2af818b2256316c246888311650d8e015806f0e321ccc45f8789189e1a7c374830d1cea2d1c12a84f484e701bc38c844700561ccc460883f116e204c45f8789034a1d4c2c0868901522234379848d06c626e462d82730fda1b8a344c75300de1ccc460883f117e1e240d2868904e61b8c374868b1f0a1afc0708315126a24dc39b47ed8dd21afc7c280e10e6d16063aa8753034a310c4da89b31862160462745a38fda2d3224dcbdf073a2d2a135c447093601bc38c802b0e6622e43868c4718aa31a424685c304d62f8224dc06f0e32111c015849b0b46312462b818b091a32e4441c0a91119168e037873311724684350889903162d1c46b868a893701bc0158733116e22e4386875509361f0c44483cb17ba0e745a4449b8ea61ccc45c91a1110602a46248c57091a2232223d0cd093601bc4d48719088d126e203849a8b0309cc8a986e30dd2168c2c086bf2381111e70f844712c10a2e1458c5891af1a8c74f48d3919e298a28dcac90a3628ca461cacd118628ca467c3190539228e36c834890233e0452047cd940e359c47e47378abe3e1439b81dd237d1a2e5758ae5156e2b541ce818a8d13313c345881080d313d403482e48c171ccc45c8881112a0fc48c582450b861a848d0868916a917163e688a284c31714130841b0c1523265208249146d230e2b08f7286370c6c27a48bd8d3e32da459c6a30d3e2d52458c775076120460378b5510221a8c0c548af97b60a545a348a9874e0a6c7ce8a80914701bc3e18278913f10dc75948998d42220a1acc48d0e320d6244bc48b0d911b867e986b30bda1c1c37048839c3e170c7068819848a0fc434444db910620621acc5c51a7a106c305835909b51b8673286e091270e8c1cd8a4e91230e8c1d08a3c8fa72d2453d8c550d4643fa0b4cd7712121f4c0b4488f925e07a403c8707001d050e3848142807f1cc401f46cd8fe21b3224dd10d09350f363a683cc878315a41e047f18b961fc2331c0870cc50e5624c8394911b157c6c141e180c247720c5c55f0315063e0f0818e83c7078c810435f807a0d7a112c1dd044907de24e81f6911703847a042f985f2463243bc50b22b91eb62b490c080fb3f4c03e41e99fa607a2210c4210d4a1a7c5e4468985ca1a2474945ff8bfe1eb443b48878eaa42943768886911322245a3839d17b522261d0839b1671221652883a5164508e611c8a7e91072d241d28a7a8797170c1e5487b96c60e7c528487994fe0e7c5f048778bfe))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc2ee86ef1b8505d653c855d188901f61e086ce80f735ac209870080a713d417282ff084900ae029802b16e62e1a029c02b00a605d403d852300fa155c0e582b110a501f6015807b02ea01f403781cb05aa1cc47e981490592045c08f812b06860c0413981e9057219bc1f890af0d3e1d8c5d28897174a14445cc41cb80a601ec2918217024e0a6a03dc07b02ea00ac151806f0ca61d4438987351172159428d81cb0ac6144446941cb974a0b14467407b8546155c03e8053005601bc3988217024e09ac0e981cd20de13fc03d81cb0ab617cc5948bbb1ce20a720e5c06f0546155c03e805304d613fc10b812703a60734398906f00f605d40158b7b174a072c59342c5973a142c5c642a3854605d403e802b00de0b1416ac2f71c8e0ae2162c1490e26047c09583010e6a07a413c88b907e21a7c4268a63174a0e345d742a380fa014c015806f0e62085c2b8812704d607340e9906f09fe01ec18d41cb862e0a720bac1b500fb00ac029807d02ea0a8c0e58ba30ac629720e5c02b00a601f40ba82a30ca61d443aa806f0e261cd445c81cb0e2e366428d41cb8e6a22fc3aa86b5058a158c0e5915114c50b161708ba4854726a403e8053005605d403785c3024e1d44389873521ee22dc122834f065e12a411ccb7b07562d9a0bac5570a520d9418e812f09960fc407188430ef221dc5d4855d14ad038e18e80e280fb00ac037807d08420ae203ec02b00a60a8c015805300fa05d411c830485472e0c1d183a114ba029459642398e260f820bac0a50d3901f602985290ada04bc26583f1063a00ac037807d0bb6038c17b86ea80a7014c1518557005601bc39881b50c92049c0a48d07047209144338175100222ec289873882eb05d42af8b81165618cc5b64175964e2dec3198b6681bf296c2ae8bb280a70a8c3aa802b00de037c0ba82d9103a0b5401582d906b201bc3988b2716ce1644124831300a505d6037802b0546037c0ba881d058a157c59588d715990b1659388d7159105d6037802b0e7222e415180df0ea21d540ba88071036235c4614175825e0e543ff8881221a050c6be824523162e0c5678b2d058a2dba06fc17505b2192440e871301bd0b662908baa82eb155c39c82d9117204bc0ba8881100e205444a83f109910b6639c88b9234222043a88649103a170c6d0881911290b260a48fd304aa3e7c1a4812b05910a8e0158731054606d4289802b00de0a8c16c831b8d3a391c7b942d9836a1cc40a48117024e047c09581e906020fc428987391ee622e434f884d09722e92151c31b05b200ac03783310a7e0a8a1accb810a1e2dea198c2d9005601bc2108f7286370b64015806f0a422eac39c8f7311821a842ed883f17062efc5d681750fd2297216cc02b00de1a7416c831b17020e6c5b6431b86360c0444186ed01be2e0c1cd8b6e86372dec1cd8b6685b314840ba82d8860b2dec1d18a548603224c43d42f79122221216cc02b1126394418042a39c3a2e8a130c8630abe158c55541b5921204bc0da407d8d6a01f40e1c091011a437a03ec12f0a5216f403e801f0d3101f609785290b7a0e5403e869880570ebc01583b517cd062e093814880570ebc01540df8d420f2a015c02b0a42037c0c588b3047a1c6403782791e2a158c130418b8056049c16c80df038615dc0938d07047222cc01582450a421c64037868b0e6a22e43ff82a305ee062c5a68be10cfe31b217bc02b0a42037c2bb81271a0e070c11c824500de1c64459868b0e6a22e43ff82a3060a1a2414542a3968e313c44488af0545070e01581c301be148438c806f0e6a22e417b88a918910bde38c802b0a420f8478a41c38056049c0e182d98a46085c14dcd2f06c61e520e1c0df053600ac290871900de070c3458ea51331070e14d85c481bf00ac290871900de1cc418d82d91fa6052408b812b023e09cc37c81e907e2100c36c82f70ade19bc39a872b10ca22e40e1884d09160d6436484b70a22037a17bc7190e6210c461b87331172213417b8f148293095435a834f02921c1c8ff42f7822e04ac08f83310971052612a8fd3069e05243838256830b158c0c242d9805601bc38c8735117e1e2416c87190a421ad41f087190e6a0bdc45f431b8aee049c683831b04aa08e218dc7190e6202948b082ad0636102434f83cb11620e9a1e5c7351172468444083ca881331b463a850f0c150c6e39a88bf0f1222e44408c49189e28b418d918a86b31c6439a8c4f0d3e0d621f0d155007d0bde17b8c488797170c4b0881923150e9e6348c5f091e220a1b1c4651a2d0d6645f8789196d0c16444850f0517168c1cd876684d7085c0938d2f039a287c86241cb8d4212aa052c2170cf901ee12a807b1bc602940e586e102921be437e833903d2364433783df01a236e471442398d6239e40d7c70706760ce42f88403081600da071c56d025e085c75e80e280570ebc0154175a21a04bc1ca8143251a28340ba81ae82532fb42858bfe80d70e4c68e82e680571c64015806b047209ac0378735117204a4459828b060a08f47ce4305989e2d1c7c08ae485172a1c4088a36830b156c53e41299d8e1c6439a82550d6604a40c285c70be20fc478b856307ca0d620c2c8bf104e061414541298d6609547e98ec70e321cd445b8855117e209c45c884d14f629e4094848d0b8e17c412b840307e2) (q (ReplayFast.packedGroup 6 0xac35685770e9a069439885d911d2121c01f86711d6a42ac849902301c2049c74c81cd0972447c0c6816102f639e450f84f113f505ae10c8003030600ac356874d0b6e44020b0c22f217a05840b583f907ee3f347258f988433060c01586ad0e9a000c3988218842b0b9427a829f1859060e00185d9024e0e1c10a8c511d32283468a41439b2a45da040cdb900c901b60c4834080071cc42ec83050006193c3044003860a00ac14e85cf0e621ab43a69297117222dc43090e704c6000c3ba823d0eca19542ab808100da18ec300887909420e7c5ef848f030501b694b88b910c221341df4003860a0aac18083af060a0aac18090db0eaa1d4c11e8263053a4a5c45b90e700561ab4227874d0e6217641da8bdf0572129c00186b7092a0da420a84010285000e2e780030e46417403642b9a52e22e4430848f088e1adc3b5853d00050aae1318713060a0bdc1da83af17d22f7c56a82ab14c908f613183050bb208f417b83b509b612dc15c42f7860a0d94131c30500560a742e787310bb2098c24b849d094e0f941fb803e85571a942ae8f7a853b0aac182802b0e9a1cc417b87752252155c32a83b10e261cd445c8861109a020414e863b077f14dc352846b076a122a14ec2f705560c143988775076200ac3a691290aae0a74040c30500560c0404042f785ee0ebc14ec3050e261cd445f8827158a26741da829d17d10bde18282f706cb1c4c39a88b906ca0c1418084a1075612c21b2c70f16fe2e245b18a510d4a406a17bc02b0e9a1ab46ed8705222636ca155c731060a1c4c39a88bf104e00ac155877508da155c17b84c7060a00ac39882ab0eea11b42ab82f708321c4c2ec83af077d0bde18282f708350aae1b283af060a08f41b282ab0e261cd445f878908361d4424984c3055e2cba1b2c2ab060a1c4c2ec84c906c9131e42c87f7053a1fba1b2c23d096e09e2155c305005635ec2ec8365055512c65ba8b6b0d4a1c4c42d44959c8206fa223c8eb252d060e85981831241037e06f8561088d122e3898c1514ea30142be848a81030ae4352929711722184426871308362eec5318bc3010215f45d2848b9c5e33640d3854688d70ed460e44478ab22962040c573252e22dc87388b910c22eec4bb8a63178642cc35b822d0bae02045d78fbf16e9106e94b88b912ba0ae43528b3284c706ac6d986b704c510362358738871b173c380429d8d820a72157d297117e1e2471e42a38b82181a14ec641055d090e35584ee8473175420641b98aee19da0d1c12f0ee1033604780cc82cb075c0b241298252141478f414f829e0dd20c1c6b71f81053624a851f098d05260a6817c814f06fc3d0841b133901e60c1817f03da0542014c0291fa6029c03c87070b961734285834e814f00a414e8029027600ac3fa85c9014e0e347e987310292111c3a6811f00b642dc7e982430a161b74456861312c905260a48028814f1cc428a4029805224a40938c51070e02641a7802b0e06029a0b4c76503a6085c3ba402982760c1401581a307e205a40dc851b047200a42888f6116f100a694b8239116e439c45c884d005200ac15184b1091627e40cf451b82d200ac0d183f10372129c28d85110f41146e2539297116e439c45c884d005200ac15183b5075e12c45ef848b13f102668968099005506e631c87f500dd032e06080cb065606e228ac6b10cde17b2289c7911a8613da287c5cf0d19142e08f812b006d111e2858403088d09de13b885d217d003e0078349049a0ac21dfc4c91c6209e2198c15d0661072e32881ca840f24fc3508c12814f0d3c35685770e121bf4383833b031a0efc053845b040d142e35887070db2102c2f8445599b633442808cf0826b362401b4125824a04d401b88ad08a9124e2498a6289b7136c35286a91685136e59f86a71845132e5f0855f17b5132626486a70d5231d2264cb550d4a2d3a262c8a512f9130e1e883ab075e1b045b843e58942129c0df83e516ed12e623891151a5d12de250855d033e0ebc1da851485570aac3d044b58f72154222ac13509850aae4d4899d08aa129c43782a3037e170415544af893e382a255cccf199906fe0df83b516d22f72254c5c10bc10a8e2508563094d06161518cbd0aba2a820bac18502e9129e78b83ab075e2d9a24dc951052a26b224cc52b098a1d843a3446d8e9a2312211c65b1ee5063636c818d084511564ce863f135108de3878236884b185c34a44238e0e103436c43439c060d0a1e4c7bf0791103622c8c20826304c412682530ee510262f3866c87c30d1468243cb8e56104c31b431b9bc6095438390b6858b017418d422f9d7608bc39f82c4874f1d342e78d1908da00da02fc0f900bd0e6e019840e872b0fdc6d4438da0ba091c7e343639a4e16c2158c6d905610d662c7835884d714d4135433188d20cc21acc2bb21510d0e88b83318d2a1a5c049842a85130a248728e83050640ba144d0410512409a197c5e706350ade8128f1b056e40f218ec13f06a10c6e750840e85db0e7c1764305860a08746a04305860a1832167c2cf1c990c1643e80bc85c300f401d800085b3037410242d580b601741a842c5845e240a158c12d069509ae13590968547158c2ad8aa4853b0e1c164429b8536325c646850119410a6e14d8ccb0a06335a14dcbc1198509ae7578437213d072e38887b71042) (ReplayFast.packedGroup 6 0x410c07a903f05e203bc744806101d23c6c01d808501e6400406a844108721e34134904b090a0774420426981aa03bc0748f1b01e6400408590431d1200ec22084390f1e48cc1308c271fb109863c680f5207e03bc744806101d23c6c04280f32002222c06280c7018211fc82385490da2443a127cd890651076612f9024821703d481f80ef1d1201840748f1b0076021407990010216411424181d9209210ec21c888b0f1907660859045090603d481f82f101de3a2403080e91e3600ec04280f3200203540ec824f25be48cc12b81e102bb00ec1db85e702ba1f0412dc2ad0141095e0428e8900763c740f0424f81e640040ee904b0b4e1ee2121cf8b1a4907660799001048607740ec904b049713847d642438216411424180f5207e0bc435b80ef1d1201840748f1b0076021406a92df246607840778e8901d23c6c079900101ea40fc06083b71e3a179c02e815d00660f2c292866c82bb0a3423b8f70821703d481f82f101de3a240748f1b00760214079900101aa03046e483df1aa6450c266810b11ee139426e904b1f5a12140ee81e105ba3c7407b823505c9042e6a983df228603d481f82f101de3a240748f1b0076021407990011b92042c6898fad02ba11fc0bbc45f208d05760ec84cd07be035406081e105ba3c7407b840105c9042e0778e8901e6400482484cd01ea40fc178806101d23c6c04280d5018a412c2cd848503ba23343f381a5035214c42898fd880fb05dc7294007800e0ed4003830500f9001e003815d0756001c182810a831b199412d418388b6090a0aecb670abe2db2003c929000d042e5bd855f170102062ef8245053901f61d784ca80d7020427a82fb1011001e0038649076a29a2003c06b101a1fe43a8810b000e192c157406b82ba042c003864b0ff22a543a8806b0a76406412287131bee43dc1f885bf0b86060c130406b8a661cb408580070c961fe454a86b11066171c125830d062a063412b807d094a0d34199824f04e214bc526806b051105760ae853284972a543a88e6b1c7e098435b845b1a610576218810b000e192c3fc8a950ea20c643ba8e6b08320982085c37f02162a542ab8fd5060a1fe4299818d062a092c29d82490e522a543a7832720561f040ae8e69065209a45e2410b8aae2a5435a824b02160f042ba425b8d621ca43a785850b8e102c14f870b094a05dc1ab424b8aae2a543a786b10a9e10d211bc7250e8505be6ac917882830504615416b892e0bda0a0c141075631f20a0cc2b02820ed45e94141925230ac559839f04961ab41678cf70e1e0f3480c8141052a33c40b58b6108d2096c19886a902de1adc3de8ceb031214720b5c24b079a4064122901d022e2acc356829502820dec1678cf718560e7c512816b19fe18f43528dc5046d0b3e1258a250d5a40741bd834320310a562b0855d19e20cfc675424b849640641bd82cf19fa30ac1a88b61052a1b4c83a435184aa1b4c334863d21610b3e80e837b2032421416783c882e3037446640eb81d6059c0b883508613185c1848e22851f15fc147448787ae0834236c2b5013d11ae37c917288b314e40f143f98a4a0fe21e1c12f0786126222ac76f21c109d61c58525210e1d647348281066e09d445386c4888f1c94335442587161dfa0a4c52502910d963928364883b0954014441b860a30fc1d58bfa88071b4c336863d06c60df4858416182c2100a20ac6af0e46417428742df85be34aa0b0c3ab17dd04d61bf85cf0e9a1cb48b785d702c20a0402c813488070c1461943c38e124592170cb5f06262c3a13ec2e100ed0116111804504fa4362147cd970785098e35383a504c60a3c879424394be090c6fe4263874a0ae2073c48d0e36157c2bf85010786098c26c88d911b623744268849107e25cc26b85a10092039c20e864685cf02f4173440189d6139c11a43f98e4e1d221f2c615085d036e06d859687370c141cd43bf9b121af41a284ae87371a14571438d819a0d221c3d1e123921354240890103910de63b790ee865700741cd40f181e20caa1b4d0450902412a13dc49b1455053e8b7805904a2053c13d43658cca1d121a1c259023e1be41b2834302a618321b2c0c906e10d0612a8c2e829f172c39786cf029e00da199c6b30b9a093c2f843018a1237d2087c10f0e150bde2b4845b0a990b9602e803685a717240d542b98d4e432c73742b18afe167c4e28d28852f1b0414b40c984620322155c5cf0f36109214fc40308161b3a11bc70f046e1df437785c1109e334422a84b2853b0b9427a82ff185906360c68b5d0ac6291a13ac269027109be29582750ec21d6424b891d1b02457c19e8681218108e638786a50471072e35281ca84c71eac1e142398e421b0411c423d8f02354c23c42398afe3952117c52b22d508666d981ab002a41443dc81f3002d07360d392c8831b157c137418392b20ea400a417b8e9a0e320b5c24d014a0ac20a2c72d0d9e0de41ba8271028905a63a684ba82c31d3435783ed1a6104b655883728217006c017840f1d85038e3a7849707820cf4096877a814b15cc11c840108b20b4c23c403f807e08640718002807f08640c1802b11d200fc27f86ad000615dc3a68731042e121c0938e9902d2073488f846502f6042c0f8842b066500fe001803f014a086201fc2190006038c0c1816b0432000c10b83270b32))) (q (ReplayFast.packedGroup 6 0x42408380f70076412412785991b92065409e91ef227e1f7c3c983232002059c744838f088a1864826403b849e372407480fd0076410c02d84bf07be04e445a81070ade1ac411e91390b8e346201dc0f30022093c0b68e8901fa3c6c01d80d7010a01842cc8dc90b72169c800904b03ba0574823847d07ae05dc7ec808f03520b640e08845017e49343d181910f5d07061dc9047008e114429881e5077a3de481f41a981ae00ec0bb8fd9011e077403080111b921f7c3ee87db249a48cc709819188e61134174830f01a6088481f41778352121a0aec24f01d2148c3c040f3849e372407940fd8022093c0238dc9015603ce35a83da81d34114127816d0b72169c800904b01d2410c25f81590a5a3eb426a80f281d3093c2dc90010b4e412c0b68e8901ba411421b804100ee07843c6404781d2410c0238f1b038e40040e28fd903ae093c0d285991b9203f4744804101ba08043ef924d00ee11041f9904881fb011c78d81c51fb20694127816d209205547d680fd0b3237242328475208e444c825853909a211f40f140e9808e083a06ad17d1d11011e06a900101d23a240239043049e37240ae904908de0f6a0aec1a50076035c6e4846f013e444c3cf904b0fc23f3a06ac0472086069412781c11fb203540ef85af0b72412c82485d30f76473c846853902ed03a602382332085011e02380d701b203a47444047849e057482481911f5a011c0d285990b7209720c8c27102bb06447d6828902ba042e7ec824f0b3211041c787930fc20c8c08542898382400402381a5049e166404f879f0fc2076c1004191808e0694127859905121334268904b0322070412ed001158609720c8cfd901fa077c1278047034a166404f87990f3e025c3f0819104ba14c414990008513011c0d28dbd034a093c2cc913f0fc20c8412e8fd90382400213dc38f01ae2682138c159209109a617480d284c3059c744425f80e2060212dc67100a2413212bc13f1d11093e008848881e73a242388f1b08be411c079843d209a11ec1ec824f084e17d4337424f9d12035c01d805b106a48cc436809f055a06940d4832f071a3f62119c05b0423004488f420f88e23c6a0ecc3630da6413a09cc13900b6076445a413980b60f7c45a8091004644b489c903d226e41343328305059204e4015827a83b30f7c36c86bd06910656266913682bb0554744410b82a6400207ac43b01e7438c1c740e982ce400206dc3c51fb103560a98fac81831dac82740a182c63eb2008c0d51b9203d407480f301de40fc78d90011d12021401d80610216413c008820f00ee11cc81281db019e0edc7bb80a1208a21fc0ae8233246640f422f82eb208e11ec96f40a18216413c07a903f01de3a240748f1b002211cc1db803b01aa01dc0678f7701e640040ed820f204a031c0608dc904220f9430a83bb2096133427284e30ffa1b5c337866b07a60fac7d690470ce611f41df84531ee221148f78c848023042c82780ef1d1203cc80080e91e3603d481f80d5018e03046e4878d0f1e493441492330022076c067904904c23dc4050904b01b606548218443209a18541dd87fd0dae0f4c823867308fa114a0cac4bf22160f7c6a9819500b6189430f867909ba093a06dce8900c200ec822887f06d210f402d80db209a40f40ec85e704b611a2050ce8900760844822887f087a016c826825f0142409415682b30bce11a481e4211819e412447b84df20860f94221904c819f1104222843b208641340ca9044802303cc80081db0f261f84079900101d23c6c07a903f01aa00447b881b30c0900463c792330216413c0778e8901d23c6c07a903f00220316104825f055a0acc812831f2079004682380c5208a042c8278dc9002200cc08381090ead03163c680ef1d1201840748f1b010a03cc80080f5207e11ec445401180221e4c3f0878f2466042c82780ef1d1203cc80080e91e3603d481f80c50422033c2cc832313e60b6420d8fd9034a0c5c0ce8d0f1a2e354c8214211876e065482182570835033e824810b209e03bc07980cf209240040c08afb09da166c82540cf885e0f940b086250e922bec2848b04802303cc80081db019e0044823826904e1004607a903f01d23c6c079900101de3a24085904f03b609847b880cf02b23eb43c787c70f1a478401d80c11b920f9c3c087fd0776450c26684dd1a12238409e810700220ca4108902484d303cc80080d501ea40fc0778e890f1a0184177804a84c343543c740cfa08a1e4c3f0878d23c203bc744806101e640040748f1b01ea40fc06a826108f60da482385a7019e13342708fad064226dc7ec40cf8b4e033c7ec83bd185109863c68085111507861c381591f59042e0778e8901d23c6c01d80d5021609a443f807704d2411424181e1209603d481f82f101de3a2403080e91e360214079900101aa1e34130884103ae3f62134c26920920784138d04b0b4e137c3dc4257862a343a0f0c0f5207e0bc40778e8900c203a478d803b010a03cc80080d5090a077496f884124661f6c0f082571ee206cc4ee831303fd095e079900103ba03a478d808501de3a2424280d501ea40fc17882692092042c8218061137a4934699904d04e221fc12b80c11b9201640ac8fad0512133426e84e305ba08d407b83e1006d0a266e49137085e0fa41a2860e84e30e3c74442698216) (q (ReplayFast.packedGroup 6 0xbf40ed805f2092412c00990470116031474480610876486c822835f1a263eb2062c0bb1e3600ec7b880d90126410c17e81db00be412c0fc8013208e022c0be8d13208a019c96f92330eba04644ee40bfa31e10e205dc093014311c4821409385fa076c02f90490026411c045803b1ee212b40498e890142002422480948157004c82383d700763dc402483fb105620bc414819308a2046c29881a5034e350c7ec40a18026411c045805f2092076c17e80931d1200ec7b883931e36036486a92de812b0e4c78d409380c2110406e918f017d01de689817c80bf412c00883dc8027017c00980932186412a009c4651e36004c800803b1ee206cc22f90430092017c05080771d11024e009900100be1e0408487bb246603ca037c0611f5a058c74440418d1e0d72009c06f00be05cc00984cd012a021422f904300be00ec7b880111d12035c02081ad1fb2024c1f384df09ca04848258fad05d2042407c81e7227e35cc3c98485264e413c1dd904c81273a24266845f2086017c01d8f71208a21fc13e878d2392478457880bb06d2321412540419d12035c01d8f7108be410c024804100ef21fc13d4041802600ec7b8845f20860124085805e8027117c02f817300261e0443f40138076017c22f8f7100263f640d681731d12410c024827a8027021402f803b1ee2057c7d680f90026412c0f386e705d21e04822836909aa01046b9405f80be01be2328f1a80bf412401d8f71012a010c02f900101b206cc06d904b00de3f6422f9043095a283c7d68e4b0b3226da037c05f2002036c825803b1ee206cc824806f03ea01dc3da80f680ef1f7c074405f8896017c03b904b1d1241240498fd90b5e26da049c0d700763dc40d6821b0155017e824803b1ee2017c1f3813d208612b489b80c502b613347d680931fb213f446883208127024c7d0411387ce1e048a18093017216740ce409387ce450c3fe8781012600c400e8113022213dc1d38a1c827b004468d405f81564114824815b1f5a10cc82283d500763dc4256804309a604f46f880bb00bd04f625680430c5d04e6801914106ed036e01d8f710086412406c81dd0366166c56d40c580763dc48248dc90022117c82184ad08c61e04062904b0912166488a90d3200101de74480d700ed0316298803b1ee213b42a48fad1fb2077c196404181ae010203bc077208d030601d8f7103da07c406d900080ef4124744813900763dc401e80111b921194230845f08c63c6c821844100ee09ec3c781a5036606b491990011fb2087c1e3903f018a030209cd04900763dc4744803d0b32119422f90591e36410c22084ad00ee09ec20d82090f1e1e4c0d981b70d4e202c3f187e518620ffc28c83170c9e0c2a08cc095056e409415f903f05fe0ab44f5409f831e027a08ac15b1f59042e26f904b133e042601d8f71099a139487a8fac820f00ec8648f70820700ec7b880fd81f206cc02181191f61028601d8f710896117c23280f320863c6c3ce879f2466021406c91ef0fc202847ec80fd02c61e047d684cd1f61028601d8f7109fe03ec19181651c920c8405040fd80763dc407e81f30a92045426684e11f623eb207ed04500ce00ec7b8801120960da40ee804725be32141748fad03e21d6a07bc03b1ee2069c07d9049119602aa079c03b1ee2119423b8f1a81d3004401d8f710f9210b4074903f0d960a1a074c1d700b502ae22f904280df07e401d84ff02f9016e070860480ab03e40e44047899e13540509048808305cc744403b808203a47d6805b208600ec82481551d12110405f80ab2001010602a904501d23eb4081805b208600ec8248047049e16646e487930fca010489b9143099a13a40aa8e890882145c079904d0046192c037832900060db44788afc81e703a47d6824f00aa411489b84e9039e372430c83450052096a020c78f0fc6015482283d307d60fa4079904d00b6410c0748fad049e00ec0aa8e890082412422083fd0bb2448c12d86fd08a903ce127803b00b600840748fad005e040c31c874b08d6096a074c05b208600ec824801101d2110412b40e9826e03a40798e89009e0842079c03b04bd03a612780e90b5e412a074c0e91fb200ec82485d3227e1e4c13080ab808e093c0088dc9071e3c6c2dd90ef015503a603180e92096079c079804702ce3a24127821d03d600446e485bb02420ba41d98f1b071e035c3c68e130c4e411a079c03b026e004407940e9826e00ec00880e901e704fc0c040e98b5e093a05fc0410871015602d8047049e00446e480bf1e36015405580e91f5a040c0f4837904b503a601d904900b6410c21984d302c200ec09b8011008e02fc78d80ab0d6a10441278dc9222613ea05fc03b2092016c82184330822011c1278599017e3eb4269816109f6162c2c685af03ca40040748fd8817f093c02d80950ade00ec82490430866055405f8e89208e11e406b847b0d5a34b42fa81d881d3130419140bf8076412402d90430866011c0aa8e89071e1e348e4837720963f2c085405b8076412412785990022016c822806708e23c6c042845f208e11ec05f82331d120e3c06b80f50f1a1e4c26784d30fc2412c7d685af03ea40041918fd9011e034c1748e1a817f016c822803b209210ec06a405b80b600ec1278d53039e04e425e90b504b5016e10783df02063eb40828fd903be) (ReplayFast.packedGroup 6 0x215c03983d080271a9c3e240118022307c5f98c1d0cb601c40038019060a00a412a8b3d05160b5a008c06d1832307404a8b3d0d4e2b7418a809300ea01c40088711000e00641828be10516005c15c8013183501b660e8add012a2cf418a809300321994182806d064e0e1484140978cca42e204ac01907160b22049cbf30cbe2b7203bc38b18a101d6122813b00d9005e03880110e22001c56e8c1d06321ae400b4071836a00660368c1700e2307c03b8c190e5a24a4537837d15ba0c145f08bf30cb24a5c45c899500ea1e0c0d18b3d054a44cc00c4075860a2f841d18bf30022001c6e8807480ef24a41be8add17e6196494b88b91102265446f8b3d0d0615d40d18117078200446e8840d181901c618284c50e5201bc5f98c170022001c1828be1132a24a453783a300e23024281807583963072038c37f04ea19ac1fc406f87160f0a036c305103e2f82033c6bb051d01961588751052d018632886a50d8209b4151405f80da15f44a3405b8cca08da025cff1202a41cc84180ed1e85012613f83ce808f140438888a080871c3c89d87c50a8209144188fe0807b1ca472d403b84ee002200bc69f115500460088305188d004e03990f280230eac600400980863a24004900100220124821804b001240040088785002e00ec0248f7120864124256804302fe051c4958013208e011c825847d07ae3a2401e800920020fec41587f310521e5c228820d071e14c47ec80a31e35005e004900100b6005c82581ef1431016e024904300863a2400490010022012e22087852091005e0218e89001240046e48017071e039478d40178026411c23e8017226e00cc024904307ae0024800878d1052114410685311fb207ac0ce8217057501266e480110012400423782da80870024800817322fa002480081152092410c01d8f71095a012407c8009200204743d891e120061e9482540178086002480080170026411c82283d900763dc40ad8e8902be00f482480f508763c6c05984710fc6024a021c0092002005c0f69045099a010c82484cf2096165482280432092133c82580090b5e4002021c0092002057c00bd045001240047d680170086134c0b9904880874114009904707b211ec7d68043084e012c3dd936108a619cc93e90450026411c1ec847b1f5a010c213804b0f764d8422986c7209d012e0838fac808700ec7b88839227e432200bcfad208a004c823803b1ee23a2401e80430096005c7f4404b9d1241140049001087608ec824404780121e9480040439f5a411426684d509a6412c824800913da400200bc839107a44fc3cb80af19090026021804700120774009904700763dc400b805b1e36036423b80270f3a1e642bd91ef00963ec4037405b80be010a00bc0430026411c00b904300763dc4004847d00b63c6c02fc0111b9208a202dc3d708ee0ad422840438026411c00b9043001200ec7b8904900b63f6402f853106ce010a02fd04900763dc400990470012005c821805b1fb211f41eb804300be0894435936108a1017e0f885790026372426684cf143e411489b842f07d235ac3f58f9a80b703ec0d38539119612441b740478022016c266805f1d12011c67a9044808f011c004405f80e2016c266801720860184221887f209a017c2174061802e01c402d84cd05d200ec821800903f200440329045226e00bc069806102f1019605882e90026411c23e8d2d0bea1b6c82786c308350186009904703e24044060405f8c2a01da02dc05b1f5a00ec7b8805f01f6025c7ec405f85ea016c7d682ef207e024403b8013208e002423e803b1ee2019405e81f10b323f640d3845880b700ec7b88fb100b63a24081809480b744fc3c991ef0fbe02c4174803b1ee200240ee801100ea12242cc805b0409005e0fc803b002e45f40bc4017802e45f4744805f1fb2023c0f880612092019c298836680c301840099047001211f40ee808b0022166c134817080cf019c822917d00be3f6404b8013208e45f474480dd00c2002423e81dd229d025e0f8808f002209a203bc2fd209d019e2728d5280bf3a2406e803b1ee2018400b8013208e002423e81dd011614e42fd836f0f96025c1d687db05d207fc02dc3b9062230b481f401780763dc40d9820e801307e4825805f0026411c004847b208a11fc8278017209200ec7b88077208612b402181f509da298489b83e5226200cc6cd904d1922192c0a840438076449a00bd049007601dc821843f209a0f94276817c8013010c827805f209200240678e89002e45f482140178086413c02f90490012033c744904b086610fc822904d07260f9478d84cd09da040c7d640098086413c0ed805f2092412c0099047011600ec7b8801100123a2401e80dd087202fc3c7879305ea48cc3f0801700b607cc78d8fd9034e086c05040098086413c02f904b03f200ec00880d5001202ec17a80c5002d002602f9049209607e401d8f7100c600240338fad208a01dc82184ad01550356825805f03f200ec06c80e11e3640fc0468065018b07d40be40bb8086413c0ed8013208e022c00892df108248cc3ed805b08ba3c6a049cfc92085016e0ed803b1ee206cc4ee805b03fe0ab481f83b9072d010e0ed8013208e022c01d8f7105fa024c82180bb1e36010c06c80c501aa02fe03080be818b00ec7b880bb1e3606cc06c80932086)))) (q (q (ReplayFast.packedGroup 6 0x20c04380851cd2048c1bf833705023bfc1f786bd075101ae00689b7010e0224054806b015b26041da895a815300344db83ab0182021c044806b870a3f72034c0850112289c04989c880830714734400d801a01040e280691cd2014a020c04100d201ac0294069875e4bfa029c95b0756255a020c00d00a6021493d879b008201a415380af01a206642a5823f0e4e1ca4392815120b60b2c05480d50ed63d4477a84d5037d02a602981c501a501a600680530d22010424485d1018e06ac6c6400d80a601a4020805300d21e6c043800d055200d41208e1706b60b2c82d80a901c215fc07240a99ff23f6c3018ff4801b021c042800d08ca3c1a006c06900a61e6c00682ff1b6d003633980a908ca003405b80b5010e021477c8f0b1e123bf453985f9050a200a054c087010a35042328ef701523c142cd80e08153021c04287411dfd01a6232836a80a7022c03480850152014c33183671de2038c7aa80891e56062c35a8e9301ce3d5c18386db015a03946a984d51e9102b639285f5011602147788d4d015a02dc26687a705f23c8431485a51bde0b9a073c0a90116021403480e30ed63d52034c0530152039c034836b01d2202493c9177020a03c450640e981a20c0c101814280d302a4071806881cf038c02980a9010a358407487270e521c94165905b0daa03ac06a836701cd03a60298d6101d203ac6c88361015e1d3420f40eb81c602a404380851e0e1dac78540e980a6358405480831ab2175c2bb822d01d20e240e840e9845a175c054808303d6065c113803700b20852073c0e5010a1dac7a884d51de9038e07181f303de0a42071c0530b2501ae0428089070a3c9a034c08501123ccc3b58f2e80a702a4034805301160214044845b12b224a410a8f2b20ba380c8be8ac51e423ce41418e3680d315ac041829103a2198c034845701c5014e041874f00d63c3c17180e70a96115c098873b00a608d420b40e7811602147ab80e70d760372073c9a307562722072c9b907562632071c347026103864df83ab002103764e680db8756269a005c00b1376035e1d589908017217c043808b13a10006000876f0722002c17140d59e463d6c3018f4c815f35640a1400b81160214044874f0dfe02a46a280af1a99000604580850112000437f927b1c4100063b78f11024e1ab429680d308ea15c40d2808503a60004075800a81a73dbc1548339069d002e31a8467015a002c04280891c5a3cb43d98f28819f2604060c3af12ad02be6ca80ae814b25b437f40958c3601c60ac916e80cf008c0468091011e043446a893280cb0e6c20d83151ce5004e1ce801280bf0c1433290ba808f3f3485581571f3100661cf85610afe1c74069801900ca011c34f86bb00ce1c3c72a4047814a006600c805f01a60e7c04a8207018223642fe8cf9008e33ba032c07100c9029600c805f01a615842bf80a50d4a338c7df83b510c210841d5887518e6334c2cf40a5860a0eac6398c63008f1c3c176401980ca017c1cf80950ac206942bf871d0b3215a41e08fd500321c3c3528e55076a0eac35d8047019e0c140528b86819f125c3a78bd71902038c1c0833d003a051436f40478ac20e7c02f80190d4a1c3c2bf871d0756395435d8305008e3132033c5610afe1c7434f86bb1caa1c4418289c68033017c06985610032141c03383ab060a31ca032c3ab019e01941cf80950282017c06985610afe1c7406a870f0d4a39541da86bb179e08bc63c40d5803233cc2838066819f019402f80d3073e15842bf871d019e332406a8cf2819f0e7c2b0857f0e3a1c3c3528e55008e12aa02fc0cf0d5a0e7c2b0857f0e3a133406b805f0b9e113c39280db0e1e1a9472a86b7045a36bc349835b226e3d9415581350829036e06780d700be1c942e784cd0d5a034c2b0857f0032141c147859f07561adc43a822d1b5e1a4c1ad8861226e3d941558fbf18be1184105405f80ca034c2b083b50756036c06e8ce100323324283805e81bb0e7c2b0870f0d4a0bb40238cba81b7036c38786a505da31841178bb681b731c41178bc681af0694266859908b615a424485d10969033e3a6806501a60e7c04a8561099a16640a085cf019e162410c86b7092e293414740cf873e02542b0857f099a16642c780c110ea0ed406b870f0d4a0bb40678c9e81af069467289cf179a062439683811fde0684202810e81830e7c04a856110c203047df8ce480cb034c1cf85610472019400c40d58d3e1aec2aa40d387560ed41cf80950ac215fc26680d300ca141c033828f0b3e21d44308fbf060a1adc06a8c6705a6320206ac6b701aa272c63c8c63031a2e1a06ac2d305be3182069c3ab073e02542bf871d099a034c46c8e630eda17f435b83051ebe30f416f8c3a81a721847df839f012a0eac1da85d9060a3d7c61a89b10f4206342128c3b18621b0407340958ac215fc04a8300819f141c2cf40658a0e0192062ca05088e1152060c70f118d02fe0e68d928177095414040b38df6377a032c71d0afe019203ac30500e902c635881ae815f1d3c0b7407d848e01f2055c3850291029647a826e81471ad405240938742024a04ccfd3013102863578dda812b142431140938d4e35e203ac67b15e501ce353842280db192c94b401980da0062038c72500dd01b61d58bf480330c1461c40178e6a22e445f87ff0f12) (q (ReplayFast.packedGroup 6 0x101c00f40378e4e127c27c4031804e228c12686e4804f094c703401f8ede149c0598544803b01bc097899a80370d943af905e80330b8463240159ce239745a5401387161152008c38b017a41fa006c38b007500060778000800b13a4179400180020e4c7a1911f23ee346c027903521363e1c00890ad000a428c240800d0f3a1f7c00990ab02c605cc7de85b5202a01fc07c84d501b202744ee81ff1ae6420c15683b905d20c92009c3d5095a10cc09c822b1f7a056c80a4005802242b488f804f003a346c1c98013002a06940024015a1363e1c85584ad1e8600540ad8fbd20061eec9b091a909fa3fc40f5819d022614c485383d708fa114200acf8721563d0c80a81dd0b36009a009d11f009e3e1c01083931e86058c0b98fbd202a44dc26680fc800b004488f804f1f0e47dc01c802100360e4c7a19139226e001426680132156058c0b98fbd01fa4052009d0351e8617d40048045210642b427f8013202a05f40ee859b029627f43658f928027084c0ad83030bed004688f804f23ee00741c9801318a20042009cf871e86069403f81ad03de066c7f840118002447c0278f871a36426c8fb90350072008400d801f0022428c89b84ed09be44e40a68fbd215617bc002806301f212b44658a9900122a243d8822307ea1dda008d11f009e3e1c68d909b0072007400d801f07263d0c1ea8011202a03640098ff103e6067405c8531214e11ec236845080270e4c7a1911f003e006c68d909b009e3e1c008901501b200e407d80132156058c04f8fbc802712b4224401182e642ac36f8b16801b485c8f783772156058c02a8fbc801747dc04d40018002003445c806d0022241c1d7800a8023002c1d789750002003445c8dd6801b00343e88001010600c420e8019002a242c32b8011049a094c34d812f048a006444080130002020c051803f01fe05ec1f884a905950046000892f00220d3c19b803e8023004c0058087010a045c09988e702d60e8c00881bc806300dc01840198032002a01bc7ff0016000404280890052091400a89311eba242a00ac3ab00150036005800d07562622006c00d10c2021c0458d5d002a00dc06b800a806f002c1dc80010e62020c12682530762128c3ba80130b5a36ca00ac08b010e21846ae800b01ae004c041845b006e010400a82a100a61c24251812b069d014e22d856920a215343d68111069d010638287070f5a0d3a01bc01300160ee410a400d90c2004c043808b0062003412280371aba01040c18940808309143ff800b010a02241d0809305860c4c03a40378ffe002c0428089127a0e841618313122900c601887ff00160214044803701260b3403a403780160eac49840318ffe002c0428089128a024c50a40198756265a009c0190002002c1dc802b002602a400540198002002c1dc802b0032284403688b90ffe01a420e89488033000400583b9005600c4057400b860a002a007c72d1b120fb401b400b8002021404489cd015a003c49b86a7121e0c5403688b90ffe0b1c12282490015003e00080ad0c962734041801911da01044c0839f066e10744e0871300da1a9413c878b1172155c2ae8563137e22040b489bb136a44bc0b58497001e178c4974041815a27344e480318002022c0448c0700d900664c08001015a192c4e68083010e022c0448337083a2704389806d0d4a22e440b886100320e643aa8031048a0934129871521ee0b2c2df86ef0e5a150c25289ba806327340458089000202b403688b92342370410a89c8803327340568001083a270403688b911021a9432586f10101004e0368d691ae900360148000801700a44e04001860a0004056806b060a002c0008937074a003404380851f6e26fc2b08013037606f40fc8117015626e44c080191399004e0008305001a10944da87110fae01ac7db89bf0ac2002c49b898100262732000c06b001600341d18001120a0ebc4968fb71286359c0fe87d7104a44444a64001806200041d7890680630c4c006838b00160c14193808b010a3cd4232907c8003002c0068001060a021c3948031062e0c9c1bf83371fce34941ba403180620914140800c806301ac1d1800d00020214044807506260b0c40287d71f6e1f32008c8e70aba2642005c04100d60c14005839f07462602005c5610022003418280870116021400589bb13a221a43ec81bd022e39a4056400b860a00446b3800b0f9d00460068001014a0c140418053002202844768561139a15a422d8981073e00644dc8727093a07dc87c8db305ee199c0888579006200744da870b074e1c442e482cb13821b0438d86a51ca9028606d801100d6359c1d587d90ac20e8c029800d010602d41d7899712ae17240c680a0816b1c3c653401180a61abc0068001014a0c1400880b5137d004602986af001a000405283ab002202d63b7838280a7014c057c30501b9014e020806b011602242b080531ace1f544168dc101530eac4d14053860a00340458089130227241cf8a09076a014c05d89c080d7000418288e7075623b2020c041001a0004052830506f226fa020c00d000202941d58379002100364d583050756274a000c001001a24a44bd400d860a00041d789d280030c14000806b06fe01ac00680870116021479f80411fd501ae03580ac801b0034056800d00d70eac067400d80d600344db87290dfe) (ReplayFast.packedGroup 6 0x9942928761212e0b54321832b116a103c36e849f006e13cc0a58013091211c412140258bea19ac0028ac51352006400e83f9094e029c00590a31d6e426a008c005000221f40e781bf003a14b422a84a70e4a0044053842f213d008e18a831303f5008600383050002129c0df84c5002a20dc2bd9162803f007c07791f70639007e1c580048033196401140178a0e008a00ac50d0045000e2a980028027165487c8592800b0004182800516ed00462818022800b0004002400f8ad2000a002c00f002206d400240118046198432d8074800b4a5c45b90e7001e107404c8021060a008c009800300220014288855b002a003c20e830503f60d544c3401580462adc03a8073073a2b52008c00f004200a438982450022005c1d583af001e10745904013805207544fc4011875e06c2007c03f060a26a2001c3050076007c0098c6500322dfc0118003001e31743b7852d12de016c2bc871f18c2062c14b86a71695003e00f8305007600940028013004614342af86b10022314c2bf88730b3e318443a8585109a003a008c3050006004c2cc801f0316009400280230a1a149400a801080270c1401d8c65060a00ec62f80330026007c00180771136049c00e802b0589004e182803b18a6007c0178c610e4a008c0018e35000a0e540098c5c806700d4182803b18be007c0118033000a0fdc292838b060a008c01d801f039e425c2868c5c806b007c0198003065601dc09381b9058900ce00f87a7000500be00f8305004600ec0018061005e030c62983f1057a0012017c02307ee030a015c33b0371009600e801f8032007c56583050081007e012802b003e0064182865d00762dfc38c841d002a2d2c3538b12805700641828032803f006400f803f0049007e01c80199252000a005c3f70045000e00180250046002c015801d0716006400f85030a1a00d40178cd5039e337201acb0b039e2c32017c0230cb2008c1fb838b018a001c66f86a50085007e00e83050009006600e8305000a0c140008019005e29f200cc02300320c140158563006a0ebc00f4035860a00040cf401f8396319200cc3050002002c7548bb4802b005400c400b803e000c00083050016025c5de400b803e09547e980b106920e2c7e986b30cde002a00fc305000600d401e801f02ea0074633401f800600d401e801f036a061200fc035007a0004022801f075e214a022c3af01bd00d61828001006901061d78ae8807b0c140118003005600ec5a58c6518ce197c00a86a7003a0014388889c807700041d79314804b00041828bbc8007000c012802080070004001402580020c14012803280732ed41da8c0e804b1c4c0118001060a196c0128bb516fe00a420e8245002e2ca2012c0230cb60c14389802500521074122803915d2005c55d4039860a009420e8015005209142e480230cb61c341d78a7d1696098c0da8174806b2ba41d78aca806731941d78bba805f0ebc52c402b820200ac1cf830514f900ae1828bde804b0d4c00189a88047000418287a080430c14000802a801f0fc48a6400b9f46095418d85ed0b96142a002c4a700030df419b8349000201648b740018002002c337872d066e003c01282c1000a000411880210c221c2c34d84a5066e00046e2800b0c720014182834b022e00bc1d58022805f310461a8ec7081a30c2011cbfd17e22fb4094840c80430c14010400f866e0004005862b0cdd002e19b872906e6002c617802505820004184824d066e0d2c02c83410e52001418280230ebe1d848a3873d038604943358611026a18c4252800f025a0d642c782bb10460a6a011c729066e0dd439480710e8d002e0058729066e099c1b9400b800a0c140058021885226c2005c005060a01941938deb00720c14193800500ca0cdc1a480010e52001419b825904a217942528fb70b1e0aec8404001866e0df41a4800b007a0df419b834b023e0004011827300a100061be83370696047c02c8787005e001420d800b007a24a41cd83051c0200048558eb300420ab4126803321060c644d88c41082618c4763403380ae08247a1402f801600f41be800507360cdc1828f0d0002008412982550696100c08f80cb08561abc064858711c1008619380652105002e005837d0129002e005837d066e0d2c1be815906e1002e002872d0e5224a41be8337060a3c4c8428e2301a20d2c168839b08363c34841810d06322f62002c37d004200bc002800b04d630bc34181590066031c244403386e2188471140218d063edc0178005001609ac0ac8621001600bc00280210cde426c44f90a2805f04ec019837d005e04dc002833700ba18741608683022e04bc0ac8a850e521cb4336863d007500ce017837d066e061c017837d026e001419b8305058200d401988ad0e520d2c09d811702b21024010803ba1463acc21d804680670c14019802e806b0cdc39688ad00670df41a08337069604ec14c81530bce023c048808d00463e0c025402f86fa0dc430d872d0e521bdc4948337060a0d241a587870812388c78980d105a211c40178769222a1ad42f482c4805f0df41b8908500960086325803b0281001600283eb00420cdc017803507ce0134318803307d201ec217400586fa001201dc6450c9a01d2002c5b3226e44e400582c10009002e077800a800b0cdc6ec800506e500e60a78280803f))) (q (ReplayFast.packedGroup 3 0x131400e84a7158a007c00a800704ee00140048f7705061494053842f20f5001e00182c9158a0c9c4cc80231d39000e002801d000a2b144d48019094e002c00981bf0022131400b80072232214441083351332213443a884b10be007c16080032136425c39e86b52202128400b8011225200840074003800a2b144d48019094e002c00981bf0022131400b80072232214441083351332009c42688751096217c012899d0e4a007c1608643065622d42078a850dba1ad41f1802d00521284066802b001e000a015c0170022008605f80208053001409391010e7a01e2009c005004a26744d48011098a148425380150016) (q (ReplayFast.packedGroup 1 0x19942e3875f04a2096403388e10bd601f437283df0c59001e002801f000e000c562899d00123fb41939117006209547cf800d07be0122004c0050022) (ReplayFast.packedGroup 0 0x507160c140008005158a000c00f80070e4a0d9402f801b012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40896 : (runProg 6 (evenMask 217) (s40896,get4 s40896 0) p40896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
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
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h28 h31 h63 h64 h76 h84 h90 h93 h94 h100 h102 h103 h104 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40896 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3530,(R Z7413 u28 28),(R u1 Z4 1)⟩,⟨(R Z780 u12 12),(R Z4640 u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u102 Z1743 102),(R Z5544 u93 93),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2631,(R Z6564 u28 28),Z2631,Z2631⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3776,(R Z7694 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨Z974,Z4985,Z974,Z974⟩,⟨(R u7 Z1995 7),Z5648,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2738,Z6799,Z2738,Z2738⟩⟩,⟨⟨(R u1 Z405 1),Z4116,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1161 71),(R (R Z5134 u84 84) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2243,(R Z5869 u120 120),Z2243,Z2243⟩,⟨(R u121 Z2959 121),Z6925,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4371 u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u76 Z1426 76),Z5436,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2408,Z6228,Z2408,Z2408⟩,⟨Z3323,Z7124,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3611,Z7483,(R u65 Z23 65)⟩,⟨Z811,(R Z4700 u120 120),Z811,Z811⟩,⟨Z1788,(R Z5573 u93 93),Z1788,Z1788⟩,⟨Z2652,Z6704,Z2652,Z2652⟩⟩,⟨⟨(R Z270 u38 38),Z3824,(R Z7751 u28 28),(R Z270 u38 38)⟩,⟨Z1056,Z5019,Z1056,Z1056⟩,⟨(R u121 Z2125 121),(R Z5689 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z2777 62),Z6832,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4176 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1207,(R Z5208 u93 93),Z1207,Z1207⟩,⟨Z2274,Z5984,Z2274,Z2274⟩,⟨(R u57 Z3032 57),Z6965,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4406 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u62 Z1515 62),Z5466,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2477 u64 64),Z6292,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3378,Z7194,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7584,(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z4924,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,(R Z5596 u100 100),Z1833,Z1833⟩,⟨Z2670,Z6737,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z318 71),Z3863,Z7822,(R u71 Z318 71)⟩,⟨Z1089,(R (R Z5070 u84 84) u120 120),Z1089,Z1089⟩,⟨Z2180,Z5769,Z2180,Z2180⟩,⟨(R u63 Z2830 63),Z6863,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z518 u12 12),Z4223,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u90 Z1316 90),(R Z5231 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2319 u61 61),Z6049,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3117,(R Z6997 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z679,Z4447,Z679,Z679⟩,⟨Z1649,Z5490,Z1649,Z1649⟩,⟨(R u57 Z2509 57),Z6392,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3428,Z7268,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,Z7622,(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z4962,Z926,Z926⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5627,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2686,Z6772,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z342 7),Z3914,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5112 u84 84) u93 93) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2222,Z5823,Z2222,Z2222⟩,⟨Z2885,Z6893,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z580 76),(R Z4324 u100 100),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1361,Z5305,Z1361,Z1361⟩,⟨(R u62 Z2364 62),Z6144,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3202 126),Z7049,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4496 u100 100),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u65 Z1692 65),(R Z5514 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2584,Z6472,Z2584,Z2584⟩,⟨Z3472,Z7339,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3545,Z7433,(R u1 Z9 1)⟩,⟨Z787,Z4666,Z787,Z787⟩,⟨(R u102 Z1756 102),(R Z5552 u93 93),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2635,Z6620,Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3783,Z7714,(R u7 (R u1 Z206 1) 7)⟩,⟨Z982,(R Z4992 u100 100),Z982,Z982⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R Z5665 u100 100),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨(R Z2744 u61 61),(R Z6808 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4132 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R (R Z5154 u84 84) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2248,Z5906,Z2248,Z2248⟩,⟨(R u121 Z2963 121),Z6930,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z609,(R Z4383 u93 93),Z609,Z609⟩,⟨(R u90 Z1433 90),(R Z5440 u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2423,Z6244,Z2423,Z2423⟩,⟨Z3335,Z7145,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,Z7510,(R u65 Z27 65)⟩,⟨(R u1 Z821 1),(R Z4712 u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5578 u93 93) u120 120),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2658,Z6716,Z2658,Z2658⟩⟩,⟨⟨(R u102 Z293 102),Z3828,(R Z7763 u28 28),(R u102 Z293 102)⟩,⟨(R Z1074 u93 93),Z5037,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2141,(R Z5698 u100 100),Z2141,Z2141⟩,⟨(R u62 Z2790 62),Z6837,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4182 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5214,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u76 Z2281 76),Z6004,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z3048 121),Z6974,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z654,(R (R Z4412 u93 93) u120 120),Z654,Z654⟩,⟨(R u31 Z1555 31),Z5473,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2486,Z6308,Z2486,Z2486⟩,⟨Z3385,Z7208,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R Z7593 u28 28),(R u1 Z44 1)⟩,⟨Z877,Z4931,Z877,Z877⟩,⟨(R Z1843 u40 40),Z5611,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2674,Z6744,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z324 71),Z3874,Z7838,(R u71 Z324 71)⟩,⟨Z1100,(R Z5092 u84 84),Z1100,Z1100⟩,⟨(R Z2187 u122 122),Z5774,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2837,Z6868,Z2837,Z2837⟩⟩,⟨⟨(R u76 Z525 76),Z4239,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5238,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2336,(R Z6064 u28 28),Z2336,Z2336⟩,⟨(R Z3121 u122 122),Z7016,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z693,Z4455,Z693,Z693⟩,⟨(R (R Z1653 u94 94) u95 95),Z5495,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u121 Z2538 121),(R Z6412 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3445,Z7275,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3741,(R Z7633 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z941,(R Z4969 u93 93),Z941,Z941⟩,⟨(R u102 Z1957 102),Z5632,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6781,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4068 u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1129,(R Z5119 u84 84),Z1129,Z1129⟩,⟨Z2230,(R Z5829 u120 120),Z2230,Z2230⟩,⟨(R (R Z2904 u40 40) u64 64),Z6898,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),Z4340,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1375,(R Z5422 u93 93),Z1375,Z1375⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6172,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R u63 (R u31 Z3230 31) 63),Z7065,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4508 u100 100),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u65 Z1700 65),(R (R Z5518 u93 93) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2605,Z6492,Z2605,Z2605⟩,⟨Z3500,Z7349,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R Z7445 u28 28),(R u1 Z15 1)⟩,⟨Z794,Z4679,Z794,Z794⟩,⟨Z1765,(R Z5561 u93 93),Z1765,Z1765⟩,⟨Z2643,Z6644,Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3799,Z7727,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R (R Z4999 u100 100) u120 120),Z1023,Z1023⟩,⟨(R u57 Z2093 57),(R Z5670 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2764,Z6814,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z430 65),(R Z4140 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1187,(R (R Z5175 u84 84) u120 120),Z1187,Z1187⟩,⟨Z2256,Z5950,Z2256,Z2256⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6939,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z621,(R Z4391 u93 93),Z621,Z621⟩,⟨(R u31 Z1450 31),(R Z5446 u100 100),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R Z2449 u103 103),(R Z6256 u28 28),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3353,Z7155,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,Z7520,(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R Z4904 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u103 103),(R Z5588 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2662,(R Z6721 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z305 7),Z3833,(R Z7768 u28 28),(R u7 Z305 7)⟩,⟨Z1078,Z5047,Z1078,Z1078⟩,⟨Z2157,(R (R Z5705 u100 100) u120 120),Z2157,Z2157⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6845 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4199 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u57 Z1248 57),Z5218,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z6024,Z2295,Z2295⟩,⟨Z3071,Z6980,Z3071,Z3071⟩⟩,⟨⟨Z661,(R Z4424 u100 100),Z661,Z661⟩,⟨(R u63 (R u31 Z1563 31) 63),Z5479,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2490,Z6340,Z2490,Z2490⟩,⟨Z3412,Z7223,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,Z7605,(R u65 Z64 65)⟩,⟨(R u90 Z899 90),Z4953,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1893 u38 38),Z5615,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2678,(R Z6754 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z330 71),Z3878,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1105,(R (R Z5099 u84 84) u120 120),Z1105,Z1105⟩,⟨Z2196,Z5781,Z2196,Z2196⟩,⟨Z2864,Z6884,Z2864,Z2864⟩⟩,⟨⟨Z545,Z4248,Z545,Z545⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5242,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2345,Z6092,Z2345,Z2345⟩,⟨(R u62 Z3191 62),Z7021,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z703 u94 94),Z4462,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1658 u94 94),(R Z5500 u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2547 121),Z6436,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3452,Z7300,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3757,(R Z7649 u28 28),Z141⟩,⟨Z958,(R Z4973 u93 93),Z958,Z958⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5638,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6786,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4076 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),(R Z5123 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2235,Z5845,Z2235,Z2235⟩,⟨(R u57 Z2946 57),Z6911,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4352,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1388 u95 95),(R Z5426 u93 93),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 Z2390 126),Z6188,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3303 126),(R Z7097 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4590,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,(R (R Z5524 u93 93) u100 100),Z1712,Z1712⟩,⟨(R Z2611 u122 122),Z6512,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3506,(R Z7360 u28 28),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,Z7464,(R u65 Z19 65)⟩,⟨Z800,Z4688,Z800,Z800⟩,⟨Z1771,(R Z5567 u93 93),Z1771,Z1771⟩,⟨Z2647,Z6664,Z2647,Z2647⟩⟩,⟨⟨Z261,Z3806,(R Z7745 u28 28),Z261⟩,⟨Z1046,Z5015,Z1046,Z1046⟩,⟨(R u121 Z2117 121),(R Z5678 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2770,Z6818,Z2770,Z2770⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4160 u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1200,(R (R Z5184 u84 84) u120 120),Z1200,Z1200⟩,⟨(R Z2268 u12 12),Z5968,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u57 Z3022 57),Z6957,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z632,(R Z4400 u93 93),Z632,Z632⟩,⟨(R Z1472 u61 61),(R (R Z5451 u100 100) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2454,Z6280,Z2454,Z2454⟩,⟨Z3372,Z7168,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3647,Z7548,Z35⟩,⟨(R u65 Z849 65),(R Z4911 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1826,(R Z5592 u100 100),Z1826,Z1826⟩,⟨Z2666,Z6727,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z314 7),Z3859,Z7804,(R u7 Z314 7)⟩,⟨Z1083,(R (R Z5061 u84 84) u100 100),Z1083,Z1083⟩,⟨Z2162,Z5761,Z2162,Z2162⟩,⟨Z2826,Z6857,Z2826,Z2826⟩⟩,⟨⟨Z509,Z4204,Z509,Z509⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5225 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2310,Z6036,Z2310,Z2310⟩,⟨(R (R Z3097 u28 28) u64 64),Z6986,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z675,Z4435,Z675,Z675⟩,⟨Z1606,Z5484,Z1606,Z1606⟩,⟨(R u104 Z2498 104),Z6360,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3422,(R Z7250 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,Z7612,(R u65 Z69 65)⟩,⟨(R u90 Z910 90),Z4958,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u102 Z1903 102),Z5620,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2682,Z6760,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z336 7),Z3882,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1115,(R (R Z5106 u84 84) u93 93),Z1115,Z1115⟩,⟨Z2212,Z5800,Z2212,Z2212⟩,⟨(R (R (R Z2875 u103 103) u120 120) u127 127),Z6888,(R (R (R Z2875 u103 103) u120 120) u127 127),(R (R (R Z2875 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4316 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1355,(R (R Z5255 u100 100) u120 120),Z1355,Z1355⟩,⟨(R u62 Z2351 62),Z6112,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3195 126),Z7031,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4476 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R (R Z5509 u93 93) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6452,Z2560,Z2560⟩,⟨Z3458,(R Z7322 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z164,Z3762,Z7674,Z164⟩,⟨(R Z968 u84 84),Z4981,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z1975 102),Z5643,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2729,Z6794,Z2729,Z2729⟩⟩,⟨⟨(R u1 Z389 1),Z4096,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5129 u84 84) u100 100),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2239,Z5858,Z2239,Z2239⟩,⟨(R u121 Z2955 121),Z6919,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4362,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1393 u95 95),(R Z5431 u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2401,Z6208,Z2401,Z2401⟩,⟨Z3318,Z7104,Z3318,Z3318⟩⟩,⟨⟨Z758,Z4614,Z758,Z758⟩,⟨Z1728,(R (R Z5528 u93 93) u100 100),Z1728,Z1728⟩,⟨Z2620,Z6532,Z2620,Z2620⟩,⟨Z3522,Z7396,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,Z7415,(R u1 Z5 1)⟩,⟨Z782,Z4644,Z782,Z782⟩,⟨(R u102 Z1744 102),(R Z5545 u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2632,(R Z6568 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z194,Z3778,(R Z7695 u28 28),Z194⟩,⟨Z976,Z4986,Z976,Z976⟩,⟨(R u7 Z1996 7),(R Z5650 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2740 u61 61),Z6802,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4122 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),(R (R (R Z5135 u84 84) u100 100) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2244,Z5874,Z2244,Z2244⟩,⟨(R u121 Z2960 121),Z6926,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4372 u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1427,Z5437,Z1427,Z1427⟩,⟨(R u63 Z2413 63),Z6232,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3324,(R Z7130 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3613,Z7484,(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z4703,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R (R Z5574 u93 93) u120 120),Z1789,Z1789⟩,⟨Z2655,Z6708,Z2655,Z2655⟩⟩,⟨⟨(R Z272 u38 38),Z3825,(R Z7752 u28 28),(R Z272 u38 38)⟩,⟨(R Z1070 u93 93),Z5029,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2126 121),(R Z5691 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z2781 62),Z6833,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4178 u84 84) u120 120),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1210,Z5209,Z1210,Z1210⟩,⟨(R u76 Z2275 76),Z5988,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u57 Z3033 57),Z6968,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4407 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u62 Z1516 62),Z5467,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6296,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3380,Z7195,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R Z7589 u28 28),(R u1 Z40 1)⟩,⟨Z859,(R Z4925 u100 100),Z859,Z859⟩,⟨Z1834,Z5608,Z1834,Z1834⟩,⟨Z2671,(R Z6738 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z319 71),Z3866,Z7827,(R u71 Z319 71)⟩,⟨Z1097,(R (R Z5088 u84 84) u93 93),Z1097,Z1097⟩,⟨(R Z2183 u122 122),Z5770,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2832,Z6865,Z2832,Z2832⟩⟩,⟨⟨Z519,Z4227,Z519,Z519⟩,⟨(R u90 Z1317 90),(R (R Z5232 u93 93) u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2320 u61 61),Z6052,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3118 u122 122),(R Z6999 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z680,Z4448,Z680,Z680⟩,⟨Z1650,(R Z5491 u120 120),Z1650,Z1650⟩,⟨(R u57 Z2512 57),Z6400,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3430,Z7269,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3737,Z7627,(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,(R Z4963 u120 120),Z928,Z928⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5628,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2689,Z6775,Z2689,Z2689⟩⟩,⟨⟨(R u71 Z361 71),Z3939,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u94 94),(R (R Z5115 u84 84) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2223,Z5824,Z2223,Z2223⟩,⟨(R (R Z2899 u40 40) u64 64),Z6894,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4332,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1365 u28 28),(R Z5418 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2367 62),Z6148,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3207 126),Z7050,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4500 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z5515 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2586,Z6480,Z2586,Z2586⟩,⟨Z3488,Z7340,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,Z7436,(R u1 Z12 1)⟩,⟨Z788,Z4668,Z788,Z788⟩,⟨(R u102 Z1757 102),(R Z5555 u93 93),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2637,Z6628,Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3784,Z7715,(R u7 (R u1 Z207 1) 7)⟩,⟨Z983,(R Z4994 u100 100),Z983,Z983⟩,⟨Z2083,(R Z5666 u100 100),Z2083,Z2083⟩,⟨Z2757,Z6810,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4135 u84 84) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1177 u95 95),(R Z5157 u84 84),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2250,Z5910,Z2250,Z2250⟩,⟨(R (R u121 Z2964 121) u122 122),Z6931,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z615,(R Z4384 u93 93),Z615,Z615⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5441,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2428,Z6245,Z2428,Z2428⟩,⟨Z3337,Z7148,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R Z7512 u28 28),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),Z4716,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5579 u93 93),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2659,Z6718,Z2659,Z2659⟩⟩,⟨⟨Z294,Z3829,(R Z7764 u28 28),Z294⟩,⟨(R Z1075 u93 93),Z5038,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2147,(R (R Z5699 u100 100) u120 120),Z2147,Z2147⟩,⟨(R u126 Z2803 126),(R Z6840 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4184 u84 84),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5215,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u76 Z2284 76),Z6008,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u121 Z3058 121),Z6976,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z655,(R Z4415 u93 93),Z655,Z655⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5474,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2487,Z6320,Z2487,Z2487⟩,⟨Z3386,Z7211,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R Z7594 u28 28),(R u1 Z45 1)⟩,⟨(R Z885 u26 26),Z4932,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1871,Z5612,Z1871,Z1871⟩,⟨Z2675,Z6745,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z325 71),Z3875,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1101,(R Z5094 u84 84),Z1101,Z1101⟩,⟨(R Z2188 u122 122),(R Z5776 u120 120),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u63 Z2839 63),Z6870,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u76 Z526 76),Z4240,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5239,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2339,Z6076,Z2339,Z2339⟩,⟨(R Z3123 u122 122),Z7018,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z699 u94 94),Z4456,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5496 u120 120),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u121 Z2541 121),Z6420,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3446,Z7287,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3752,Z7641,(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,(R Z4970 u93 93),Z942,Z942⟩,⟨(R u102 Z1960 102),Z5634,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6782,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4069,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),(R Z5120 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2232,Z5830,Z2232,Z2232⟩,⟨(R u57 Z2939 57),Z6899,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4344,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1376,(R Z5423 u93 93),Z1376,Z1376⟩,⟨(R u126 Z2384 126),Z6176,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z7067,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u71 Z733 71),Z4554,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),(R Z5519 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2607 u122 122),(R Z6496 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3501,(R Z7356 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,(R Z7446 u28 28),(R u1 Z16 1)⟩,⟨(R u76 Z795 76),Z4680,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1767,(R Z5562 u93 93),Z1767,Z1767⟩,⟨Z2644,Z6648,Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3801,Z7728,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1027,(R Z5000 u100 100),Z1027,Z1027⟩,⟨(R u57 Z2095 57),(R Z5672 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2766,Z6815,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4144 u84 84) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1193,(R Z5178 u84 84),Z1193,Z1193⟩,⟨Z2259,Z5956,Z2259,Z2259⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6942,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z623,(R Z4392 u93 93),Z623,Z623⟩,⟨(R u31 Z1458 31),(R Z5447 u100 100),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6264,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3355,Z7156,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R Z7524 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R Z4906 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,(R Z5589 u100 100),Z1820,Z1820⟩,⟨Z2663,Z6723,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z306 7),Z3835,Z7799,(R u7 Z306 7)⟩,⟨Z1079,Z5049,Z1079,Z1079⟩,⟨Z2159,Z5754,Z2159,Z2159⟩,⟨(R u126 Z2816 126),(R Z6846 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4200 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u57 Z1253 57),(R Z5219 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2297,Z6028,Z2297,Z2297⟩,⟨(R Z3092 u64 64),Z6981,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z663,Z4429,Z663,Z663⟩,⟨(R u31 Z1564 31),Z5481,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u104 Z2491 104),Z6348,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3413,Z7241,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,Z7608,(R u65 Z65 65)⟩,⟨(R u90 Z907 90),(R Z4954 u100 100),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1894 u38 38),Z5617,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2679,Z6756,Z2679,Z2679⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z3879,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1108,(R Z5100 u84 84),Z1108,Z1108⟩,⟨Z2198,(R Z5783 u120 120),Z2198,Z2198⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),Z6885,(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4313 u93 93),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1341,Z5243,Z1341,Z1341⟩,⟨Z2346,Z6100,Z2346,Z2346⟩,⟨(R u62 Z3192 62),Z7023,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z704 u94 94),Z4463,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1659,Z5501,Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6440,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3454,Z7303,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z160,Z3758,(R Z7650 u28 28),Z160⟩,⟨(R Z964 u84 84),(R Z4975 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5639,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2719,Z6787,Z2719,Z2719⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4082,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1141 7),(R (R Z5124 u84 84) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2236,Z5853,Z2236,Z2236⟩,⟨(R u57 Z2947 57),Z6913,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4356,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1389 u95 95),(R Z5427 u93 93),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6192,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨(R u126 Z3306 126),Z7099,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4594,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1714,(R (R Z5525 u93 93) u100 100),Z1714,Z1714⟩,⟨(R Z2612 u122 122),Z6520,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3517,(R Z7361 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3606,Z7465,(R u65 Z20 65)⟩,⟨(R u76 Z802 76),Z4695,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1773,(R Z5568 u93 93),Z1773,Z1773⟩,⟨Z2648,Z6672,Z2648,Z2648⟩⟩,⟨⟨Z264,Z3808,(R Z7746 u28 28),Z264⟩,⟨Z1047,Z5016,Z1047,Z1047⟩,⟨(R u121 Z2119 121),(R Z5680 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2771,Z6822,Z2771,Z2771⟩⟩,⟨⟨(R Z462 u12 12),(R Z4168 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1203,(R Z5185 u84 84),Z1203,Z1203⟩,⟨Z2269,Z5972,Z2269,Z2269⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6961 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4403 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u62 Z1504 62),(R Z5452 u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2461,Z6281,Z2461,Z2461⟩,⟨Z3373,Z7170,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z7561,(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R Z4914 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,(R Z5593 u100 100),Z1827,Z1827⟩,⟨Z2667,Z6728,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z315 7),Z3860,Z7812,(R u7 Z315 7)⟩,⟨Z1084,(R Z5065 u84 84),Z1084,Z1084⟩,⟨Z2164,Z5763,Z2164,Z2164⟩,⟨(R u63 Z2827 63),Z6859,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4208 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5227 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2313,Z6040,Z2313,Z2313⟩,⟨Z3104,Z6990,Z3104,Z3104⟩⟩,⟨⟨Z676,Z4439,Z676,Z676⟩,⟨(R u31 Z1608 31),(R Z5485 u120 120),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R u104 Z2500 104),(R Z6364 u28 28),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3424,(R Z7253 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,Z7614,(R u65 Z70 65)⟩,⟨(R Z913 u84 84),Z4959,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1905 102),(R Z5622 u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2683,Z6761,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z337 7),Z3883,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1118,(R (R Z5107 u84 84) u93 93),Z1118,Z1118⟩,⟨Z2213,Z5809,Z2213,Z2213⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),Z6889,(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z577 76),Z4319,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u31 Z1358 31),(R Z5256 u100 100),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u62 Z2354 62),Z6120,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3197 126),Z7035,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4478 u100 100),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u1 Z1674 1),(R Z5511 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,(R Z6456 u28 28),Z2576,Z2576⟩,⟨Z3469,Z7329,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3763,(R Z7690 u28 28),(R Z165 u12 12)⟩,⟨Z969,Z4982,Z969,Z969⟩,⟨(R u7 Z1990 7),(R Z5644 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2731,Z6795,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z392 1),Z4103,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R (R Z5131 u84 84) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2240,(R Z5860 u120 120),Z2240,Z2240⟩,⟨(R u121 Z2956 121),Z6920,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4363,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u90 Z1421 90),Z5433,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2402,Z6212,Z2402,Z2402⟩,⟨Z3319,Z7114,Z3319,Z3319⟩⟩,⟨⟨Z772,Z4630,Z772,Z772⟩,⟨(R Z1734 u38 38),(R (R (R Z5529 u93 93) u100 100) u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2623,(R Z6537 u28 28),Z2623,Z2623⟩,⟨Z3524,Z7398,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3533,Z7416,(R u1 Z6 1)⟩,⟨(R Z783 u12 12),Z4655,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1746,(R (R Z5548 u93 93) u120 120),Z1746,Z1746⟩,⟨Z2633,Z6604,Z2633,Z2633⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3780,Z7705,(R u7 (R u1 Z195 1) 7)⟩,⟨Z977,Z4987,Z977,Z977⟩,⟨(R u7 Z1997 7),(R Z5663 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2741 u61 61),Z6806,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4123 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R (R Z5136 u84 84) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2245,Z5890,Z2245,Z2245⟩,⟨(R u121 Z2961 121),Z6928,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z599,(R (R Z4374 u93 93) u100 100),Z599,Z599⟩,⟨(R u76 Z1430 76),Z5438,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 Z2415 63),Z6236,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3325,(R Z7133 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3618,(R Z7491 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z4704,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R Z5575 u93 93),Z1790,Z1790⟩,⟨Z2656,Z6712,Z2656,Z2656⟩⟩,⟨⟨Z290,Z3826,(R Z7756 u28 28),Z290⟩,⟨Z1072,Z5034,Z1072,Z1072⟩,⟨(R u121 Z2128 121),(R (R Z5695 u100 100) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z2783 62),Z6835,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4179 u84 84) u120 120),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1229 u84 84),(R Z5210 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2278 76),(R Z5992 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z3046 121),Z6969,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,(R Z4408 u93 93),Z652,Z652⟩,⟨(R u62 Z1520 62),(R Z5470 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u104 Z2482 104),Z6300,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3382,Z7198,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R Z7590 u28 28),(R u1 Z41 1)⟩,⟨Z864,Z4927,Z864,Z864⟩,⟨Z1838,Z5609,Z1838,Z1838⟩,⟨Z2672,Z6740,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z320 71),Z3868,Z7828,(R u71 Z320 71)⟩,⟨Z1098,(R Z5089 u84 84),Z1098,Z1098⟩,⟨(R Z2185 u122 122),(R Z5771 u120 120),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u63 Z2833 63),Z6866,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u76 Z522 76),Z4231,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u90 Z1322 90),(R Z5235 u100 100),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2321 u61 61),Z6056,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R Z3119 u122 122),Z7009,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z683,Z4451,Z683,Z683⟩,⟨Z1651,Z5492,Z1651,Z1651⟩,⟨(R u57 Z2518 57),Z6404,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3441,Z7272,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3738,Z7628,(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,(R Z4966 u93 93),Z938,Z938⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5629 u120 120),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2694,Z6779,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z362 71),Z4064,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1127 u94 94),(R Z5117 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2224,Z5826,Z2224,Z2224⟩,⟨(R Z2900 u64 64),Z6895,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u76 Z582 76),Z4334,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1369,(R (R Z5419 u93 93) u100 100),Z1369,Z1369⟩,⟨(R u126 Z2377 126),Z6160,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7058 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R Z4504 u100 100) u120 120),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u65 Z1695 65),(R Z5516 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2590,Z6484,Z2590,Z2590⟩,⟨Z3489,Z7342,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3547,Z7437,(R u1 Z13 1)⟩,⟨(R u76 Z790 76),Z4675,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1758,(R Z5559 u93 93),Z1758,Z1758⟩,⟨Z2640,Z6632,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3787,Z7716,(R u71 (R u65 Z221 65) 71)⟩,⟨Z986,(R Z4995 u100 100),Z986,Z986⟩,⟨(R u57 Z2086 57),(R Z5668 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2758,Z6811,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4136 u84 84) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R Z5165 u84 84),Z1182,Z1182⟩,⟨Z2253,Z5930,Z2253,Z2253⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6933,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z618,(R Z4387 u93 93),Z618,Z618⟩,⟨(R u76 Z1439 76),(R Z5444 u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2434,Z6248,Z2434,Z2434⟩,⟨Z3351,Z7149,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7514,(R u65 Z29 65)⟩,⟨(R u1 Z825 1),(R Z4722 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1815 u100 100),(R (R Z5581 u93 93) u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2660,Z6719,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z302 7),Z3830,(R Z7766 u28 28),(R u7 Z302 7)⟩,⟨Z1076,(R Z5039 u120 120),Z1076,Z1076⟩,⟨Z2151,(R Z5700 u100 100),Z2151,Z2151⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6841 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4195,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5216,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u76 Z2287 76),Z6016,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u121 Z3059 121),Z6978,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z657,(R Z4416 u93 93),Z657,Z657⟩,⟨(R u31 Z1558 31),Z5475,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u104 Z2488 104),Z6324,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3388,(R Z7217 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R Z7595 u28 28),(R u65 Z62 65)⟩,⟨(R u90 Z895 90),(R Z4934 u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1885,Z5613,Z1885,Z1885⟩,⟨Z2676,Z6746,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z327 71),Z3876,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1102,(R Z5095 u84 84),Z1102,Z1102⟩,⟨Z2189,Z5779,Z2189,Z2189⟩,⟨(R u63 Z2842 63),Z6878,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4243 u120 120),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5240,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2342,Z6080,Z2342,Z2342⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7019,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4459 u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1655 u94 94) u95 95),Z5497,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u121 Z2542 121),Z6424,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3447,Z7288,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,(R Z7645 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R Z4971 u93 93),Z943,Z943⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5635 u120 120),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6783 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z366 71),Z4071,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),(R Z5121 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2233,(R Z5832 u120 120),Z2233,Z2233⟩,⟨(R u57 Z2940 57),Z6900,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4348,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1377,(R Z5424 u93 93),Z1377,Z1377⟩,⟨(R u126 Z2386 126),Z6180,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7079,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4571,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),(R (R Z5522 u93 93) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u122 122),Z6504,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3503,(R Z7358 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R Z7451 u28 28),(R u1 Z17 1)⟩,⟨(R u76 Z796 76),(R Z4683 u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1768,(R (R Z5563 u93 93) u120 120),Z1768,Z1768⟩,⟨Z2645,Z6652,Z2645,Z2645⟩⟩,⟨⟨Z247,Z3803,(R Z7741 u28 28),Z247⟩,⟨Z1032,Z5013,Z1032,Z1032⟩,⟨(R u121 Z2112 121),(R Z5673 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2767,Z6816,Z2767,Z2767⟩⟩,⟨⟨Z436,(R Z4151 u84 84),Z436,Z436⟩,⟨Z1195,(R (R Z5180 u84 84) u120 120),Z1195,Z1195⟩,⟨(R Z2264 u12 12),Z5960,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u57 Z3020 57),Z6946,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z625,(R Z4396 u93 93),Z625,Z625⟩,⟨(R u31 Z1459 31),(R Z5448 u100 100),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6268,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3357,Z7160,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R Z7529 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R Z4907 u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,(R Z5590 u100 100),Z1821,Z1821⟩,⟨Z2664,Z6724,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z309 7),Z3854,Z7800,(R u7 Z309 7)⟩,⟨Z1081,(R (R Z5059 u84 84) u93 93),Z1081,Z1081⟩,⟨Z2160,Z5757,Z2160,Z2160⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6847 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u90 Z486 90),Z4201,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u57 Z1254 57),(R Z5222 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2304,Z6029,Z2304,Z2304⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6982 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z664,Z4431,Z664,Z664⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5482,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u104 Z2495 104),Z6352,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3415,Z7244,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,Z7609,(R u65 Z66 65)⟩,⟨(R u90 Z908 90),Z4956,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1897,Z5618,Z1897,Z1897⟩,⟨Z2680,Z6757,Z2680,Z2680⟩⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,⟨Z1109,(R (R Z5102 u84 84) u93 93),Z1109,Z1109⟩,⟨Z2207,Z5790,Z2207,Z2207⟩,⟨(R (R Z2873 u120 120) u127 127),Z6886,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4314 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u31 Z1352 31),(R Z5244 u120 120),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2347,Z6104,Z2347,Z2347⟩,⟨(R u62 Z3193 62),Z7024,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z705,Z4464,Z705,Z705⟩,⟨(R u1 Z1663 1),(R Z5503 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z6444,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3455,Z7306,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3759,(R Z7651 u28 28),(R Z162 u12 12)⟩,⟨(R Z966 u84 84),(R (R Z4976 u93 93) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5640 u120 120),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2722,Z6789,Z2722,Z2722⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4084,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5125 u84 84),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2237,(R Z5854 u120 120),Z2237,Z2237⟩,⟨(R (R u57 Z2948 57) u61 61),Z6916,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4359 u120 120),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1390 u95 95),(R (R Z5428 u93 93) u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u126 Z2393 126),(R Z6196 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7100,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z749 71),Z4603,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1715,(R (R Z5526 u93 93) u100 100),Z1715,Z1715⟩,⟨Z2613,Z6524,Z2613,Z2613⟩,⟨Z3519,Z7380,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3609,Z7466,(R u65 Z21 65)⟩,⟨(R u76 Z803 76),Z4696,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1779,(R (R Z5569 u93 93) u120 120),Z1779,Z1779⟩,⟨Z2649,Z6692,Z2649,Z2649⟩⟩,⟨⟨Z268,Z3809,(R Z7748 u28 28),Z268⟩,⟨Z1049,Z5017,Z1049,Z1049⟩,⟨(R u121 Z2121 121),(R Z5681 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2772,(R Z6829 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4171 u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1205,(R (R Z5187 u84 84) u120 120),Z1205,Z1205⟩,⟨Z2271,Z5976,Z2271,Z2271⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6963,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z647,(R Z4404 u93 93),Z647,Z647⟩,⟨(R u62 Z1509 62),Z5464,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2467,Z6284,Z2467,Z2467⟩,⟨Z3375,Z7172,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R Z7568 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),Z4922,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1828,(R Z5594 u100 100),Z1828,Z1828⟩,⟨Z2668,Z6731,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z316 7),Z3861,Z7813,(R u7 Z316 7)⟩,⟨Z1087,(R Z5067 u84 84),Z1087,Z1087⟩,⟨Z2171,Z5766,Z2171,Z2171⟩,⟨Z2828,Z6860,Z2828,Z2828⟩⟩,⟨⟨(R Z515 u12 12),Z4215,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5228 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2316 u61 61),Z6044,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3114,(R Z6994 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z677,Z4440,Z677,Z677⟩,⟨(R u31 Z1614 31),Z5486,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2503,Z6376,Z2503,Z2503⟩,⟨Z3425,(R Z7255 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,Z7615,(R u65 Z71 65)⟩,⟨Z917,Z4960,Z917,Z917⟩,⟨(R Z1923 u103 103),Z5625,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2684,Z6762,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z339 7),Z3885,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1121,(R (R Z5108 u84 84) u93 93),Z1121,Z1121⟩,⟨Z2217,Z5817,Z2217,Z2217⟩,⟨(R (R Z2877 u103 103) u127 127),Z6890,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z578 76),Z4320,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u31 Z1359 31),Z5270,(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨(R u62 Z2358 62),Z6124,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3198 126),Z7045,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4486 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1675 1),(R Z5512 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2581,Z6464,Z2581,Z2581⟩,⟨Z3470,(R Z7333 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3764,(R Z7691 u28 28),(R Z166 u12 12)⟩,⟨Z971,Z4983,Z971,Z971⟩,⟨(R u7 Z1992 7),Z5645,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2732,(R Z6796 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u1 Z398 1),(R Z4111 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z5132 u84 84) u100 100),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2241,Z5864,Z2241,Z2241⟩,⟨(R u121 Z2957 121),Z6921,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z595 76),Z4364,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5434,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u63 Z2404 63),Z6220,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3321,Z7120,Z3321,Z3321⟩⟩,⟨⟨Z774,Z4631,Z774,Z774⟩,⟨(R Z1735 u38 38),(R (R Z5530 u93 93) u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2626,(R Z6548 u28 28),Z2626,Z2626⟩,⟨Z3527,Z7400,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3534,Z7421,(R u1 Z7 1)⟩,⟨(R u76 Z785 76),(R Z4663 u120 120),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u102 Z1755 102),(R Z5551 u93 93),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2634,Z6616,Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3782,Z7708,(R u7 (R u1 Z205 1) 7)⟩,⟨Z980,(R Z4988 u120 120),Z980,Z980⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5664 u100 100),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z2743 u61 61),Z6807,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4131 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),(R Z5150 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2247,Z5894,Z2247,Z2247⟩,⟨(R u121 Z2962 121),Z6929,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z606,(R (R Z4376 u93 93) u100 100),Z606,Z606⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5439,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u63 Z2418 63),Z6240,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3326,(R Z7135 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,Z7497,(R u65 Z26 65)⟩,⟨(R u1 Z819 1),(R Z4711 u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1791,(R Z5577 u93 93),Z1791,Z1791⟩,⟨Z2657,Z6713,Z2657,Z2657⟩⟩,⟨⟨(R u102 Z291 102),Z3827,(R Z7757 u28 28),(R u102 Z291 102)⟩,⟨(R Z1073 u93 93),Z5036,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2136,(R Z5696 u100 100),Z2136,Z2136⟩,⟨(R u62 Z2787 62),Z6836,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4180 u84 84) u120 120),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5212,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2280,Z6000,Z2280,Z2280⟩,⟨(R u121 Z3047 121),(R Z6972 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z653,(R (R Z4411 u93 93) u120 120),Z653,Z653⟩,⟨(R u31 Z1554 31),Z5471,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u104 Z2485 104),Z6304,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3384,Z7200,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R Z7591 u28 28),(R u1 Z42 1)⟩,⟨Z868,Z4930,Z868,Z868⟩,⟨(R Z1839 u40 40),Z5610,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2673,Z6741,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z321 71),Z3873,Z7837,(R u71 Z321 71)⟩,⟨Z1099,(R (R Z5090 u84 84) u100 100),Z1099,Z1099⟩,⟨(R Z2186 u122 122),Z5772,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u63 Z2836 63),Z6867,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u76 Z523 76),Z4235,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u90 Z1328 90),Z5237,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2332,Z6060,Z2332,Z2332⟩,⟨(R Z3120 u122 122),Z7012,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z689,Z4452,Z689,Z689⟩,⟨Z1652,Z5494,Z1652,Z1652⟩,⟨(R u121 Z2535 121),Z6408,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3443,Z7274,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,Z7630,(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,(R (R Z4967 u93 93) u100 100),Z940,Z940⟩,⟨(R u102 Z1956 102),Z5630,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6780,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4067 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u94 94),(R Z5118 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2226,Z5828,Z2226,Z2226⟩,⟨(R (R Z2903 u40 40) u64 64),Z6897,(R (R Z2903 u40 40) u64 64),(R (R Z2903 u40 40) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4336,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1370,(R Z5421 u93 93),Z1370,Z1370⟩,⟨(R u126 Z2380 126),Z6168,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u63 (R u31 Z3229 31) 63),Z7064,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4506 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R Z5517 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z6488,Z2602,Z2602⟩,⟨Z3498,(R Z7343 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3548,Z7442,(R u1 Z14 1)⟩,⟨(R u76 Z791 76),Z4676,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1762 u100 100),(R Z5560 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2642,Z6640,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3789,Z7719,(R u71 (R u65 Z231 65) 71)⟩,⟨Z989,(R Z4996 u100 100),Z989,Z989⟩,⟨(R u57 Z2089 57),(R (R Z5669 u100 100) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2761,Z6812,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z428 65),(R Z4139 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1183,(R (R Z5169 u84 84) u120 120),Z1183,Z1183⟩,⟨Z2254,Z5942,Z2254,Z2254⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6935,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z620,(R Z4388 u93 93),Z620,Z620⟩,⟨(R u31 Z1449 31),(R Z5445 u100 100),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6252,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3352,Z7150,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,Z7518,(R u65 Z30 65)⟩,⟨(R u1 Z827 1),(R Z4724 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5582 u93 93),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2661,Z6720,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z304 7),Z3832,(R Z7767 u28 28),(R u7 Z304 7)⟩,⟨Z1077,Z5040,Z1077,Z1077⟩,⟨Z2154,(R (R Z5702 u100 100) u120 120),Z2154,Z2154⟩,⟨(R u126 Z2807 126),(R Z6844 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4196,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1235,Z5217,Z1235,Z1235⟩,⟨(R Z2289 u100 100),Z6020,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u121 Z3060 121),Z6979,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z658,(R Z4422 u100 100),Z658,Z658⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5478 u120 120),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u104 Z2489 104),Z6328,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3390,Z7220,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R Z7596 u28 28),(R u65 Z63 65)⟩,⟨Z897,(R Z4952 u93 93),Z897,Z897⟩,⟨Z1888,(R Z5614 u120 120),Z1888,Z1888⟩,⟨Z2677,Z6748,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z328 71),Z3877,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,(R Z5096 u84 84),Z1103,Z1103⟩,⟨Z2194,(R Z5780 u120 120),Z2194,Z2194⟩,⟨Z2848,Z6879,Z2848,Z2848⟩⟩,⟨⟨Z535,(R Z4244 u120 120),Z535,Z535⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5241,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2344,Z6088,Z2344,Z2344⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7020,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4460 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1656 u94 94) u95 95),Z5499,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u121 Z2544 121),Z6428,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3451,(R Z7297 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R Z7648 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z956,(R Z4972 u93 93),Z956,Z956⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5636,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6785,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4074 u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5122 u84 84),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2234,Z5833,Z2234,Z2234⟩,⟨(R u57 Z2945 57),Z6909,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4351,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1387,(R Z5425 u93 93),Z1387,Z1387⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6184,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R u126 Z3302 126),Z7092,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4584,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),(R (R Z5523 u93 93) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2610 u122 122),Z6508,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3505,(R Z7359 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7461,(R u1 Z18 1)⟩,⟨(R u76 Z797 76),(R Z4684 u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1770,(R Z5566 u93 93),Z1770,Z1770⟩,⟨Z2646,Z6660,Z2646,Z2646⟩⟩,⟨⟨Z259,Z3805,(R Z7744 u28 28),Z259⟩,⟨Z1044,Z5014,Z1044,Z1044⟩,⟨(R u121 Z2115 121),(R Z5676 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2769,Z6817,Z2769,Z2769⟩⟩,⟨⟨Z440,(R Z4154 u84 84),Z440,Z440⟩,⟨Z1197,(R Z5181 u84 84),Z1197,Z1197⟩,⟨(R Z2267 u12 12),Z5964,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u57 Z3021 57),Z6948,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z626,(R Z4399 u93 93),Z626,Z626⟩,⟨(R u31 Z1461 31),(R Z5450 u100 100),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R (R Z2453 u103 103) u127 127),Z6272,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3359,Z7167,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R Z7530 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R Z4908 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z5591 u100 100),Z1822,Z1822⟩,⟨Z2665,Z6725,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z310 7),Z3858,Z7801,(R u7 Z310 7)⟩,⟨Z1082,(R Z5060 u84 84),Z1082,Z1082⟩,⟨Z2161,Z5759,Z2161,Z2161⟩,⟨Z2825,Z6856,Z2825,Z2825⟩⟩,⟨⟨Z493,Z4203,Z493,Z493⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5223 u93 93) u100 100),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2306,Z6032,Z2306,Z2306⟩,⟨(R (R Z3094 u28 28) u64 64),Z6984,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z669,Z4434,Z669,Z669⟩,⟨(R u31 Z1574 31),Z5483,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u104 Z2497 104),Z6356,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3417,(R Z7249 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,Z7610,(R u65 Z67 65)⟩,⟨Z909,Z4957,Z909,Z909⟩,⟨(R u102 Z1902 102),Z5619,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2681,Z6758,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z335 7),Z3881,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,(R (R (R Z5103 u84 84) u93 93) u100 100),Z1114,Z1114⟩,⟨Z2210,Z5798,Z2210,Z2210⟩,⟨(R (R Z2874 u103 103) u120 120),Z6887,(R (R Z2874 u103 103) u120 120),(R (R Z2874 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4315 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u31 Z1353 31),(R Z5252 u100 100),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨Z2348,Z6108,Z2348,Z2348⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7026,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4474 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z5504,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z6448,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3456,Z7316,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3760,Z7663,(R Z163 u12 12)⟩,⟨(R Z967 u84 84),(R Z4979 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1969 102),Z5641,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2723,Z6791,Z2723,Z2723⟩⟩,⟨⟨Z387,Z4086,Z387,Z387⟩,⟨(R u7 Z1145 7),(R (R Z5128 u84 84) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2238,Z5855,Z2238,Z2238⟩,⟨(R u121 Z2954 121),Z6917,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4360 u120 120),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1392 u95 95),(R Z5429 u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6204,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3317,Z7103,Z3317,Z3317⟩⟩,⟨⟨(R Z754 u95 95),(R Z4610 u120 120),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1726,(R (R Z5527 u93 93) u100 100),Z1726,Z1726⟩,⟨Z2619,Z6528,Z2619,Z2619⟩,⟨Z3521,Z7385,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3610,Z7470,(R u65 Z22 65)⟩,⟨Z808,(R Z4699 u120 120),Z808,Z808⟩,⟨Z1787,(R Z5570 u93 93),Z1787,Z1787⟩,⟨Z2651,Z6700,Z2651,Z2651⟩⟩,⟨⟨(R Z269 u38 38),Z3823,(R Z7750 u28 28),(R Z269 u38 38)⟩,⟨Z1053,(R Z5018 u120 120),Z1053,Z1053⟩,⟨(R u121 Z2123 121),(R Z5685 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z2774 62),Z6831,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4172 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1206,(R (R Z5190 u84 84) u120 120),Z1206,Z1206⟩,⟨(R u76 Z2272 76),Z5980,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6964,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4405 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u62 Z1510 62),Z5465,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6288,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3376,Z7176,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,(R Z7578 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R Z4923 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1832,(R (R Z5595 u100 100) u120 120),Z1832,Z1832⟩,⟨Z2669,Z6733,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z317 7),Z3862,Z7815,(R u7 Z317 7)⟩,⟨Z1088,(R Z5069 u84 84),Z1088,Z1088⟩,⟨Z2177,Z5768,Z2177,Z2177⟩,⟨Z2829,Z6861,Z2829,Z2829⟩⟩,⟨⟨(R Z517 u12 12),Z4218,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5229 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2318 u61 61),Z6048,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3115,(R Z6995 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z678,Z4443,Z678,Z678⟩,⟨(R (R Z1632 u28 28) u64 64),Z5488,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2507,Z6380,Z2507,Z2507⟩,⟨Z3427,Z7265,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7616,Z88⟩,⟨Z922,Z4961,Z922,Z922⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5626,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2685,Z6766,Z2685,Z2685⟩⟩,⟨⟨(R u7 Z340 7),Z3899,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),(R (R Z5111 u84 84) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2220,(R Z5820 u120 120),Z2220,Z2220⟩,⟨Z2879,(R Z6891 u28 28),Z2879,Z2879⟩⟩,⟨⟨(R u76 Z579 76),(R Z4322 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u31 Z1360 31),(R Z5289 u120 120),(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨(R u62 Z2360 62),Z6128,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3201 126),Z7046,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4495 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R Z5513 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z6468,Z2582,Z2582⟩,⟨Z3471,Z7337,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3775,(R Z7693 u28 28),(R u76 Z178 76)⟩,⟨Z973,Z4984,Z973,Z973⟩,⟨(R u7 Z1993 7),(R Z5647 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2735,Z6798,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z404 1),Z4114,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1158 71),(R (R Z5133 u84 84) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,(R Z5866 u120 120),Z2242,Z2242⟩,⟨(R u121 Z2958 121),(R Z6922 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4369 u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u90 Z1424 90),Z5435,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 Z2407 63),Z6224,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3322,Z7121,Z3322,Z3322⟩⟩,⟨⟨(R Z779 u12 12),Z4636,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1738 u38 38),(R Z5542 u93 93),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2629,(R Z6560 u28 28),Z2629,Z2629⟩,⟨Z3528,Z7412,Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40896 ok40896)
