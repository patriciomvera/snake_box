import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s34019 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126450682658823) (lf 7231862349700968775702) (lf 57349)) (node (lf 58827831861283) (lf 1026943867054456876) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449747535) (lf 123152416637000) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 1130512370872401982) (lf 7986667575) (lf 7986667575))) (node (node (lf 112160656171140) (lf 119853881704459) (lf 8191210140623480274976) (lf 112160656171140)) (node (lf 34638307581975) (lf 9371909858729212428340) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101255893) (lf 9371981937213971415130) (lf 15101255893) (lf 15101255893)) (node (lf 3547567) (lf 5903651732698609958920) (lf 3547567) (lf 3547567))) (node (node (lf 2214764553) (lf 9371810766343270563868) (lf 882802290967740464) (lf 2214764553)) (node (lf 175926222913568) (lf 8265123229802647207990) (lf 175926222913568) (lf 175926222913568)) (node (lf 193520556703776) (lf 1130488178797658132) (lf 193520556703776) (lf 193520556703776)) (node (lf 3473719) (lf 6493920523659648335884) (lf 3473719) (lf 3473719))) (node (node (lf 53330676293649) (lf 1026920777309929516) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687899719) (lf 1117018059967332410) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 1130507970812559392) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490145) (lf 675621314945531924) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335443) (lf 98963160465419) (lf 855766399552307222) (lf 1335443)) (node (lf 4228259887) (lf 7822239241346715402292) (lf 4228259887) (lf 4228259887)) (node (lf 15034097868) (lf 8412697194487219961932) (lf 15034097868) (lf 15034097868)) (node (lf 25233924200) (lf 138001997692998) (lf 25233924200) (lf 25233924200))) (node (node (lf 3288604689) (lf 864776894657429532) (lf 101166075953188) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 1116991671688314932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558295504352788506) (lf 1117019159479009382) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326223) (lf 7453205256490795139080) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 8043735265026314502172) (lf 111063023288394) (lf 1286173)) (node (lf 9445602264933327044768) (lf 1144014369366818870) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504023779) (lf 137998642249748) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 828747003226963980) (lf 3440961) (lf 3440961))) (node (node (lf 1017911383462019235) (lf 105557948629036) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 44535120453641) (lf 7822338327135587500096) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584176538181550126) (lf 138001058660388) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3285391) (lf 8191075026037589147668) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 119852807700491) (lf 828753601236353050) (lf 10000343173)) (node (lf 1466419) (lf 7527136372163099492404) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 963886875604074580) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2089087) (lf 5682227753418909384712) (lf 2089087) (lf 2089087))) (node (node (lf 1220629) (lf 8043591149838238384156) (lf 855785095410728998) (lf 1220629)) (node (lf 1414164371814629402) (lf 7822284278442500816950) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832738461) (lf 1130507969201946632) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 882806691161735176) (lf 3522845) (lf 3522845))) (node (node (lf 103914386186381) (lf 1008892085552283676) (lf 1071961172301643838) (lf 103914386186381)) (node (lf 15235342531) (lf 119852807815226) (lf 15235342531) (lf 15235342531)) (node (lf 1099004218327990436) (lf 1130512368188047382) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457353) (lf 7453232280287582666764) (lf 3457353) (lf 3457353))) (node (node (lf 56628540137507) (lf 125351037042732) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979639883) (lf 8412697187890150195264) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 134701315325990) (lf 679987) (lf 679987)) (node (lf 3187075) (lf 999900282278887444) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899086345) (lf 139646433034247) (lf 738678306798600224) (lf 4899086345)) (node (lf 169328347856916) (lf 8043699249423435006004) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641470487) (lf 9371954913417183887446) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105569) (lf 7010429355525432049672) (lf 2105569) (lf 2105569))) (node (node (lf 954848892909928580) (lf 819740901202378780) (lf 107764488110122) (lf 954848892909928580)) (node (lf 69823216672815) (lf 8412634131997808754742) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025195735) (lf 1130491476795719692) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244331) (lf 7453376393276635529224) (lf 3244331) (lf 3244331))) (node (node (lf 1564833) (lf 954862082686615596) (lf 999910174930747466) (lf 1564833)) (node (lf 125907840311491) (lf 1035945568885194810) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720846502) (lf 1130507970409906202) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424599) (lf 7674728317161321299980) (lf 3424599) (lf 3424599))) (node (node (lf 11879637129) (lf 1026937269984591916) (lf 11879637129) (lf 11879637129)) (node (lf 44535388872717) (lf 1144019866924957760) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 1130512369932877872) (lf 1728691) (lf 1728691)) (node (lf 981870486713761803) (lf 7674755343157132083220) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 548869) (lf 139646432804875) (lf 101165136429078) (lf 548869)) (node (lf 90068884532267569981440010) (lf 1144037459110920236) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 126450951569480) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 138001460822078) (lf 16712130743) (lf 16712130743))) (node (node (lf 139271) (lf 1117015860944044043) (lf 7674728328156437577760) (lf 139271)) (node (lf 11437512784544503578646) (lf 9150566944242804670516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354475983060) (lf 1026943867457142880) (lf 136354475983060) (lf 136354475983060)) (node (lf 3293449) (lf 7231817306008113594376) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 981870486714122268) (lf 936845486496284720) (lf 1269787)) (node (lf 106115691389089) (lf 9150566945342316298294) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025113761) (lf 1103473178103300116) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440955) (lf 7305577262904345001996) (lf 3440955) (lf 3440955))) (node (node (lf 15101075617) (lf 1144014369366392876) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821735768226848774) (lf 136347495776314) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 876589) (lf 1130514567882424352) (lf 876589) (lf 876589)) (node (lf 3359079) (lf 7231817312605183361044) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1089541) (lf 864791188308672523) (lf 8191246163922941165590) (lf 1089541)) (node (lf 7449468971) (lf 819754095341912116) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 1008918473831350348) (lf 6107619411) (lf 6107619411)) (node (lf 2089211) (lf 138002266128458) (lf 2089211) (lf 2089211))) (node (node (lf 1543675923) (lf 963856087935975452) (lf 855785095276511268) (lf 1543675923)) (node (lf 12416639157) (lf 918834384642457654) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029609626) (lf 1130484879457419272) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408153) (lf 6493992579054663139336) (lf 3408153) (lf 3408153))) (node (node (lf 18143888187405) (lf 9150539909450900865052) (lf 7305793463174249873470) (lf 18143888187405)) (node (lf 5033730115) (lf 954868679756480570) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 1130491477466808342) (lf 15504007331) (lf 15504007331)) (node (lf 3359043) (lf 7453178237092054122508) (lf 3359043) (lf 3359043))) (node (node (lf 55528894275589) (lf 981890277923356716) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259970569) (lf 918839884214009920) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040730801) (lf 134701181108260) (lf 16040730801) (lf 16040730801)) (node (lf 3359091) (lf 7674584206371291693076) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074117765) (lf 136347495383051) (lf 936833390257455130) (lf 11074117765)) (node (lf 3557187603) (lf 8265006135112823734324) (lf 3557187603) (lf 3557187603)) (node (lf 1531270608053633044) (lf 1026937270387376212) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563509310) (lf 6493884492663606050824) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5704491029) (lf 810733701947621404) (lf 936849888703545382) (lf 5704491029)) (node (lf 12953559197) (lf 8412580088802280210486) (lf 12953559197) (lf 12953559197)) (node (lf 53332690034767) (lf 1130512367248523272) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277089) (lf 999900281473581064) (lf 3277089) (lf 3277089))) (node (node (lf 121506840682645) (lf 1026906484061798428) (lf 7674755369545411149892) (lf 121506840682645)) (node (lf 1613893) (lf 954875276826345530) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 1103503964563554326) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342667) (lf 76972793610252) (lf 3342667) (lf 3342667))) (node (node (lf 10847144912192639614982) (lf 139646433034284) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385855918090) (lf 8412724209487914467392) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007267) (lf 138000520839210) (lf 2007267) (lf 2007267)) (node (lf 3383707) (lf 7674701299961603538964) (lf 3383707) (lf 3383707)))) (node (node (node (lf 221195) (lf 1117004865827602443) (lf 891800691847544864) (lf 221195)) (node (lf 103915996995749) (lf 7896161325630509187124) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104419007622332438) (lf 9371972927815693402198) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3187075) (lf 8191020976244990836744) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 918820090991296540) (lf 104460584468522) (lf 1237015)) (node (lf 11732696719070832541742) (lf 9371864823832450269238) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 15101321431) (lf 134699569987596) (lf 15101321431) (lf 15101321431)) (node (lf 3211569) (lf 7674755336560062316552) (lf 3211569) (lf 3211569))) (node (node (lf 1826971) (lf 1026919677798285356) (lf 1826971) (lf 1826971)) (node (lf 125907840311429) (lf 1026940568519524410) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 1130517866014703642) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440987) (lf 891789699013197836) (lf 3440987) (lf 3440987))) (node (node (lf 12416491657) (lf 1144030862041055276) (lf 12416491657) (lf 12416491657)) (node (lf 114912724082829) (lf 112157300195400) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007253) (lf 138000521297968) (lf 2007253) (lf 2007253)) (node (lf 98959536521227) (lf 8191291198819703324692) (lf 98959536521227) (lf 98959536521227))))) (node (node (node (node (lf 548875) (lf 98960878764043) (lf 882806692101259286) (lf 548875)) (node (lf 24741897609229) (lf 1144039658134208556) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 1144050653250650184) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781975) (lf 1130514570298343492) (lf 16577781975) (lf 16577781975))) (node (node (lf 9961593105863934033926) (lf 1144039658134208523) (lf 8191246169420499304480) (lf 9961593105863934033926)) (node (lf 105015777091751) (lf 1008905279691817012) (lf 105015777091751) (lf 105015777091751)) (node (lf 16644833494) (lf 9371981940512506298464) (lf 16644833494) (lf 16644833494)) (node (lf 3244301) (lf 8191047997842755108872) (lf 3244301) (lf 3244301))) (node (node (lf 10404368996933625331722) (lf 85769021095964) (lf 104465953521726) (lf 10404368996933625331722)) (node (lf 106115557105825) (lf 9371954895824997842998) (lf 106115557105825) (lf 106115557105825)) (node (lf 17248821457) (lf 134702523645972) (lf 17248821457) (lf 17248821457)) (node (lf 3162431) (lf 666609717644263436) (lf 3162431) (lf 3162431))) (node (node (lf 2617548835) (lf 116553870164012) (lf 2617548835) (lf 2617548835)) (node (lf 15436669122) (lf 954868679756546112) (lf 15436669122) (lf 15436669122)) (node (lf 1639368545190641708) (lf 137999447556128) (lf 1639368545190641708) (lf 1639368545190641708)) (node (lf 3228009) (lf 6125039689778361270292) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4630585349) (lf 1026920777309929483) (lf 936831192845123606) (lf 4630585349)) (node (lf 1450033) (lf 954862082686664756) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 9371972922318135263308) (lf 14698586323) (lf 14698586323)) (node (lf 2056381) (lf 138002668781648) (lf 2056381) (lf 2056381))) (node (node (lf 10134659219) (lf 85769020866588) (lf 7305793448880598712356) (lf 10134659219)) (node (lf 12953526453) (lf 1008906378532044854) (lf 12953526453) (lf 12953526453)) (node (lf 14832853205) (lf 1103472077786349576) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 828753600028393480) (lf 3195163) (lf 3195163))) (node (node (lf 1279038238836817932) (lf 9150548916650155622428) (lf 7674737351848366751806) (lf 1279038238836817932)) (node (lf 6644392003) (lf 1026926274868150330) (lf 6644392003) (lf 6644392003)) (node (lf 7047258181) (lf 1130494776001740822) (lf 7047258181) (lf 7047258181)) (node (lf 3342661) (lf 7231844329804901122060) (lf 3342661) (lf 3342661))) (node (node (lf 15369281699) (lf 105560230330412) (lf 15369281699) (lf 15369281699)) (node (lf 12101532526851584983048) (lf 954868681233039424) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15973613744) (lf 134702523793446) (lf 15973613744) (lf 15973613744)) (node (lf 3252619) (lf 855765297221943316) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 981890277923356683) (lf 936849887898239002) (lf 13221798021)) (node (lf 12282405043) (lf 9371810779537410097204) (lf 12282405043) (lf 12282405043)) (node (lf 14295916741) (lf 1117009263874359380) (lf 14295916741) (lf 14295916741)) (node (lf 9445881521099197104318) (lf 630578721601978376) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99516339626131) (lf 7084369465202851627036) (lf 7305766428382346068006) (lf 99516339626131)) (node (lf 35738356244535) (lf 9371810780636921724982) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909938767) (lf 134699302060040) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162407) (lf 7674701293364533772296) (lf 3162407) (lf 3162407))) (node (node (lf 6936696433977169445004) (lf 1116978477548781596) (lf 999906876395864132) (lf 6936696433977169445004)) (node (lf 55531042054213) (lf 112157300195386) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 1103512760656707606) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342673) (lf 855785093665898508) (lf 3342673) (lf 3342673))) (node (node (lf 15503515811) (lf 1008918473160097836) (lf 15503515811) (lf 15503515811)) (node (lf 13691871426) (lf 9371954901322555981888) (lf 13691871426) (lf 13691871426)) (node (lf 2023651) (lf 138001997414442) (lf 2023651) (lf 2023651)) (node (lf 3539327) (lf 7453367392674450538516) (lf 3539327) (lf 3539327)))) (node (node (node (lf 42333143965709) (lf 116555346771979) (lf 8191147090228696973344) (lf 42333143965709)) (node (lf 103915996881045) (lf 8486457135990288580660) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134471) (lf 8412724223781565628506) (lf 14430134471) (lf 14430134471)) (node (lf 3252619) (lf 6493929528659879837704) (lf 3252619) (lf 3252619))) (node (node (lf 10256777044238822162438) (lf 1144000075715264540) (lf 891813893100847152) (lf 10256777044238822162438)) (node (lf 17114325175) (lf 954863183674900534) (lf 17114325175) (lf 17114325175)) (node (lf 17114587355) (lf 1130507969470382092) (lf 17114587355) (lf 17114587355)) (node (lf 3375413) (lf 936823496263729160) (lf 3375413) (lf 3375413))) (node (node (lf 999903581619568790) (lf 1144013269854748716) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1026932878448541828) (lf 1144034160575987770) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738633) (lf 1103472079396962336) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162463) (lf 6124994653782087483412) (lf 3162463) (lf 3162463))) (node (node (lf 96768164659336) (lf 1035945568885194796) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912724033677) (lf 1144030862041055304) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147495) (lf 134703463465030) (lf 8121147495) (lf 8121147495)) (node (lf 105557411594251) (lf 720658406570197014) (lf 105557411594251) (lf 105557411594251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981883680853491723) (lf 999900282413105174) (lf 77978150488493595035746308)) (node (lf 3288702989) (lf 139646433312812) (lf 3288702989) (lf 3288702989)) (node (lf 12396576851988690042896) (lf 9150539935839179931724) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 1130514570432561222) (lf 2039929) (lf 2039929))) (node (node (lf 5435957261) (lf 1144050653250650123) (lf 8191291205416773091360) (lf 5435957261)) (node (lf 105015642841239) (lf 1026919678201331764) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 1035953265735155812) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 828750301493461000) (lf 3211535) (lf 3211535))) (node (node (lf 14698127515) (lf 8412634117704157593628) (lf 936857586492899398) (lf 14698127515)) (node (lf 7121298999747529801888) (lf 9371972910223507357750) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859683) (lf 1130512368053829652) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 675616912738271244) (lf 3309887) (lf 3309887))) (node (node (lf 12013838499) (lf 126450682773548) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 1026926274868215872) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324271) (lf 134701180600356) (lf 69826438324271) (lf 69826438324271)) (node (lf 3441003) (lf 7231844334202947633172) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483200005) (lf 105557411708939) (lf 7231844337501482516506) (lf 2483200005)) (node (lf 1369121227842879504) (lf 1035926877187293236) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134467) (lf 1144026463994724428) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 1130534363252768862) (lf 2007261) (lf 2007261))) (node (node (lf 12013723795) (lf 810733698726395932) (lf 891802893152731172) (lf 12013723795)) (node (lf 34638576115755) (lf 1116992771199549494) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305037) (lf 137997836435464) (lf 15101305037) (lf 15101305037)) (node (lf 3326235) (lf 909801896485928968) (lf 3326235) (lf 3326235))) (node (node (lf 103914654638235) (lf 9150566931048665137180) (lf 909831585313407038) (lf 103914654638235)) (node (lf 14161584323) (lf 1144019866924613690) (lf 14161584323) (lf 14161584323)) (node (lf 13134550210374361710628) (lf 138001058545686) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3260743) (lf 720652913172807692) (lf 3260743) (lf 3260743))) (node (node (lf 15369281669) (lf 116553870278700) (lf 15369281669) (lf 15369281669)) (node (lf 58829174317131) (lf 8486466149786613104704) (lf 58829174317131) (lf 58829174317131)) (node (lf 974931) (lf 1130512369261789222) (lf 974931) (lf 974931)) (node (lf 3449251) (lf 882806691967041556) (lf 3449251) (lf 3449251)))) (node (node (node (lf 581639) (lf 1144019866924613643) (lf 882790196339834906) (lf 581639)) (node (lf 12282388627) (lf 1035926877187407924) (lf 12282388627) (lf 12282388627)) (node (lf 14832803989) (lf 9150566962934502342742) (lf 14832803989) (lf 14832803989)) (node (lf 17249067201) (lf 6124985639985762959368) (lf 17249067201) (lf 17249067201))) (node (node (lf 117108525670533) (lf 8043600157037493141532) (lf 909818391173873702) (lf 117108525670533)) (node (lf 69823350956079) (lf 100062672257078) (lf 69823350956079) (lf 69823350956079)) (node (lf 12913153249393756520526) (lf 1103463281961631756) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3309863) (lf 7453367386077380771848) (lf 3309863) (lf 3309863))) (node (node (lf 8117414155484147122316) (lf 98959939239980) (lf 8191291226307494019142) (lf 8117414155484147122316)) (node (lf 97926681115941660810297348) (lf 116555346772026) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805726941383) (lf 1130494776270176282) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490133) (lf 101164465848332) (lf 3490133) (lf 3490133))) (node (node (lf 11879637157) (lf 1117004865827602476) (lf 11879637157) (lf 11879637157)) (node (lf 1679437) (lf 9371972915721065496640) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 16845176874) (lf 2056403) (lf 2056403)) (node (lf 85765799510027) (lf 7453376399873705295892) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 81000833945388945089052676) (lf 1008923970718318603) (lf 909828290536620064) (lf 81000833945388945089052676)) (node (lf 9002857884217955877012) (lf 8043744285419708792884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430036119) (lf 9371954915616207143002) (lf 14430036119) (lf 14430036119)) (node (lf 3326211) (lf 7453160220494521352200) (lf 3326211) (lf 3326211))) (node (node (lf 117659959222418) (lf 8412580074508629049372) (lf 8191210149419573297200) (lf 117659959222418)) (node (lf 1441187619047604256) (lf 8412679167994082541622) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 1130525561656688652) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522869) (lf 5903624713299868942348) (lf 3522869) (lf 3522869))) (node (node (lf 6509830173) (lf 918834384642424876) (lf 6509830173) (lf 6509830173)) (node (lf 47833655337027) (lf 1117015860944044090) (lf 47833655337027) (lf 47833655337027)) (node (lf 7449960523) (lf 137999447048224) (lf 7449960523) (lf 7449960523)) (node (lf 3342687) (lf 7305586274501646270484) (lf 3342687) (lf 3342687))) (node (node (lf 25841543503907) (lf 1026940568519524396) (lf 25841543503907) (lf 25841543503907)) (node (lf 990906280989720716) (lf 119853881704520) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523800663) (lf 16443179112) (lf 8523800663) (lf 8523800663)) (node (lf 117653515894791) (lf 7674566193072293806102) (lf 117653515894791) (lf 117653515894791)))))) (node (node (node (node (node (lf 90117) (lf 126450682658827) (lf 738672809240461334) (lf 90117)) (node (lf 90067113590792198824411146) (lf 1035951066443415596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 1144037459110920264) (lf 5302214727) (lf 5302214727)) (node (lf 17114800375) (lf 1130514569895690302) (lf 17114800375) (lf 17114800375))) (node (node (lf 13691363460) (lf 1117012562409111563) (lf 855771897110446112) (lf 13691363460)) (node (lf 65424633159703) (lf 8265123228703135580212) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711868629) (lf 1117012562409242714) (lf 16711868629) (lf 16711868629)) (node (lf 3383707) (lf 693629112224530440) (lf 3383707) (lf 3383707))) (node (node (lf 153933775552532) (lf 918820090991411228) (lf 7674737344151785357360) (lf 153933775552532)) (node (lf 106115691421881) (lf 8412697182392592056374) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101321437) (lf 1130491477332590612) (lf 15101321437) (lf 15101321437)) (node (lf 3522871) (lf 828743704692031500) (lf 3522871) (lf 3522871))) (node (node (lf 10625756967207516209168) (lf 1035927976698888236) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 56630687948871) (lf 1144039658134208570) (lf 56630687948871) (lf 56630687948871)) (node (lf 13355938164155175485482) (lf 1103489671583268896) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3514795) (lf 6493947549655459119124) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 1116991671687872523) (lf 7305793441184017317910) (lf 1597587)) (node (lf 7449485359) (lf 7896026217641687826484) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 981896876067078220) (lf 1728595) (lf 1728595)) (node (lf 16712130745) (lf 1130534361642156102) (lf 16712130745) (lf 16712130745))) (node (node (lf 5436088337) (lf 85766739165212) (lf 90166933143588) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 1144013269855191092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 9372063008604333998182) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 7674566185375712411656) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236565) (lf 8412670146501176623132) (lf 999913478834339920) (lf 18143888236565)) (node (lf 9445602263833815416992) (lf 9372062982216054931510) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15369789635) (lf 1130534358286712852) (lf 15369789635) (lf 15369789635)) (node (lf 3506497) (lf 7010456379322219577356) (lf 3506497) (lf 3506497))) (node (node (lf 1351717) (lf 918839882200645676) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 7896125303430559924288) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718439) (lf 1130507971080994852) (lf 17114718439) (lf 17114718439)) (node (lf 3309935) (lf 720657311219318804) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074084997) (lf 125351036928011) (lf 101165404864538) (lf 11074084997)) (node (lf 3691421747) (lf 7822284277342989189172) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 9150566961834990714964) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 5903588682303826657288) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3556941843) (lf 8264952078723155656732) (lf 882806693175001126) (lf 3556941843)) (node (lf 1414164371814563866) (lf 7896071254737473241142) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8265136760400524181660) (lf 1103489669972656136) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3178785) (lf 891813890416492552) (lf 3178785) (lf 3178785))) (node (node (lf 121506572230797) (lf 9150593952646429409308) (lf 7453376426261984362564) (lf 121506572230797)) (node (lf 14161633475) (lf 7114129466) (lf 14161633475) (lf 14161633475)) (node (lf 134155788124324) (lf 1130514567211335702) (lf 134155788124324) (lf 134155788124324)) (node (lf 3162443) (lf 101164465340428) (lf 3162443) (lf 3162443))) (node (node (lf 56628540203047) (lf 126450682888236) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979607107) (lf 981890278997311552) (lf 58829979607107) (lf 58829979607107)) (node (lf 1666396739890462770) (lf 137999850209318) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 3219847) (lf 101165002719252) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205138888510980100) (lf 139646433034251) (lf 828753601639006240) (lf 9740205138888510980100)) (node (lf 1387137825643986964) (lf 918833287144243252) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 8486529212276024311894) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105537) (lf 7305577260705321746440) (lf 2105537) (lf 2105537))) (node (node (lf 954862087519248530) (lf 9371765730346996776988) (lf 108863999754282) (lf 954862087519248530)) (node (lf 11732417495893935570990) (lf 8486421108292781178934) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 140202833862875) (lf 1103472078054785036) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309867) (lf 7674737322161552801800) (lf 3309867) (lf 3309867))) (node (node (lf 1826977) (lf 963869282075574316) (lf 1071967769371410506) (lf 1826977)) (node (lf 125908377182403) (lf 117654858416186) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071983720075411622) (lf 1130511268944838682) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490135) (lf 882782499758440460) (lf 3490135) (lf 3490135))) (node (node (lf 12416508041) (lf 1035944469373550636) (lf 12416508041) (lf 12416508041)) (node (lf 5436448781) (lf 9372062987713613070400) (lf 5436448781) (lf 5436448781)) (node (lf 9224480056518695862450) (lf 1130514568956166192) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1008892084880637963) (lf 8191264177221939052564) (lf 1008892084880637963) (lf 1008892084880637963))))) (node (node (node (node (lf 286727) (lf 819754091852234763) (lf 891795194289405974) (lf 286727)) (node (lf 26941055131685) (lf 1035953265466703916) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1144040757645852744) (lf 7449731143) (lf 7449731143)) (node (lf 17114783975) (lf 1130534361105285182) (lf 17114783975) (lf 17114783975))) (node (node (lf 385041) (lf 1144037459110920203) (lf 882793494874718240) (lf 385041)) (node (lf 11437512780695877238806) (lf 9371927873127721943092) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15034138836) (lf 9150612004428334268512) (lf 15034138836) (lf 15034138836)) (node (lf 3326217) (lf 7305604282303086018568) (lf 3326217) (lf 3326217))) (node (node (lf 32437539397651) (lf 1008892084880998428) (lf 882809992917844030) (lf 32437539397651)) (node (lf 141300197744825) (lf 9371927874227233570870) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305041) (lf 137998641741844) (lf 15101305041) (lf 15101305041)) (node (lf 3473723) (lf 7453151215494289850380) (lf 3473723) (lf 3473723))) (node (node (lf 123708011454621) (lf 105557411708972) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768159698950) (lf 139646433312826) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 827469) (lf 1130517866417356832) (lf 827469) (lf 827469)) (node (lf 3457383) (lf 7305604288900155785236) (lf 3457383) (lf 3457383)))) (node (node (node (lf 872488965) (lf 954863182198259723) (lf 891795196571336726) (lf 872488965)) (node (lf 4228243495) (lf 9371765743541136310324) (lf 4228243495) (lf 4228243495)) (node (lf 5839151171) (lf 8486529206778466173004) (lf 5839151171) (lf 5839151171)) (node (lf 2056411) (lf 1130534361910591562) (lf 2056411) (lf 2056411))) (node (node (lf 1812111379) (lf 981870486713892892) (lf 936849888569327652) (lf 1812111379)) (node (lf 12953526455) (lf 954863182198292534) (lf 12953526455) (lf 12953526455)) (node (lf 9224362949183415074970) (lf 1130485978969063432) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490073) (lf 7231862342004387381256) (lf 3490073) (lf 3490073))) (node (node (lf 10477894764999764770828) (lf 9371900838335818137628) (lf 7674728344649111994430) (lf 10477894764999764770828)) (node (lf 5570601027) (lf 963875879145439290) (lf 5570601027) (lf 5570601027)) (node (lf 1035953273856082082) (lf 1103472078725873686) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178821) (lf 693631315408535564) (lf 3178821) (lf 3178821))) (node (node (lf 10773348923200854310916) (lf 1008911876090232876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 9150503900445091135552) (lf 57729796874249) (lf 57729796874249)) (node (lf 17248690353) (lf 1130534359360454692) (lf 17248690353) (lf 17248690353)) (node (lf 3391859) (lf 828753600833699860) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221601413) (lf 139646432919563) (lf 999883785980166170) (lf 13221601413)) (node (lf 3959873587) (lf 8412580087702768582708) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 9150611997831264501844) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9445881521099734106334) (lf 7010393326728413020168) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3556941829) (lf 9150395794262824747036) (lf 999900283486847014) (lf 3556941829)) (node (lf 12685058205) (lf 8486367065097252634678) (lf 12685058205) (lf 12685058205)) (node (lf 69825498701915) (lf 1130514566271811592) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178789) (lf 101164197412872) (lf 3178789) (lf 3178789))) (node (node (lf 103914654638221) (lf 9371972895929856196636) (lf 909834883848290372) (lf 103914654638221)) (node (lf 46734143692867) (lf 981896874993221690) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731273252903) (lf 1130525562327777302) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457357) (lf 828759097855049740) (lf 3457357) (lf 3457357))) (node (node (lf 10847144912193109417990) (lf 954875276826345516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385788735498) (lf 8486511185782886891584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 16845832234) (lf 2007251) (lf 2007251)) (node (lf 3408255) (lf 8191210134026410508308) (lf 3408255) (lf 3408255)))) (node (node (node (lf 352267) (lf 963886874261880843) (lf 999887084515049504) (lf 352267)) (node (lf 99517816152213) (lf 8043735278220454035508) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248573974) (lf 1035945569153761366) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3195139) (lf 666607518621007880) (lf 3195139) (lf 3195139))) (node (node (lf 3691175955) (lf 981870486714007580) (lf 108858631045162) (lf 3691175955)) (node (lf 12953575607) (lf 8043735279319965663286) (lf 12953575607) (lf 12953575607)) (node (lf 17114603743) (lf 137998104870924) (lf 17114603743) (lf 17114603743)) (node (lf 3244337) (lf 8191264170624869285896) (lf 3244337) (lf 3244337))) (node (node (lf 1564823) (lf 1035926877187244076) (lf 1564823) (lf 1564823)) (node (lf 125908377182341) (lf 1035947767908483130) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 1130525562596212762) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473755) (lf 8191264172823892541452) (lf 3473755) (lf 3473755))) (node (node (lf 12416589961) (lf 981902372551442476) (lf 12416589961) (lf 12416589961)) (node (lf 121509793849541) (lf 1117004865827602504) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007221) (lf 1130534360165761072) (lf 2007221) (lf 2007221)) (node (lf 100059182366731) (lf 936830093333495828) (lf 100059182366731) (lf 100059182366731))))) (node (node (node (node (lf 286739) (lf 918833285130780683) (lf 891813891356016662) (lf 286739)) (node (lf 3020251173) (lf 126450951569452) (lf 3020251173) (lf 3020251173)) (node (lf 53331750395977) (lf 8412670172889455689804) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 1130525565414785092) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 126450951569419) (lf 891800694129475616) (lf 1140957193)) (node (lf 105015777091735) (lf 9150593965840568942644) (lf 105015777091735) (lf 105015777091735)) (node (lf 16644833492) (lf 1117015860944126048) (lf 16644833492) (lf 16644833492)) (node (lf 3293453) (lf 693629116385280008) (lf 3293453) (lf 3293453))) (node (node (lf 10404369013426366930954) (lf 1116978477548503068) (lf 891820490707484740) (lf 10404369013426366930954)) (node (lf 106115288670369) (lf 8486529194683838267446) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101206689) (lf 138001058529300) (lf 15101206689) (lf 15101206689)) (node (lf 3211583) (lf 8781316788803793485836) (lf 3211583) (lf 3211583))) (node (node (lf 2885984291) (lf 119852807700524) (lf 2885984291) (lf 2885984291)) (node (lf 126458200121538) (lf 963875879145504832) (lf 126458200121538) (lf 126458200121538)) (node (lf 1957999) (lf 1103512761327796256) (lf 1957999) (lf 1957999)) (node (lf 3309929) (lf 6493974571253223391252) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409392645) (lf 100062672109575) (lf 720660605593452570) (lf 1409392645)) (node (lf 35737416622125) (lf 963869282075623476) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916739) (lf 1035940071595622476) (lf 14295916739) (lf 14295916739)) (node (lf 2105589) (lf 1130534362313244752) (lf 2105589) (lf 2105589))) (node (node (lf 10403094675) (lf 1116978477548273692) (lf 7674728330355460833316) (lf 10403094675)) (node (lf 16711622837) (lf 1026920777309962294) (lf 16711622837) (lf 16711622837)) (node (lf 14832853197) (lf 1130493675550572552) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 7010510420318724866056) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305586188) (lf 8265123215508996046876) (lf 8191246185913173721150) (lf 1279039888305586188)) (node (lf 97322144410151951708749891) (lf 1035933474257109050) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7047258149) (lf 137998775959574) (lf 7047258149) (lf 7047258149)) (node (lf 3162439) (lf 7305631306099873546252) (lf 3162439) (lf 3162439))) (node (node (lf 125906229436579) (lf 1116998268757737516) (lf 125906229436579) (lf 125906229436579)) (node (lf 12101532530700077006856) (lf 9371900858127027437632) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 140753461969072) (lf 138001058676774) (lf 140753461969072) (lf 140753461969072)) (node (lf 3375481) (lf 936830091722571796) (lf 3375481) (lf 3375481)))) (node (node (node (lf 73735) (lf 1008911876090232843) (lf 7453340374375221149722) (lf 73735)) (node (lf 12148170915) (lf 918833285130944564) (lf 12148170915) (lf 12148170915)) (node (lf 14295916693) (lf 1144030862041235540) (lf 14295916693) (lf 14295916693)) (node (lf 17249067257) (lf 5534689829625983565832) (lf 17249067257) (lf 17249067257))) (node (node (lf 117108525670547) (lf 819740898920677404) (lf 855775195645329446) (lf 117108525670547)) (node (lf 35738356244527) (lf 954863182198407222) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364451415) (lf 137997836943368) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211559) (lf 8191210127429340741640) (lf 3211559) (lf 3211559))) (node (node (lf 8117288054694580748428) (lf 1144000075715657756) (lf 7674755370644922777670) (lf 8117288054694580748428)) (node (lf 55531042086981) (lf 1117004865827602490) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214755541699262988326) (lf 1130534358420930582) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375445) (lf 891813890684928012) (lf 3375445) (lf 3375445))) (node (node (lf 15503646887) (lf 1026932871938015276) (lf 15503646887) (lf 15503646887)) (node (lf 14631403723) (lf 8486529200181396406336) (lf 14631403723) (lf 14631403723)) (node (lf 2023635) (lf 138002265882666) (lf 2023635) (lf 2023635)) (node (lf 85764859985927) (lf 7674728321559367811092) (lf 85764859985927) (lf 85764859985927)))) (node (node (node (lf 42333143932933) (lf 1117009263874179083) (lf 855785095008075808) (lf 42333143932933)) (node (lf 9002857885867424759972) (lf 954862084163272756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134423) (lf 8486511200076538052698) (lf 14430134423) (lf 14430134423)) (node (lf 3285391) (lf 828744803935240200) (lf 3285391) (lf 3285391))) (node (node (lf 14429642899) (lf 7822284264148849655836) (lf 936849889374634032) (lf 14429642899)) (node (lf 139650863194294) (lf 9371900852629469298742) (lf 139650863194294) (lf 139650863194294)) (node (lf 17114587351) (lf 1130511268005314572) (lf 17114587351) (lf 17114587351)) (node (lf 3391797) (lf 999873891047030792) (lf 3391797) (lf 3391797))) (node (node (lf 1318945) (lf 100059450884140) (lf 1318945) (lf 1318945)) (node (lf 1026937276495052932) (lf 1026943867054456890) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1621361843598311524) (lf 1130493677161185312) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3244383) (lf 6493929535256949604372) (lf 3244383) (lf 3244383))) (node (node (lf 101166211170440) (lf 117654858416172) (lf 101166211170440) (lf 101166211170440)) (node (lf 990906280989769924) (lf 1035945568885194824) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8121147479) (lf 138001998348358) (lf 8121147479) (lf 8121147479)) (node (lf 4832198663) (lf 6493974572352735019030) (lf 4832198663) (lf 4832198663))))) (node (node (node (node (lf 1204357) (lf 1026919677798285319) (lf 101165136936982) (lf 1204357)) (node (lf 3020201997) (lf 1144050653250650156) (lf 3020201997) (lf 3020201997)) (node (lf 12396644407632502292496) (lf 8486466156383682871372) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 206716307161192) (lf 1130517868967493702) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2214731785) (lf 810733698323677212) (lf 936836690403262496) (lf 2214731785)) (node (lf 7010591510958326464662) (lf 9371972909123995729972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275530) (lf 9371981942711529554020) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244303) (lf 7010483398720960593928) (lf 3244303) (lf 3244303))) (node (node (lf 120407060603027) (lf 918820093004709916) (lf 108864000032838) (lf 120407060603027)) (node (lf 9445602264933595545776) (lf 1035927976967716918) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913040483) (lf 1130517865612050452) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 6493929530858903093260) (lf 3350935) (lf 3350935))) (node (node (lf 15235063971) (lf 7114014764) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 1035933474257174592) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438291535) (lf 137999715483684) (lf 69826438291535) (lf 69826438291535)) (node (lf 3457387) (lf 7305631310497920057364) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630683653) (lf 4832313355) (lf 7305631313796454940698) (lf 4630683653)) (node (lf 11215908654132681342992) (lf 98963160514612) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134419) (lf 9372062994310682837068) (lf 14430134419) (lf 14430134419)) (node (lf 2007229) (lf 134706147213416) (lf 2007229) (lf 2007229))) (node (node (lf 14161207443) (lf 7084360458003596869660) (lf 936838889426518052) (lf 14161207443)) (node (lf 34638576050203) (lf 1144014369366425654) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 1130500272620437512) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 999873890375516168) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682651) (lf 9371927859933582409756) (lf 8191291221909447508030) (lf 121506840682651)) (node (lf 15235326147) (lf 112155286896698) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 1130507970141470742) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 828752500785184780) (lf 3293511) (lf 3293511))) (node (node (lf 125906229436549) (lf 117653516124204) (lf 125906229436549) (lf 125906229436549)) (node (lf 50032947060803) (lf 963875880487796800) (lf 50032947060803) (lf 50032947060803)) (node (lf 974899) (lf 1130514568285077542) (lf 974899) (lf 974899)) (node (lf 3473785) (lf 891813891221798932) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122313) (lf 119852807815179) (lf 891797395594592282) (lf 1122313)) (node (lf 819754100241744018) (lf 98963160629300) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14295802005) (lf 9371927891819419615318) (lf 14295802005) (lf 14295802005)) (node (lf 2105593) (lf 666607514460258312) (lf 2105593) (lf 2105593))) (node (node (lf 117110136348821) (lf 8264961085922410414108) (lf 8781559997477323096102) (lf 117110136348821)) (node (lf 34638576148527) (lf 1144014369366540342) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913288357932669026382) (lf 1130484879725854732) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3326247) (lf 7674728314962298044424) (lf 3326247) (lf 3326247))) (node (node (lf 8117414157133615890572) (lf 864790088797028396) (lf 936857581124190278) (lf 8117414157133615890572)) (node (lf 97926681115943859833552900) (lf 1144030862041055290) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 135805726941351) (lf 137999044395034) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539285) (lf 7453340366678639755276) (lf 3539285) (lf 3539285))) (node (node (lf 12416508069) (lf 1144026463994478636) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921925) (lf 1035933474525855808) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056371) (lf 138004682096682) (lf 2056371) (lf 2056371)) (node (lf 954848888546885643) (lf 7674737328758622568468) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 81000834017446539126980612) (lf 1144031961552699403) (lf 936849888300892192) (lf 81000834017446539126980612)) (node (lf 9002857885867424645268) (lf 8265105214304626065460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577650839) (lf 1026940568922259546) (lf 16577650839) (lf 16577650839)) (node (lf 3350935) (lf 7674521149379438624776) (lf 3350935) (lf 3350935))) (node (node (lf 2214780949) (lf 8486367050803601473564) (lf 855780693203468336) (lf 2214780949)) (node (lf 175926223028272) (lf 8486466144289054965814) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556818512) (lf 134699570495500) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359031) (lf 6051198665889813790732) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293661) (lf 954863182198259756) (lf 53330676293661) (lf 53330676293661)) (node (lf 56629748359235) (lf 1144037459110920250) (lf 56629748359235) (lf 56629748359235)) (node (lf 7449960491) (lf 1130500274231050272) (lf 7449960491) (lf 7449960491)) (node (lf 3375457) (lf 7453160227091591118868) (lf 3375457) (lf 3375457))) (node (node (lf 32438747504683) (lf 119853881704492) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465227) (lf 1117012562409111624) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 16845832296) (lf 8523800631) (lf 8523800631)) (node (lf 119852807585799) (lf 720658410730946582) (lf 119852807585799) (lf 119852807585799)))))) (node (node (node (node (node (lf 155653) (lf 136347495268359) (lf 828753600967917590) (lf 155653)) (node (lf 90068884478223274941366282) (lf 123152416636972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 125351439925320) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 1130517868430622782) (lf 16712130791) (lf 16712130791))) (node (node (lf 13691486349) (lf 1026943867054456843) (lf 7305793446681575456800) (lf 13691486349)) (node (lf 11437260579116744491030) (lf 8412697181293080428596) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711950551) (lf 1144034160576118874) (lf 16711950551) (lf 16711950551)) (node (lf 3178761) (lf 828747002958528520) (lf 3178761) (lf 3178761))) (node (node (lf 153933775552520) (lf 954848888547246108) (lf 891809490222497840) (lf 153933775552520)) (node (lf 106115691421857) (lf 8486484158687564480566) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101321425) (lf 1103472078591655956) (lf 15101321425) (lf 15101321425)) (node (lf 3359035) (lf 7010429357724455305228) (lf 3359035) (lf 3359035))) (node (node (lf 12953329821) (lf 100062672109612) (lf 12953329821) (lf 12953329821)) (node (lf 98530627489893313900199942) (lf 126450951569466) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876645) (lf 1130511269347491872) (lf 876645) (lf 876645)) (node (lf 3539297) (lf 828747003763834900) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597603) (lf 1144013269854748683) (lf 882787997316579350) (lf 1597603)) (node (lf 3154468903) (lf 8043600170231632674868) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 9150566957436944203852) (lf 5839167571) (lf 5839167571)) (node (lf 17249018041) (lf 1130517869235929162) (lf 17249018041) (lf 17249018041))) (node (node (lf 5436219409) (lf 918820090991181852) (lf 828759099465662500) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 864791188308705334) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 1144050653250650218) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277079) (lf 720650714149552136) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 8486457122796149047324) (lf 114361558171728) (lf 18143888236557)) (node (lf 1597507) (lf 105557948629050) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 1130488178931875862) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 7231817308207136849932) (lf 3522881) (lf 3522881))) (node (node (lf 55528894275619) (lf 954868679756480556) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874309) (lf 8412634137495366893632) (lf 57729796874309) (lf 57729796874309)) (node (lf 17047609574) (lf 1130514568150859812) (lf 17047609574) (lf 17047609574)) (node (lf 3342703) (lf 738671705568083988) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221568645) (lf 7114014727) (lf 855768595756826650) (lf 13221568645)) (node (lf 3959857203) (lf 7896071253637961613364) (lf 3959857203) (lf 3959857203)) (node (lf 186922681647172) (lf 1008922871877861460) (lf 186922681647172) (lf 186922681647172)) (node (lf 1720444884563640414) (lf 6051162634893771505672) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 29139004465171) (lf 8412526031313100505116) (lf 891813892429758502) (lf 29139004465171)) (node (lf 1414162721943142426) (lf 8043645207327418089526) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 1130511267736879112) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 909828288926007304) (lf 3211553) (lf 3211553))) (node (node (lf 88521223348365) (lf 9371954881531346681884) (lf 7674737355146901635140) (lf 88521223348365)) (node (lf 15235375299) (lf 136347495497786) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1103496267982045206) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 855760899175432204) (lf 3195211) (lf 3195211))) (node (node (lf 10846928735012479320070) (lf 7114129452) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99739700883462732043010058) (lf 9150566950839874437184) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 1130534359494672422) (lf 2023669) (lf 2023669)) (node (lf 3416479) (lf 7305766418486741418004) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122436) (lf 981896874993221643) (lf 7453232291282698944544) (lf 1122436)) (node (lf 169328347742228) (lf 9150503893848021368884) (lf 169328347742228) (lf 169328347742228)) (node (lf 12618104422856248672326) (lf 1026938369899003990) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248821441) (lf 7453151213295266594824) (lf 17248821441) (lf 17248821441))) (node (node (lf 954862087049461892) (lf 864776894657544220) (lf 12348882986) (lf 954862087049461892)) (node (lf 11732696719620923932718) (lf 918834386655871030) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 15101321435) (lf 1130493675819008012) (lf 15101321435) (lf 15101321435)) (node (lf 3326251) (lf 8191246156226359771144) (lf 3326251) (lf 3326251))) (node (node (lf 1269911) (lf 981883680853491756) (lf 999913473465630800) (lf 1269911)) (node (lf 125908377247941) (lf 1144031961552699450) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108012517094375590) (lf 1130512368456482842) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359067) (lf 7453376395475658784780) (lf 3359067) (lf 3359067))) (node (node (lf 12416589989) (lf 116555346772012) (lf 12416589989) (lf 12416589989)) (node (lf 12248998395249496195084) (lf 963882476215304264) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2040053) (lf 1130525564072607792) (lf 2040053) (lf 2040053)) (node (lf 85769020735499) (lf 909808495569223700) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 155659) (lf 98959939239947) (lf 828759098526138390) (lf 155659)) (node (lf 26941055131661) (lf 125351439925292) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 136347495776328) (lf 7449862223) (lf 7449862223)) (node (lf 17114783959) (lf 1103490773510832196) (lf 17114783959) (lf 17114783959))) (node (node (lf 647185) (lf 1035953265466703879) (lf 7453376406470775062560) (lf 647185)) (node (lf 11437512784544503480342) (lf 8412724202890844700724) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136354475983060) (lf 9371972933313251541088) (lf 136354475983060) (lf 136354475983060)) (node (lf 3178765) (lf 7453178234893030866952) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 1026906483658915868) (lf 891817192172601406) (lf 50031738724379)) (node (lf 141300197744801) (lf 8412724203990356328502) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101304993) (lf 1103478675661520916) (lf 15101304993) (lf 15101304993)) (node (lf 3506491) (lf 7674512144379207122956) (lf 3506491) (lf 3506491))) (node (node (lf 123158188531868) (lf 4832313388) (lf 123158188531868) (lf 123158188531868)) (node (lf 127008023044291) (lf 1144050653250650170) (lf 127008023044291) (lf 127008023044291)) (node (lf 827437) (lf 1130525562998865952) (lf 827437) (lf 827437)) (node (lf 3539303) (lf 7674539170375017906196) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1409359877) (lf 963870381587218443) (lf 8191264178321450680342) (lf 1409359877)) (node (lf 7449468967) (lf 864790088797077556) (lf 7449468967) (lf 7449468967)) (node (lf 6107586627) (lf 1026932872340865100) (lf 6107586627) (lf 6107586627)) (node (lf 2105595) (lf 1130525566220091472) (lf 2105595) (lf 2105595))) (node (node (lf 5570207763) (lf 1008892084880769052) (lf 101166076461092) (lf 5570207763)) (node (lf 136902151184567) (lf 963870381587251254) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956382669815962) (lf 1130488177992351752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522841) (lf 7305649318299359805448) (lf 3522841) (lf 3522841))) (node (node (lf 1279039888305635348) (lf 8043744272225569259548) (lf 8191237178713918963774) (lf 1279039888305635348)) (node (lf 5033746499) (lf 981890277923356730) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1130493676490096662) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 828750301761896460) (lf 3195205) (lf 3195205))) (node (node (lf 10773348927598900822020) (lf 1026926274868150316) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12101532530700077023300) (lf 9371864829330008408128) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 17181819088) (lf 137999849701414) (lf 17181819088) (lf 17181819088)) (node (lf 3424627) (lf 7674593213570546450452) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074183301) (lf 954868679756480523) (lf 7010555466210603302938) (lf 11074183301)) (node (lf 3959840803) (lf 8486367063997741006900) (lf 3959840803) (lf 3959840803)) (node (lf 186922681532436) (lf 9371972926716181774420) (lf 186922681532436) (lf 186922681532436)) (node (lf 9445881521099734106302) (lf 7305541231908302716936) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5704687637) (lf 9371756723147742019612) (lf 101166210678822) (lf 5704687637)) (node (lf 105565801316508) (lf 864791191127326774) (lf 105565801316508) (lf 105565801316508)) (node (lf 69825498701911) (lf 1130517864806744072) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195173) (lf 7231979435594699227144) (lf 3195173) (lf 3195173))) (node (node (lf 121506840682637) (lf 1035913683316555804) (lf 8191291225207982391364) (lf 121506840682637)) (node (lf 46734412161093) (lf 1026932871938015290) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808365607) (lf 134700241584150) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178833) (lf 7453277316283856453644) (lf 3178833) (lf 3178833))) (node (node (lf 88859811120685952352403462) (lf 963882476215304236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 1008911876761583680) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007219) (lf 138001460477994) (lf 2007219) (lf 2007219)) (node (lf 3441023) (lf 855765300040679444) (lf 3441023) (lf 3441023)))) (node (node (node (lf 614411) (lf 981901273039798283) (lf 87967909888032) (lf 614411)) (node (lf 103916265447589) (lf 8265096207105371308084) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038389123694614) (lf 9371981935014948159574) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3219847) (lf 5682272789415183171592) (lf 3219847) (lf 3219847))) (node (node (lf 5838659603) (lf 1026906483658801180) (lf 111057654333482) (lf 5838659603)) (node (lf 140200686117047) (lf 8412670160794827784246) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202699612375) (lf 1103478675124649996) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260721) (lf 909801898499457032) (lf 3260721) (lf 3260721))) (node (node (lf 1826967) (lf 98963160465452) (lf 1826967) (lf 1826967)) (node (lf 1026937276964839618) (lf 119853881704506) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 57731273498697) (lf 137999044902938) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490139) (lf 909804097522712588) (lf 3490139) (lf 3490139))) (node (node (lf 828759099600830600) (lf 1008923970718318636) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713566560397) (lf 116555346772040) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 138001461477438) (lf 2023543) (lf 2023543)) (node (lf 3892674567) (lf 8781587009179482718228) (lf 3892674567) (lf 3892674567))))) (node (node (node (node (lf 548883) (lf 954862082686615563) (lf 909828289865531414) (lf 548883)) (node (lf 26941055082509) (lf 1117019159478976556) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 8486457149184428113996) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577650871) (lf 134703328591940) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214731789) (lf 136347495776267) (lf 8191264183819008819232) (lf 2214731789)) (node (lf 101717107859607) (lf 9371954894725486215220) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 1144037459111002208) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 6125039683181291503624) (lf 3326221) (lf 3326221))) (node (node (lf 10404369013426299748362) (lf 1144000075715379228) (lf 936856486981271620) (lf 10404369013426299748362)) (node (lf 141300197695665) (lf 1026920777712959542) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821409) (lf 1130507970007253012) (lf 17248821409) (lf 17248821409)) (node (lf 3244351) (lf 5903633720499123699724) (lf 3244351) (lf 3244351))) (node (node (lf 2886000675) (lf 123151745237036) (lf 2886000675) (lf 2886000675)) (node (lf 15436792007) (lf 981890277923422272) (lf 15436792007) (lf 15436792007)) (node (lf 69826438324327) (lf 1130534359092019232) (lf 69826438324327) (lf 69826438324327)) (node (lf 3342697) (lf 828750302298767380) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483134469) (lf 100062672109579) (lf 828750302701420570) (lf 2483134469)) (node (lf 35737416605713) (lf 981883680853540916) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 9371981929517390020684) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 134705073422430) (lf 2105565) (lf 2105565))) (node (node (lf 12013707411) (lf 1144000075715149852) (lf 882795693897973796) (lf 12013707411)) (node (lf 16711688377) (lf 1035927976698921014) (lf 16711688377) (lf 16711688377)) (node (lf 14832853149) (lf 1103473177297993736) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 792708304429465608) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397525) (lf 8412697168098940895260) (lf 891817186803892286) (lf 88521223397525)) (node (lf 13356277955) (lf 105560230330426) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 1130500273559961622) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 7453205258689818394636) (lf 3211591) (lf 3211591))) (node (node (lf 12148056197) (lf 1144019866924613676) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 8043744292016778559552) (lf 1663051) (lf 1663051)) (node (lf 17181573296) (lf 1130507971215212582) (lf 17181573296) (lf 17181573296)) (node (lf 3408249) (lf 7674638249566820237332) (lf 3408249) (lf 3408249)))) (node (node (node (lf 188423) (lf 105560230330375) (lf 855768598575562778) (lf 188423)) (node (lf 12148170899) (lf 1008905279020531764) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 8486484176279750525014) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105599) (lf 5682263782215928414216) (lf 2105599) (lf 2105599))) (node (node (lf 117110136283283) (lf 7527091322972686172188) (lf 8781505954281794551846) (lf 117110136283283)) (node (lf 69823350956091) (lf 1008906378532159542) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451407) (lf 1103512759717183496) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227943) (lf 855758702970912776) (lf 3227943) (lf 3227943))) (node (node (lf 8117414157133615939732) (lf 9372062967922403770396) (lf 909835983359918150) (lf 8117414157133615939732)) (node (lf 97926090784102505085681668) (lf 1144026463994478650) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526599) (lf 1130491477735243802) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391829) (lf 909828289194442764) (lf 3391829) (lf 3391829))) (node (node (lf 127005875298467) (lf 1035940071326973996) (lf 127005875298467) (lf 127005875298467)) (node (lf 119860459299010) (lf 1026926275271098432) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023603) (lf 138002668585002) (lf 2023603) (lf 2023603)) (node (lf 85764859985931) (lf 8191237155624174780436) (lf 85764859985931) (lf 85764859985931)))) (node (node (node (lf 42334217805837) (lf 1144030862041055243) (lf 882806692772347936) (lf 42334217805837)) (node (lf 9002857885867424759956) (lf 9150539922645040398388) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038151) (lf 1008926170412744794) (lf 14967038151) (lf 14967038151)) (node (lf 3293443) (lf 7010438362724686807048) (lf 3293443) (lf 3293443))) (node (node (lf 118209782145171) (lf 7896071240443822080028) (lf 101166881767472) (lf 118209782145171)) (node (lf 1581121) (lf 8043744286519220420662) (lf 1581121) (lf 1581121)) (node (lf 1144037465621479638) (lf 1130512367516958732) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3424565) (lf 5534689831825006821388) (lf 3424565) (lf 3424565))) (node (node (lf 2214830097) (lf 864791188308672556) (lf 2214830097) (lf 2214830097)) (node (lf 1026937276964839556) (lf 1035951066443415610) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1621353597059760200) (lf 1103473178908606496) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3277151) (lf 828744804740546580) (lf 3277151) (lf 3277151))) (node (node (lf 101166882275464) (lf 1117010363385823276) (lf 101166882275464) (lf 101166882275464)) (node (lf 990906280989769868) (lf 117654858416200) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121147447) (lf 138002266783818) (lf 8121147447) (lf 8121147447)) (node (lf 4832198667) (lf 828750302432985110) (lf 4832198667) (lf 4832198667))))) (node (node (node (node (lf 1335429) (lf 1026919677798285323) (lf 7674701301061115166742) (lf 1335429)) (node (lf 3288719403) (lf 819754092120686644) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502259728) (lf 963882477557563468) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307161192) (lf 1130525565549002822) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288473609) (lf 819740897712635932) (lf 999887085186564128) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 1035926877456089140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275482) (lf 1117018059967381604) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260687) (lf 7231844327605877866504) (lf 3260687) (lf 3260687))) (node (node (lf 14698111123) (lf 9150503880653881835548) (lf 1071965575314260038) (lf 14698111123)) (node (lf 9445602264933595545760) (lf 9371981917422762115126) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181492323) (lf 1130525562193559572) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 828744804203675660) (lf 3375425) (lf 3375425))) (node (node (lf 12013854883) (lf 136347495383084) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 105560230395968) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291503) (lf 1103478676735262756) (lf 69826438291503) (lf 69826438291503)) (node (lf 3342701) (lf 7453205263087864905748) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4630814725) (lf 116553870163979) (lf 720660609754202138) (lf 4630814725)) (node (lf 1369129474381430800) (lf 1144013269854797876) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698569923) (lf 8043744303011894837332) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 138004682096744) (lf 1810621) (lf 1810621))) (node (node (lf 12013756563) (lf 810733699665920028) (lf 101166210170918) (lf 12013756563)) (node (lf 32439015923739) (lf 864791188845625398) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804045) (lf 134702523547656) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 7453277314084833198088) (lf 3440925) (lf 3440925))) (node (node (lf 86322065875085) (lf 8412724189696705167388) (lf 936853183077679166) (lf 86322065875085)) (node (lf 13624729795) (lf 116553870278714) (lf 13624729795) (lf 13624729795)) (node (lf 134155788370116) (lf 1103489670912180246) (lf 134155788370116) (lf 134155788370116)) (node (lf 3342663) (lf 738667311682322444) (lf 3342663) (lf 3342663))) (node (node (lf 1026919682161262724) (lf 119852807815212) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829040083011) (lf 9150548936441364922432) (lf 58829040083011) (lf 58829040083011)) (node (lf 811091) (lf 1130517866820010022) (lf 811091) (lf 811091)) (node (lf 3506553) (lf 909828289731313684) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1140924421) (lf 7114129415) (lf 936833391868379162) (lf 1140924421)) (node (lf 1482805) (lf 1116991671688036404) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 8412724221582542372950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018081) (lf 6493920521460625080328) (lf 17249018081) (lf 17249018081))) (node (node (lf 117110136283269) (lf 8412535038512355262492) (lf 101166881308714) (lf 117110136283269)) (node (lf 69823216705591) (lf 7822338321638029361206) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357932668993614) (lf 1130485979237498892) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3162411) (lf 8191237149027105013768) (lf 3162411) (lf 3162411))) (node (node (lf 1319067) (lf 98960878764076) (lf 999907975907491910) (lf 1319067)) (node (lf 97926681115943860034904068) (lf 981902372551442490) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143297191) (lf 1130500273828397082) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359063) (lf 855760901994168332) (lf 3359063) (lf 3359063))) (node (node (lf 11208532105) (lf 981901273039798316) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921869) (lf 9371981922920320254016) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 138001058758704) (lf 1859795) (lf 1859795)) (node (lf 963856087935844363) (lf 8191246162823429537812) (lf 963856087935844363) (lf 963856087935844363)))) (node (node (node (lf 112710479093893) (lf 1008926169741606923) (lf 101165808025632) (lf 112710479093893)) (node (lf 1499191) (lf 8412679166894570913844) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 9150612001129799385178) (lf 122609976533143) (lf 122609976533143)) (node (lf 3449251) (lf 8191029983444245594120) (lf 3449251) (lf 3449251))) (node (node (lf 1543675913) (lf 864776897476165660) (lf 7305793455477668479024) (lf 1543675913)) (node (lf 175926223028256) (lf 963870382929657910) (lf 175926223028256) (lf 175926223028256)) (node (lf 193520556818464) (lf 1130534357749841932) (lf 193520556818464) (lf 193520556818464)) (node (lf 3408183) (lf 6124985642184786214924) (lf 3408183) (lf 3408183))) (node (node (lf 6509830161) (lf 963870381587218476) (lf 6509830161) (lf 6509830161)) (node (lf 47834058006599) (lf 1035953265466703930) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181459499) (lf 134702523744288) (lf 7181459499) (lf 7181459499)) (node (lf 3408225) (lf 7674521155976508391444) (lf 3408225) (lf 3408225))) (node (node (lf 58827831877675) (lf 1117012562409111596) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 1144034160575987784) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 138004682702958) (lf 7986798679) (lf 7986798679)) (node (lf 123151745122315) (lf 738672805079711766) (lf 123151745122315) (lf 123151745122315)))))) (node (node (node (node (node (lf 286725) (lf 136347495268363) (lf 792716001010860054) (lf 286725)) (node (lf 90068884532267570048622602) (lf 1117015860944044076) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 1117018059967332424) (lf 7449731147) (lf 7449731147)) (node (lf 16712130775) (lf 1130525565012131902) (lf 16712130775) (lf 16712130775))) (node (node (lf 112160656171140) (lf 123152416636939) (lf 7453367399271520305184) (lf 112160656171140)) (node (lf 11437512784544503578662) (lf 981883681927544884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950549) (lf 8486529217773582450784) (lf 16711950549) (lf 16711950549)) (node (lf 3227913) (lf 7010456377123196321800) (lf 3227913) (lf 3227913))) (node (node (lf 153933775536136) (lf 963856087936204828) (lf 909823888732012592) (lf 153933775536136)) (node (lf 106115691389105) (lf 981884781439172662) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321377) (lf 1130493676355878932) (lf 15101321377) (lf 15101321377)) (node (lf 3391803) (lf 7231790286609372577804) (lf 3391803) (lf 3391803))) (node (node (lf 15100813469) (lf 1116992771199516716) (lf 15100813469) (lf 15100813469)) (node (lf 98531217785703672605851654) (lf 1144040757645852730) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876621) (lf 1130512368859136032) (lf 876621) (lf 876621)) (node (lf 3391845) (lf 7010456383720266088468) (lf 3391845) (lf 3391845)))) (node (node (node (lf 106663500726404) (lf 100059450884107) (lf 7453376400973216923670) (lf 106663500726404)) (node (lf 4228243499) (lf 8412535051706494795828) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 9371927886321861476428) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284664) (lf 1130525565817438282) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1204243) (lf 954848888547016732) (lf 792723701350400036) (lf 1204243)) (node (lf 106115288719541) (lf 100060390441014) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956933029675162) (lf 1130480481410842632) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293463) (lf 738665108498317320) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 954848890023739420) (lf 130854232637544) (lf 15944730714125)) (node (lf 4765294659) (lf 918839882200645690) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 1103469879702585366) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 7305604284502109274124) (lf 3547567) (lf 3547567))) (node (node (lf 55528894341157) (lf 963875879145439276) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 8486421113790339317824) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248936113) (lf 1130525563267301412) (lf 17248936113) (lf 17248936113)) (node (lf 3482023) (lf 6493992585651732906004) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 7114014731) (lf 909811792090578970) (lf 10000375941)) (node (lf 3557187619) (lf 8043645206227906461748) (lf 3557187619) (lf 3557187619)) (node (lf 186922681647124) (lf 8486529211176512684116) (lf 186922681647124) (lf 186922681647124)) (node (lf 1720444884563640382) (lf 630578717441228808) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3557007381) (lf 8486313007608072929308) (lf 909828290939273254) (lf 3557007381)) (node (lf 12953559221) (lf 8265006136212335362102) (lf 12953559221) (lf 12953559221)) (node (lf 53332690034775) (lf 1103490769484300296) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 936849886690279432) (lf 3244321) (lf 3244321))) (node (node (lf 103914654638229) (lf 8486529180390187106332) (lf 891820485338775620) (lf 103914654638229)) (node (lf 8338874188302428700867) (lf 139646433034298) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616135) (lf 1130517865746268182) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260747) (lf 909804095509184524) (lf 3260747) (lf 3260747))) (node (node (lf 10847144907794593103878) (lf 136347495497772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 9371927879724791709760) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056437) (lf 134701985955882) (lf 2056437) (lf 2056437)) (node (lf 3359103) (lf 7453340371076686266388) (lf 3359103) (lf 3359103)))) (node (node (node (lf 106507) (lf 1026932871938015243) (lf 747685506053357600) (lf 106507)) (node (lf 101716973740181) (lf 9371864822732938641460) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856248672278) (lf 9150611998930776129622) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162371) (lf 7674512142180183867400) (lf 3162371) (lf 3162371))) (node (node (lf 954862087519248516) (lf 85766739279900) (lf 909831583300042794) (lf 954862087519248516)) (node (lf 11732696719620923899950) (lf 9150503894947532996662) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 140202833862871) (lf 1130494775330652172) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178801) (lf 891787499989942280) (lf 3178801) (lf 3178801))) (node (node (lf 1564827) (lf 1008905279020367916) (lf 1564827) (lf 1564827)) (node (lf 117111747289221) (lf 1008926169741606970) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720617126) (lf 1130514567479771162) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391835) (lf 7674737324360576057356) (lf 3391835) (lf 3391835))) (node (node (lf 11879620745) (lf 1117009263874179116) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082885) (lf 1035940071326974024) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007269) (lf 134701986414640) (lf 2007269) (lf 2007269)) (node (lf 1116978477548142603) (lf 8781559987581718446100) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 286731) (lf 864790088797028363) (lf 855785094336987158) (lf 286731)) (node (lf 3288703019) (lf 1117018059967332396) (lf 3288703019) (lf 3288703019)) (node (lf 1712209) (lf 139646433312840) (lf 1712209) (lf 1712209)) (node (lf 17114783927) (lf 1130512371275055172) (lf 17114783927) (lf 17114783927))) (node (node (lf 385035) (lf 1117018059967332363) (lf 7674737335355692335136) (lf 385035)) (node (lf 101717107957911) (lf 8486511179185817124916) (lf 101717107957911) (lf 101717107957911)) (node (lf 16644751572) (lf 9150621011627589025888) (lf 16644751572) (lf 16644751572)) (node (lf 3195149) (lf 7674539163777948139528) (lf 3195149) (lf 3195149))) (node (node (lf 10404224881745549475850) (lf 1035913683047874588) (lf 936853188446388286) (lf 10404224881745549475850)) (node (lf 106115557171377) (lf 8486511180285328752694) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709890896033) (lf 1130500273425743892) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522875) (lf 8191020978444014092300) (lf 3522875) (lf 3522875))) (node (node (lf 1335331) (lf 112155286781996) (lf 1335331) (lf 1335331)) (node (lf 14362927298) (lf 918839882200711232) (lf 14362927298) (lf 14362927298)) (node (lf 630829) (lf 134700912672800) (lf 630829) (lf 630829)) (node (lf 3178857) (lf 693635713455046676) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2483101701) (lf 1008906378532012043) (lf 909809595080851478) (lf 2483101701)) (node (lf 7449600047) (lf 98960878813236) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 9150611993433217990732) (lf 14430150867) (lf 14430150867)) (node (lf 2056413) (lf 134704133898320) (lf 2056413) (lf 2056413))) (node (node (lf 1812127763) (lf 1026906483658686492) (lf 855774096133701668) (lf 1812127763)) (node (lf 16711622839) (lf 981884780365168694) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 1130491476527284232) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 738665112659066888) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305635340) (lf 963856089278496796) (lf 882809987549134910) (lf 1279039888305635340)) (node (lf 5570650179) (lf 1008911876090232890) (lf 5570650179) (lf 5570650179)) (node (lf 6778806309) (lf 1103473178237517846) (lf 6778806309) (lf 6778806309)) (node (lf 3227973) (lf 7010483400919983849484) (lf 3227973) (lf 3227973))) (node (node (lf 12148056227) (lf 1035933474257109036) (lf 12148056227) (lf 12148056227)) (node (lf 12101424440460528091144) (lf 8412670166292385923136) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 17181819056) (lf 1130500274633703462) (lf 17181819056) (lf 17181819056)) (node (lf 3506547) (lf 792714901499232276) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221666949) (lf 963875879145439243) (lf 909828290133966874) (lf 13221666949)) (node (lf 3959840787) (lf 864790091615698996) (lf 3959840787) (lf 3959840787)) (node (lf 14832804051) (lf 9371981933915436531796) (lf 14832804051) (lf 14832804051)) (node (lf 9445881521099733975230) (lf 7453115184498247565320) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 46732801187861) (lf 819740897981153308) (lf 1071957877524906022) (lf 46732801187861)) (node (lf 1564735) (lf 9150449851752004452406) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 1130525561388253192) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227941) (lf 7305766411889671651336) (lf 3227941) (lf 3227941))) (node (node (lf 103914386137229) (lf 9371981903129110954012) (lf 936856481612562500) (lf 103914386137229)) (node (lf 55530505183301) (lf 1035940071326974010) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 137998776467478) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 792710507210866700) (lf 3244369) (lf 3244369))) (node (node (lf 12282290339) (lf 981896874993221676) (lf 12282290339) (lf 12282290339)) (node (lf 119860459299010) (lf 9150593972437638709312) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056439) (lf 138001863180330) (lf 2056439) (lf 2056439)) (node (lf 3506559) (lf 7305793440084505690132) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1155085) (lf 1026937269984591879) (lf 7305703374689027883040) (lf 1155085)) (node (lf 101716973625493) (lf 8412670159695316156468) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038163) (lf 1117010363385987158) (lf 14967038163) (lf 14967038163)) (node (lf 3227907) (lf 6124994647185017716744) (lf 3227907) (lf 3227907))) (node (node (lf 5838921751) (lf 85769020981276) (lf 855785096081817648) (lf 5838921751)) (node (lf 17114341567) (lf 8486457137089800208438) (lf 17114341567) (lf 17114341567)) (node (lf 14967070935) (lf 1130500272888872972) (lf 14967070935) (lf 14967070935)) (node (lf 3326257) (lf 8191291192222633558024) (lf 3326257) (lf 3326257))) (node (node (lf 1827007) (lf 1116991671687872556) (lf 1827007) (lf 1827007)) (node (lf 954875284410613892) (lf 1117012562409111610) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500755017) (lf 1130534358689366042) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539291) (lf 936825695286984716) (lf 3539291) (lf 3539291))) (node (node (lf 101166882275492) (lf 1026938369496236076) (lf 101166882275492) (lf 101166882275492)) (node (lf 121510062301381) (lf 1117009263874179144) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523817079) (lf 134703329247300) (lf 8523817079) (lf 8523817079)) (node (lf 3892674571) (lf 999880488116797460) (lf 3892674571) (lf 3892674571))))) (node (node (node (node (lf 548899) (lf 963869282075574283) (lf 936849887629803542) (lf 548899)) (node (lf 3288703013) (lf 136347495776300) (lf 3288703013) (lf 3288703013)) (node (lf 101553310987325458780586000) (lf 954875278302806092) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9372063017957162926262) (lf 1130534361507938372) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 3288473613) (lf 139646433312779) (lf 909815092638990368) (lf 3288473613)) (node (lf 135802102669463) (lf 8486529193584326639668) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909905947) (lf 9372063005305799114848) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162383) (lf 6493974564656153624584) (lf 3162383) (lf 3162383))) (node (node (lf 10537361555) (lf 7822338307344378200092) (lf 107764488405060) (lf 10537361555)) (node (lf 141300197630113) (lf 9150611981338590085174) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746397716005126304) (lf 1103489670777962516) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277119) (lf 6051207673089068548108) (lf 3277119) (lf 3277119))) (node (node (lf 11208532131) (lf 125351036928044) (lf 11208532131) (lf 11208532131)) (node (lf 126458200121538) (lf 1008911876090298432) (lf 126458200121538) (lf 126458200121538)) (node (lf 69826438324303) (lf 1130494776941264932) (lf 69826438324303) (lf 69826438324303)) (node (lf 3391851) (lf 7010483405318030360596) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630618117) (lf 1144014369366392843) (lf 7010483408616565243930) (lf 4630618117)) (node (lf 11215908654132681342992) (lf 1026919677798334516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698602707) (lf 1117004865827848268) (lf 14698602707) (lf 14698602707)) (node (lf 2105533) (lf 138003608305758) (lf 2105533) (lf 2105533))) (node (node (lf 14161191059) (lf 6715425576528734748700) (lf 7674737337554715590692) (lf 14161191059)) (node (lf 1116998273120780468) (lf 100062672142390) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101305045) (lf 1130494775062216712) (lf 15101305045) (lf 15101305045)) (node (lf 3293467) (lf 855758700152176648) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397517) (lf 8486484144393913319452) (lf 8781541996272953114686) (lf 88521223397517)) (node (lf 13624713411) (lf 1116998268757737530) (lf 13624713411) (lf 13624713411)) (node (lf 6778560549) (lf 134702523662358) (lf 6778560549) (lf 6778560549)) (node (lf 3227975) (lf 8191075021639542636556) (lf 3227975) (lf 3227975))) (node (node (lf 15369412773) (lf 112155286896684) (lf 15369412773) (lf 15369412773)) (node (lf 50033081294923) (lf 8412679173491640680512) (lf 50033081294923) (lf 50033081294923)) (node (lf 974947) (lf 1130511269750145062) (lf 974947) (lf 974947)) (node (lf 3424633) (lf 855785094202769428) (lf 3424633) (lf 3424633)))) (node (node (node (lf 319495) (lf 105560230330379) (lf 7674728324857902694426) (lf 319495)) (node (lf 12282388643) (lf 1026919677798449204) (lf 12282388643) (lf 12282388643)) (node (lf 14832804037) (lf 981902373625217110) (lf 14832804037) (lf 14832804037)) (node (lf 17249067233) (lf 5903624711100845686792) (lf 17249067233) (lf 17249067233))) (node (node (lf 99516339626117) (lf 7822239228152575868956) (lf 7453376409769309945894) (lf 99516339626117)) (node (lf 69823350956087) (lf 1035927976699035702) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364418639) (lf 1130534357481406472) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260711) (lf 7305793433487435923464) (lf 3260711) (lf 3260711))) (node (node (lf 8117414157133615939724) (lf 819754091852234796) (lf 8781560015069509140550) (lf 8117414157133615939724)) (node (lf 97926681079912863791333380) (lf 1026937269984591930) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 1130493676758532122) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424597) (lf 936849886958714892) (lf 3424597) (lf 3424597))) (node (node (lf 126456052375714) (lf 112157300195372) (lf 126456052375714) (lf 126456052375714)) (node (lf 14631395522) (lf 9150611986836148224064) (lf 14631395522) (lf 14631395522)) (node (lf 2056419) (lf 138003608223786) (lf 2056419) (lf 2056419)) (node (lf 810733698323546123) (lf 882786897804951572) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 80999653353768227677749252) (lf 981902372551442443) (lf 891813892027105312) (lf 80999653353768227677749252)) (node (lf 9002839869819446395028) (lf 9371900851529957670964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038103) (lf 9150593986731289870426) (lf 14967038103) (lf 14967038103)) (node (lf 3318163) (lf 7305586267904576503816) (lf 3318163) (lf 3318163))) (node (node (lf 14429905047) (lf 8043645193033766928412) (lf 7453340386469849055280) (lf 14429905047)) (node (lf 35738356162593) (lf 8265105215404137693238) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 1130514566540247052) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 5682263784414951669772) (lf 3506485) (lf 3506485))) (node (node (lf 4362346525) (lf 100060390408236) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 123152416636986) (lf 1630279) (lf 1630279)) (node (lf 1621361843598295112) (lf 1130494776672829472) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3318163) (lf 7010438369321756573716) (lf 3318163) (lf 3318163))) (node (node (lf 101166882259080) (lf 1144031961552699436) (lf 101166882259080) (lf 101166882259080)) (node (lf 990904631520952460) (lf 1144031961552699464) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800679) (lf 138003608961118) (lf 8523800679) (lf 8523800679)) (node (lf 116553870049287) (lf 7305631311597431685142) (lf 116553870049287) (lf 116553870049287))))) (node (node (node (node (lf 1597573) (lf 98963160465415) (lf 8191210135125922136086) (lf 1597573)) (node (lf 3288719399) (lf 7084369478396991160372) (lf 3288719399) (lf 3288719399)) (node (lf 15101206733) (lf 9150548943038434689100) (lf 15101206733) (lf 15101206733)) (node (lf 25233924214) (lf 134703462809670) (lf 25233924214) (lf 25233924214))) (node (node (lf 5435957257) (lf 85765799641116) (lf 828753601907441700) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 9371981916323250487348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224209946) (lf 1144039658134257764) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293455) (lf 7305631303900850290696) (lf 3293455) (lf 3293455))) (node (node (lf 119857237680274) (lf 9371864809538799108124) (lf 936859785516154954) (lf 119857237680274)) (node (lf 9445602264933595480224) (lf 1116992771199942710) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7181459523) (lf 134700107366420) (lf 7181459523) (lf 7181459523)) (node (lf 3408193) (lf 693631311247785996) (lf 3408193) (lf 3408193))) (node (node (lf 15235080355) (lf 139646432919596) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 1144019866924679232) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503516619794991923246) (lf 1130500274499485732) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3211631) (lf 7674566191972782178324) (lf 3211631) (lf 3211631)))) (node (node (node (lf 9463472261) (lf 117653516009483) (lf 7010501423015074758682) (lf 9463472261)) (node (lf 1581233) (lf 864790089333997620) (lf 1581233) (lf 1581233)) (node (lf 14698569875) (lf 8412679184486756958292) (lf 14698569875) (lf 14698569875)) (node (lf 1153058959936684220) (lf 5460866824533992112136) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 7748434236364146507923) (lf 7822230220953321111580) (lf 828759099599880230) (lf 7748434236364146507923)) (node (lf 1414164371814629418) (lf 7527136373262611120182) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832803997) (lf 138001058430984) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 855785093397463048) (lf 3490077) (lf 3490077))) (node (node (lf 103914386186389) (lf 8486511165991677591580) (lf 999903577860980798) (lf 103914386186389)) (node (lf 14161600707) (lf 117653516124218) (lf 14161600707) (lf 14161600707)) (node (lf 134155788370084) (lf 1130511268676403222) (lf 134155788370084) (lf 134155788370084)) (node (lf 3424585) (lf 828753600296828940) (lf 3424585) (lf 3424585))) (node (node (lf 1368103) (lf 123151745351724) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 9371909865326282195008) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 1130525563401519142) (lf 811059) (lf 811059)) (node (lf 3539321) (lf 936849887495585812) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4899020805) (lf 7114129419) (lf 7231862355198526914592) (lf 4899020805)) (node (lf 169328347856932) (lf 1144013269854912564) (lf 169328347856932) (lf 169328347856932)) (node (lf 1761367) (lf 1008923971389489238) (lf 1761367) (lf 1761367)) (node (lf 17249018049) (lf 828743704423596040) (lf 17249018049) (lf 17249018049))) (node (node (lf 810733704834072708) (lf 8486322014807327686684) (lf 96764002959402) (lf 810733704834072708)) (node (lf 69823216705583) (lf 8043699250522946633782) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357382577635406) (lf 1130488178260787212) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3195179) (lf 882780300735184904) (lf 3195179) (lf 3195179))) (node (node (lf 1319063) (lf 918833285130780716) (lf 936859780147445834) (lf 1319063)) (node (lf 117111747289283) (lf 1026938369496236090) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846534) (lf 138001058578458) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408215) (lf 7305793435686459179020) (lf 3408215) (lf 3408215))) (node (node (lf 12416589991) (lf 1008922871206674476) (lf 12416589991) (lf 12416589991)) (node (lf 42336231399437) (lf 1116998268758081600) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 1130507971886301232) (lf 1859763) (lf 1859763)) (node (lf 981870486713761799) (lf 891794097059708948) (lf 981870486713761799) (lf 981870486713761799)))) (node (node (node (lf 10470137988) (lf 1026940568519524363) (lf 7453340377673756033056) (lf 10470137988)) (node (lf 30239992635415) (lf 963869283418030132) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 9371972930014716657754) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 675614717875765256) (lf 3514795) (lf 3514795))) (node (node (lf 2214780937) (lf 9150449837458353291292) (lf 7674728336952530599984) (lf 2214780937)) (node (lf 1441187619047604256) (lf 9371909859828724056118) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457250336) (lf 1130485979774369812) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424567) (lf 666609713483513868) (lf 3424567) (lf 3424567))) (node (node (lf 6510092321) (lf 981884780365135916) (lf 6510092321) (lf 6510092321)) (node (lf 56630151028807) (lf 125351439925306) (lf 56630151028807) (lf 56630151028807)) (node (lf 7181262891) (lf 138001058627616) (lf 7181262891) (lf 7181262891)) (node (lf 3440993) (lf 8191029990041315360788) (lf 3440993) (lf 3440993))) (node (node (lf 58827831894059) (lf 1144034160575987756) (lf 58827831894059) (lf 58827831894059)) (node (lf 6376005711) (lf 1035951066443415624) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 1130511271360757822) (lf 7986798647) (lf 7986798647)) (node (lf 125351036813319) (lf 6493992586751244533782) (lf 125351036813319) (lf 125351036813319)))))))
set_option maxRecDepth 524288 in
private def p34019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4afe2048405257d34069698d0119b6048c66f4d018252049468052d39a0635540938ce0a5a3028467052cfa5a64b3c0b092d1012e02849268ce09a0f341c07d8d2ca5a74b3c0b092b525a3087c0df80570bae173c314816f0b4a059c2b2926d06ee4b4493e92c9080a375a968c21f00ae18a42d2854523424a1a967c23124c94b0e02b869d0dae02442cd81cca55f4b0c9578ceaa59b18ac8d392cb81fe3502964c62b1ba6469c6e852c78c560f4c95b83d9005601e2962c7b10da94b0e10a820d1b351a1e3d88686a58318ac66591a719914afe6dd91a71b7149ce02a809124e603c295ec09125771a5c334c6690dce08f295cc7c90e094ade31591a707a633d41f48e1aa56b028404e8caea4eb485c30e468fa4ea1a3a959c6df24eb49d411c52b182420442957c20b19c94ab60208064a433091490c861ca557028493e52a99b76153c70c52a78f861a3a952c62b1ab2359c2a791a71ac94a8e34b8090a543012403f529f80d6015c0ca9287040a1b4c3e186dea4e349c436a529d80ae4a1a94dc125012201e494cc6970f821a3294bc097042a08e294ac03f00fd4a4e03292918c6218bc01f804102b14a3e203840b1c3119ee39e80910cf61a82946c69b012119c604886970d3619a433886850e6e00260048062a51702441c3869b25131ec439b5287832a071a924c62b24914a16196846307154a0e2a78386a50318ac203840b1bc6469c6f0527f8b020cb424c83caa4fb024434b86690dce08e236ec06b041a025c36e527ba34e387293ccd65234e359a93bc68f24eb1f0c37446a38f621a8a939c6a324e31ec434d400980120e1a36ec2230c5608dc33986e70016015402c86691a66350436e91a7040a49be2c08d42a4db01a40358d5aa4d349a46d0526b828a490a934c20b1b95499e090812300fe011c68346b58f421ad2932c62d0b5d498e0c9806b07e20fa470b8e2b007a0ca400c52618a8a0e2a92fc629060e0a4614882f2915322a4368525d8f821b4292dc7c30d6149663e08732a4af0ff402c80910d2e1a6c33486710e9a1cdc20b84c70709495635892538f861a62336cdfd0c5205846ca866d1bd60c1c17982931aa607ac07f8cd68cdb376c336820b1b5636540f48cd702d6494607f8d52a49f1a944f5c7a10dad22a63e086848cdb22a431587fb1bb617642e7816f02d6059c0b08e391aa635bc057866d1c56469c4f5524d807e0192925c23f064527ae711847f08c627aa454c8a90c5618a42ec85cf02de05ac0b38e391aa635bc24c8e2b234e388c23f846313ed49261f483d28cef19dc36c48a98c6218bc316862b0bb2173c0b7816b02ce058471c8d6f1b2a134c26584991a4638ac8d383d308fe22a44f6815707d2145a923d1a708fd1e5e3e28796a48b1b6404886770d3d1d1e0ca81c48ce708dc04886e70f821a5a336cd6f1b2a348c92080690c6218bc315849913f6264c0ff88ab0222055c0aa86b10d6a011c041866d0ce60f6434c8747078a024419480a31c2e0fc47194d238242048c0928d2319fa490e023807ea48318ac2048405247f388c8d38e2aa47b45cc30d523b8bae173c0e98560a47306dc8d251778bde45da91bc6290b49477e2d285ae8e0719542d1864c8d031a04381419fa3be1c120cec19d033e178a91ac6030bca0ad48d85233888e48c63ac861f0cff19fc3de522f8d0647c2916d22909f548ae2f7921b0d071a0c3e35229881e489e11f86630b6948960bc84fca4470b042e0849ca44317c42b7861aa43f0434096521d8eb2091433f86f704c1486e2f78648a39f473c382521984c2485e3da92158f8a1bca909c7b50c3d481e2f592068cfb1edc33e872105f51a0e34187b30c3d484611882faa41f19a43a68418a41b1094223520b859618fa904c5fd07021192903c25104e948160608260a407179432d8626a403170413051ff8bde187a8fec199004d47ee0bd84fc8e3b1a0c38e51f989fa10943bf91f78eae111a8fac67f0f0213f28f9c7810cfe1c8c17e51f18bf619228f7c17f05f947b6341871d05f947ae14491e98e3a1bee3e486faa3cf13ec8f2c7550f8a1df28f1c17b05f91bd637a82fd0cfa1c828f0c7c723bf1f2437851dd881e16b28edc24304c14766259863ea3af03bc14447ad8f5a170a8eac6bd0eaf1ee43ab46ab8cfe1aaa8e9c76d0f061c328e8c7530ecb1f243b251cf8f921eca8e6c67d0dfe0a228e5c46523931d4c3aec7c90eb9471e8e085e2a38b1af48e1c7b90de9470601080230a5546fe30091bd81de119a8bec5d70b9245f28ddc2c90c7d46e625e836507e546de27d91b58f6e1ee43bf51b38bce14f28d8c6530c4d46be2fd82d7050d46b62128444a357006c011836ea35309ac05a80dea34f0cf41eb51a58bd60ac41638272a34702c406f51a184721b443e086e68e231f04388519f872218441c7519d8e72466e3d086a4833306640cd85e2a33309bc06f5197816e11028cac4b907e9464e0b191888ee31f043b85191816203828c7c4b907f146363148b8aa3171f043a651899996126466751878bd606dc2a15183866e460a8c2c3350721460e1f383cea30306ec0d98026a2ff17642e5917d859245ee260863e8f0f1f143c35179897218fa8bbc61d22eb191c8b9c7b322e31f243e3516f8be6187a8b6c5f50c3d45ae2198435004d45a612582d1057d459e26384290935) (ReplayFast.packedGroup 6 0x4c6e0808d28a6331b8c3bb8692a62f1edc3905315a62629cc06488c8a627031c0668926a6231b8c00c930f8eee19d2986c01b007e056c08f5233884e48ca33fc67f0eb14c2e8da84fca61318a418382f2a5e717bc30e51ed8f961d9e3e287668e0b47b438247b78f721eda975c69f01214b8e6b081651a754aae3b187830f9d1d563e28754a53f03ec1304845848a098215cc2b9108a4b8c979816525d6377c69d805502ba36040b48e071b9a0284314806b043a4aac70585a50a8a49f494f84091b6a157470052ab881a4aaa983c3d71c054aae10e806b25554c0e0ed8deca5d70594318862d25d64c1c9819300a60f176c2e7829f05564c12975c2f526094ba617a92eb25d24632982c6291336286416a89b0a5e74b8c42282b91ac218c4314862d25e6266c50c82d513620aac18d52f3a5e63582980d2eb16694bce31492f313354bfe02b87471ab54b8e42282b902ce4b3c6ae4d9b8daa0712422c2b9108a059c15c88450c52366c17983071abd366e15c884502c235542ed85cf02d634948d282a103d6366a8d2c16b1a4a05846aa81e11b3521164228d61133618a450c82d525c521164cd85db0b9e18a40b2884503be0a948d292f394320b744c252eb8c524bac16882dd17c14bae3148b2105aa2b328d2c5d70b8e21140f2853f02ca176c2e781df054a368c70492e3234a14cc58a51a5933608c412591a505814b8e11f89b0a34b0bec38ec71d0e0921160b2899b0bb6173c314829f1432261416e8dec85730ae40b382b9108a357c0b08d5503d605ac97f42b9908a0ae48c685c70bb6175c9718d611abe07946ab853f16fe069c51d91a505522cd4974c2d7156d4b8e8c685db0b9e0594971829f156e08fc9758b34a5c705948c685db0b9e077c1528ab725c608fc59a52e385ae4bca422c2b9231a171c2ed85d70b9e4b8c422816526024ba46ef9305166a0b5c55b82a50552076c51d8d9f0a7e069c5bf53058c6218b498152e98c6218b49748b352607057418f5217a42e097a974d30102ca46342ed85cf0c5218b497482d7156e0a940e991dea5d3059469d8dcd041608346d18cf103d204f49748cc0a60305948c686310bb6173c316831b053e2cd455b92eb85ae37b2422cd5f1aba4b8c6b082210572211c422918d1ab6082c9758d57195a076c04e8d59032a082437086df0f621f0c36a86e90e8e0b5c11e52e382ce4b8a97fcd9b1a494bf62fc84cd0c914b96122825e85730ae497292f382ce37340b28d3b1bda4bcc1058ddf03d6330497dc15d25ef03fc6c052f59c06101c70552f39bda368c0f481e51982377c9798cf1041a3732979c1651a7604f4974c0fd1a294b9615c8d6125c7356c0b581611a4a35546af92eb1b3703fc65642b98c520ae4971824b05ba0b445f08629059e176c97b91a51546171c2eb862925f6366a971c2b925ca1c143e486f125ea4ba416a92e31b954ba615c82cf25d205946ad52e38b8e175c97182ab0552293c12f81a30a7e4c02971c5c70bae2b34971825f03464bca97ac2b9059e176c2e792f4a5cb176c2e792e5059e0ae4162824b25eb09146ad816525d20b5497e92f503b64b8c1528acca5fb176c2e792fd25c6469414f8a28a5fb18c42e385db149e2b341548272857307ec15c92ff25fa0b549818d5f25d6076c0f28cad1ab23574029809d0e8e19a633486d0a607355c6af85c70bae14fc9808acd162a069c971530185560aa452781a717a94bf616785c70bae18a459092e92602355c98182a925f94c0e31885c70bb6175c314827325f94c066af862903ca0aac6ae8be105ee057c6aa52ff85720b3c31886290c5a0b741688be125fe357c0ed81e51ab20c7c140815f1a494bfe2e385db0bae18a46ab91a525fb2a8c97dc1a70a7e327a15cc2cf0c6218a431682b905ba0b445f0815d25f308fc18f52f78c6218b497881a30c520ad41588ca51546097c37c872725db1efc8b642b982ca0ae416785db0b9e4ba416a92ed03464bd40ed82a5159a4b8c15a8b1f04be17bc97752f582ca18c42ed85cf0c5a4bd2976c1650c62176c2e7862d25da4bd614f8acd25e308fc18d52ed8bb64bb415491a515994bb60b292e90b8e175c9768a29159a0ad458f85ef25e24bce0d3853f16294bc612f92ef8df21c9c3df861ea5db171c2eb82ab0a7e16345ea52e98b8e176c2eb85cf0c522c8414f82a503b614fc2c68c9ea5cb0b0c97292e902ce32b46af92eb83d607a46ae820b1aad4ba66b08cc102ca34ec9748cf1252a04f409b8d1501f63602974c211041a368c0f38ddea5cb4b946b092e902ba3602974c16525cf03fc69d413d8c5602cc09e811ea5cb059c0b581611a4a03fc6aa52e385560ac451452e184960b7416052df87e2020a3e3c7c90f8e486a96ccd5b0b02359a8c4d18919594b564fe84d313e94b3e96782310c6218a431692d925aa0bca96cd2cf25b2176c2e792dd82d60a8296dc5d70b9e18a42b285a4a5b308c493286310c5a4b4c96ac16106454b4e31482f303a648da967c2310c524b3c932816102d6059c0b785a524da4b4c0f1855d256a4b646998cab1a52352c10e805325aa49f296cd2b500aa4b646bc8d8d1b0e0874204927ca5b3015496b821d24fa4b5407f8ccea5af03fc65c52d58812101466492cd1c314b4e31585d70b9e34c46d68d771b7e159402a821d0142469c93e84051b75)) (q (ReplayFast.packedGroup 6 0x38048d38e03080a12640488b0b013e13347028513160127ae1128dcc80bb2ce407f862902c20bcc13e805d0e8f08946bc405d80a602bc3a38d890932101403493490db21ddc34f86750d4e1adc04880f10222017422f84630242361c9938191071e0c9400c47478c56469c6c3846301e235e4352822513d61d1a9a1ce0702c236326cdc2f5167203fc074869300a6176c2e78629059e08ac14082a526864ba46cd936d00d24dbc9b98de5013a4dd49b88abaa6eb18ac9ba81cb0db21ddc34f80910782165c7138e39234e4b6a9bac62926e94dce16780e90d2605c4140822b00a618a49b88abb26e61ddc36c81cb26eb15142ca85a51c714dce057806900a61a2435b810f024237dc0c681e50a26369c71b8e2d005e0eac04f8062a6e30aec6eb536f850208ac0b180af00d2014c315862926e2361c9b78d8b0a0a13d422f80f10d4a1e8436b9348a6df058c029809f07fa4dba9b8c16300d2014c3158629234e11d46c484f5078214146c5809f26df024434d87b10daa4d229b6cd6b02c635526cdd2e905024d0c11582cf01d21a4c262817126da366c16a84cb1562144c6b68aa7075635a26cdc69300a618a441b8d9b08c613446b2936f01221a6c3d886d525fd366e3148837098a03a434980530c56173c2ec8aff08fe469c6b3840526de0244939869b00261ec46cd536f8c56469c349809d013e35746b492d90b5235ba9b6c2cf01d21a4c2628171268618a403480af26d60b5408688e3030e2c4426384c924e6018456d536b815e01a43148abb09aa134c9398061154d2ce607f80e90d2618ac2ed85cf0c5217646ac8d7702c2058c1528db51b7e2ce492384991b76469c6dc847f08c636b415d8aad05ae2d92923c62b0c524d0c16882d716e12ce659c8dac9b2f18ac3148ac5178e0b745964b3981fe35dc0b18dbf01d205846da86931ab218ac2e786290bb20aec6cb8b39165a12642698dbb248e2caa6cbc0ff1aee05846da822702c636fc95f81851b2e36bc9b4c3131b65365e3498d5900d2014c04e8673041a082c67392a11b2d46660269198a6cf0aec1715365805200ac0188cf126c237fa9b1c1951b994d861f88080a6bf0cd41c7535d88be13dc27a535b8a8a16929acc5a51bd54d5e317862b0b9e18b42ec806b00ce01b46bc8ceb1ba64b248d3924908c611fc28b8dd509f221e298dc227043a377a681cce1027a340a349d31b02ba05a43499346a6ab18a420184071c3a38e49a7c55d0b494d2e71c92b58b02389a349d31b0d26057495a80ff1aed4afe31592bea56b4c6c0ae8629256a103420492412696169295ad31b02ba059c97b931b02ba4ad49a75339845e376a95ad3390e6e1ec434d815d00a6016c035822726aa024404d92b503be35ea9aac053044e35fc04d8090a6a70bdc11e52618c56380c8d383d71c020094192846324c2075a99cd33926360574029862b01fe36248d383d71b22361c192846307460e129a8c46316c94ce698d81090572057499c8581269f03fc6bc534d9b56076c6fe5339a636057431493390b4a014c2a292852697157407f8d86a67303fc6ca531b8d26042415c815d02d2059c0b280531a6234a469d8d4b01364cdc699806b044e024434b869b0f821ec43428737263609f499c8d430b0200246a9533980a618ac8d383d71a820094192833703ae34fc2a29335873a0e1a98dc16502d2352c99b81671a761a4c6988d33044e0574694809b00a601ac048869d0f421c5c34d87b10e6e1a5c3e086850012354c32182e705ee34e40ef8d348013014c31485a50aba15146a08d4f0746002297dc4f908391a4e0ae816902ce059402993350d2634a469d8d4b013608ac99b933901221a6c3d886d515ab1d1c699469382ba016c56a869301364ad46bd4693a66a05740b4816500a618ac97d822b263603fc6818d8d027a02cc670811f00ce04849a486d90eee1a4a9a4c7471af12b560ae816915aa4d1e07f8d8ca68b10349204ad5a5f64cd40b281670bb6173c0df82a502120ae40ae934501fe2b549a35271a4e2072a9a3c629157626240fe8d7895ab4cd40b281670bb6173c0df82a502ba05a4317862d0c86132c6ca85a91b22362c28b83ab15a94d1697d933502ca059c2ed85cf037e0a943159343047e2b129a1c62b0c522c2c16a8aaea68336248d38d86a67f0244173933b8d3a1e8438b5335a66a05740b3816500a618c4314862d1a5234ec04d822b26760c7c98482f7267a20e416e8858a67b05940ae8d2902ce34ec17b81691a964cdc95e533b82ca05a46a5933702ce34ec115815d1a52026c08482b900a618ac99c80910d2e1f04346933b19ba00ac98d8cff0166047c090807907b20f4c6a18d3307ba16046a385a91aa54cee0b2815d1a5204f40808cfea67301ac69953378c5610142048d43234e350299ac15d02ce0a0497b52fb82ce4bea984cddf050234d2929c0190122494c33546e38d3e080c3bb86e285270a4c98453339ade0aec6ed533187ae378a397c7b10e5d4cbe35083890e7b1c6c39e5299a532024292ac2bb01224954087518b812210748c58696a65b372415d8dde852318a4148532ba62e0c0298dc0fd26354ca615d810ea64f026c0498d7325423382992c2bb04054c8e21484c709394c860ae815aa63f0b5417d46938d3e1a4c04883ff080a10249638d88a63b1f2c383c7c50e0d) (ReplayFast.packedGroup 6 0x381c6b58dd705764a94203840b24f749ec71352a59bae06543498d6b00d2014c31580910d321a6c3e187b10dbe1cdc10485811c4e469c1eb8e1d064a0cdc2a79245a66a384a6dbc4991bc50cc62068b390d26014c3158331057249b46ad92d9012216048d383d70d364a946b28325066e1ec46b1873726690cc62068b3900a601a4048869b0f621cdc1988db70d3a1e843ba82e302d649146e68643258e12646e952c78bae173c26f845f1ba215841ca5245881a2ce4029806901221a6c3d88737066236dc34c87c30e8a0b8c0b585d70b9e0ddc2b492451b76126419692838af20f2a922c54f0c5618a46e68dd30c8612646404db780a618ac1da83d7064a0cdc6e78dad25064b22198c40d1672014c03480910d361ec436a87370d321f0c3a286df0d2e1f0434682e302be05ac31585d70b9e0cc48d383d307ae15a41ec8325248a0cdc2079249259a36dc97f8cf5024a4b1a6dbc0691b6e339c018812500f14bfe029854f250d4b360298d771b0e3614941c54f2669491631582e302d6057c206805300d2024434c87c30dbe1d1419883d7064a469c34d87b10e6e49146bb8d8b1b0e0e849415245847a0b8c0af862d0c5e145c315816b081a014c03480910d321f0c36f87450d3a1e8438b833107a60f648d386970f821d343468629248a190c15d82e5170e2dec0bd84f9258e153c6de52459c0a380427c83a1082d0cc6034840d248a36d49b18e030932160419852458c52190c15d857b17152b563158ad51b01366e2c08b6c96730b8c0af816b047a1a4c315809b0126027c6aa8d811b1a36546708d8b249235e456acd890576160424c8b6c85c701741718d32865f49140e342e380ba08f46a593371a620b8c3498d2500d2014c3148225065e354c2d28545038e1b643bb869f01221d1e04e809f1a6a16a46a3432f80ba34c4112823d1a964cdc17186931a4a01a4029862b0c520cbc6a184990b0232143218d3b02c234a404d80910d321f0c36f8745066308142c783c8865f0b8c3498d2500d2014c31591a707a60f5c6a083d90046007c19283370a9e34fc018839d070e1ccc39a87370f821f0c3d8872b0cd61a6c1aa80190122110c055809b012633fc6948cdd028a038211ec05d02da34c417186931a4a01a40b78d3b0456058c694809b0bb6173c15280530c56175c314823d05ee4ba49238d35065e354c2d285450b52071c2b28d470db2469c3bb8d430d3e0fec048432f85c61a4c69280690456026c029832f0db21ddc34f80910782102c9668d42865f08ac0e385491a9d08f602e816d1a620b8c3498d2500d205bc69d822b02c634a404d80530c5618a411e81c70a8a16946a9854f1a82469c6a1840701221a643e186df1a660aec2c0820885c70654699423d80a601740b6816f1a761a4c6928d3102c634a404d82e304561b443e086e7065e08f4984432f82da01740b18d2901361a4c69280691a6205bc69d822b00a61b643bb869f01221b543d887150dc218ac2eb85cf0c5234cc0ca82bb05ca08242cb8d530b4a16a42b28d47234e0fec6a142e384562b5436a87b10e2a0b8c13fc2bb1a6501762ed85cf01d203fc59c827f00ba0b3c152832f06611a2631586d90daa1ddc3d886a70e2a03c417384cd09a6365c0c48b0086630a04344822b059e03a43498d9b02e20cc43a34d9b850208ac344805302c64d2436a87b10e2a0b8c15d8d789adb18ac203840b26811d1e167869302e237dc6f2831326e22a92197c0ff167209fc02e828101d2176c2e782cf054a1a240298231013a0cbc3a382810d120b3c318862d02c60c7c6cb936f15991d1e034822b0c5618a46eb82bb155e2aec9ba8ab6865f014c1158281013a19a434480690d260cbc9998643081a4cfa36ed33b012119a631485a50a8a19a40e5468984561a4c9b692ff0db21b4436a87770f821ec434f86890dce1c5417386431ade1b746ae809d04791b7634980530b5235a46b6809f07fe0eac048800300c50cc6314832f057637246e583131b2e2b4408684cb11a2061c563432f8c564dac557405d8d2601746b080ff1b022ce407485db0b9e0a94141934304fe4c9c6f68331065e382c31485a50c56175c2e78565234e380c24c8b2d178626a40fe8dcc865f1a4c6b0936300a618ac116832f038e1b643bb873b26ca380c24c8bc30b023732198c6931ac201a49b18053030a0c4c984809d043e0be4705840d0ce6373436e820b19e24a846d142f9843e18a42d285450cd2071a02ec0ff05064d0c13f8b390d2605846aa805d0e8e014c3148d7f060e35ec04e82f91b2a16942a2823d0dd61ec436a92871af10be62c9926484ff03fc3498d9b050609fc6b081611aa90a0e0b1816f1b0109fe07480ff1b364d0c17a8b390bb6173c02e82a513d64d8c057806900a618ac314827f1c0a027c1ff80910d321a6c3e187b10cd61ac43a286d5038e15142d28e0b0a9e38048d38e03093204440908283064a0e42141c05300320f14014802b07b20204678427f9b024c9c141827f26c602bc0298331038e1b643bb873b26ca380c202849905f14d9631591a707ae3804192846308120e2a198c6290a8a1694705832f8a92382217cc06900a61a7c33a86b70122044404e812126ca0be400c871f065e0cc43d5c7c50f56170a993d363015e01a4029862b0c5227ac0e286d90eee1a7c35380f108c6))) (q (q (ReplayFast.packedGroup 6 0x356c6ea815f083234cc1ec80af08c60f4c0788dd305c20b6c24c8b708e7b014c349926d0c5216942a2873307461d3c00485a92316058c6eb873d1c59462e33880530d2649b431485a50a8a1ccc1d1874f001216a46bc8d8b0e7b089c20e809109ee1a8439e91a48ce3014c349926d0c5216942a2873307461d3c8c58671083a13dc8d287370f621a6c0488227248149160b6823ca34b014c315862907120e1c22f832d09ea4912338c3a30e66002431485a90b4a1514349926d0ce1462e029869324da18a42d285450e660e8c3a780090b524bec338cdd5044e19c23a7c62b0e9e1d443d8871b0e6e1a841c38091064a0cb411383d71ba5353e27c918a8e67002402e86930e6646946b047338e6638240b0816b1b2203fc6a74733801218a42d485a50a8a1a4c93680530c560e8c94092bf260e3604702815f1a7602bc23183890e661cd43e087c30e9a1ac420c841d07b213dc1e98ded1c060c4c24c92b103194c1e004805d24be05846bf52bf85064d0a940d281098a05bc1985281801201749408e0724be37da940c3a3001218a42d485a50a8a014c95f816b01fe4a0295fc62b1c0a13e420e874f0f621cdc1c38325065a4c1a940c1730012017434981711bd7497c69c4de98d0e1d3a004c0091bd2377c0b0816b1af603fc69a4de980ba00246e486931aba18c4317862d05764afc9408deb260616d46f48de1074610242018de51bc6058c9248d7b02ae33bc09288e6a57f01740048dc9044e1a4c6ae82bb24da014c31580910d321f0c35886df0e8a4afc6f091a71bc64bfc9818deb266b1604998c2070b1e0f1a981c629269d4bfe11382bb002a005c08a83c304114afe349926d00123724113805301221a6c3d887370c5637a41d192bf070e0c941969330a57f18a42a2854726b1383e231864316c90026349805d24da014c31586290c5a002493285a50a8a15742da840f257e0884981815f02c6383c048869b0f621cdc97f932f1c6e353c94284631c520e2c19283d6a65f0e8c33852ff8d2649b4110805301221a643e186b11aca38746e88d41057602bc08a927d0932083495b8e189c1f18b42da840f0d2618ac97f8d651c3a374471084050576386495b9183041a383c1d4898ca5ff18b42da86930812100c9b68dd71c6e389c15d83a324924bfc67c5303a57e0884316862924ca01742da85a50aba1514004869324da35546bc8d911b0e0aec1d18671080636249248ce125ff08344c6467180a619c295fd26500ba18a42d2855d0a8a0024349926d00a60a0c95f8d791b0236446c38d8d043a05ac1d184091a520244231932ea57f0024141926500ba18a42d2855d0a8a1a4c936805302be058469d82e31c12380470383a308c6102433d83889adb101c6b6524580a618ac71391a707ae38741928337248935b63158d6d081a102c0b1927aa57b469c71352619672024434d87b10e6e18ac7019261234e09f4700846324e5002631680090b5d4a3e9478e23080638aa4f5ce0702da34ea004c00913d64af4105805d257e05b46d381db1bed4b5e9248e02a57f03fc69681db1a714af6004924180b6375c0b692d71a6527ae02e86290b4a00240b986310c5a4b3c18f833105ee262c4da82dd03a625d2198ce0702da4b9a148c2f70576262a004c17300ba1a4c318862f0c5618a4316800907fe1034202840924f2490496485a50aba16d470c8e212492460c95b81571c1e049410683a91145002631685af0d260174936805300120b8c04882910d2e1f04373935326050b8e98d82211b990a46048927d0d2e1f0437393531b9a082c6d1400980ba1a4c936805300120a4417a82e3043a4af2171c16b047b03fc699400982d6002410e8dca80131a4c02e926d00a6024434b869b0f821ec4342873701fe002202ec69300a608f4171816b02be27ac02e8d591aee36d46df92bf00d2026c04886970f821b9c19893531b5d0cc6171815f00ba35dc04d86931ab201a44f58053047a36fc95f80910d2e1f043a683310b52370c6de92a589f20eac20e405d93d618a419885a50a8a0b8c0af823d0d26014c02e92a51ad63634034809b25fe4c9c6f282f705f206546eb53278c52169431585d70b9e16a42b28e2d234e0fec71352ff81221a6c3d886d5250e375a952c9eb0c520cc42d2854505c6057c3498053254a355404d927925c749b46ad8195065d49e63158405081249e2952c9eb0c520cc42d2854505c6057c029862b00d24a9496392cd065e10142049340a59b027404f8d7b0b52362a963c1951af14a96034805d13d618a419885a50a8a014c31585d70b9e026c2b28377234e4a9400981952592101424c80910d321a6c34e87c30f621e8435886d50eea045408881cb05ba4aee0bc84daa54b0cbc0e383ff080a1b4471287c10b521b9c9a98de2a4af024417b92ba80bb27ac31483310b4a1514171815f02d608f402e805325c636049b18e0700d2026c1978b398c5610142048e03234e38024f5c2e302d62ce411589ea96730b8c0b58db5044e36b2198c2e302d60cc459c822d045e36d259ccdc50456382a198cb3905c6057c0b5823d066236547058e391bb61a4c6b7806900a6490404886990f861ac431582bb1a46043c0898015000a126471591a707a60f5c71183d9066e4a6c70b8cfd073a492492b8e3286632ce4171816b047a1a4c31583311b7e) (ReplayFast.packedGroup 6 0x1cce3158733268a38749aa92bc8e674c0c2d48e1d07fe386a38bc12102160b6c0b584df044e1a4c936805301221a5c34e87c10f421d3438b85990e66363409181251a3a490c67c473389be089c15d862b09321a9432182e502ee361c8d38ad48d4b18ac91f45998216002402e93030b5238746c38e21254a386a26fc62b1c02381c8d384991c050b6e96484991bad042e349926d00a60b6c352810b1ade356c67982290121042e26f82db0c561664085873316da27ac0b78dcd1c16385c5b5c5811c0527ae315859902161ccc5b6862916e227ac16d83770d26175c2e781710cda16542af8b6a8e6727ac26f873302de4b9c14147338b3227ac35282db0d2649b4029873324820242399c7330b3327ac26f82db06ee18ac2e785d902e605840b192bf1b9a382c70b8d3b08fe118c70185810932315a085c10b13d6137c35282db0d2649b40298d3f1bd6024493083770c56173c31485d908fe05c42cc866c9bd727ac26f80090d26017493686990f861ac408880af1bd634ea69fc9eb09be1a9416d869324da014c69f8091248249860b792519b9a08a470552418d2605c43368229047b08f46bc4d3f89be1ccc262816f06620a0a399c9eb00120174349817124be35fc07f89eb0c56352c24c8d4307ae1ccc19b8d3e93d7137c35282db0d2649b402980e902d627ac6e68e0b0452024434c87c30e8a385c93f8e029c2f1a4c93686a500a6137c16d8e0b1b9a08a4048862b07ae1ccc19b8dfe8217137c16d83770d26017493680530c56173c2ec810d0216385c0b9815f02c2058c95f8d3b08fe373470584630452315c2c092608b3308a46998dd708c6315c2cc8c5a9c2f385c0b5800900ba497c8d2cd7f01fe34e270bc12109be360409181251a2a490c6784dab8c5e18ac03f8085003e012c1eb83f289bf0b6c26f862d0b59358e04886970f821a140314cf385b61a4c3158dd907ae1ccc19b8d629277116c249472b87b20f4a338d24319b9137e349926d0d4a014c16d873d01221a743d087750d321f0c3a2872b1bb219c46ed8dd3065a137c6bc92451bae126494146718ce20b6c3958dd905760174004893b074633960ef8dfa92771a4c02e926d0d4a014c16d873d01221a643e186b10d2e1f04342800903b2018c002802b005e043c6b9926719c919c616d872b1bb20aec349926d0d4a014c39e80910d361ec439b86990f861d1436f86b102be058c338893b1c26352c71c8e27065202bc2c0810f040e0f1c09083d900ea021467c493b80a6462c3218e171c56354c1ce832908c60e12338c16302be0b6c3958dd905761a4c93686a500a61cf404886990f861ac433586710052013c028804b1276462c3218e2b1aa636ac19680af0326006249dcd4b1a3a33e40578127021d19c60b1815f05b61cac6ec82bb0d2649b435280530e7a024434c87c30e8a1b7c3588671031e08249a582bb19e6462c19691a48ce3058c0af82db0e56376415d893b0d2649b435280530e7a024434c87c30d62009c05381150ce2462c24c91a58c8638aa338c2db0e56376415d869324da1a94029873d01221a643e186b11276009c053810f02424d843a286df0ce2389c67c832d234924ee16d872b1bb21a4c93686a500a61cf404886990f861d1436f86b106ee175c2ec801f064a0d1c49d82bb19e619c4920816324a1490615d869324da014c04886990f861d1436f924102da494699a8e26a4830aec349926d00a6024434c87c30e8a1b7c92093351a85490615d869324da014c04886990f861d1436f86b1015e043c090936101fe33846c491a58b02081c03a83c699e70aec1bb862b0b9e17642628cf302be11fc8c586431aa638ac231849916b9462e2ec84c50b9e0ddc23f862b0c522dc45b2849908c6350a6ecc6931b9f0ae496c8d6e99e70b3c679812126c2373c0928ad51b29373e67b8cfd093234962c083ca99e70aec318862f0c52044c24c8e2b0c8623c496f81569277175c1bb872b0bb20d1c349926d0d4a014c16d873d01221a743d087750c5618a46ed8d5b1ba6137c6bc893b07e249146eb8643093232142c38c26927735e43498d5b0c6218bc6758157024a49043a7c62b0c52190c24c893a89bf057c0b18d331bae118c321849909bd1cf611393388e571a9416d869324da014c31583d307ae0f9c92483d90e56376c6e7822f0e660242395c325003e008c35282db0d2649b4029822701221cac3998e171ac633cc32182bb00561cf494d815f1b091cf626283770b9e18a42ec847f26a234fa399c6970f821a1402987328e571a4c93686a500a6089c04886970f821a1439581631c261cce018839d00c51cae349926d0d4a014c11380910d2e1f04395868d0c6218bc0ab87331b0a3384018839d06aa01e422180e11a011cce11386a50d2649b4029873d02da35ac709873319f11cf611386a50d2649b402980ff1a7e3374692873380624a6a352c2db08161024338ce3902c605b49288d9485b700242d482db08120ff4716816302da362c07f8d4685b7002431485a90b4a1514349926d00a618ac39982db1bb238c411383a101221d3c34d84190f620f6439b83d3070e0cb471442db8e66002431485a90b4a1514349926d00a618ac1d1874f0ce21cf416d8389070e118c192832d07ae350c0af8d8885b749b431586290e6e1ce43d887a10d361a9404882271af2)) (q (ReplayFast.packedGroup 6 0x382c04992b71c0616046788e05040e18ac2898bf908420fc46ff83a91c110cc602e8009013a027c04582831bb6042c0b08dcd02c6375c32182070c5618a40308bfc85074c0c6f085a91c35081e045810b02c60174004809d0126027c103872b02c2137c95b82831c4e190c67b8e2505b60aec3148513168e10841f88e11075238a2141c08b0216058c02e8009013a024c04f82070e560b6c0b084df057612642c08009013e058c716809319f2144c5a1842107e2384c1d48e36840f4c0c1dc8e1a8117042c0b1816102be002404f80930c56173c31485d906ee11fc141808b06620f2415d8b6d16ba2dc42cc85810c86081c3508d4a8b3338e42318d52879317642e7837708fe18ac7038d3b1c163814678846324922dac62b43318bb2173c1bb847f0c5618a46e68d331bae376c231864318b5022e14185d90216058c2e7815f06ee11fc0b08009013e024c04e83310792166415d86a1040e12640458de48d431a843528cf9249238b2352c6291c1d1a8667e92491c65081e7158e270c86462a045c05d0012024c04f810b02c60cc40b085990576057c1e480af0506022c349926d065a126471c8581040e07646d345999c0e3814678849925ad0f266798cdd2492351a198cdd719d6375424c92491ba50a0e2ec810b02c6173c0af837708fe0584004809f013a18ac3a38283066216642d4932d079237922ccc62b1c0a38b415d83c988c62d72198c009013a027c141810b02c6058404983b91c0a0aec19843b98b5233bc6f292491b6d0cc6085815f00121d1c2ec81630b9e0ddc23f809f1c5a38c423183a3167d0a0e6e485a91ba9042e004809d013601746bd810b24be35fa085c0090136024c670809f1b1649246c48d79021636542c0862b1b020a0c15d832916da36141dd83f116a10a0e004809b0126338404f8d8b2492362402e8d79021636542c0809d1af6022c349926d1b022b5415d8d8d02da34a4057820703b235ca103c053005e064c98882088217002404d92cc80130174349862b021600246b291a726063762004c10b00121a4c02e926d00a6081c198815f02c2058c141873301221a643e186b10dbe1d142cc93030c5616648d386a10772345405781150576380c2c08d250792005c2c782048773354c1dc8e0a8d4318ac3148dcd2592375c6ed86430af232122cccd411ba238041dcc0af05760452198c20702161a4c02e926d00a618ac314859902de05b414186a107720cc48d38ce50d4a1ac43e1869901221cf497a82bb16e22db407f85971b291a960888113015e0aec69d43b98d4216640b6816f040e042c349805d24da014c315862913d61c5c67a91a70e7a4bd405782bb16e22db408a85970d66365435287b1024a0fec1dc866f19fa38cc5a59263269933d67118d87251e100409292b68e2f27ac350805d021616640b7828302da081c349926d00a618ac04886990f861ac436f87450e2e33d48d38d15015e045415d92f69a2b34ec6a192ff1a4927ae67285988d4301742cc93030661166602e86a10b32042c141866d0452002492f8dca8d43166402e800902161ccc103869324da014c04886a124be05ac8d246a18d3a1e843ba86990f861d14358926d0c561a840898111002a27ac15d8e011c16469c6928e0293d71a743d087750d321f0c3a28dcd259235e46eb8ddb078a190c1ec84db09ee13e42108dd48d4318ac09086a10e2e27ac7008d81234e048c0928e031a2a33c42c0804707920f6404049eb8c5618a415d8cf516e22db48d3864325691c5e6918d948d4337346bc8dd71bb6190c95d459980ba002408587330d2649b4029859913d61d440b5871b050619c63508090840f042c004869300ba49b4029862b040e05840b184df05060b6c39980910d321f0c35886df0e8a19c438b91a70e560aec68c8e270c8615ec8c64d19857633fe2c092ff266133ce6a584991a851cae71c84990d491c5e0ef8df28ce31a4c02e926d0216081c0b0828300a600240b1873301221a5c3e0874d0c564c0c2d48e211c3a386c1d5849908321cac70c420782160174315871702de05b414182070662469c981873d01fe19c239ecd53080e350a198c16d19e50a0e1418227045238049818e0a850737346e893030e79081e103871702da05bc085869300ba49b4029862b01221a643e186b10dbe0a0c8d3930319ca0cc40878013015e08249378d5286631c5c672816f098a0aec1988d8099cb49146bc42839a82374470080af2651081e38b816d040e339414186719ada3652141c10b024a348c2008407256e3472103c71702da05bc6728207047b1cf492842078e2e05b4672810d0242042c349926d00a618ac04886990f861ac436f8745047a33d48d386711b2a0a0c6c492ff0b020f1c10383d900ea02146704671824205b4091812501fe19c467f4cf58242361c09181251a32490c67a4ce5821601749818ce48e2f1c5c69f93471a9534fe38b862b093233cc8d38d891a3b03fc6a14cf3821633969658d8693d7002402e869302e2497c08593031be51c5e02e800902161ccc16d869324da014c315816b09be0aec11380910e2e1a5c34c87c10f861d3435886df0b32043c0028013041227ac70e8e39234e4ad24f5c69300ba49b402980910d3e1ddc3d186970f821a1408580090b8e175c31484990d4a190c0ec8ce500c614fc2d0856d1705) (q (ReplayFast.packedGroup 6 0x2465b8cbb195e32ac17b82811549080e0b688ce821718b4318827f063e176c2e786290b4a1d3c0b682a519fe151435080690c5e055c46782bb0e56080c6bb810b19cd080e02b9287032a015c36c86d50eee1ec434f86e10412080c1e0820d25a20242395c5db0b9e0a946d78d7b26121cac67748cf8d4237246d68d791a66015c17b80a1050219a238ac0091972233c65d42079ba6081c6f146e3857609fc35080690c562b5438a820d012e264c3f6899b09320f046df8091032a1b8a56ac0090c56462468a8ca691ef0aec3158163001232ec6f2849905b607a46cf89930422493467748cf801232bc0858ca68d3b1a74048474f8c5a18c413f831f0e9e4934318862f02ae233c15d88f715aa12646c6810b19f12b563158b2d13260bdc1068ce091ef18ac6bd8cef1bca049424c88ea919f18ac6e48ceb1af2375c09282f7093223da3a7c0090c5632e465d8caf23120aec68c47158c5633bc67c849913264abc0f482db8c62176c2e7862d053a0c6c67f427f84fe35846e78d670b5235a41fd86290b4a15146ac8009195a0b6c04c8331a49a337a16dc22b00ae4b8a13fc33104fe002466581eb1be909fe38a85cf05b609fc2eb856108ea0e52395c125119d1c562ed85cf0e2a0a9416d827f06ee05c439582bb1b4e1d3a395cddb1b5a34cc1408d8a8e2b0b6c13f837702be05b434c929300ca00fc315871505761cac5fc8ce511d633f46ca472b89321cac6c68cf90b020494477474f8c562adc55785810e551c566ed8ceb1af21d3c6eb46998012335c8c48ccf19ca32e216dc27f00d2176c2e786290b5216942a282db1b7638a402b822b0d320a946a180af0502374c15d81950d62073471386d90daa058c3bb87b11b121adc38a810f02ee4d9a358c281015e08ac02b862b0c520aec0ca8aaf157607342698dd90db11a66712837702be05b46c48d6d1c4e2b5404886970f821d3497d83a51c2215a619a831d88f20e3a16dc5db0b9e0c7415286290b4a15142d480691a4a0b6c0b1856915be0aec5a58d311b7a35dc02a80af07f6028c04886990f861ac408781211b552d2e0b1800916960a046db8caa9697065402b86290b4a15142d4862f0c56166455b8aaf039a0fcc1e086d900961ddc34f809100ca359256fc16300d237546bc8dad1a660fec051873380ae0a045a045698c6218bc1fa81570ad20aec2cc8adf050236f46bb873319cd2b7e6948d470e6633722b4cdd51af236b46758d3307ba049414088d485b7176c2e7831d054a16a413f8377001205c416d856919fe49348c445698b5206146d542db8c5e2d2c1fa82db057616646cd828119e10b6e3158dd51b5a33ac16d83dd05022b7a18ec16d0b52057c13f837700d234942b48b67057619b418e8dbf032a2daa18ec15f0c6218b424c8cff03d60c725b5c05702da057c31485a50a8a16a49938d8d1b0a38b25b3c62d0c5e145c31586291baa35e416d8dd709f22c0463c82dd16cd1cce09283dd11d119b6316862f0a2e00243159189199e333465784f916cd16663158ab7155e0efc554456982da16a4316862f02be145c2ed85cf01ee0a740f580092312333c65c82bb16d509fe13f83318012361a13fc5cf25b6175c2b485db04fe36ec71592a919e64b6c715816d1c4e190c2cc833084ff4b6c2e785db184e0a9469f85cf0bae15a4399827f1b7236b46e182bb0b0219b269fc5cf0bae15a46e28d531c460a0471e854b26662ad2613c5cf25b618c42ed862d02be05b461381eb053a0c746ad8cfe99e70a946a18281156a166615d8dd284ff0a0413f85988e6734fc15d873299e34da467f4c278b9e175c2b480090c5618a465b8cd7199246246788cce969718bc1fa862b0c5233cc6a38cdd07ba2d2c61382dd15bd378694c807a9bb31ddc35380f09b6f07ac69c4da79b362fe467f8ce5062637f26cdc49919e60a046df4d879b0e33026cbc8cf05ae23922ccc2811a82354c6a585989b1718ac3148dd705b6190c5854d3f9bb6175c2e78dd10ad234fc2bc8b1a9b0f07ac6f64cf58bb6173c15280090c5632dc6558cc1231233d267ec12519f93616051832e9adb38940518d889acb002465780a3199934966928227044a36d2692cd251b99356e24c8df69a97352c6a942e3a6360b8c6e44d4b8b0234ca69fcddb0a9e36b269dc5db0b9e075c0ef829e9a4b08ac6d64d23a4b21a1268ec091241e1a5a68cc2f716593456106899299ff491c6cb4cf785ee365a67ac2bb05022aba678c6430a9e3202672c62b0c520aec3218b7097f318ac70e8dd71c72469c15d8d9b1c4d2dae315862916e22d9c2668b5c968349c4048474f824a1d3a59fc7350e8b1f0c3a24ad58c560ffc1fd927a800f014c04886970f821a140318007065d1cce2c08ab68dbf1ac436f87450e6527ae20785b48e8f0bdc59a473d883e16d2349c0690d251cce15d822700d233fa38bc45f24e51a966e884031ba51a86110822b1b5d1a4e057828124e519b62a38b848b33153c5c244df8cda382a1e4c02b00f50ee6048869f0eee1e8c2d043319c56175c2e786290ad24aa45c34291813a10242a5932e850718b42da420799ee042e10682908117082c967405d8c560f5a004c69300120274049809f00ba357466f8d69249216a46ec405d80ba081c004862b00c22d0202ec10b02c20174004809d013e022c14183310576) (ReplayFast.packedGroup 6 0x12922a1c5e70a8515062f3854088bb17a422e42758bd609d213dc5eb04f509ce2f582728c4f179431344ad8c5612b2085c3b5021519b600492c08cd30cf41c745818012333a29ec0091999137e0048cca883b0024664441b801233121e1c00919750cc60048cb886430024659431b801232ba18cc00919550c1e0048ca885f3002465342e3801232b215ec0091981054e0048cd2821f01a40558123021d05460a9863d02a10a4e3a6841a84ff134c26886dd05d108f6289818c840f1ddc38c4203864218dc18c410b8122059c048810b0c5208fc179413d8e361d22085c0910b9e176c96e81eb04fa04f415c810b01220c1c0b7816104620b3c004862b195e462465c8bc316da0af417d871f0f8a1bcc154929f150d071e3e086ae827b02440b081eb001232dc65c82250b02071c66b410b81220a4c00481eb195502460488df5027a0574085413d812237b4085820301220b6c03681090bb6173c0b2829f057218b4318831b19fe0f0409e81dd05c6081c1718ddd1afe015405082f724d219ca103c06d02ca34a469a866905ee14f209ec10b0212176c2e7816501220a7c15c862d040618c418d8cff07820b6c036820704fe1a8411e82f91bba04f46bf80a105ee19cc55281fd01f6342a09ec10b0c5e04f434483f685f305946948d3501424cf2048c10b02ba0242054c067012e085401a80768123042c10180910012332c0f18dbb03d236940c88e030d4205946a180550502071436887c10dce176c2e782a51bc6042415c86310c5a0c7c6c480a105ee2a9411b81fd1ba5024620e81e303d205740b2820700da18a40488db51b02377c7048da3043e02840c881691c0e2ce419785450a92169426f40918c5a18c418f8165040e176c2e782a500da042415c86a119fe0f041e183bf0cd20cc46bd8d771ae60a0496393490db21ddc34f86750122025c68180a905f10cc63508165040e0cc409e866d01420bdc34b867286630cc434d82f7255e19ca34dccef1b3e372410880351bc11a6600c930f0db11a5e07d8d070416342a336c0fb1a1d19a60b28d291a6a34b405082f70ce6082c699441d801218c43168cc102ba0c7c20e453d80b221546a093031a9510760b28009195632bc20e80fb195110760048cb9197604f4653820d0afe4c12101c0090406077c0f08cbe85f300e400c420382160574101427f84fe34e216dc009197d080e00482031b0d08f611e8cfe8407042c1018065008218c4317862b261908f61df8d39047a09fe1408db2847b0be455f420780aa015c698420382120ae40b28009196e332c655822b0502071c66b85811971071e0368057001216a46668d6507f6024434d87b10daa071c0e681951971071e314935a8217002408581c7195a078c6af41c78216002410181c70216081c11e827f03c607746fa8163057618ac6ee8df70932264c1058da084ff08f415d8207038e042c004827f05b6076c65f42db801232ec31582db196509fe0049192847b042c0048cb903c6372a103c10b03c200240ef8cbe838f071c0858009040733040f18dec838f18b431881c7063e00241018ccb1b1249341034203838e499408581c70c5a18c418f820305c649b4981823d057609fc032433181420254677427f8c5e18ac020803f2522011468083f711d623bc1df88e8847b37246bc86a51ba2028402c9256840700243158cb9197632bc38a82bb04060bdc9818b35165a0a0c66483bf164e334c1f88b25073633120e3c10b00120cc4085800904fe10740e3810b03c208f400485c70bae335c65c84070b020aec36f87c30f3e05b43348cc90b3e334c2a28d3b230a065c662853d196614d45bf4669880e00242cf854719a5107608580090662042c31481c70b4a151498185a924da18ac3348dd31c4a35b470c8e29044e01641fe839f01221a5c34d87c10f621d3439b841d26ba0e22334c10b0c5216942a293030b5249b40f08009197235946668cc919a6089c1fd8059065a0e7c94541c7821600240e3833183c2330213fc1e11995071e08581c703c21a620e3c10b0b5207840048cb9057619b2085c1c702c6042c6b3806d04fe49946b08d5f1ab235746b59279001232b435081e91aae19a404b83308cd3064437141c78216356402b8d6700da09fc6b086a11aba18c4316831f1aaa02840e38d6f080e495a0e3c0a11ac20bdc6ac80570572071c1e08cf704fa19a20e3c06d0142015c92b410b84fe042c70181c702c61ac2371c0570c524d6c19746b19c0e12646f680091982171c2eb81e90d1237fc2a08da31bbe18ac6e6820b13f214d47044689808a01920e3c10b04fe49946f68ddf1b0202846da821f00ae0024660862903d2368c0c885a50a8a071c36887c10dce08e41058dcc8b33007403242f98c52166416a8ae885b7082c4c9410b84fe042c932420980ae071a101c00919ae32e4657858105761d1a085c27f0bb6173c31485a50a8a042c6dd8dd30406057c0b182a51a861ac471342039ba6065402b8de31b120bdc05082f8821718a42d2827f0bb6173c085815f02c60a941018209249a33d2104c16302be15143508dad1bae34cc02b8499015e0a0492386890395080e13f82030dc623da101c5db0b9e0a94004862b197237246d68dd71a66126414082db12fe07a4957410b84fe18c42ed85cf0c5a0c7c3a7816d054a042c10182bb249a))))) (q (q (q (ReplayFast.packedGroup 6 0x17c430d4e27885e376630a85e28b7316e42dd8dd89c4b12ec28b4dd18c1e0bb46e84e23886e12941ba847e9c430ad47004e1d8a4246ca6abc53f236601446ab4e1b84aa035413c4e1985ae0bf270bc04b010d384e75890c3073a4312708c6051c0122a645480629c1f43947ac820d21e9382e064920c8d37182c34d4e05842a3d0a701c6050c4d380632f86269bff170c39484449bfb13041fa4df7836e14fa6f9cf951f0a04947814ded8f6a48544224deb819a37a697782609bcb090c06382609bc71ed490a92e49bc3109c2234ddf8c02475a6eec6f70e5248326edc427019a37662238dd584c2374e37c875a9ba319643274dc3886e13b42564dbf9b7e370a6e5c5f51b9536fe6df8f97024e3cba6e7c7070df937368e687cc9b87370c81b4dcb8512187c34087be9a2b17ac68a4dc9899612726e2c43709551d1e3a387cc9b873e1c0948f229b7f048c0928f048cf719ec1c24dbd8096020a6ddc5b70b7a11926dcc7670efa13f21c5c403065a0e2c59f83ca9b6f015c0c886669b6b0f441eb8daf8966039a6d6c06d080a1cda6d5c22b2519369e2fb86469b4b460c25384570a16124a6d1cfbf074e3ee26d0c04300c91f1e3e387b29b3f0f741ed8f069b3733348b64d958a36147458a428da3da1272142c2850b760a326c6c49907891b9637186e49b1701340724d898aba075a6c3c65d0c7d36166f484189b0301440134d7f8c26178a6bdc251059609d26bcc48106dd35ce28384a69adf470c3904d6d85ba48ba6b5d1710c8935a626692fd09fa359e39887ce9acb197c31f4d61896e18fa073c437094d038e073801b01c5357e06481309abb05fc27e4d5b8bca356a1bac33d07210db61b6801f06e9356e32d863e9ab3012c1f68d57866e0dba6a9c5d10a7d352e26584fc9a8f1d542224d43886211726a0c2d5058534fe1b2845c9a77185423f4d398c2a0a7a69ac663047e16ba698c23f040534b616381b704f5349612182d7051134662ee853f2366014419c836e9a2b0b1c31f4d0f84a209da685c3650a81341e38491c31089340e26284a69a03198431f4cff8a4646ca67ec525004d33e631b85ac99ef198c2d64cf58996127a679c06900da32e4678c42723ee1da2677c663249533ae0bf850099cf33841304ce581b211723bac5250ee933862dd861e99bf103c2804cdd8862129266bc5e70c7d334e20f85ac999f04642534ccda62e0bf2665c0db04f1224e0678130825f05e40974803900616244494cc9848a0b12662c06900ce33060bd812e997f1c2465dc7b70c3d32e621384a0996f015c39d92890cee4a340078208996712cc2554caf85760ba2656c3d307ae0cdc8c74cab9a46018a654c05508c61d248ce80f0994f00c404e8c798752018a613c4bb02b52fe65fc8ea101263cd25fcc09b012a393a5b5c43709492d9e21b84af09c212920a5c14b0c7d15662aa85590bc52d2e25f863e852f11e407c838f051e0a5c1a0c341067e178a5a0c06b044e495259cc2cb04e52b7e25c83f2915322a410443178f120dba188c317062218fa56ac0770b1e01e247bc47901f123ae2e8862691d3094413948cf861e18fa42ac60d0cae139c32745a78b4e18fa2d5c5ab0c7d1f2625e863e8dc3064c10286e103551f1607080e7016a09ca3e1c32707091f06028836e8f731e241b947b1848a0afa3d7c3e100f11eb612f92150e3e0bea185c30b0c7d1ea619a836e8f4f00941b847a58c6e16d23d1c46301e11e8601081bc8f3f0cd41cb479d833206f23cdc68700c51e562f585e5056d0a4e39b82928f27052c03f4791866a0dca3c5c72505f91e2619d83390bc51e0e37d86f08f030874105819325660812370c6cf0dc11de639884fa8d1f025c3474777884e0d3422247758a46009a347c68f00ed0a8e23c839485370a6c2ea82a28edb019c6f0432f80ae0cba3b1c05716811d8611692c28523087c148475980d64c923a8c3ff25f51d3e26293568e9708849a9469384561a4a3a4c40525090f2603383c8801300248c4406380a6018a0e2c057038901ee033807a840b01ac102411180d2044208ac06902290e1e02c838680ef019c03b43c780da0f1a1c2c05907090e2e02c838a871301641c4411380d2044a0e4c0570391073602b81cc8397015c0e540f180aa03c21e2c06d078901e60338078879701b41e547478f721eb23a1c7b90ec11cfe3dc873e8dff1ee437f46bb8f8a1aea337c7b10cdd1d063d887908d9f1ec436747378f824a8a333c7c10ccd1c9e3e087428e4b1c9c392470f8e4e1c3a37cc7270df11b0639386c08d5b1c9c35647318f061e02396c7830ed91cae3c187628e531e0c3ac46bf8f061afa38dc7a70f351c663d3878a8e2b1e9c3a547038f4e1d0233cc7c90cf10cce3e483328de71f243c445918e361642371c71b0f491b7e38d87948dbb1c6c3bc46d98e361d4236ac71b0e611b463bb87a28d9b1ddc3c946c98f421dd2358c7a10d9119ae3e1866a8d5f1f0c39646a58f861b322e1c7af0b8519e63d485c28b231e742c843338e520cca00cc679003119be33780188cd719ac00c46678cce0062350c04b26c11a7e97493008d3718a438146978bca46c233ac04d235114fe2f3853e84ef17ac13b42798bd609e2328c6290ca11936314864c8c9718a4325464f8c52193a253c62b094d12a631584a8895718ac25544a58c56) (ReplayFast.packedGroup 6 0x4f2a9f2c2430bfe19e29f1c58d12d94cfe28e8595267d314e2c48c52a7c32ec42c489a499fb150c29f836919f931269f093e30b1a31229f1c58927c327849a6c58513c91cae398872b0e5217e49a653df9146162448853dd92a21624459534d884a13349a653db9136162446453d9954216244b753d78a32068c29f5211a42216ba9eacfa307363e6a9adc42526b6476a9e9c9710b122a8a9e6c95b0b12293a4a4c589137d22be4578585279922be4578948a7a322c42c68948a79f069c9c4d38922d94f362c688b0a79716244d653c98b0a22be2c488aea78f196c9db53c59baa46729e1c41f0a2d4f063ad86ad020d4efe9da93bd92da4eee2c68a98a7731d6c3568102a76f18241578626a76b16142c48968a767180c32553b192c216245394927924e162445353af8092021a9d6c5892757161c45253a9834e38de121825e86870d0c71b53a78b0e16244ec53a58cb616b29cfc1a704c930b62c4858712bd27ae11889ea93af4e7c616858d0b16275a616ca0d0b1e30b29d1c58f12354e8650b858f186d4e7e2c385850b12274a9cec96d0b1e298a9c8c24327214e6e206927ca73315ac7145397819e4d8e2dc9362a6af0b5c9ab5395868a14aa9c9c0cf0b724e1a9c8c1a304bd4e3e9b383d0a403090c6f4444ba402112a8fcc4cd23f14d969b28aa2a71b0cf41e8478b8f161f429c5d2a10a854e261219216a70f4d3c30f538581a6009a9c1cd6724494e060bc88f8a36b13f48da861a9b7333d42658db899cb12f41b38ce4997717bc65d537f85560a6a9bec0b301bd4dee1688d9aa6f3194c997537785ae366a8e9d1d305894aee95d8300a6eb008c00f80e49b0f17946c3532ba656187a919c0cd24654dce2c28c7ea6e3161463e536f8bf60b5c323536d8bea18729b5c6590c9549e628e85f124f1067e0cf87b0a6d30b5497991cf0f614d9e1a2833723654d9616b8a28a6c7187c9b0c7b526bb48543aa9328a6b7374c2235359a42e18829abc6f523b54d56058847ea6a318142af534fa4d21ed29a6c44508ca0e6427d534b8876178a8e8c42723a232e2948d291089547468e88444a69310ec07a8d3aa68f16145e45345819248ca9a1c5c50c7d35962f28d64a68333240cf92e4a67f0e042a8533d8a3a16542c1533b86a246b299cccbb0e4149ee93d916ca66f0da41fc4cbf8bde32fa99ac0cf26614cce8ea812ca6634a44226532f8c06193a3b6c40d0ed94cb616e92e1263a191a994d201088d35b62fd8d6c9b57015c6d54caf844e32ba97dc40f25f54a8e01a92a29db70e8c76d4e278bd2389a3d7c0990f5d1d6611387588ea3028c3a8474f81d21d3a3a5c0a10e951d2602c8748a64f0b5c8f84d2d856234b21e4c09307914c96315811f00460f5c0b38090a60b19649824e2b8caa38aa98dc3d307a210c419b845ca623210c987c06900d63322986c47526bd19fe33f916ea613062c71253078c0a3882982c2ed1f2d4c0e2ef8564a60313b407352ff8cae193a651c5fd0be617e465152fb8742451a97bc1910456071297ac4af25df10c425352e98bc61e24973c529004d48f62f7923d0c890d5e01e83a50a6a0d5a971c19703ad4b6e025807ea5b3007c1c752d78ad649e2968c4c102b54b3624c8e78a5971a4436781aaa593144c961c5e90bca124a960c4bd08b94afe2e585c508fd4af621384449a8f109c6a346838d0619128a7c39d229d4a1e2139286a5771cc439152a5892212fc9525147a28e0e9c1d4915aa56f079429f4e0d87523832288c50b0a214ad630a82a4a56746cc958c5dd08b94abe2498491255312f4952c42f08b91446288863e9db70e7c76d52a3842a01ea94ec6610a2d451e8a283ab228d4a6e3aa8448862b0c54467529983220712949c1fd22d14a463ad86f904c94a3e72f8fbb07423efa945c5e10baa11fa943c67f08894a160b08090a507065419747c7844a4a72352c7c725e5137e35286e88117022c198410b8216137a940cdbb0aa149fe9778844a4f71ed490a91daa4f3186c33c87b2a4e319fc30d4edb87363b6a937c5210a7d47262f591c8a4d34854132456786ca124a2b1c5670ba2158a933d01101fe41d2878c39d2229438e2d581f4a077438c10690f09e4f3c9c81d81271e653c9e09481231e4d499633f91aca4c7195431f52618caa335a92fc5c10b76119269fc42f097a34fa92bc5ef0c89495616a921a9d030cb41e242d385a60afa6f6cded0c4139067208e571c7e049472a4e419c82390c0938e809c8304a40918e40a4a7491c76152518dea2112925ce6b073e398a8f2d1e5089949261d38fce81d703ac929524787420e9c8894e018c120ab4700524587420e7c77952418c0e388291fc0cd08991eb612187ac9feb0b3c1524e7381f639ca7bacff501fe04047ba4ff59f2a03f47fa522f839a493c07850199cf603ec7334fc19d92406407e8fc0a41f35ac3bd51f78c0a480a3bcc7790f9d47b639287d0a3af485413051cd81fe04047be51c9859645ea8d8c4b50c7d46a629085648d2f180c34b51a5884a46748e491bea33b03349065193a3d20bf28c6c3ed23170cdc1e751898156049c0884f978c1e193279ac49902293cbe05780f09c7b01549754e39887238de1a285e29c6705fc718cccd0c4138b61a283d09247061c71248c5918a031c0668922918b23140648a6e9c57168c305864a9c53)) (q (ReplayFast.packedGroup 6 0x1ecc8b887b5242a53f416a92e52436259c2658964a9fb266c2c3898ea9f7082c3d8534b8b1e16245d450dd8c224d2a850c63702b5381686e8e05214153e631b85ae864318ac19054f785ae0b544b94321a99e3762045c3c30122022c1904aa5945a4e2455254b185a228aa877c11b2961376621b8dd8a15343bc7a882152151527e02891b2a59f4b3c10683308f5f00dc3d74c5998b2527c63754f582ae056ca7a80b302ce013c0488337004d15061ea8523066e1502a6dc4f91f911dde90a87550eee4b94a6d8a7714be0d34533477796b62dc45a3877716a953d6012816729e7017404846f58dea097aa78c4271bfd53be38387ab092e0b02a76c41f010553ae07b82a0a9d317ec6924b8d971a0b4459154e785aa0bf2a5ecac509962b1a5e3d4bd178d539625a843f02360f4425554bf87a252d23c1ce370f063492a19c4210b690a3630f87b322e230e4a5f94330519538e606858717d52b3e30994cf0bc52ae655c8acea9c30b5455354df8bde187c34187b3098a45c4a6994bea9bb02ac5a054db94ee4af454554d9886252d2a6bd15d248a4592a6ac6152695034629f85df0a46149413c80d1004d09561298255004d2cde1658363166d533e12b94cea5bf012c96f54d3886e52d2a68c4e92539533e12c8026a99b16942d851758bde45d2341c5ef0d052cde06d8e1a959f2cdc16e8acea997104c28052dda5ba0a72a64c09102c2059c0aa54c785aa192498e82c29c37386c13c8253004d531608b8150a987185421d82590bc5530621484d3241150ce323864505ba50caa5fc647297e1912680c4bb1a014ad60b784f502da4ad2a5fd36f05aa2ac42658aaea97b2e7c5d6834d17654a1e16a82d715592f1e5f18bdd173e2ecc5e39287244152ee16a82bea9733afc7db810120e52ca659482dd15812ae616b82d5157152de07b8d3a851b2b0c1468ac49b0f12ec6c340b5816a02dc2f151f9819a47e2a5ac4b5094952ce12282431561479e5928b2d164e479c5945433a8662cbaa2dcde325e5290ea2d8d5b096a0f3a520ca49147e291c5208a430996479aa58c43f094d52be27480f708fd52b652384d3148931b62f88c6c943f287c16e8a2ca95710f41e854a9995a4652a53c6110ac152965c980ef1579528e56680ef17754ff6130826504864ff2a50c1f51b4207ba7fac5f91fe9527e1df8c1ea37b134c8de549da88a186aa4dc2b119dd526616b82faa37b10a48de549386a6524aa4bc4e71c55525616b878b8f164dba146c5f909a610a41468644a9270d445f54a618b162982a48c571147d523e30885e325cf149c97354598a5251627fac75d22e210a426984670c9203a47fa548d86be1172955c5f901de4c9c9558466a5e3198c9784cbba5fa32ec3e6548b835e06d401354898b122f52a43ca0f0b123272a42c16f1c551c9e393868ca90716342c28a16a7ef17d49fb54818b1a16144fd534d8b1a4d32a31d4630de1170e30082430b854b463c182608d931a7436484d880fb01f4968547f8486033413053efa7de327aa3ec04d0f4151ee06d8274a41f483c27e5479a64e478471b5433899650caa3bd1ef1adf35bc1305475a42a1aa2a39c01d00420392a38c34307ad1106012844080331b7400c546f85661a5aa13c429098e509c9914dd5819a3752a36c0cd266151ae1218ddaa8d303349f55175a2ea187a05dc0bb01f15096a129166a8cf10e42f149dd8b122772a32c95d0b12296aa31c7650939518606b81bb04f1517e3138607091547968f284faa3cf0d3420991e7257946fe21484c7237d517625a8d5aa78b03349e2545b8982356aa2cc1d10ac9515e262864ea8ab05fc1805451a8a2514e2c7858713095146572944f8b1225e28dbd1b70c3d305e60b858f0b0e279260bcc170b12272a616cc2d273951360418158a86b0074012836ea85f01140f84d479a8e50ba6bfc5e70a4235faa17d4350b0e16244e74dc9884e3722a0ed42f2839512e0dc8542a66f130403e9336a893130400f807d06d250f29fad3f51905511e12185f5050d500ea018c50a34b13348d254458bde17d42f88b1ca8872a8453283bf15115106a208a8b098e2a02a20c4cd099629e2a1fc2cf0c9d50f61eb83f6a8770d94a1cc33707a130e661c85870b12276a61cca190b1e30e29d3c1db0c4d4e869d393a08ef313343bc9256a86f184c0e985210ac150d64fd858f1845481621185c1240950ce2668bb4a863134c92b542f8b12161c4e8542d871e1592902d20508b950ae1a291b2a853133491254278ed21d0c8df54258e861da29d9c65327655086632858d13e54f463da921527a250842c694239bca2612a10cde51629507e0bc812ca83b30a42c78a04a83716344d854198a4a46caa0bc2d725f94d5e063817726ad505620984faa3eb05fc8fa54138a4a06c429f534f8c3e068c9a754118c22178aa07c2490cdd4d662dd9358a81b0bf48f691f0a81708c49955409896210c4a03c051009a1172a02c2b5047e07ba33ec67d0c39500e2c489e6a8034d9c1ea45b38b2608c42d953ffa36e4bca3d6c2d70f594ff60d38984a7f701441b953f98b2a17dc32253f784861eac90953f58b1227f29f9c0cd26c54fc64c480ef13ed4fbe2c48a10a7db164c2d853eb9baa1132366c6cd0e754fa626686448aa30e042b78550a7cf0e042a8c61f0f761c642a853cb8b0a) (q (ReplayFast.packedGroup 6 0x513612194c4a7fb09141604465884a1192997c0cf08994c2607d82fca54703f407d8ea4a4c3091433c520b896218fa8dcc24b05a20a1a877d50f0bbe0a9234cc1910d324bda843c2c729353dd61659460906718a493047658cca4c2233fc0972545182e2578f74893712d487740eb80aa03aa1ddc41f07a10066305945321322c1c8438b1f0cae006457884b70902145c57e84c515b20eec3b4842909360ed44c2858d162a46e4a2843bb8be61edca84861a80332adc305945321322c1c32b864109ee20d441984270cfe2bf442a84e7059e145c71284b911c22b94064810d15b2111c1a687530eb647443b292b90d820edc1dd849d058204c426e824f049a01cc00c50998cae12bca26467fa10e2c7c2f98ab70cae18a433f8acd29fa4d146ea88e1145217ac905467f884a195c314867f088e46740648a2911c217ac16384bb0c7d19fe843867f163d421e32b9087159a4264177932ea133421c566945315b2121c578848515fa1094a6a875f213137568ce82451ba942662629209260e2c6a843c65728a6182c9fe848515fa121c578842515b2514c30584af097612e428194cd160e238457283d30eb603240bb834d0d8204b4099909909323e748439515809e46ac0705099a1320f7484a55118a4e0e3aa7ec4b709762bc447091d582ee4752a29d45329f954361228ab6aa1716a432855098ade2c6ca42d4850d3553f620f8ae4a9db033c42254df809e0dbaa6ac60b0cae1d543b394cd0a2e13142718b07257a126c1a4834d076a0fcc57254cd897211141a68ae4a7fb13ac28b4df7a38a2112305c5070c16058497f4d958192111a305c5ed0c1a182c58d8603163e533457e85d10cae4ff451485070ca22b642c985511bee36529fec603163e17b430f87b5242a17449fe80c7030e23829fec26527fa068c29f8b14a99b180c58f94cd159a182c58d8173059e5352666cccd0c395356666922115b1534632b86290c7d53363018b1f031623842f6850d0cae18a468a8ab71452532612294c5818e37a2a5ec6570c5235828eac4270192111c8ea921ea89b138c28b4d6f9ade539aa00c5a50b594c862908df6a3cf132c8f8493b8096013c0a842798bce479c1659187036e14fc2eb85df1a0224ec13c51e78232479ca00836526415006330841f0b5a38742d25321823213048f3841f091e061ca6851e782320da4260941309260d94a844d7f853e076c1524d47a99e535267cc36523650da61b4944a97c7184c0e9942c8f63148c1b191b2853707f43d8428d8a8614fc291836e8233504c08c829b154a33e470e8363051a19842da94ed08b6144c0a88117004d0a3608c8cf91c3a0d8c552941317c633e48f3938f0b26387408c845b08a20a6c90d8363154a504c6a38521097e179ca26810902ce024401380bd0bc635fc2f68611051a4e828f3c29b23cd33e614d8cf90cc229042d78593274230e48ba94c9297d39c608080fb1ce1351e31b943299f30a6ca664aa586d6512a520c5a51a690a6e520926f03ca079c70e8dbd0232116c14d81871a8d0a6e248823f1482387408c845b24de07940ec81e70362068c6de836b06c6148430894a717c615942c9940108f2351c0b0829b274230e4341917529be52f416e8aa49483290467c85250362073c12b81a099f32904990811908b629049908cf91b7a04641b58363004e061ca6254bfa696542a990c543236607640f2950c99f3290408c836306d653f499080d3299e33e401354ad83be0a9214dc29b03b214fca0cc5df0ba20a7a990c36b097e4c8267cc5250362073c0d04a41823212fc52081b903625424520853b02320d8c0f381e505b6179ca0c8d010372068c11f823108b6020c16d84811a8e185c0b984510a26141c2f18cf9297e09042c98c39274247fc34187b50f7e4854392825f060252b2a0cca41036206e408c84bf283254268d985dd0a464e1422e5419948206e4a0c8118a9fb16942108cf8a83312fc22d80830b4a5442990c08326425132520c23f0232150c29f836b0a4a075c15b877780ca07ca08cc5e702325064a258e1d0a8646cc29187771481532616a8d57a9fe53f2520c5d71aae068c520866123bd355e16486631a0250ca3bbc1192366175c2f38d192832512c70e85430346148c118823f1482340404181e503ce17443bb80e50162123c6ab85a519f1355e1c8850508fd1dde25d8d47027205cc2478f750eee30e49d091ff0f7e1c94180934b2a11351e0a881651ce529065f18a40984f0b240c58c26978f48541328c2c8233124c6de8d57097646ac68c94e5178e046409c938f09552f1e1a49514823304640a847779a8e1ddc38f8301178d355e33084bb2356179c31f85d729ca355ca6455178c22123aa8acc391a8f4e848ff87b51a8e305aa89d26f0a42074ca8781b90f5154462108cf92642056290dc6632865290661c93a123fe290490d87b529fe48549728c2caa1f184c2b24b3786d62cdaa86c5df0ba24b72a66c4212999539602780e497c753940134b8d971a2f8aa33c16102a1479e21085b0948329048ff87b5242a4b945978b2d0996479a651c61528cd31b66518c6c9eeb13840734e739eea3a647398e5eaa1726c4967c58713450f0e1e192cf05f154264d289a1069a268aa83c3d30121541654f856f14bd540e1b283f8aa03082c17d54ff8b1e16245a8521ba3fe) (ReplayFast.packedGroup 6 0x49c81e40ab806a0854965867e800b116c00240a783061ac43764033816a037a002c0050d1208ec07d83cb014e14140b682f509ee39ec019809503061b1492d92a700f20f641ee8e792316125425191891cd9029e2288005012a1a2411d84f705ea03ec1e5848702e612040338665096e17a428b935f014e39f418c8e771ce6016420481830d8a1b0c92d8737015639b40b38e750442233c73840ab9cfa04240558da52599029e240866502e612dc28b935f08a2001404a8689047600cc27b82f50796121c03381651b4a029c0c186c50d86496c95380ab021e01e403b81fb054e01640fc8736854f3b9424c8ee083f70edc77584091dc107e60fd8ebb09323ae2053c0950d1212040b28005079600cc0378c270476019c17a84f71d223a2c7428e8d00b20cb40c186c70d8a1b0c9538dad00ee029c33781f91d05029e0b280a7018603e40b58dd1054e3a1c45c82df11990f2e08080058d12120411d84b7000a0f2c26e866502e6145c986816d1f05137625b8689047612040b980050cca0f2c28b8e67261a492a1e5c66502e6145c0378c2705ea241c1e5816d1ca6549c07782ab11a50f2e04a84f700561372002c0950d1208ec0378c27000a0f2c01582f509ee13760c1879b0d8d0f2e28284811cd2121c228935f120e398c2318e5302ca395497a8da51ee62422002c40f012a1a240378c27090208ec17a834909ee00140b284870a0a0f2c0c186e10d8e1b0c7298e6925121dc4204846309ba24c426c85ef092a187c8c187bb1cca1c0c3a4856f07651b861e583a302ca54da1e5c16526be54e2002c48126be0254344823b05ea13dc0c186c5254e001456a8e62800b0bd404a823b09ee1a2424086e103061b14953874524b62f9428292f51cd2460c2048e65065a12641e58111000a162403b4be585ea025411d84f717c93dce24c8e6497cb060c36292a715ab00ac56a46e1a6be54c211dcbe50dc2116c240935f0476049409481671ee534c61f3943897cb116c344823b024a04a40b38e54846f083410e8236847705cc69886890242049417184b70bd20c545f284810d121b8422d935f2a66059409482f52a6a08eca9cce631ef303fc7bc423b812a019c02c95391cd2397420482210e6e1b9c72d820d047554e61d1953781fe3e02a9ace611f8a0e8c7e65533824a04a4a98ce551ee73e2c1d18f8e97cb14147b942e3a64a0b8a59dc22b0e6d1b8622d8f7302521a2433284b709020c1c2438d15083e04a45f28f852a622cec3708a52aa6301d44c686e112b92f965f2807513753e164e3807517d53e0e07f91cd07423de27b9c689025205cc33284b708b60c1c28b930d0bd218fc0b48129024a0254037806702e63e2c7c68e551f0a3dcc1fe802b061e0c0c7c18dbf04421bbaa1fc01b287d3dce7c58f8d07423952160c24b058139c67b98e711cb9549e0b98e729e3f01ac0348f1ea9b314ec4e8543f80460dc236ac0250046096c3c446958daa1a5249fc93f02fe23ea9cdc9151216132c48452d182be055294dc04101c947ae07c8cb7803601921cbc33d072d004665b83870022005c19751d7843a4e6a4a2c94517a205e4480494582fe05dc4a24401881a100427d4ddb80aa015c1454d25895e138c25349db816203e24e9c0cd23ad119e972898e8233549c4af846713b226dc2b889d30ade2754a428119114a276c2f794c9131d274602881bc88cf119c4e6848513a24a6ca93895f055e0ad44bc89a3048634944ed82d728ee033424189ca9a4b549c4af929b056a268c15789790486119c4e686070ca6121424189d11396376c06689cf28ee13b4a1f4467a536549c4af91eb139610941578979019a03bc12186011a4a09844ed86f10c06194c37d875d0512546c23351eba3d6121c4e84d2584860ad44d180ef25a234928f5d29b29b227548f582af12f147ae07786012a4e257c121929b056a268ca9889db0d360b3c8f591eeaa630b5ca8454d9a53618944db84f72a4e257c2fe856d0702274c15782b512f2268c12180ef02fe54bc29f85192a4e257ca19938f04620c0438f8721242a1eac3a18261085211ac06389cf098a5364452552f83ca50ca94dd52712be1a5c4ed865b0c4e18243038979139a090c94d89cb090e2744077950905ba263a94dc65b0c4e181c4e6860513aa18244bc85ed0ba2549c4af8425136e03bc066856d0702274c23491b30ebe0d2494d5527aa4e276432d952713b254b44e982b30c4e18144ea856d136d54b615981b72a5a09cc31b88eb91d614faa96c5df0a7d54ae064844caa4f54aca9389d4aa574c844eb55298a4e0e342b255278ade26daa92c0db1af5548e2ee8e2d09551d1e3a38648a8bb18aca2e55218eb61d54392877d29f94f069e0844caa3f135c34e5265834641c629f85211481373693291fe8f0717ec3c14d638a9e152488d414d8bf637348f8414b829a052a377c0531ac51066052823908321b64377430d88060cb41c240ab81560442182c30d060a18fa7b9c10101fe3dca837d07120de118c7f952ef89624bbaa8ec65916970b242f48b4a9bbb3774422551b859e515aa8cc4c509f94c2e985916ea4ff195432746e18be649fa2bec5931a6914be2be82130a5e1b82a84c5f91b9a4bf2a66d4cd054953f618094d593d61402a66c2cf2455526e38393fca8c318642464cf7881e33daa29c0cf23b5)))) (q (q (ReplayFast.packedGroup 6 0x3ae3668e3e811b0a0497b4013800638fc45480031c7e1a240178efd000638fc11c8ef901423c440758efe80234bdc77d40039e22004404e8f01000616a47894011811a00bc77e80131e12152c1d18011039b08ac3534013805e3bf40468cdb19b20734785806d0cee3c146d592c500263bd423c838f00460a5c781401384560a043b181c50a8a004c38b8394839b00bc77e83750a8a073478380310752018c342925d09bd07361f3938c811b0a8c7878409080a3c24785833d011a0ea478383e707761082046c08d05463c3c2048f09039a1a142028f0b067a018c01480311e0e19a41f38d790841073692e802f1dfa07342a284df8f8e3bfa0e6c1cd1e1e0a8e0b6816309bd073620283751e1500be0e68ef9047205740b181611c7e3bdc7878f05000601a47898f0303be076c7888f011df60274110802f05461bbc20484051e123c2c2ae837485470ea41d18f071e1215748c241cd839a03fc001809b1dea3c4c781816b02ca05b40ed81df1e0a3bdc7878f111df63c041108069005e0a8c78483a308121bba151c55d0545102e1f38420880f3be411c8e3e8007101c0018f10839712dc22e400388163bf4116854900063bd407f8ef902c605847878f050c860a040e586db0dc61682001c22d02be3be404d922f0005102e029805b0f461ce433b8ef51e0a05940af8ef71df201a404d87371e061b9c39d4407881610342038f091e1e3a34785522f87460ea478485691e0d1e8e3d181611df203fc0e6c1cd1c7d1e8e0e68e3f0f4601a477b815d01fe3be23d1ce3f1e0a08bc07f8f031df2077c0ed81631e023c4477d8f0f013a00bc20686431c7a1bbc36883a3075216847848f070a8a461239dc1df26a63c0239cce3f045e1a9e782867782c205ac26fcef9070f03fc77a4239832a07360f18f02832b3bf40ca81cd1e1106560ca815f1de9065677e8f110a961a24783839b064e058c7878409070e1cec33b87392336065414081611e0906560e480130f4503ae0ca82251e0e3bec075803d041608e426f81aa839b0584782815f0456057477a8ef705020734353867725324b2a0e6cf2f08be003e96c8064801b0154140800d251a49cc962801303990036006800f245d4b3614081cd249e3cba6a7c3ff1a9d4b2e4548efaa577088439b4d8180d6089c94647898f123602941c39f1e2147562a58f109d7700bc372c09f00c508a611483868d9b07ac78145758a96082211cc20b047108a63668574840b08a410286e50b3d24960359282800715240018924915307a478140038006003c4544c219a0e4ff2053c2f7014d2e9648c8c2118262e948ea8b4c9be710bc75d41fb83f637ca958cbaf05aa2d5a933c9b524ce163493a479b8f362e1c1688b1ca4eb2c645ec82d11705499e2c69257a4ae2b2416e8b30a4af0b5c16a8ab2a1b71e6c16b90da936b3ffc4ba898b05ba26d27ffd4f713120b444cf4b8da5c607da55ccab917193c6e8b68b18965f2b1c16e8b2e9e2f3c5c108820b1e353c5e78b820d1ffd229e92b88a7019a226a92bc0c701922582667c4b5199d492e32a8e74a417499c7604d9f9b3e3f4a1edc3db1fc20f7c78643db87c20f6c785478181421e028e7c479239703f469b4925845a001a287c50f0841231e49280cd118d46261d18ea6a2c7033406488cc95630b5416b8ab0a2af0b5ca704b5b95e62d6c1688bb2977f2d9457f82d1177d451e0bf92bb09f9345668a82c901c5436e16a8ab49dbf0e841cc8edea1b300740128372a0773bbc1d191589f4f10bca084f5383a607d26cac4271b293cd68b691cf22d13c9e30c84929d6b12045f146b18d624c9a754c211041a3e9a691c02b1a46024a753c02b0aee024c36fc6df0d150a6e95c829a9c9341cc07f900e9c8f03f47db4d6f848a35ba722c3a3228d32a628885b48e8b40ec7a942a79e4e0a9a1e2ce47078a39141058e48878b08341088ea8871714843028565274e49ba196c5d5260503ae77d85351e0d01ce22d837280e302bc196840308c61264654874907161cd492d87451e6a04441e281ff040201c403980ea9c8f391c75382151d69435e012802304b540e625e83652562342a73ec43d1cf9031612480c504c13e0e6688f831c5d40d62f285e9091d3e2e31985b49f070e8470f4f7389322a22798c5f524ea38da796c191199b087c10449298bea3332465c929019a232a792c2d702993c8630982a49d770e4423f4e91848a07f416242b185624bc2746c4750cd13a1e05a80269d0703046f64e7d996639ee0b484a48f4f00743d34d479a8e009a73ac60d09e6193a736c9af17b607f45994e558bce052a6d6c0531b5928e64b58a3903fa2a726d6c05500b239da6d2c5e90c56482a5f2c4cb24ad00fe01f8082809301240414adfa9e60cdc04848b9a35a10948e5423b85ba092c15f41fb917207ec11d4ad5842a025c8d049098dd608e2483c4bf08b923a615488e8919f107c56f48b9825208ea3cdcbdd16660b7456540938126018a3b8c0a30ce11bb615581d303dd1b8632c86c785de193a362c6ff0e861b0e14485c108d11ac68f68e1889bb137486c91550a9e458a26ec4dd21ae151c86d44dd8a9615248ab44a38946049c0918f3089473c940949038854f0a9c78443cb9f1204947cc42a79f3604947c5423b9e5a048c79041fb824e40d20fccfa31e2204947c741838252) (ReplayFast.packedGroup 6 0x3247ed92491cc53c1e20f84b90cc2233c1fa804b00fe4a140a54f0594524d9407786c50e420bf2189cd6b1dfe198420f8a731c563c0455084850b6a29fc0af816112464f1c30286271192038c5148313019203bc52793651eed3c0ea898e1c94c73c046b58a631e0a0b24a6885c50dc1298e6b58f0314c6296c7158a9d0ade17c425b84af14e62a1c1a6927125793c166b58f0314b638ac54e856f1192298c6b58e2b153a296c177885514fe0e544b68085070201d47b44f0383123bfa372c5e90dc90ae6464862b057228ec0868a869e032a8c6b586611e0229cc9ce841f1dfe248c2408189119229fc51d8a4f02ee45bc98b94e69e032a8c2f78d6b1e023c0c5318eff02e606245278a3b2672539a781c34d14b53c0655185ef1e0229fc781818702ba23243059345150d3c0e55185ef0c3235ac77f8a630b162a6413c88c90c3e1ed43aa952a9e0337345514eff8cc212e49e14d6b8a0a19842d68d6b154213142c984eb0d062a8a77ec3651c3935ae24284c50cc229fc282848714e6296c77e94850b5a2a8c2c98d6b0ea64cec8d68a99069238726b5c5f91ad53bf628286611df713aca0040a78142029a77cc0cf02593bde1b6837300964652724ce491d7d3bd62c2941a999f13bc6674e8d88b631fa71fc513084101ce027807298e731cc78b8f188683435c1a04de38c5646c26e2c0ef05151e8e07787a29b57013c22d91ab01c9363612282629af3418c80280ff1d6135862c289c49a9f47a4143469592fa4f1c4fa4355806e0d5434a8078820b015402981049a07378c8ff4cdb94fe293c51d82d525f9029e053874a91e7031c06688f299b311ec29591c1003a037a208c411099e4ffa665c2ef24951bce2fe875d0de64a02640c7cb0e0e1d9c9114c7f809e4dd41b94c7380de3c5c7fe8215200d316e037820d1c092ff61a0838e97c7007401080e094e30084012943519fa0dca3dcc04f0f7109be1378d8a918f231c06480c714e12dc602587b8960b0b4416e8b9e958710146c64a8ba366148ca1e49299cf63712492cf3907be422a454c04701011e8e063810328ea476a3b1c34107251d4625e8c388e9b10fc21e91808e7717ac12a94f30bc51ce69438ac28e67132c90743d589ca333a1a2c34507a91c5e25e8d5a8ddf19848bc46e58cc2358236dc2d102ee24a236cc42f08662f8a366ce3723c24dba14dc367258106c614d81b10be231cc34d85f503622c04178829a8d4f05dc71841b1853606c42f6865709d6192a14dc1b10bde1a9c545829b18fe2ff42b89359034e27fa2ddc6ab0f79137e293838d0abd0a6e2f785f5161617c4a1b8c80836317cc2f885f50bde16ec2f684df18b62c2c64086a715163214366926f1c3a068c02881d3036254a44ff8027299e03d412f8d7f0de20b3c14d8b708d9b17bc9b946a78bea17bc58582a90bde17c464085f5161617b4349c25103a64b72345c3f907ea19de19b83d68b4307f487244df8be617c42fa85a3160a31cc62a82f110a911ee011801f01bd105e20b8921018e29aa20bc0c9019a23020e2c1c51e9e3cf41058f48880f405c7df80fd1d8d0ff6033821d041a49f2112c22512490fee90e844c87d30b2c6654389a5c20b740848d0324550e1e0fe823a865f009c8b5835f120d0a8e03f83f68473038c73941cd85920c7a0e2c1c521be084485341c5842a083485140a38c6a428204fc16728cd023e1f48083003e0f42017c47308f60672009c3e9010900461f68dbc801f00c41d386e4801b0a040e2400787ae0f4425984a68007003471f800700063c3403280451e0e0e94788400d800e000c78683ab1e21001e0018f0d000e0fec78583ff1e1e00447468f08800f001c71f80111e12000c78680a31df2003c782816f1e1e13e404f8013001a00bc77e8da100ca3bec00f804503220e3c783832f07120a8a007c0031e1a027c00980071c7e0044784808f1dea11e4007408f805e3bf40018f0d013e00341158732801b000c786809f00223c240178efd00da01a40478f0b1dee0cf40b281671dea3c14006845f071d001e0518ef9000e01a477b8165070d001e0018f0d013e004c0178efd039a001a0cac68b0db21d42051c0031e1a027c009802f1dfa06540ae81611c7e3bdc78280690456001a04fc09f0146101a009c545002608e471f438980223c2419e802f1dfa08ac782816702de36d2151c0031e1a00bc77e805707b6105c3a68737044a3bfa11cc0111e1203ae1c8801f00c9004e2a280111e1203ac1c88375066a3c2c783806d002503ae01781cd1df9004e01886ee8023000c78680131dea057c77c80a302ca3bdc034802f1dfa015c0b58f05045605b478780111c7e0e846a74011805e3bf402b80031e1a004c77a815f1df2028c1fe81651dee01a40b58f0504564a3496292890022019413e804523d63c1c22f83990f85004e0018f0d07fa00bc77e805700263be405180eb08c63c3c0b781691e0a3bdc115828100d24a3496280ff1c7e00460178efd1b420042075c0031e1a004c77c80a307fa00bc77e805704723c140b38ef700d20a8c075928d25124a0c1c440eb805e3bf410f8f0100263be407f80ea854700bc8ea8efc8473000c78680131df20ff4051802f1dfa08ac8ea800c8027000c78683fd005e3bf40ca815d02c6058471f8ef71e1e3c1404f84630d25000e0098f010006)) (q (ReplayFast.packedGroup 6 0x45e6a8d84fc9b9703ec6e5516385fa4c5c979492ba2c624ac0638a76a14f177c2ee90a381ea02fa5cacb950ae22f02850c58501e541ce0868df7819e37da803c10d28c621126cbcd971e333c6448082dd11a13ff648a85711295339e17e871f0e4248543db8ce694eb48746f048cb919603240638a74943b0b5c16a8a1c9f4f52c451e4f3d817e4b9a78fc2d105813c6616a82d111c53c5e16a91ee9e2705eca734ef99f464a8c7fd4c978b0a2d42647cc8f19264fe464b4cbf997e36926fbcdf71df12f369a38bcc9e231bdc787c6ab0e62041c1d585009e1b078c1524f0b9f6e41cc07d900e9e1310dc4944f078456089c85e4f05843e064456a800c9dbf07545e6817712813aee09194e684c7374c1314e8185aa48aa23bc4771c45138630584e11cfb057428b447788ee05940734dd9a4ae49d26d2c2d527f935ae05e811e9acf0b7497e4d5d85ba47c26acd371190533762fa85ef15fd31d6638858518e9336e0bf88c8801b08ac0064c6d8bf24fa25c6c39f1dbd2a8e2f48fa695430f3473e4237812e08da54ec4031d012a661d58eba85ff172417f44df8c22137a548c4bd2919066e0cd94d8812700ac0494a8b8c2254a2514c61914512a1e2588cdc94ff019c78f40d185960342539c5f30aa1296e31894f4949f17e48de4a3b8c563762514c5ef18d927ae30a94ae92db2e340fa4765809a47f22bac21f0ae90fb6025833707da0dc21dcc64307711bce929911885ff17442ef85d70ec50a4e06c80d325cd07560bc817f11f903ce4b686550de603cc55082931522075452782ff14fe17cc8b787bd0e62535499542ff81e62a841498a9112da1bcc17f84c509fa1dfc3db861f0be21d9217fc293152225b430681d5149e03cc55086550de638ac3278a9d059e17c430f87bd0f7e1cc4392850113d60bfa4b6c1d5149e03cc5508aa30de628ec464d4e7262e47fa379c1d5149e0a4c0bf8a9081e7196c07945558efa33aa079c0f318590ae6168882083330b546b440f3a77a0ae451d85e505262a440ea8a4f02fe13eca9085550c0e03cc55182d505fa1c8c3988d5d0a021314265840f150e4cdc3158437296a126c9b38027033233f2079c4fb14e61304a428733150e512495e8349098220cc8d985dd0bbe1bcc5458775028203cc05f47338c0e13b49bc816b1c451bce260814f027e4c0454545558526122a27dc3650f6246cc2ee8525120e33949c242b9a7c62a640ea8a4f05262a44464817b2a4213ec30382b914fd13ee31384fb14fe4f1c1b49413145203bc52d8a7f052607540c68a4f152223240bd848b097a0d943d8916b08ba38741c991a3153a0e047fb44fb852607540c68a4f152223240bd848314b629cc07180c91f4611341d483491cae07a42a142b983aa293c1498a910c0618245518a29099a505c6b391fa83ab07545508cdb0de62a8c15c8a290bf634d42c98293152225b446484cd27064fa20eac29315221bcc551896d1192075453f84cd09f507564b688c90de60a4c5488aa303aa0ae451485fb1a6a164c0bc8733150e30b425986f315460ae451485fb1a6a164c0738a3b02124cb215ccc2d1c022a8415c8a8705262a4469a85930de62a8c5f287cf0e62132c91642b98de62a8c9f18a991c022a840ea8d350b260a4c548896d057212cc2aa8a7f24521de22aac4370c2a179c07384a502ca4d9c69d8e230aaa38749378051159d1bce69a9485153a332c53f85fd0b26296c1c09235154215bc9f392210b7a1ecc3ae86f308d213146e880ef1451336e9208a7e92db198c1498a910592336c262896d14fe13342638aa3150e38ac6e884b5153a28a44198a990a3617fca2e8da5154229cc51d842504964b5a66dcd5914fe25b666d896d059235ac9dd4f018b464c126b5c6191e0a09e26acc2c91ab20b3c6b58aa11e023c164b68c2d0b1a13044198a989e0348ac5514d6b852628ec5488e21278e180c5148aa314c703bc5314d598592198c0c292f899b7490455048b98c0a49bc0ed91a88ecb521454e41d5898a2a8c2f781d48e5718a493141d5852622e422f84f50c562a445518a5b0e562a840ea8c2d0966356c1648a3b119248943bd917125fa38043b2472b85262a4422f8aa322de1ecc3de91710e621cac9128a731192336c67bc2c90cc63692531c2dd049654220eac2931522293c0bf81d51ad113ee1498a9122de1a0c3de85930e6247ec27d8cf7149d22e653f88b90cc62a8c1498a9124822a848ff86830f7a164c39891dd09f522e61498a911546293c0bf88b914c62a8245cc17f281622e2531caa3278e28a49b2940c917305fc8ff86830f7a164c39885b1081e13fa0eac2d5147506860ea81a09043092c6ef481f8bf20b5498f91ed0c911d9616e8a28862712e4a68430583a64dfa16fc16110a90a4e6168d6b052638ac18984871e022a82149c29315423c046b58eff030e0a4c5508a63119219846b58a9d14b6293c91087bf0e4a15bc77f817305fa0b3c327860f14521b6c51d42939ad63bfc149816126f10a4e20f8d6b0cc2296c25c8eff02e62a742428a7f090e179416f8a4f0eca2a8c1c085fd07b213dc78383b50cd235641fc83490d1219b41498d5a85bf0e042fe93c71e090a4e51d8a73103e208446480e3059a0324001830511723f6c7e2809909ae0b7c1494d59876a29cc52d8d59249a49ac336814b1192) (q (ReplayFast.packedGroup 6 0x16ec2c9890b22ea0b549f98481256215c459e490b89024fcc5f845598b76097430981d30ab2529c90785630bba14a46aa91ff0f7e1c947938479054a0b3c17e82fb046247bc0bb8e870ae235dc4854e87846214a42ee893d1aef12fc149845d13a21a6a23ec4c508fa53326aad2d70b764fcc5f8817f03a615642b194a70bba483c309875108f20a941678ce70182031c22e8ffd02c2059c49d8b788d371a240f845598b76074c2c9855922ea0b3c34d8d2981ee3c8234dc5bb0bde074c54586190bc20904a678de90182124c14d89d68ab316ec0e985590d36074c23a832c8ab315140e985bb15164b5c0bf8d2927e62fc474385589a53117c13e94f301ee05840b38d291aee35549638f2f249e07222acc42f0bd2156291dc76508b9454e21785e90c5615662ac94b69d0f16ec9f98bf1085e074c54586130bb6177c12c8257299e1d442f4915322de11743b28e8703e145be028942ea2a717a412e85a7059a33944eb46eda99e074c19682570bbe176c2f48613150e5024258938d19ca0a6c1668e8722a51a6e27484ef256916ee37685bb25021a6c5fed49114951a6e34d85bb2502297c5fe859322ea43be16a8b93945e15c451b45bb8dda16ec34d92d125b6074c91d916f23fe1ecc3ae9171172617bc309917528620b3c5ca929f095e1294253866902ca43ba91dc4c522de1a0a473c167094d16ee34d81d3247616ec473916f8b262ff2473d17505aa0b3c8ff87bd0d5617bc94288ed0ae2239a5fbc619091d16ee7fe8bf7018e05dc67382cf0be645bc2dd9284a4774b6c5fe8593030e48ec34184c51dfe275a91dc69b181f4fbc2b88c0e97fb074c309923b241e15842b185c917f94be6118873c8ddb0aac11f86ed1b423d4a34dc2f10d35295652a85711519297e52f857115354bde079858514f94a06154928097272edc2b88b92972f2f242b88b96a5eb2edc2c28bbaa5b718642484bf798d215c45fb52d7991a15c46014bf197e215c46265285818e53140bb810304824a12968cb9f0ae22f62965cef525050a76175829ca5670354013529f8c26108c2ee85e12a1e0a941bb80e908d14a5e084949aa50b03a47905283a91226b2788c0c71e220982940c1d30c2649de12892dca4eb073c0d781f2a2af4dbc2d99498990310e4a4742c785ba479c265810d19010ac616382b0871310dc1c44c0f8b0a303a160c2dd22e24ae416091f0964b03bca8442c1898a2c941604b4781de134c0a64b2582124bba582c6650316073256dc2dd049617bc8b9916d26f61ed43d987bf1ada1c1c37d8725081a08ec143931f0142089255ecadb157a2b6c5828b2495b72d1c168915715b545e68bc83d0a3a709140fe91d2994750fc651527389e24de40b392eea3a70efc214810d23a61282938cf19092145a615c9169137607f45fa47a382f21e8a931c10d284d0c3624c830ca4b718a4a8e525782ce13ac97f519382ce39d2410c2d102fe464c41051dd848a477204fc0a3013e193a929c68903e549460b292d0a493435c5fe46d98bba1b62920c16b08fd47ce27191f31a490d4e1a98902a3e752ac25451c98c1e0bc497f515182ee031c928514b8b1230324e0c9c11ac316346b051278c5247223c9c04b0f253e5e3078f9720b305bc325444180421102603d1512296126482c49c995b64f3c4e4475997de524c60344779342449c0bb88a28327123c306847680ef47cc2804035806a08440c9807726321d62917c4b7091d0fa606d83e90bc2241a916c0db120d48a626292249a8712c46a1515b892a0f3a8a9c5a703e1453e17e83ff014a088468ed27d0b1e34728a2c2430bf60b5c9b787cb0f9a525490a86ff253e0a228a0c17f261544de0bf84fea1ab090c9e2502da28243542a591369e8f0b44a8091688107020c0a84ef18bc209d26ddc7431b752e365c68ef1229e456a4e0cc050b1227025c6d2fb171a3b9a64bc58b192d3cf60b6816b26f13cee1b284bd25653ca62f480b508aa1d9278cc2f124953afe122921525ca4f5c3d54e4789820fe2541cc8903fa2dca53dd44114f62a0a191c6330c760c8a6cbc20b1e75098e99780cf04c536367b3915307be45126a3c06700da3ca2498c9551272134c4984cdd8be63372657c06b00ce01b47a34ca3a2d6117239acca31a8d0d6639a86af06b130ae6159027080a40a2615c409080640b2389ccaf05761c4c92d8112887f18ac2f1843d887e10f40134b798bba3cf2549ca931b1a2de260ac381054d024e22d80e280c7391c75f402d80c6024c016800297cf2f9c60a835118552a566cb8f1911e129ee54a84d314f51f262f487c8a2e745b48b9936e9d0f01047435223823a13bc0735127937625dc4ae87a31145358e8938d6321993aa67548002967f2cfc80b522182ce054259fc0fb20f52a760af907a861b2a7459f830ca43f12e420f91fc9af70aa46bd521d8bc210cc21a948b07d1483e2ea85df0ac147f61fa92db07e547b6a419486a2f311ec98d4d4f9a9e0bf26f0d21522f1374e6e98de0a36346c45248177118546c60bc91b08d1718f43454f1f908a1bdc35f8179243d1c1616887051e3d47a616891eea3bb0b44a3b51d58cfe49dc94b4b47a2ae2d1a8dec64f0e6213148fd4d9b82fe366a8d8c17f1175468e0b08e749e57060c79c81231e55458e16a9162a2f31df438f817f22f247ba8c0c4cb1d01) (ReplayFast.packedGroup 6 0xd2430c948504f2042c0db823f113a1cf41318cb3a71230b244ed4610c22198c0e6926f0346387402883490c32521413c85210216504c0db823f0b6a1a8469880bd078610fe131843f271203ca21fc589271225c44b3896512b20b1c44d4263887e098a1e1c61124de387402885e70e7a0dbc54586d503ba0f0c56f4263956e03cc13188e0887f16244b98957113a098e1228262817b179c3158437087e1b5412d9087017a32ca1b0c36107ae487a670c6610e79303e5ec8c9f14222e0c5b8c1fd1e690736a4281cc94af17d41218dea93934854a3f457d8b0a167a0e6cc0f039a295c2a2857d05632dc4158457d82162dac2be89c894bf15c40858b6a939326b456d89968afb16245ea8adb16fd07360e68a5f27de042c2b889c8839b07342be8a571a7515f6167857d22e9295e2b88d60839b33846b08a57039a33fa670c57119c234ee9df8cff821617bc5b582431bd24a0c9bb82d71b9533862b881cda77e042c5b582430cc608fc2f78de9118a06160c281cc96d726042c48b14854307740f482a082172dac08586191a061242660c1630405300e05a80e097ff14848d4833528592ece32a8f96973f05b41524b6b9e32042a273c4e70a2d294e2768b6a93d74d3c2a14665897619948dd4911836e23a20dcd4130372009a1f1c5230a4a16ea185c30306150c861658d0083df12bc488410b864207bc08583e30cc250043d88a529223139428b468380360dac4878f2e87c707bc085861904f20c8420f86831222068c3d88a53090228a40f78683172615bc4f59387018e0f8a488c9110a7e175c5cac2cd0dc92e4e48a8b759866163c5094a538a423ad24f5c95d0b1e294a4e1cc090b12270a487c7b10bce46cc2ee85d70ba248ea190c1ef0216198448785ad0c3209e419085a4921f07bc085861904f20c84487494f851e0c5a487cbf701ee243a48ac5870b120462488c2eb17250c863098e1d0a42074c7818361064250b2487c41f1a32141469d88fb8722461467f4321a4de23ec9508e1d00a214842f39087064232b490f48fb8a42107c68c9087071a27aa431c77f242521863ba91b28eff1d542268c16888b48c42224567a1de299a20ccbb312024e4c5284219a34e11d424d410b83de186413c810b173e240c3418219128a159ca82841910c224546058c0310c617c45d744198ade10644a78c910efe1edc6708f108d07504c1548251036e461c29f82770a4616eca6f42198c3207bc13c810b173e240ca09868311f63c9c3d88aa522d6533c013890f23fe1ecc8b885ef0c32124430a80f5229e0b3c6bf85430a7e0e4404990a72692042426293f912220864600490fa3fe1ed435d8bff172a243a47dcb8f0b0e2e72341c61903de09e40858b9f1206504c2b784930f622a948b594cf004e23ec30c84930f6217bc248861501ea453c16782d51a720a940ef83912692131434185930b62103c8db8b7491f715bc47d8a4d1796031c8ff81791e1e1ef261ac177127d240e331823f286510662b7894f192230d40bd94ca87c7228c2c78902843347fc3df87250f7a1cc43da86bb02f633048fd91e3265614041ff82d904320f8c20c514fa45613141c88d3aa1df161c0795087a3661f0429f4ffd8162037c0268f2f8a8614fc748c36b0ee93a1e4538589262939f601387751aef0d848d94cfd8a860d8467e4b9f821618640f78279092612443d883651e76150c8d98391009a19d43ba934901ea18540b78d7e8acf2f742b78b9e82171864248861903de387493780510a42179c2b384930f6210bc19083cf159e18b4a19806503a6042a2b3c5671c3934a68e080b49a0713ac8e44c13a3fe1efc39287b50e0e0b5468194fb263d27864f0858f18252e665e9856f17310a762d2829c83df07bc4e08d1d8ae215bc6694cd98b12282a669ca0b0b123262667d1c129852ff62c6858514252fc68fd951b23c52ebe30f87bf0e4a1ef4398817f244a14048a7932a972b33145ca4b97895e18fa5cac17f23fe1ef435581050f7e1c9439885ef23f6140499582fd099e029416c8d1c97270aac11f818904052dc60b0908696cf10bc23f4a5598ca27bc5af8e9114f900ce66c803291cf10dc66746ed8c7a4a72305c5e90c5610c42f145bb81ba4aca2b0c1690955156680b80ff1d8d11f62b195110ac10fd61f98b7107e90eee20f8ef7119d0a763308cd283df184c0e985bb15160eec155823f03de3d4c02194cf05390eee1dd928117fa156452a847d0b26168c52f8683098a182a23ec5bb25020eec2ac8a5517fa184c0e9920f0ac611f4305ce2b14be336c5c9447d88fa521452f4559877616ec9408bfd292e297c2f791ff0f6645c42ac859321de191a2acc5bb25020eeca4b8a5f17fa47fc3df87250cc22e4c6aa931e877752142dd825d03a62a2c2ac92d10bde1bb41dd88e716ce182a473c66119a60f421ddc25d0ab21bb42dd92d10bde074c54585930d0613141dd860b972a48cc2408b910ae22eba1ddc661095e182c5b383bb1cf91bb696885bb0c26074c30c8b970dda529c90785630bba11f42498479054a0b3c91584cb172a12c4473490b8bde132c8db46ed972e16ec8ff87b322e2074c54586190b261a0c5f284c5172a10dc24986ed22a515662ac8bf1121647fc3df87250cc234a416792109aab08c42d74d2983a616ec9078d289217242c2dd4bf18ab2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26f6023943c935f031c46e4989a22e446c1cc912492d7013c3e24963a26a3b541ce912e8d8702f44a98b2117c21b6c5c542dfa6424a0416f442ba90a10aa350c5e1086a10cca45827688570bcc05e926722210b7e15882df085519ae1a88adc8b6310e423f451f86a20d3c5a442dfa90a1984965811d13ae4be416f442b8a8a521405e92cb023a10ac2c2858d140a26d4719442b8b62376435043e984a616ec14d8254837703bc36140c381861bec0778ddf0516064411582090da619ac28f842b0cf106ce06d83e9120e06ec0d949458b2a45ca491c24b05892456a85831e91c705e4280485f8bba177c2e880bf10bb05b40b5864e8feb17d42f88b128f37436c3cd47f381e6291451989632526288a1b1c5f106c516c66078b188ac708fc4b643b9975a0b445aa436183be16c216fd16d0f7e1c94a4c82fb181e16344da4263881a0ee208ec11d130216144c2411d8b12163458a40bd84c60b7c05e82cb113a18642608562817b0b7c44e88e3017a098c3f9829d036e461c29f8cfd06c204742ee8d248fe7098c47182df017a270c2f881b70a7e177c91c93df10ba16243fa87f3137e2ebc4d0485d90be21746008baf1739238e16f89c081a306dc068853f0bbe3dd21b1c5f30bea2bea16fc0bd0ade042c48a82df04c6238c1b18922922b0b7c13188e3121f12f41b28f3b0a86035448748bf8b1e161c50947c79866245457142df817a0b7c2b78b9285bf3c9c05e8619053a13ac77f82df091d098e3e394650f8e22744a288bf0be2098a4a2c7c7138122fe3e380bd13851f1e05e88bf0ade1f1a491c8df16ea161c48ac9d5174e2dc45a748f1883e0d949c5918e917f238c05e856f117e17d45c9826384c60d9479d80c113d522fe2b788be91c715bc2b880bd19a5158e41989c0887f033c9f543c3869a2f9a131c26328ca0f0c21f82630c32270413c8923113910fe2b1826384c615bc05e87c684c70f0c13188e30c3210fc478891504f1248e330841f09d6248a48ac66124f64e2406081a30a8614fc2e8818709d6389496f809e91e315bc2b880bd141632645be8b71173120ce419827891c715bc05e88bf8216237a1e1c3c328ca0f0c45f88f12712068c0858619138202f413c85430a7e504c32a83490a32075c9fb88e3122a26e459e8bed16e22e4248ac5f50c3e1ed43aa93890346270495e8425113a33f448a89bd137624a6276849a922b16241098b431e6a2e72478c10b11a72b642c48976917f0f0c2b1c8bf24f64f7c0678562917f042c569939711a50f0e2b780bd117e34743e39413021602f430c827903ae19542b788df2712068c47185f50c3e1efc39287b50e0e23c448a8a1313320f0c50149158b123d1c5c248f197b616244d748e38a7e150c11f917d22de0a3246fcb1b0b12260a45fc56f017a098c3e3c0f30b1225aa131c0bd0ade042c13188c724f5098e577939711bd06ce0d9916a817b1f1c13180bd1dfa227644e89b70b0e271244ec5890b1e2fa23e3c26313811116271816725fd0d8e8c38d2d24720d8c12985ba878745b43df87250f661bec2fa82d11e6a4dec8dc82fb03fe1f1c0c091a0870f391476d8ed7074a3b8a131c3c3070e4c8493780bd290a387430c82790a4233e40d1848128761114659852119f25214085826315fe28ac5858abb15d2238c4c491d31641098e93781a30a4233e40858263122a54346164445896e10c473d844487870e1c93781b7117e18641c3948504f202f4248810b290a0bcc30c82b7031a38742908cf91c2e49bc0d187b10c2250eca79889d15463ca41208d6b04c607ec4a283c311e24dec48048bf870e02f411f852119f2486a44ec42f096224a226fc52119f232ca1e1cae90b1e26221c3c38709be0f0c2b8838702162dac2fa861f0f7e1c9494193ef0cc245cca4c873d8b2635521c3c3c3290a15c42a2810b1bb21cf42fa8c0f0c3e1ed438383870d43366c350473d95922c3458c8cdb15651a865e48adb16e50e1e4d68bd5070e2cc226fc4eb1c55111625b843122f212aa1e1c2b1078510fe331823f0e7a17d430f87b30df62c141679447037e4e2490081a3018207c401f8c26883317d4a2643c394be08fc9df85f50cc615c49c4861f0f6a1c1ca4285af0b260f0c2c48213193e08ec5bf43c39422265c16e9174858f038c00141cd8de21bec8d740bd839a49bc0db82c7039a521493780bd0346042c9d8938915822aac4bd8c1315e502f60e693210179098e8ff9217185902f60e6941307861984a4282c70c3209e493781a31c3a0d24085843f0832164c05e8cdd04c64e2407984451b9a16244b140bda4de387402885210c22137ca5380bd210e07641f385b08833098c9c480f3113a106451e8b7112e10f0e30c81cd290a09e4163810b24de068c70e83490d4233741e1859304c62274222c44527121094540489da2e64e249e647798b1203ca1e1c5af03b20f0a350c61904f20b34179926f034638741a485210bce184456f8cd70daa421c37784b3087d158e5f6858913710f0e9af8562858f0734331810b290a49bc44e823f0b6a103c69a8593036e504c0d182c707861cf460b43c395e24e245348a6d0ef229da163c1cd1c3a16d46988619290a09e4350926f03460144290810b0c220f0c05e8af1271229b453b88bf14620b1c5354af192f61624578489d8cc6073493781a31c3a) (ReplayFast.packedGroup 6 0x2a94240818d20fa030c71b81a315c9230e05e85f50c361ed490a8651118649bc0d18e371311230e05e86510afe021ca098619056e17d430d87b5242a075c46188df81c6297c7e148c3954a12043bb818d034641f471b8a328aff194430c857f036e06cc146c53f0bbe0a322bfc619010e1944a0980bd056e439445e857f22424e3c9b3836907ae24a401348bd8c3209e23f9c57f22411946585865105be1fcc2c292cb0b12282c4a28a108fe7275c376c655224d194605e85f50c361ed490a865128fe4ed2328cc49010e4b2c05e85f50c361efc392858509022bec5b882d123de28022d0d2ad073a3b2a043c08717ed0a3616588331eea1304146446b8192033445e43218bd60c82215c0f902da276c05c815f0dda09d21b1c07503fa3d22145c17711b507b690e922c83770b4471940c382ee230a043c087017a186406181bb15b227040d982b712ee168455341bb817a10ac061861903760adc0f6828b023a11ac1c0836288d725f42d08aac86c71ec41c9911a85171864061808714ee09e400c849083db030c21588de8377021c0d9811c8187021c25f842b06c602f430d87b30df618640dd81ed056e030c51f8b9d1736529412193890a3a0a2c0d189bf037e494a061c6190856021c0dd81ed056e12fc1b180bd0c36030c235851d13821944a098a2f2712075c4df81a324a519463d986fb0f6a1c1c8b4446b86c602f430d87b5242a2714079858d2712476c60281a3018240e444e40c3818630220f6c1b3138106ee043842b06c602f430d87b30c3207b44a681bb056e27ac23583810aa30e5488d446b8b12269a0ddc61b0f661d7437d8619036612442c28bd3176e03bc28e83810aa211ac33081bb0b26165426282cf0ca22f620f6c42b06c602f430d87b50e0e18644d18a2b056e07b455287b128260e4c0eb911b0eee0e040d193890fe507b630c8a2b056e23c44d1851d010e12fc2158363017a186c3df87250f661bec3dd87190e061ed490a8a390702154c0df858514b238dc8ed89bf03460d241d8805b03da08c4080830094b30ae451b4a398b0a270a515c8f11346021c2158619243a036c16581b3120e1e7c24885850d12270c1c0841d0dc9270e2c489ee934723c4043842b06c602f430d87b5242a186451582b713462a94a0981d721ca1ddc9c88a38934702f430d87b31386161440189a3152d28ae0d9858519b123c6043842b06c602f430d87b30df6186447882b701e64e2451581a314b22bbe29f8aa50a4a2b960eb877694b31ecc37d8c6505722dfa478c5e90c32487406d82cb120e1e7c248868911e206cca108381083a34020d9c1b70365030e4018a5901862fca4f5c803149a268c5dc494d86c602f430d87b30eba1bec30c94a317762f6c1c081bb08d211ac16785bd098a15442c9864317c2253432849c38b0a318a4a6c6570921030e3da92150f6638dc06191da91e32534635447786ca150a043c0870c320474a2888f10921021e043842b06c602f430d87b5242a2b944e18477083226262c4895a88ef1864248842b06c602f430d87b5242a021c4e189890b1211da4c4cae5010e10ac1b180bd0c36186415b87bf0e4a05dc180907d0462144c4b683950d1226224e1c0f3138627ac9c4927b0346030481c858f15dd2b9630c849115e64f7a4dfc7b5242a1ecc90293e493474e24061927a810f26fc0db83e3010e5142497c587289d1f1e572858f1309021e30c8491125e26fc0db83e308560d8c05e861b1642021c3e38587171d1f1e0db83e3085602f429f82ff0b0e1f1c59389a3174607f41c090ea810f1efc3928587036e0f8c05e8aa5010e1b6c0bb898f060208c40e24b21937e06dc1f18af3113924be30c8491137e06dc1f1892f11390f8e1f18d0a95e726fc49788f1275929ce3ba853e925f10ac1b180bd0c361ecc3ae86fb14e624bc5dd94a3070206ec2358469059e13142de85510b26190c5798be0925f10ac1b180bd0c361ecc49780bd11e21b6c58ad4ff13350f8e1f1903894e731ac5ed894d85722e12497c75d0df623f44a6892f01de0e042358469037613142de82cf05ae29cc4a9859315e526fe08e89bf16174f2c9e48585017a1b6c57dc589132d2bce32b8650937f10ac9658363017a186c4df80bd0db6266c2c68b7e937f1ecc37d89be91b7236c4684aef8832246a1f4c5e107d123c627d88f089cf195c2734ae3855249d2534c63114d106ce59b81b295bb107c8c74aa189662a8252dc62f14b52b6e2918d7695a701a46a34a9188662a42560c14908b2038a34cc21f15a90ff602b8698812f025c1fe407180da01c2362c6010d892a8e1188c5a94e300745384a6d81424aea534c6371a29290e02e8a42945702f431087b30df6163453489b0885728ac16f8619056e29b42154a77962a16344c24a6da90a09e2061c0390df6090c6ed80c294d326144f982b9133528ae16f8619056e02f451580e31d0e3f0a52fc589114d292676f858511f323e40bb9381179923e647c817f127928f60bc8ac691b705fc46d4a33917605e452448c382fe230a515c61909220b7c30c82b7017a12dc5158dfb0cc228c61668cd6945728ac08e927b018e22ba515c2df276a0b7c30c82b7017a03cc31089eb0f6a3bf49378aa5242a068c04389c31c6e3d64470807515c927ae05e93d10c41270ea1188b0937f24bc47e82b911dd)) (q (ReplayFast.packedGroup 6 0xbcc1b685bb221509ce0f68a150bd609cc2ed8d00942b0ac40f68a1504f2145250ad203145e1754a3d4a07940e28522a3c5490a8e4342519c585190527865bd8bd105a22c4239cc739177d268e0db89d692f7102404b47398e720b749438b2a929b40ec1d592451dc923c62b78571188d236e4f0858b0b1a272a34fced5227a0e8489a45bb8b761a7c62547c596b62ca416a82d715551e1e0eb81f28d3f0d341a88c2e8b770d3c1a88c188a2b021c8f644ad8562021a1fcc00709590be60bc8177179d0b8e87490fb041a3d7213dc0f9031a39ca0f6c8db05c617ac0f6850d0a2a09ec13a85db0c7d09ee17181ed0bd6143428a851307f107b617c82750baa480c17c827504f606d42ed81b703da0b8c15885eb091e270473985bb0dde0db22ddc16508f201fc28889a285f30be4171865d0ca212144ed952d05620bcc51982f312d916ae3158b9685f307b417c81b70f8a1a7ca2542f983da01cc15889c103da0bcc17c80871572392217cc48f05620bcc17185eb0d8611e42ed826b010e2ae44a6850b12f507b617184b705f209ec47881b703da275a1fcd26b05620bcc51e42f988b60b8c2438481096e0ac41798661010e2ae417c82bd19ad0be617185eb13821e1c4eb42e3945e28fc0d781b7036a16ec1718a9113ad0b8e51f81b500fe116451f826b035e06d42dd81b7056206342f583f9255a0b8c2d582f91472294c24887170841294e01182f3190225b65158e4885f3008c07c8c8112d90b8e17982bd05c60c6c17c812515290fe622c845b147e06dc1fc4a2b945627aa51fc8db04e609ec22d85430bb611642f5897b24860fe61fc89d6947b218c31f4a3985e60634519cabd1c9128be24584930c0e480a515c79b0ada37624d1c2f313462a544a64a078b1232824f5cecb20fa03fc80d406380c6403a431c62f0c56024456f886293cb116ca8a49c58a3a53c24dfc4991dd926c684d83a12125269e77c81012a6d25364d3894d073a0e9c89849a7a2563b341d0912892af255c73f49a3854e39041ce84a30006268c0928f88934b4374640802687b70f6c6cf8fd093473e641ce8f9a87e70fcc1ba838691b7368446d498f8146488418f4989897e13041b6497b8b5607da4b5d2a31cfd1e1e37788cf083e19a43c3491585de24524abd031074e40924a6cecf07323b4246fc8df1d61251607e9012925f307c61d84d3184924a696a8a1a91fb27f44c3899d140e27d493188b28b7709542dd48f19de21172477c4bd07ed238647085490a964472470d0c50a8e433a46fd0c507424322335c66b15c1236e956827a9187013c1b9486387f20f4a3f9c023003e03821c3c38717191e1e29e841b07321072379c6f30f0e43c476341ed88b60d7c0f6469983221a6466645bb8b7609d23e3c4af23e51e1e92383991d811dfe2c28a008d8709cc13a804d232101ce02780730046038234fc96b04f5194630282b30c4d15fe31584b519ad14e61eb88ce879b13ac94e42d394a64c041e6811b004d07fe0ff82d289cf183c93f43e99b4a3aec422428d859e183493f41ed87d209d20ddc179135506ce07c8e7281a3036406987748187174c97f4087817a030c0438acd0c421efc39281b3130a03444708177060208c40dd81b703da33843e341ed959a23840bb818d042e4182068c1b301a206ee06180870c322adc4c280bd0c421ed490a82b701e6439410992e4810f021c0dd81ed03660a2c061892e8517504c25c8369243e2b6c013922307ad07b6061861903da24bc0d98289836e0f8c24941ed818606ec0c680bd0c320adc83e88db051628f20ddc1bb01a206ca0ddc0c3037616244bd93f312ad06ee05e8619056e06cc27d87b107a21fcc87241b3823a030e05e85f50186186c3df87250f661bec8b887b5010e15fc32881b303da06ec273918706920a343bf8b1504960b449bd80fb0511139e05e85f50c361efc39287b322e2275c146c6610972107c8ab86c32346139a0f6c087090206ee04380c30366194405e85f50c361efc39287bd0e623b7c9bd937705fa0b3c4778b770d8647ec306865528ad06ce328857f05be02f42fa80c30c361ed43c380870c3206cc0dd81b7051906ee061857f0ca206ec16585eb017a275c37686ef05e61a7c70441bb817a06ec05e89d70dda16345028fff1c6506ce05e842f036612040f681bb991206ec5bf41ed83da0d2406d81b30596275c672835f1c36068c29c851b17f919462bf80bd0bea030c30d87b50eaa26c432888fd10c62ec4064844d069216348c38bd490c7030c4d8857f259606dc2a18365269519462bf80d1259515fe05e85f50186186c3df87250f7a1cc43da8707242a021c079824323b6097c060857f0ca2218c7a3947f16b1218ea3f89e48ca3120432893a91e8e2dfc5bb8b431a7e05fca658b508ca328148f4899a8aff03cc8ed80c1136251fc9d48bb117aa34fc9a544df9a520382061c5f50afe030c32881b70a860d2416f84df017a021c46186190b12161c4318493053a229620f84b910aa05842734863982e218c06488a4918706dc1f185890b0e229436d898e89bf15fc0618651036e150c1a485f509be02f430d87b50b121d544d2952b1141137e0db83e30b124b3a061c57f017a186415b8651018649bc0d184df11bd030e328857f1186186415b8087017a237ca098619056e17d430d87b5242a) (q (ReplayFast.packedGroup 6 0x3ca234c42924c10cee01780bd182e30b419d83210b124e8a068c5dd01a2241a215c23f0855068612b81a08883269401385e1071a11fa215c2cb085641c490d8dd105da080c32c85090b6910ae15582ca871300bc616433b819e16e49b0861a86434eac45842cb810e150c937823f2826075c34d42b38e722af41c0879a8553228c4bb945312b90a8e4e7858918450a7e60c807513cd0a2e1c389c085131dfc502427588820672136c6210f7a47d4a0e41d996a60efc5b741cf97562f7c1df8bc4836f30641df8c50836b177c5bc41afa0c2400c07f8eae80e701d4612402f805e01cc15986510c0a194c349828880e701cc017932123d900be01793c7005e51bc144402f80e600bc16581af051224448f641af805e1bb4190402f864217ac0db828904a20a7c19d828b039e06bc0da826d051209441548275036a185415885eb09be1b0c017862d1a724b4c0ec426d8c62333c15141cf8512185412882a9064217ac68788e924ee18c431e81cf0856137c3f9826c85170a241548321051628ba19dc1b7053e0c8414e8488853f0c84487846884db013c4de41b780e647b40db8321053e461a0dbc26d08d20c840db83690ced0a8e31e8735004e4e5419d82a284ef446c2d0911684db18a4190838904da09dc32a87c9114a124a13bc38904da07940db82a90c520c8403982b10bd61954670863f096609dc2c688fc87130e24234c07323d90f8e3af846887130e2419083e30516124a1c4c389064112b60b3816102ad00be93b802e864312b429c802f278e0c822b7c5bb0eb114e6039946f274107b60f68c9c8947116c2a143cb89460f2c001451fa39a4062270c0031c8603f478a44ad85660c8603993a085bf0584327427797ae09dc64540dd9ce23e4c74b80fd1fe501ce16f8073064206dc25682a901ba0f8c14e8a2e88ab490ca1e429f836e0aa4687804f04a2183c1f18b39053d0e261f1848e864301cc8c38073036e12b41548d0f04a22ce4a8a8073036e12b41548d0f009e035453940dd80e6461c256825100e62444318860f036e0aa4687804f1672037414fc0e101620bc414f40dd8bd6013c06a84550eea178a06bcea91f4901ce16f84ad02160e244eb84e100e6549425e861504a217ac06b80dd01aa4ab403f832106be0fdc0a98e3886432b8c01340d79522147a039c4ad09c2275c08583890b5601cc6bd832101ae0fce032815280e712e420f82510bd615bc03987f317c60fcc29c45ab871228ba2b7c61504a217ac903851f0c6238e41fa451f8bd6481c6878631199e522a270c9d725b612b4681829c885728ec9ca8f0883b307642d743f3954214ac51d42bd82fe0af21e2c07f11dd071e0e3811487870b3c31a864e87130ac4154808686a705dc09642bd82ee22b2144c2b1005e0acc15e808726420a2414e93a0851300bc15982b1010e4e8401782b305120af217cc1eb0b690af6158802f0566145213dc9e115622cba13bcb1717022084633427185f209c40bf894284e30be447f407782fe01da134cc0d17d60efc5fd425598e603f41e24253934e25ac73540db857a258a017c271005e176c06d82cb0c6e0954134945f0d1216ac129426984d20d4c20f80db04aa09c431e863704ee1e4c270919484ef3bfc274848e84ab00bc13b826904e2176c15880db05e60b2c54882552406181c24386890722063412992a104f60634a5c427b952a2af43cd8a2b0e72059460a425584e200bc13b826906ce2a442ed80db0c6217ac1a984810c2e1a8412a827a86a70ac406d802f04ee09c417982cb031a1a2493394b884ef06dc29f85df04ed094e13b82530f0d09ee13b85e3035e14aa134c2710bb61a24134836d286a06dc3c3426981b6176c1388689059600bc15886310bd60e243d3943f0f0e09a43c483530c0e121c13d435384e2036c2ed83890d121e9c3c385eb0c6250fc134878906a6120430b4389836e2bba1a9c2710d12036c017835305620b2c0c682f329710d4e1588087157109c68c3802f0bb6036c165863d0c6e0ac413892030c0e174c2ea845d04ee517c1ca92671b420d4c20f92a1231d0d4e17993af22220af4885835300c6059421585131b7d0d4e482835312190af615e8ecd074644a215ec3a907363b3a138c2b101b60b2c2ed8271145e270431e82bd083e463c94a83f2857b270493382f3057a442c2dd88f10ade0f0a15ed26705e644bc24789c124ce16eca2282bd0c361ed446d8707069a19ac5d28c3107122d32138c02f01b618f428f402f805e013c06d82710bb60b2c33b807388b601ca33bd41315c900be06d82cb005e2f8c13885db255a1e1a017c0db04e2176c31885eb01ba00bc24384810c2e1ddc032878708a60672017c2b1010e036c13882cb031a037406a85430bb60bcc31885eb0eee01943c3802f090603e44b68a38805f0bcc55c8491005e39222edc0db0c6e194415893210a2916ae0db81b506da0dcc19b921e89c3123c69884e10ced147e350845c857b0d3c28f83510ae20af45d086db122d0af646a8ae70d4e2afa139c27305ba0b5c593427395520b5455f41ed970207f450740db83da28542f582bd04e61bbc2e785db240609d406d848e887b10f42534273934609ca15ec2b1142a17ac043848515720bcc3308a3d0dde107c2d58091057a49346564a3d856228542428273036e27040438ab90902) (ReplayFast.packedGroup 6 0x4314488826b02ca4102135c09b024a042486090cb00a609ac089d0bd1e0e044a01ac0b11b6236cc0b29041024a01e4863833d0eca00d2389c0b11476430c015805b1c2611e4334838f02ca431c23d9041024201e233dc27f1e7e016c0b98a5f02023eac6bc80b1013605ac0b289db11ee410422f90c512220494533826a8ceb00bc072426ba08243041c290c3009e116c072826b006b427c01a90bc870b0c9c691838484ff177c2ea805b02e6297c0808fab1af202c404d80531b6236cc023816b02ca410413f89db11ee19ec04086751806342c22d8e13138119ee488845f2182048421ed0c5217a2d046c0801525120e1446f92df1c2509fe0b2904100d205ac8608047219602c413e825704a2533c07b80df01ca0c94090843d08b642f478382bb02262d7424c90c7067a43144888e130cf5044e15d806904fe0aec03481130e261ad4a8f4a69841a42f2533ce1308b600bca724a5f82da35e2343c687194e433252cc0b50ec9294e6908d1f0c7d29363029516840b133c1024a3faa0e18fa452c0c71bca05e44524a3d918a1bb446547278bfe17dc59141bd9c5a0f3c8d98025003e06f2194cc43184a0d345fd407986520f7c561872700f102fe2ee85df017d28ee22d94e4947309f407783952056057c4ed91eb21263f7c0808ee68e6712cc3994a2b949a05fc547437388a20dca3d0c01d03ad095612a80d78f42035a514c619021601f415b46e58dca28a41d1839f1d4528a684783ab1d3d285624a84f4940b1e9c4b74a038c1a4daa4f0c2c90bce18a432c917a939f50dc043419f833e21124dec4d30cf926ee12182d728ed26c60bf91f8934f1d5490a844a8d4b031c78f467d937616245fa456b85aa15ac8b193690b1a45dc352867d0142475a31bc5d3090e063425f8433085e10c42ee85d908a250b4a1e84211ab618dc31381df0f4924fe0a382cc87d31c9437c870f07d11e2630e92f30be2302a372c9b11d491a2e2e885df295a50621a1c34312e112b61e88d312855056e32d940082af056c0ab80b3253510ae49f842b02f22f2a1a3c0bd068e1b0a1f9c293120d0d1e30c86ed068e0fcc2ee8ce50bbe175c2f492e705261a2c25684910cc21b940a581411dfe05b405f468b895a124433086e5083e1e2434544ad822e1bba1a3c4bf0bd20d1c1b3835f0db22b3c318815315be493425643f38556198c6fd8b4a868f1b6467283f319ca074ca8785e9159e0cf4467835f068e0e3424849a59d8a3b2424c8e8492c7258c1cd83a91d3d268e179809092db49241c743198b02118c18c496b82c2058c9bc4963a10a0e8c74e495387560e7c767494d8ada07124a5cf9f1d4603f47fc425984b2471a4a1c9ad02fe2802175c2ab05da0baa136d03904d9246e15582ec8f27174c3c941cb8396123a48bc021003606f2488d0c50812432a487d3c7092124360859176920b3efc7dc83991f751bbe12c86ee91ff182432e8626860b19749db407380e627f2175c2eb060923f6a0983691cf923c62ca80f291d3184c4748e1c8d4f033c67886a691d3074c5ff42ed847e0bb46608dd091b72534a6b48bf9d220342458c4c5093629ea456c61325b922968e28132914725440678c508f4f279c06788b28f43000c75482151f5d1a2e34587c88f3b11ec5484305847e0c1497885a529f11e4e2f092dc8f1300bc1ea82cc8eff33841b683868bfb10942fe8dfe8eb3069c50144498e52112239ac04d03791bbe21d90a2860b080c0af83048ddb01f40434309808a0dca03ec0bd0dda1a6c36184c10592186403e818b0cc61f2467b85cf22fe3394377806505b60c2456f46ef89824b040a2815f07ee12440b191a716cd01f637686c30d360b2403e866307e61f2203ec0d900f9173e2e793428ddb3c9c34d86c303163bfc11f816f16091b6e2c689908d8714b44eb46a7821a3722350d1350a9e434a34dc02f0b0a03cc2c688b11336261412585f529891a4e2c2899a8cef008c640466b809a1e8406f46518f4e274231ac4c5059e139a316c7b50f7e4854383872507d1112e06782650a6e112a30bc6fd242a14cc71b45ab8b562a322edc94b08322c622d5c93d1bca2c322d0c58d0b16257a294ca6f23b62bb221ec4b50879068629481a08acf18f4534453982c6057400445099ffa038a131c02f0f3908be117826288570bd461a44178242105a1b5c2cb13ad0d0e466807514cd0cee86b834286430b246f142cba4de09b6136832105961864938432184da340c165426d917a09b2151c0fd1fed09b619d826d0596195405e86210f7e1c943de87310c1e10ac1b582a30b120c821b5c2cb04da0cec32a80bd0c421efc39287bd0e62183c215858f064352fc1b58320867709b419d842b005e179c16694bc86d72fc4a0e42a38f7e1c943de873118522ea45f8891a84db0a8c136802f017a28a430d87b5242a0dac5aa8a67123e137e063884486d728a42b3858712a653245c542a3805e10ac05e826d14520ceca5f853f0c361ecc3ae87bb0e321ed438382a30962548c08484df1aad0a8e44e850906d60a8a284c8bf0b0e163c4f994c113f50dae2c489cd267e2752151cc331846530460e426d98720b2c21580bd0a7e0cec24094bf0a860dac30a877501ea115c29c850904da507426582a28a73388c262826c8a1309b4a0e85870b1e132c4fd44df85aa32fc6a091770af6)))) (q (q (ReplayFast.packedGroup 6 0x39ac07188a91ca20ecc24083fe82473a94060812304a605947494075802e04940b8802f087a07bc1c2807501820404129909d075a05941e4903d018e3dca03ac171075a0e1403a8fa3024a00bc00b80e31152024c2408e1d124a422c1ca8beb073a424a03ac017024a05c421e81530cc20eb428583c902ee073c2f38cd706060c541e4805300da021403a89d9186e30945a981fd05c60f0404c90de80eb014c03683631906285c1db807505c602647a7436383b20efc1b189fc8793254449c83bf12390ece0b8802f039a005c04281ef070a1b8466585d1091e46cc4f283dc875b10f40a9802f0bce09de13c8665039b340c15b4171887a005c2568125005e0e14765907d224227ac0808fc31b5605c40588543236603446c5417188f6038c4548f59090236ac1c7911704ee0f7c5f54125839a0f241c2843d002e0b2c2f380bd02a619949d781cd03de3744330802f05de193c42a85d10bda46cc1a48409081e024c247861b07ba1eec381817102ca22741d6812507651026917851687bb3e8c1a1c005000505c60f785e7087a02f40a98665002e0b2c017838504a627ac02680e301be12dc059830b02e107361ee8a410a06005c1658279087a02f401781ef070a38741a48561096e120494e8cdd081e36ac30d87bb0e0622741d983ad03464ebc05e8cdd0c361ed490a81cd068605941294343824a094a0e6c0bd039a000c1328342824b05ac029806102023ce484e906d210640f4092840929b91586290846b1c3a140c00b843d017a054c01785e706de435c33b848e8a07005c2818a4107bb09e421e80bd02a600bc1ee8b9501c5140e47484811e050f7601782790cc2005c165843d017a054c51885e70cc218f425b8ca903ca0f747e14495805e0b32235d49f0a7d10f66d086890a850ffe498892900ea24ba1eec02f1d0d07be0f786610a0a005c24381491df507be33085050a06005c2759227005e179c13c816f059a28fa0e6d2f3178e1ed200bc385083e005c25c83cc802f107c0f78485274a005c0e685a483df09e40f78661083e49bca0041ef870a107c33092a103de52a21c2c50d0cc2144c2da838503ca079c16d8cd7047e00bc0c382cc87a70bcc33e873904fd0e162898661070a16b21e7c5430d1207da1e4cd03010d0e1693785a509d605846a992fe86bb058c0ae800686b3267450d82d513650d5e4708d6286ab13146d742c7847e0bbc101418391960b1a092c16502be276c0c18f8f024a3e8a19ecf810a963dc2188c0c9018e288214cd24d255a05420abd24d02ad09fe34f895322620e8c768426b82123502128c17b1c62188416791bd0f79073629091b326be22e20d6c5dd0a7611720a4c6051c3a49bc31388b900a21ea20a3c57b024f0b54486411f93be162462241138572373c94940e18be21c9a05bc169017e009a05ac6d10b3d02663a58a6d0dcd01e62b084f4809f12541eb4043892a0f4a020c495230500ee24a811e806f02c402086748057090c0e691da802f196c34b8e032801003e01d8eb10056418c00790c90a2600dc0af900501fa3eac0c680171e7e36c46d9842105620f645608311217e010c53483c8808700ac831800f2192144c01b8db1031a36cc01d8eb102be401407e8fab05622b0418890bf01c6116c86186870d2100de0159063001e432401d8db11b6600dc0a3814921c500de0159063007600dc758403b801e432401590630d124ab42898da10076010c95284928087144c51792030ba6241a01dc513031a1084a0292ae802f493400b400f801e493400780178056418c00b926b1f55005e0159063002e3ac201bcfab002f03f403c400f8056418c6d88db3001e430c01b900502c2044c75880fd1f56013c22d8017066a4d7c461919f072211c4290873b016a28ea00bcf3f0056418c0ae904102c6432c8628113081e237c01b900508c6010c863800f21863ac407e8fab08b6013c0b090c1002e015404c80671b6236cc866803b016e051c0a485a6816f03843f980b7000d044e00786892185010e1ee830c8077433c470822e806f00ac0af9062806b02c451d4017801e430c34481f4801f003c1d290cc801f3cfc00b8eb107c202640159063006a361400740179e7e01940218041213e3eac866853507c200dc01d86cf0e5e0d5c00b835c807700ac83186910f5e049c01d407982be401200bc017019a06b201dc15d208100d61ff8163219500ae015900501f600d47d5402b82ca00ac7588035196e05b48658fab0226430c01d9041024605cc6d0924d00ca00bc79f8151003e025403c90c7219a427c0b690c30a6a094407c8793000d094601d845f08f24314488832707361f0c2358358822701143bb81e7294100d601592ad1d6100ae0b9805b020235e47d580b1005600d423c88f7115a0e5201ac05b02e6297c86581011f5635e4058809b218a00d4820811304a2110c22d92ef2186384c0188327005e037c23d80471e7e049403c8355218e0f641e74251805e038a089c02f02d60484058809b00b628ec8618e1304d603e413e90411222432c090816b2182026c0298113218a00c404d825084d7016c70990c32182410448890c500a6117c1c2843d1e7d094665587c2806b016c0b981651af100ae02d817314be432c0808fab1af202c404d85e10baa09fc79f802b0cf609f414c8251218228ec8618713006a) (ReplayFast.packedGroup 6 0x179c0a98093090e094c0a4d1ab090a03e447f8609129d04a614780f88247005c33081228107001400b86610106048e243814881070014182802d08d6005c2f38005087a12141ca841d0126121c04180190246188c01786d506dd048e21e838520ee040476140938032005c0178daa810710f40028485072a1074016846b002e00642f384871f760dbc040c02f060a188c36a402d802e00640028485090e46ac016830501f100b60168019000a121c00b85e70bae177c2e883170096198429194df0a42121417f85250c3210f40f7838504a602040018093024639a47298463024a152c0418e58824b31ac62a83bf1835048e29691888127398c7bc8f9a81030e1421e8005090a148417f80810126046674f809581f639da049c101054502062968385002e10f400286190032121c29194df0bce175c2ef85d1062e012c129808102020e8c75384e0810300b42018661070a005c21e80050a4a148400c84870a46537c12980810a96024c07d80831d29024e7378083a76e075a040c0050cc21744313802f0032121c00b85e70bae177c18b804b0a46537c290843d070a231c613893b24ae059c2d285af03be1a2c3cd8eb31d6e3a6c7258095044901d679b8f3308c63c52016c005090a19842e88627005e006424380170bce175c2ef8317009646ac29194df0a420bfc8c58619087a07bc1c2852d00ea00b4129407580962fe4242816502d603e449d8ad326f20a542d284dd118e3f8c7328fc71fce014c117402d97f201d404083a3005a1b7c2bb4081a11a03fc81340759d42399407d8e78803300142428619087a07bc00b83850a5a19842a18e1d23660e542e883450c4e079400c807526f2076c0b58dad009232bc04080831dd63b847278eb912f63af2041c0831d4e3d340918f6a81070e8c1d491428103425c77680ff205d01d633080050a8638748d985d10c4e07948ef4019800a46cc2e88e210cc200142a18e1d2366174431381e50b5e169479e8661000a150c8d9802f00e64edc70e8487034607bc00b9379059e059c05f80c100ea121400c8589136e04644bc89cd13aa0e0451c4075890a00641df8075148e259451a8a25022629e203ac2650dee1ca44ee920d247e0d3433e4019890a03cc00c826504861bc437d8ddf16c6315c53a8c4080e7150c8d985230371001600b81250cc20e140f780051c4a01cc0178517096e232c03a858714ca30940ec8c1880eb232c0798c8302ea3142039c017005e19840028075070a07bc71281250a2e12dc46580e3087a01cca7140758a82462c0de40739fca3f841d58e64800b00bc21e81ef002e0e1400284bb04f220cc1649485039a01cc6d58543236601342ee85d10a4603443ba848f07224d52039ce7302ca020c0a8893b0092150a002c125005e005c09483c9000a031ca214005802e0494094826900ea01cc25b868301020e1424087b1071e00bc21e800502e2395c049896282e301d4094807309021ec41c78017096e1a0c0408005024a0f240bb81cf02e227941a14171802e0494094826903de01cc2408c59096e1a0c04087b1071e10f470e91b3140e17441c086e11c9a0ffc7724005802e04941348385005e10f400285091b560ea41d1896301fe408a002c38503de120400b8125079200bc2968003000a073c0bb8f951f4207341ff4005800a46247cd400584ee00141d4808587463f3a039c48f070a07bc0928129002e00bc07188cb02e20f2403a84f708be01cc07f818317f60ca404283a31faa3dfc2b48fdc830706dc0c183bf14ca076653a81d8830703cc0baca7517110216202805300da30946418a8917f60ca462184d9077a017c21f8773048e503a039c8cb01c63e840428183053e01cc24c93331b2905c6092802f1196038c00b8129079201b421e81ef070a395c734817702ea10140e780e31196397c18380170bce142c1858315010a398472e81831cb6089c10688050ce504a600b84ad024a00bc21e81710252120407188cb1cc904a6247843d002e12b40f781711dd60e147508ec500ea049401784b70f621a0c1c780811dc2393c13b839b1db227940028e65039a04a449842779f0a244a0b8c075002e12b4092802f03de0e140b88277212a0a443d88481071e42341d18bfb137a3042148c0e311963e7213bc017005e049403a84ad02e2040407f827717f62974608829109022fbc53a8b4485232974489867d09a610a48038b4484ef0ea41d18277091e1ec41c7914313ca3f6213bc48101c63f6423c8f7a82e3005c256802f070a05c483c810101fe3ef4284901482e30494a428a0700ea005c256802f03de0e140e68dd119960e54a09808503ae05c4846854b20c905c601781cd199607bc24786e10ba246cc00b84ad02e200147b54171a90a01d400b84ad03de0e143308dd10dc2332c48a85d1072a0c3ca0991b303ae32bc24780051e9a048e7b282911e8101d600b84ad024a10f40f7817100ea45847768053075a048c13b823f010a441c8768f6d1996083404b89f509a227f213bc12302e2005c2568075087a3bb41d6805303de4584092823f010a441c8768f6d041a025c4fe84d51435048e0b88385002e12b403a9097087a3bb41d681ef22c2049401782b7010a3db468183ff02023f9424080e280eb05c421e8153005e179c13b843d03de01d47798385002e049401783c90246)) (q (ReplayFast.packedGroup 6 0x12ec0ab8d8703db01ac19841d183a21af48e1875703da033c99441ed9c16205a0e8c06900ce357a0dbc08103a200144474081846e06dc040888300d201b40178823040221cc10181790fce496c44c8cf50ede1c3c0f64203836e08dc0408883005e208c1008873005e08dc0db80811106208c101889924b61f9c3528848840701a40368db8810300bc15182ed010201b403482ad093e131425085bd22ce33d403382ff091621ec92d8dd104061f7217fc4c500da01ac2418875140620f42c9930f0e161c6c2c18870855b1da43b787430e1e4c3c9838803055a20fc241883c855b10a4263920910750206034806d102a120c40b88110852131c99180810ed2202c3a182ad241247dc40142ed80d201b40358cb923a233cc3b583490e36080406487d705920bb440984c11aca03cc3148585104a207499e8e1d10050bb6036806923a20d3440842a390320a8c43b848310da033442082db9a0e4c3a151c8190cbe01a403582a310da216c420930f26821c24385870d0346470c38a86bf108a076406087e105b640e4440858510fd0b6e25f806d00ce219420983e506922d2c2ec845c854737544204237836e222443e823710f210a4034806d005e12840c1876f0e1e4c3c0a442378562120c0c1811f0403033467941b7836e08040fe4203914a20b2100c201005e01a4036806700d6080c0c1888b0292221c3f1930f0e161c3438d86bf267a16144498803110a047c24180168407080c112c7d50b121f92101ce0100ce080c2c480f3114a20d2101ce0100ce1fa445287ea84030b2432f85e51bc507f640381fb8b1222520f6d30f109106de0348067005e48d44118849261e1c3435f81b70fce224c09888730182350c403858d111e163c1b28868836f06dc44781d18b0a22520dbc2c90cb215fa054c02f1459025e11f86630b6a52840db81d10d12387404b823f05ea0774956924d015202f40f68203044a059c0fd93dc83db06249578e3e83a306dc04b823f03ee07d47a981d11a6a156c2ab8d8903da080c0b181890926057c0c48b67092107b616d823f02d605841918cef1ce60b2423d856708a629620dbc23f0cc616bc0db856305da16920dbc097047e0bd492682011b42493404b823f05ea0f3c05480bd054638140f6856d168a07f460640a9a1ea3d648728e0f046e1ba495390ad036e283c33f80a912de271c1ec8121018e0d3c7e189e5222d080650380bd21ea3d648728e0f043a08dc4cc8a130dd61ba410092c5254e082400781dd036f42b4016867e812f08fc17a8619278e384491a92030c0e158c1ca924d23d60ce40db80ef2036403480990091e3a016411b86eb0e820bfc1c1809685ff083450985850ae506de92683950cfa06dc4f88b6118d6383c3a281fd07361a2487041b78cfa49341ca81b705fe0cf42d2911c867b1fe41bf833d21ea3d6404b90e4867b15b42a589ef001e07741e741b7a49a383c3a2854b036e003a19cd24d072a0cf419c897d155a2bf4707874503fa152c70281dd001d0cf69268ab51636260c0fe8da11c090ce6926833915b226141c08744867316244bb8381223615b44c08da1079d0ca666287d685a70b4c0c143198a3e252a18acdfb03d2054a188c25f03050c3e51e830b9a22344c31f40b9817602e42f1430780ae2cea182c84523b625ca181c31111ae033445b42ff93ee16544f942e3a55a0a6c03242dfa8fa4662169c84502910af60178182856f10c46a183ed09550a8e4e3856d141d0a7e32b84eb05be0f320ddc2bd0376228203ac07520de0834834906b08c63fc214ac02f056d0a46085861c851f042c31042778906243a134d307276e0bca117c7290b85020e4b180828453374c8ed412986720dca05cc0b90251089e3088440844b0b244c741ef89660b4a086c0cf084e0434803951b18410766063941e839f2c942e092aa839b234c4e093c7039a38742a181a303b2073c4e341d9817a1e243da921525ca2d0c2c4898c839f4f1c8a541cd800a22741b293c7092506f608592f2836f16640eb41938a3a17f20c1c77912cd05d64ab80fd1fd60e9c7eb4149932a16245bb409389c638ac04941259d120e6c745409389c6024c0a4937902ce04920a4c0932132052427184af03262a1c6988d428293024c2718eff029205d422287c682eb138c25785d3094a00bc23d83d0829305241ea41719c3e0e7470a41498cae172c0a4813f1bc50526049812589c63bfc3e3412392de03344f340c391e622ea049c4e302ba05840618d248107424c845839d1d490206a1291be805b0f641b540198862129c6a1940926f9005e29086050a7e387432d8bff03b6380a002c005095e005c016801909ca129200cd367003100b62188d188033005c1e84005800a048c2438005060a1984002802d0a7e006400b80910102179c8c5846b02920dbc19280930106121430c843d03de0e14296802f1b5604940b885730f1e49640ba83a31cca39a43a48e5282eb0ddc1148ad701de30aa0b8c54b067a3e4407f8e58824b19f41d18e651cb2152c0924091a76e4b8a040c005003200b4235838503de10f424280172316179c0a481710102030431786310122059c0048155005e105c4964149829205ac0484171810610f40f783190103001400c802d08d6030400b836f087a0e142f380811ce5024e016846b002e0064002843d070a) (q (ReplayFast.packedGroup 6 0x1dc219ec01307f90ce60098e3c8663004c6db43298026199a191c0130ce10c7e009869c863b004c39b431180264a3217ac01325d50bb6009866e85b7004c3b042cb802649f2162c00509210ae62c48b0685471e840f8429f883e0a7a14bc603240638ac2d1850506c211f2148c177125909be2128448830b08fc0c24237805e2982108d0a115090836a40820393f208062c48c7a83fb27fc2c48c8483f700bc15a809683a303349ae41bd88e602ea0dbc1b7042208546e341b79b3208346ce413184de17a43b2412f9c0a2a8c10890a4817318cc31d831f0f29020623c831d004640d414b406d87ce537a018c03118f101ae3ca80b880d3060ca59831080330d942a184fb15b6006422a406784f22332009c0130b0a019c3da81d080cf00bc38381fa8027020400982f5010e01b4034806b00ce225c0de87b50e0e06da036c081017a01b43cc87b70c4101b609782a3010202f4036806b271e43b2097c08100260bd40438067025e200c30c806900da01ac09885190b6e16f42df82910f6a4854383876703fa179c13c926f0402068c2358adb09422b3c162825f04061d344064203805e20620fec01300d62244a5d88428263020400982f5010e019c097880300da01ac2c18593026222440fe87b5037907f6009806900d61c1c6a088428263020400982f5139d04be036806b267a162440440678102004c17a8087005e07443da87070f2e521440181fb00ce164c5d9406780da01ac11b4013810204bc00980bd0262019c9b6883082630204097813100fa16140de88971e0207f2033c081025e06f408580130262080c4484013810202f409892270572019c035801300923d22009c01300da01ac56d83d721d90ae6040806d00ce02f4165854307ce4b7c7b641fda732200a009c013005e04c41558096802704c40fe86630bce0c84036806700d6489c15c8f49002643b215cc0bd010107f6040813100fa04bc0fe42039e0238a440141fda2da20c2097c131025e1ed4383802f040607f2151c58710cd080e383858503f507f6988881c825f080c01787b50e0e07f42f3879700da01ac002812f260a3c042c981fb100608de28e8582825f1ed4383930f0306198c3b386bb00d201b4033882519ea2064190812f0fad080e16d87ee83fb1c1c90a806900d600bc0fe930f1246202a0fec02f010201b4035880d104e38dc0d18543244e02f416583e721d907ee079930f108d04c60e881310f6907460408137817a1882098c707005e07ea040c137010200bc407820303fa04c435e91c31bca4f1c4144131826e0204017880f00ce080c0638069026104de09b81d1005e1fa20e8c137040607f4034806702ee031c09586bd238637949e387ea826f0744017820303fa04dc0bb823703060ca432d86c10d7e1e1439194fc846f080c0bb81d103fa01a403380c702561af435f91c30e4637941328237042f085ca2a4237a78e20ba0e8c1d1040607f4034806702ee031c2c6812b0d7a470c6f293c7000a20c20e8c02f040607f424281d1090e2052112c71d263d080e09b822483f7203c9878838836f35044234137826e201c0fd8137810206dc09b41ed819a26ea0a1c0cd023d04de0a18137055e01a403680671bea3d54198904e828704dc15c806900da019c4d182f303da050c425882705ae080a0a1c2b9026e07b417989a300d201b40338237106e0b448298f5b0282050c32d8cd7054508de15c813703da0bcc4d1806900da019c16a8203a0a60cc47ad41ed80d201b441c885910a620a416e92e10e1a1c3c39687d119ea47c46b38851098a534c427413780d204dc2628237278e07b441c882925c24c746ae41ed805e4f1c11b8137098a01a40358203101a07b44054203826e131411b93c704060bb40a4882702fe1ac2176c06900d6531c9a085f70bf6068c0d3880324de20c2101c06900d6080c3f74237857204dc0b4888b278e212c42c926d0bca01a403382f3106e0b44791865b029605fc81b4137857201a40358237026e1ff43f887ef1a821c1c38f8f16826f04dc16dc589108d04de17682b9026e08dc034806b05861c1c38f85891e2e215a11bc8090b12225a09bc323046e04dc19e82db06710cf616b82dd10710ce641482d5104d0b6e033806b05b508de15c813710962164033806b02ce3d1416882db106d04de09b82370663050c0a08d5a864701a4035904b0cb6179453f926d00d201ac0479049064613e40a5903286471ff4176c589110d0ae62f2806900d618a4017860305720ab4176937914fe412c178833b02c240cc003808f1b6a0f5c824843109f2047c0c1882f21aa21e2176c2ad0572180c2f2806900d60bb4314802f09e20bfea3890d707ad0bb61579042855b05a415642db855e3d0a15cc06900da01ac8238caf0ca618a42f28141028618fa156c16726f10a8e4488585112d08de936816500d634cc3a781691bad06de040802f036d080e3f581ed8bf6531a0dbc65d090e12140db81ed102906de0db8005214220720dbc0cd05b61fbc00281b683db2134435883d261e1c2437f82b9276e20aa0dbc0cd0b1a0b6c4214081810207b40db4201a64a49b20f6c2b1090e07b440a82010fb6031c16d883c84030ac4243820083db0ac424284870bca074410187d70cca0b240c584bb02ae07b2101c4850562074424380cd05b61f64100c2c90316) (ReplayFast.packedGroup 6 0x500213ac5c50b9a09d4154879503ca32c407b8d2b054a03fc0b08d70855318e42f3863b0c6617a42f581f3197a003c48b854b1b1637c48e7830a8137026c05e82759b5207946fc409b847e00742f281a303e61e540858dc100ae334413e85e904ea16a471d822d25324b1424985050a2638d46c7840d01360c4213ace2f19a2072c7c19185074e385200ec1df03c218e42f3863b0c6617942f485eb197a09d40eb801d004203941858a3d239609fe31c863b24a109d60ef81e1197a03dc2e68d391a6e03fc0b08d7c840b0b5c37e8dde839b4c24a7441cb8396005c4e041cb9382072c13e802f06de08142c481cd12b908160e680f2839709d44e080bd0396021c13c82b111a617d430e889d0f6a4854102858901e609b69328f30840b25741548e3723b626e40d180c11dfa09b20d2c5ef051e1ecc8b887b5242a042c972925526d2049c1a781a5040909d68a589c683ef14cc298933483cf079c0e541f5a7e631220f3c1e70c323c6424641e79a06072a0c4c6030c1e072c8f680050311072e06880868313180c3068488830b18a413a81d6825f38140978d971e9503461b0865901a20bbc0c2415b956628dc5b48b570bea48ca068c0d109d603440c480d1199618640178eff06d6194416386e105be174c0e540d1847e521405e891b00fa00bc3fa86190cb2186c3da92150b56124430680d1081e46dc26286c681a319642da40b7956637944764077805e18a417f4017805e01dc00b84f301a1005e00b8a4100ee05bc00b865b000a179c0f3815b0b4a2b6c1b4840f0b5e53cc05b84f523b20b3427d848a816f08c4a09816d098a120ca2f81e5256e150c05b834901820eb48a391e527c1005e03b865b002e380c23a88b883cf056c002842083670ef4816407780ee196c002802f047e4f1c0d9845f0906181c0f3945f03ca4adc93785430bba175c2918349072211fc01a816507f207dc0b5815f03ea0b740a882cd1ab6130c1f583d907de09fa16ec1f5000a01dc11f865b0366181c241945f256e17740f2926f0a460e4423f93c703ee05ac0af816507f200bc2a180350692079c22f92df070646341ec827f84fe236c55e90811da604047e5427f84fe2af413d89b505ba1b9213fc27f075a0c3427c83171da10c3683f830d206d0c5e08094da83eb001403b865b0366181c241945f256e17740f2926f0a460e4423f81f702be150c0fa92df280107d603b865b03660014241945f256e07949e386070bba49bc291839108fe059411f81f702d60fe40178543006a175c0f382a702a207d454a913283ef196c42e41f5800a05ac9cd82cd152a356c13f83ef0985079e32d81e703d623aa0f7cee5205203fc84841b38cb601dc00b81b303ca189c2e880d10cb60014245940119f210820d9c0d1002e196c0028543091650041b2842081a300141b1848a812328ec0d94077887a024432d85b5282616bc9e38d8903e2034456d83911c3a38ac0028efd03ea0ad41a481a3081e07bca36802f030603cc2c4895b136a01da068c65b07910246068936707a2034432d85b5000a0f9c0fb8091091507dea09802f154a45ac25e8019258107be3e2831681a3196c1c581ef289646cc0028091091603441e294328123196c2d785b5278e0e2c04882b503ee46cc2ee80050c46103c23f8f3d02d60f3406d83cf00ee252460043cf973a16244d043cd957a09ec4da808305bb05fc2c48be1159a0b7459a43c9800a50ca18bd3e100ee047a0f7c65b0b5e48dc0f741f792d61692048c65b03ea02440fb41ef8cb64f1ca0985af000a179c0f781d70b4a45bc301937906c60c5c0b5928b091507be32d85af000a0d9424581ef0b490f06147949c85e3183c1788b9f0c9d0946307810b04a10efe4f8858918d50ef62a386a0876f0dbc04341ef8c0607ba1d9c4f3248239d20f7d48511fa23ec21d8f3d09e611fa0c9c36f010e281c0c989870b122c7a0c9c02f06de021ca0986550c52179c1d981930692150c8d9944b034614641db83bd1c6e1bc41df93e5084e4e840f789fc877f0d242a181a31c6e1bc48d9851928960ecca098589005e0dbc04386550c52179c9f2858f084e30dc64181ef83de0b348ec43bd805e4f621dbc3b303260d248d985190a86068c017836f010e4f642ff82431c6e1bc41db858927ca10944fa43b798de109433c43b386c60dbc0439402832717fc1b78087076e090c1d981930b122f7c6378b89084a0ef48d6419393ea064c50b43b3876e090c9f585ff06de021c1d988e7077e285c4e289fc877f0dbc04383b704864fac1d988e70bfe16245ef8b891906109c95e83bd9d7e1d4c3ad871f25721be47a38e3687670d8c1b7808707650ede017836f010e4f621d9c8a30b121e9a1b7c655276e0dba1d6c11f0306052406683fa86df001478c848d06c70dbc1b194850f62492c279816b1be50e1632a85a920b219321c1c0491b7a150a1b7c2c50caa0e0c1b7853f0a86116c45f82ad10bd025618c82530dca0eac1cf80951cc50dbe32a869706de0014a9743838caa0dbc00286290706356c22b85432866079434b438386c212521b9c3a307363b721b7c3610caa00bc31487c909f60b321b1c60306c2183c04385d119f24e821b0c3610c1a180c1624361999600147108490860f0014481401380260c1a04cc01301310d3e009856a868b004c36443438026))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc127824d02221adc35a86d105b60c7c2cf80590aa503a64fd858513f102ae05580e913f202ac10080e9a7ea0316175807c8173084c11d40aba7ea034413c805a814b516c6ab407b86a2072a02fc7bf0e4a1ed438394e7263e1e04a5d405b8396016c02f80b91ab1017e07480ed018e029427b81b100f603140bb938719ce4cac30f8419299253140d182210f6a1ecc3de8247049200b435d875d0d56041408381030156017c030812b022a1acc35b86b50d460bb4103831f01e20de417484d724bd031605280f7000a2f0203dc0a509ee06c407480ed018e03dc34d8571051e48643da87bd0d7648542c692690d5603140d181a9005a01ec0bb8b2c80f7041c0308133025a01ec0e3868c81db03a402d802f014a13dc07b8a47151205dc0d8932b046202e4542823719c20292074c17d01730014052405b814a121402d80e9090e03b40bb8921017243549e388d881db0294242805b01d2121c05c80f727c243549e38ac481d303dc1488bb480b702e40528487024600bc071848501ee055c0768c3d03a21aa4081810701d2016c1578af504864fac1a483a91f4608f40ba40ed81ee00bc0528485090e038c05c812302ae13dc0ca805300be018415781710d521c7c3af810301de03b45628aeb11b237548ce93c50b7210943a9875b0b7e091c3608353022a1acc35c86b505da1b741bc834b0666119420284db063e0b6417e4195814a121c05c81230cba041c35493b702e3048c90a91db0eaa467457541579f2a08f40ab8e5f0d12019496c890482af016c6d1935f251d02e69e3802f017229e407b8a47118205dc0528a2501de121c53584172772382a05cc485014b00bc0528017042202949e38157014a196c00b80b92902180c49a8c71160637846f240b982ae02940fe80b91266236412182d713762c940918483125902e60fe8195014a06dc58080b915ea120c57589a70e3e05c205cc0c7017106de0fe935702ad06560ab80a5002e24d49ab8b0282e307f40ab8b0111b23c4c557415781ee029400b94811781029605280f7178616244d440a581ee00bc0528183126631dc043828f02e2055c0fe417181ee0edc63a41578c5a0522052c0a516da16244c940a5805e02944608a8902f603dc04380bd22c607f432a8250814b091405281a325ca1bdc90a87310e3e055c49c817b1e261bd40fe82cf05a22c24a8c84e682af4b9437c87bf01ee0a3c04340a5a7ea00b41b580a50a5a055c93780bd03ce072c1e081fd08221efc1f482d522c6304c8ba87250fbe24dc17d81810b2a088c2c88322814b02940b8817d926a16344554171851e1efc39287bd0e6218b48fd91e30c6a07f2052c0f7014a1a6c5814157817a3a0c81c40f785d603da091c0c7019a248207bc12301ee055c068869b03fa2c0c49a85ef2899055e09181fb18fa07ec5194123824607ec9fa412381a203dc05e826d057225fa07bc02f0ef2259205cc7a328521df490a8845155d029613e808681371b8c36883230672015c142408181420b2a022c0a502fa140200ec01d03e500de08381d10d51007604d8081006e17942f485eb03d24ab4032924d008a007407b8122803b007431d86390bce18cc2f28a531a0a343468b80030a6a0854507409b810200dc00e86390c7618cc2f485eb03ce026c0b981e902ae05c4956924d19f6379c6d48a53042a02e20b8c5e903ce00dc02d85e70bd6042c5148c4d15362c6406681070d5a4bb20abc593010245d401b809b03d249340f1815f017a007467d8de71b5237047828d4c817327a40668970813717a40f385930c7218ec2f5809b098a055c06080b9247a24ac0aa8165032902e604d8081003a042c0b780b882af020401b801d0c7218ec2f485eb249a07a40ab802d02e234340018d0503c6342410f91d4832b020401b801d0b8a17340b78f0d017105c62f485eb01c5026e9618081006e07a477f836a81034b0c2f385e50bd205c420f81cb1bf20db46f780bd0b7500de2f485e7006e17940b8809b06d900de0b881b72592072c0ca80370752363c0e583a9073a171c70f808101fe353204dc41f092500de9648d83006e026c07f8d3c806f00dc0e541f3803a18cc2d741b7832a05c42f385e903964b0c20f836d1bde0ea46fc419582e2179c2f285e92586107c1b68cc30ade02f46684171803a3e2a07bc01d036e33b4671820b19d103ae2ae8d89004a0e4204dc5e50bd211e4247403780b605c401b8e0d198d00de1cd83a31985007681a823f0bce179428a80f7003a18e42e485cd0c6617942f481d31e4205840b794a7092616a428b401d8136007431c85e70c7618cc2f285e90bd607ac0ca80eb006e09fc18740eba58613a407592be832b17142e694ea813700742e285cd0bca08fc04d8a0704ea068c0f98795032a334407b8d4d054a03fc0b08d8e832b08fc00e85e50136281c13a81a303e61e540ca8cb50b8a173407b82a51a5e058407f8d74832b08fc00e85e50136281c13a81a303e61e5407b85e50136281c2a4801d047e09d40d181f30f2a3c643198195055233520cac01d0b9a171411f85e50136281c13a81a303e61e5415282c71aa216a40b78d451a9205841d58a99032a349a163c01d0b9a171411f85e50136281c13a81a303e61e5415280ff058e05846c942c7803a08fc2f2809b140e09d40d181f30f2a3c6431982a98b52) (ReplayFast.packedGroup 6 0x140d440f78f6a485407b41a983ea025a0c0c045176e304c5af4097805e4efc04b81e7005e006414787bf0e4a001417581a90305025e04b800501cf00bc9df4097805e039c04b82ab0031039e073802f01e616244ac40e7805e079c9e9802f279a17bc01781e70306011416a8cbb0c3e3a048c088c922ea1ed43df84c5099e016c0c087070e4a12d498f8223117a206c53e82cb01ce083c13541a981e616249ed895912b63c4c4b841a595f62dfa062c661018905d66a1805a824f0fcc09140c5851e1efc392931f0b66049a022c0c50089051e252805a82234bbc02d405f8be611a2022c02f03521a6c14787bf0e4a05d42c682cd00be01142c58213097a04440a3895b042225c20a3c1a902ea017c34d80450b16084c16684bd02221634085822511421f4c45a9369028e0692112c1a90d360a3c3da921509be0112101c4150595011602f81a9059a011431486550f92325a022c1a90d360a3c3df872502ea16344c5889f23c605ec18082210fda1ef4398810b133e072c20880450595017e0d4869b051e1ed43aa921502ea16342c2820300be227c225895880bf06a434d81750b1a0a3c3da81e70b0a080c90a805f116a53b44b8405f83521a6c0ba858d051e161410187bf0e4a017c4ad82119e26226a02fc1a90d360a3c3da92150b1a091497289a700be22820d4c52d04224854376828f035216340178ef50b0a4efc50c80f7133506a62c686930a5a1bb436181e7068e183c32a802f0c520a3c3d98211242a2ff49df85f10a36211493080c108462a4467281a9299e009c09682f084231ed414786ec82eb14b434d828f0f7e084401782cd044a05d49df85850b1a14b496588af14320fa44cd4225805e162c109c69b06d6068c14787b5242a163423385a0842316342968288841b09f413983b884074f840f389610fee27a40d286da838f0df41bf83be830b024c0dd808682fb0d340e54155838e4a6a098c0211945027e21884bb1ae6027a092c2251b49027e25a82b702a100fe275803e8127024c04f83a507323da485c82152209027e0c2820d073e3d8c10a90b48127024c04f839b21fe42cc10a8f60813f442485d82151edd024e7b39103042a42da043c087211e426c1cd9088810f021c845839f2109021e1d28399212500fe00b84850c0600fc32e8e2b072a021c10185b4810f12e414f4085a2de07c4094817c807f024c01f8485090e00bc9ba9197255a180c28293b30b5218a400b8e2b0d2e071c0988086807f144c2828eff007d01261298083024a0ea40808084807f180c28293b302aa16a42898485090e027c01f8049010d0496108821309320492109c3731dc9084676c839b1dc10556301802f0c5238841668154841b42c410a8f5e840f3a2424c8ed88407080c0f586968407121c1b68201870e072a0c2d101073e43f2043c0930c060a5c9e3818503e101de97a8017177a4bd4043807703fb18641b18278810f021c0178a45051e1ed490a93e1019a2114595407791ea0064017810b148a031c6f68b2a803b007403b4185803a06120f9c01d067500ce00e8032838f007469441b7803a0d020d8c01d12d906a600e8258833b00741134195803a0fd20c5c01d0ec505f600e826282eb00741894171803a1d920adc01d0f71055e00e86d4829700740a54155803a144209ec01d25d104b600e819c8257007431f4123803a178a08ac6011b89044600e872a821f407c84080ff1da502f637886f722e21cc4322922512a901a664791e11525019e0af8150803301f40028f27010e01f430c8363000a00bc69a922720e2164c20781a3021e3bf425e8f3b017a511400c80c10c3613143da87bd247a4854398806904ca238c033410f860e01f603e808681a3117c96d40b7803a501c131407d83960ac408880b700fa03440878b1914ae3132087c5ef00fa034408a87b5242a04ac3de87310f6645c43b3812300b648cc576886f24f60304096810f023d04b603e8aed0592034408a87b50e0e12ec0c5815502124b840ad412b918a4d8c2944123803a034403e81150f6a18640e88aed0cc649ec1908a3c816f01f406880b7142201f4068812c816f048c05b805b00fa04448ff87b50f664854383875d023a38dc2408a4f13de02e45af4123823a072c03e8111016e016c09180d1022a1ef439887b30df645c43da87670bea090c6ed812b021e4fba096c589193d043e2658d6d021d04ae90a8e370e0e323450080b90291043e26591e717ca242c6a5941505c2100420a8343063e04f435a810f19ea12742bc842d078d048e068807d022a1ed490a884524f601f455940b780fa044406881150f6a485405b884524f62aca05bc0d100fa045405b87b4822b47fc78d40b7822201f4068921519ee176c05b87b323fd02de05b89af0582176a088c2b100fa1de44b4405b80b6005c10641058de6072a081c425045e4672076c24305ae1bd2074c2fb05fa08b420680a1068902ae00b8c4880b74fd402d81fd03ce0d8c101805b27ea07f40f383630b1a03a202dc0ab27ea021c02d8589132602ac4d493f50216458c14787bf0e4a4c7c05087fb024e088c02d85970595016e9fa828f0f7e1c943d991710f761c643da8707242a042c13e85ef0156016c0908bc316da27ec98f812724aa08cc11a840d005e03b4079820b25c903de972824500bd03b616a94bb0586)) (q (ReplayFast.packedGroup 6 0x493414c8092808f00f479e94850c060e54023868908a201fc00b802f1d1a072c07a8385012903d600b86030c520212023c02f01ca52141ca81cb007e1954314804703d607a4926816705320b343e484210309024e04981ba808f00f479e94850c060e540e5807d00b6005c01f802f0c520a2c210801d0e2e23bc156816f009200ce023814f0065039691a803c818b00bc3148d8b02aa0a8c072407d807a01f400b89d680ff18a409681d680fb00f4a42803f0e6649cc245403d803200bc01e80458b12011201ec03d0caa1624016806f012e01fc1b189e103121b840628189005e03d4068935b021a01f4276805a807f00fc02f40bd8826072a00ac015017901a600a80688217005413840f7802a0d6207ac015140903ce00a8a0681cf005434a40d1802a22ca062c01513cd029600a89b2812f00544ce407f802a261a03ec01513e9011600a896e803300548f68045003209e2037c0152741011600a8b89005e0054079804512a2091406382610dee1cc435f8005192605e4352813300b64e8403784b119be540a022c01512a2091406382610dee1cc439486bf00323294628919d18de001464986a703b2489402d810906aa4e8200cc0151712005401780f3048a006402f8c93008a2f7c4a880c70d4a098402d86f70d7e1cc4a0f810900fa48a46e8407d802a017c649801912a200bc0798629163e1e8c637860d09da370c6d781f307a1017e002802c80a315b40e54045802a00b402280051925011600a8b89005e03cc00c895102f6011462888a3031253b48398df71bba485402d810918de1c7c98084ed07860bf2022c3630059006600c803d805a52140c9402d802a47b200cc015274200544f091ec802b025c028836b08ee017c07b807d031a011447c809700a20dac017879d0032042c13e802d0886186403f80a5072215140e9906720c2422c0c881c9092200f436986d708be11e4357919b1ff60d6c00a80f0814b01fc02f80f700fa063402288f900a20dac0e5861901064ab4957407f80be03dc03e804511f201fc052809700be01441b5837506ce0f9c07b818d0396019437240a5812e017c028836b003200bc3ce8367299e03dc0c6810b0c32184c0e986d91b2204f4248845b01ea1bbc0b38f2080ff025c02f805106d60d9c07b807d031a011447c81370f7a1cc400c810b20c20294207807f1e72140410d8a00814b025c02f805106d612f48fe407d80be01441b58097097a107c8fe809700be01441b5802f0f3a03dc02e8b9480a3014400c810b005e017c07b8097062a2e52028c0a500fa029402f802f0cd6031401780a513a2095c0cd805102524b6c30a81f4818b029404b89d725524b6a052c1a301ee025c00c83b70216031406880e7236606b43a880a50711039e00c828f0f6a485408581a3012e186429d80e704be090418a8e270921039e062838881a3031400c828f0f6a48540d180c104ca0e22062c019051e1ed490a80970f622a940d1805f01ee00bc30c8efd06ca0b1447e8f3b0722072ca67861501ea063406082a1010609948d8409fa0aa44fc24c913880bf025c00c81fd01ce0d9c1af94cf0302034410881e7051e1ed490a80f7008a340c20f818f25ca068c0d0916b013e048c02f89ad018a284204fc0e70032042c344815280bf025c068818100320a3c240804503ce07f4073836706be533c10887b30a3214ac04f811b00be016a0d0c1a10539063e0fe841f03ce006407b802f008a292c0628a9a8303079c02281a48237025c0f380e703fa0d9c10880d100320d7ca67809f00b6074c14787b301ee12047fa8180813f18ac218860b027a0a4c08d809e81a306a42c481e701ee01144d68203039606a406884c503ce011410881fd012e039c1af836700320a3c3d991710f761c643da8707242a042c13e802f24aa25a43ff8a11299e4b941228ded0c5207fc01c9485141617c428e9279084602b4091852b031e06ac365925d06524a641bd85528407079c02289968353079c0228a0d03ce011407b8bd5005e03cc6448b7f1826327c00c80d1098a3c648a08c6481a303dc0f3804500320a3c3df8725035203445ea8c89042e2832068c58903ce011400c822501a2016c07b828f0f7e1c943de87310f6a1c1c08581cb005e25a43ff89ad1402282c4cb89430be209148da8501060207fc264820281a3034404b81e700320a3c3da8707005e0114977810914aa079c02281a5012e0064977810903ce03dc022828f0f6a1c1c0178227277e162496593fd197e0a34508422781ee079c0228019051e1efc39287b50e0e48540178bd501e6322450692e51992082ca2a4225812e06a40d1801903a607f407383671c5601940f8823103ce006414787bf0e4a03dc02281a527de4c7c96542138936016a108c21103fa198420f85ad0032183c30985a48423006430a92da80bf017c63440e7812e00640fe8211255203040f380450216039c6f681a481cf079c0734211a5b607f40e5841f15ba233c9268669070d083e218805a8353079c0228019051e1ed490a802f035107f607b861913ae0edc13c41f582460064085831483cf07f404b41a9834a4b949df40f785d6006204bc01901ee4fcc04b40f783ce03dc62989e881ef0a3c04b81a90b120bac9f080f716b106a614781a903ce1864175827927c207d408f87bf0e4a249c789899083eb) (q (ReplayFast.packedGroup 6 0x6761e582a701ca3cac0fc4199848a090c55d419780f64faa03fc119032e04cc03f41979dca3b8424c8e8a8287050c0c1413580d21e7c09a41958042245c3c340a7814e06ba0c7c66902ba011205dc01513b602ec22e40a7814e03740728eac80bb01740a94045808a06040c7819501ba01fe03f8e8e832b452424c9056831f043407a82068303060408680f51db9060677780dd2299011608c8c07023601120b7ca91002a0cbc973812d285904d6761810b80d2042c88d4129821a155201bc0cd006d0496298933081af1f1454a89b50192035a085c10d223103fe07280dd1d8503ce07b8180812704d40c6402d802e00160168005002a024a070c5f90c921314269811081bf207c09284c509a6042408840d5841e063a002c02d000a124a058c453026a019c0c7407d824625147dd406f8f8249bc1b6406980d203dc0998ec680d305bc765404d848617ec6a74015802a03fa022d05d22ca12648af40199cce3fac07b8fda802b120c03784830032005422d87b1000a01f470e89030722037a00ac4830032007477e80f301c200141b2807d094601340d180c110c22b6c8d980b101aa0e442e880df16ce011469a84c504ca164c00a806881bf0a540c6810b20ea41dc09492ad1d3101fe77484991ddd006624182eb01fe2a9407f801900df34fc037401981be034c00c802f0b1201fc02240df81fe00bc03e80de81ff120c01640a7a0be3aac07f9000812f025c053805a80cf019c88f41939fca3fbc24c8f8e830b06f402d4181a0ee03fc809414f9f86053c7dc879f1f7603dc3448e5e829f03941ca8fba8263025c0a341199de626fc7494117822e423c84d80f71d45045e08b812302663a9208bce9f021a424a045c10d02660462038cf5721e608548554067a2461264828405d883a04cc29e40098302005c0c0848704ee002401ec195030100260048193097e053c01e92e7052604c41f892e7022e019c0da403d830200240c98199097e053c3028689090e15142af856500ba00bc9839203030a007424185a903b6009c698807906e2116c043818f07b20fc4035811705e609544da803d00e2022c0cb819b9da603dc8994197824222c4065849921ce3d6c10e868e811740fc8228f23043a4752038c0031eee3f2c7e28fc71f0e01c47d8405d804a04b40cb805d0b52022a0ccc14f03021814217916b26be51620cac48326bd00260c0814f0c0a388422884571a6200240628169031d00260048181005e4c942438194801306042418487003a28543448d31005e00240cac421059a1c5a0c9c181090e0d9c210418f8132051a0c2c15715be058496f8a5a829f053c0c0c02d06ca01ba0bdc4cd05ae073a0a7c483002e00740bd827d00be103c1a4802f0d1206040c2818f003a053c5258a9b030629f416b941701b603bc36287cc829f17fc00e8243029e01dc62e8c6905ae05fc6a785492929053e00e80db029e2f6464688211705053e077824303262f2416b94e9040a1b1438092150e421c0c16982fd0202053a0c9c0ef0486007413e8dd92a11063e1df8c9b190e2a5c5e984cd048603bc792418580a20efc00e818517ba06266488821170d06160c28bcb030603bc3ac8782830b133400e827d0f364bf43e7873109fe28ac1218b2482f74f1c0bd868903030ad42b1417b80be05ec0c08483002e00740c28ac916322be40bf819915650616028817a8303005c0288b0c82f7017c9e38b0f003a2c7432d8483077e133420781fb159644dc3bd878522e21c94636873d28a9017e243805e82df048c8924167891e19740aac48f149a189a0a7c3af039504f61d881ca826f0e640e54133873e072a094c39d0395048e1d081ca82370e9c0e5406180c2072a086c3ab039503de1d181ca81eb0e940e540e58736072a06ec3a90395036e1c081ca80b7129c02d40d18952016a062c4ab00b5029e277805a814b12d402d40998962016a04bc43700b50256315805a80db0cdc0364093802e0b12043c629134502163bf81ca81074b9c0ce4045808a006203fc01d01a2025c07b9151014901f600e82788093196c00b8689009207ac31385d3255a4b044eb40498d12196c956848700ca49346a1801f0092113ca1e943280930a6ca19403da1ee413424c90f8803b00749e3803c808f020c0e5403d805a0dbc00e4033a55a1174245401d807e00cc00e848a80670074072803d0c06005ca42803f0caa00bc31481cb008e00cc2f0843b087211bc8c9864b1b6a25ac313807f0b52031402481e9249a1a2414c807d010a229c9ea8f98810b035c0e288c70ada231203ec8f9085625340dd40498caa521401e80170c0600bc0728f3d0c52011c019846f0c9625ac00e843b0bc210e403e91931b6a01fc2d480c50396016c024862927f629c40eb808480ff180c32a86270396005c01f8629010e0db41848195098229243724047836e0e42019c03d0c0619541d9401d807a120c01e896b007a180c9019485007a180c1ca81cb002e1954017885d003a3a34228868900fe02543018689070a03d200ec02f01ca00f4a4286030396195403e803f008e2174156801d072a016c00b86290c82021c21083850e2e12f41fb924d0066020c06d8dad0126048406e822105ee02643a580a700ee071c373871105ca0b9c07794270576402a049c8f9085615b4129408783960e1c04381eb03d2) (ReplayFast.packedGroup 6 0x4044072901a80db005402492ad00ce03ec0a74065a02641dc07d8fba809300bc7398e8d24160054033839501fe27aa018c01d0062019c032845f01b6012458c80510aa1019601881fb037631a4028858d27e2406a024c45f01b603bc02440318062019c007802f003a2c7464d8a9f048606241df8015189e01eca344031806201dc025c1bb03f500c6018801d009500c6033801d01de117c01880db00930e54809401b961a4d6c62e400f80ca06bc1ca8049001e00bc02f801b01c608e40b08062801f017c017801b00da0c0c463803f125601240d780b1001e0244039854b2035024604890128163493401781dd03c204bc4534091a21a058407d907680e7231c06d854f01f61e2c03b406d805e017c00d80e3035e053a024c02f00be006c07181af007e053c495830305ae0124064816a8037006c03981350a2614140d780650f3e017c0178e73012227ac03680b3042603cc4d2407380ca006c02f81c7005e061c05885d1236639cca3987350f0d006e344801a80cb017c0d781668037017c0d7803f038e0514106806502aa006c00f839300e6075c01a81370432035c88941d780ca007c0d7805f038e05541c992ad03c200fc0a285130b520d5c0eb8f0a841b00fc0a2924d0436144c9568da1041a3c2a10dd2ad249a391c10d4137a21604dc886421b9b4200d401f8145249a017c017821b22163d447db90a907c2257c06689ca843700fc926820d825e074a0b4c16902a104d602f81af038e055409a41f5a2261a24761410b81463e9c08541cf841a07d457441a9898e134c00b415b98fe099c0ad40d7839e01ec0ec40c38352035a024c1a9018500160248004841b06a4106421983520aca10bc1a9047902a60d480a8810f06a4043421584d20012108c1a907a5082e00281a90c6d08260d4893e840f06a45154205835210aa101c1a9128507fe0d4827a83fb06a439c41fba40600120fcd351000907d60d4827283e306a452441e7835223e20f2c1a92595076e0d48a9483ab06a40ea41d9835237620ebc1a90f35074e0d489b4839f06a43e241cb835239b20e4ca430009071e32e8004837f188c00241bb8c0e00120dcc605000906d60d488d0832306a45e5418d83522f520c2c1a9120101de0d4807682d706a49f0414583520bca092c1a9179104860d4818c821706a452840f1835225d2075c1a9159102c63138004815f06a44ad409d835226b2035c1a91355014e0d48ac6809706a4568403d83522f62018c1a917b900a60d48bd080431894002401983522392009c1a9166500362998124800700d40068fb51fd6004c0f181e91f5a3ea410f8191249a000c56a85751e5a3f6c2a28375230a0f6c8ea4013800a00347da8e67013a014c00980af00323fac00a8035055e037423a8fd31fd20cd43c8836d21b24fec014804b22de0f646c48fa900063fb410a82230ed9004e7f5801300623f6c0108e6701ba00f4245403186ee004c00c4021800a197400685b4802700d40f18fad03d23ea40c8800d1f6a087c7f5924d00062b5479685750a8a0e547ed400d800a00d40068485090e07ac7338feb005a006406e86691fa60cd477b400d806a077c7d681e51f5206440f580310d0a497400980b11efa00347e481610631004e00281a9006a077c7d681e51f5200c4342925d01e206441578d1b01d603e40b6816b00423fa47e48013045610141048623005a01ac7f08545272903ae7be801d000a06a401a81df1f5a07947d4819100621a1492e800d1f920abc179403181e200d40f58e671fd600c40758019007b00f47e940f1806a07ac0308e6681d700d40ef8fad03ca3ea40c881eb1cce3fac018801909163f4c23c845f066a3df418c816102ba0e447e48f8d0a8a08ac96640af815e02c623c8018815f00640028035055e3ed4733809d00a611d47f480af1f5a076c0758fa91fda088c20682cb04163eca057c00503523fac73380dd1fa60cd401a8625090a005468d81bf03e206e43e08319031a395410c8dfc812706a404940a38352287450f408d800a0abc0b2816d030901c632d800480df04e40954067a3ee001201ac0711d8e01bc01a8669021500d6017803520f6028c038840715820234283815d00ce0342046c1a900de00d483d80a300e2101c245818d02c602c2037c00500e2028c203802f006a41ec2428015011a05149ba815d15823b1c892810b01ba11d42388391222a016c037804f1bf9028e54e8035805e01c476381010ab23efc01a810502da11e4334816500ce04449ba838e811b06a401780711d8e0634071907b02023efa038c071011a2cfc9568fbe811b06a4002802f00e241ec9568fbf011a00543038485028649340bc817f0186028c313408d800a4f1c8f54071800a01c432e848500ca1a2400f9115090e023488c815507250236072912480e34934038802900c901c60d48f5702c2443c0c68121011a003c0ee81e121e601c4110868e811b057c80b8161221e057482880af0d1244540468da121550236140833d011a0c9419386d72232466c1c7845f01e1044e6ad8004802f06a40028bd10cb6005c64693b7005e32545888183048606d400a8c610292044c50441b5823e01ec08f818302864faa0c7d35f0cd20e3c00f833f00ca063c0a340ab815600120d7c485000906b61578004835307ec00241a3a78e00120d0c11b006d)))) (q (q (ReplayFast.packedGroup 6 0x940a2804b008649346d0804f00421a24011404b8096045a028c045002a00bc3348087036101360228015005e01341cb8393010e06da026c025028a00540268051022e012c10c80571dc604047ed405789f2006c0808ee48097015c27c913f009644ca02bd131227a03dc7684053822e147c045825280a301c4014404d80e2116c1008029808616d2012c02500be07fa012c015005e00a403b805f18c200940c140298052017c0a48145002a00bc00b8183008a013402880c102ea28540d4912d227e039470381b122650146610884502121bc48b880e0809b005422b845126be002489a8039227e06a4231805b204100e620580788053017c014802f02c600e40c1402980be0af402f8029007352cc0a48145002e17e401c80df009a17e421481a90e8e44fc89d8649026636ec3e6404d8462005c0a4811102124ff438787d127da191a01cc053168e377c08892970df900a626294b3007200a402980ef029900e600a8a15041e0264262825d028a005c2fc86490f961f4490a872505a60bf406080fb08ba05b498686892042022c80e402580be009401680151386017c2c28025805a005457e8c6518be05fc07681a713e5002e0be9468800300b40d1811d005e23c402680390a9e152400580010a36090c2fb854500a2190c14080570f561d7c2368077002a0164012816a80af015c0b5842500ee01640124057802a0e54815816d22b90146026800100ae090c37e805100b200540b5824328d1015e026800b00ae1a043e889c902d6005402f807725fa01aa02bc04d00ad016600a807b02d5015e121921523b6015c066816a80af0054028cddf00ed013601c854f0a92015c00580010b36167416b806529d2016438f8721242a1cfc71b91db0a6e03f409e403980160004121859b0b3a00e48d78617009900e60058001048600e40b5807b004b097401293ea80730004028851b048617dc00a807701b6154c3c686810229002e2c680018b2a0004016818c800300b416b82430b2600048d786ff0e420bec0388d5480030b5c12180010e121c1c8e186ff0e3e018a000c5f70b3a166c00080570a9a002c2ca80b916fd002e121825f01da1e0ca3c87ad0de208d495c867908c205fc1a28497084e4b845ab801516bd0006000802d01390006121859d0bee0b5c01c80550002002c0448ddb0f061bfc0d587210d9e242417d403985ae090c2cd859d0bee01948d7854d038215242a780590e3e1c8490a87ab0e7e098471b80ad007206ac365831d06620184195813c80cb1bfc390805985fa020417d404d8a36090c16b85f7009a0a1c38086ff0e321c842a982fb00b20202031c1cd04c1003e0ad800e80b70234007404f83c6003a022c1bf001d010e0f5800e807f16340e94025819a02ba001c0030037006c099810d1cc5006e0128e6a800f001c090821700be00b400d86890a1a06bc283818f010a003c0dc80070242017c016801b06da085c28681af0a0e063c0ef85650bba149c1ae83ba804b048c7ef401b801e001c09082170a1a06bc283818f005e017c071803f035a151400d820103c607ac0f4816101860084011c02301ea03948984023a25604cc8944021a1a63d74857869921f5007e00f802101ea046c76a40219da2037489e401fa2563b34086912e800f061c0168007002a007c4c4815d012e003c0d6802f277e0474a358c48803f058c0078021003e1304052850f0276010c17c8044803f003c00381ad004206e400f842102be05740118db5071a16c2011c08702960fda00fc007003e0574017804f1b6a016a00fc00f004a008c00f8a8b02be020c0ef828280b7003c0988045249a07ac3d28158809f005404993751b6a04c404992ad0089012e09980f71ddd001e00780070842122c25f81ad003a05840b1804b0d1250e49af8451028e08440d4815d006301fc018916501ee4562025c00f091606b401781b90036218c0d88201041600ca003c00f091612fc01081b902c6001c0ae81110096493400d814b011e14e2025c00f035a00bc47783b5009e2a440f992ad02a619b4072841a800f003c00e8163035a0584010848b097e057c017802d0372116c56f815726be11441b3814b022602dc0b78139042602fc00381f91bfa16a4004809f038a074a00dc15d249a006c10040498006111c3ad86ad020e012408d8fd68093000c0868106806b003c0d6852d0239003e0d18067005a003c01781fb037647ac0ca80f8806301fc091810d22aa457424c905a803719a49af804501a1003e016804b001e00d40188067005e012400d807702d6016c53191a50151016e0c18191024a146c081401b809200bc007803500b6060c08f814321aa006c2c689ec80b700c4024803502f6016c9a68c3e80b700bc0bd81ed25ed012601a8031001e00bc0248aed01d62c3457c89b1144d0126024858d01e10126018800f005e01240c18a2302fe028c6b44049806200d40078049023e2bdc6ea8148809301242c6897c809326c45784035802a00c4033800f005e01241ca805b006a3a349568104806b00d400a8395024201f400a839503f6174c48383490d1201a40fa405b801e048425f864102c2058c017842100e207ec0ae85cf0ba6016c10482e300c63f0426581fe809300540338049072a4ab4344806500da41d4072907c80db00540338049072a4ab4032868900da) (ReplayFast.packedGroup 5 0x17fc121842501de036c4e983e28057001400e81a3005a00d458c802515da00040e880298f9607646d3402780024512012c02d277d008e0bf844d27821d54094400f800a080402e8e25001e006e0b6801a80430014055401f85ae476c378921522e21bec38f936f264e0bec17e8001081a088c050809b0af90066002912f18fe3f3200ac177006d004e8ed92150e3e1bc48b8802b264e4dbc16b80e8802305fc0d08cea801303747d14005803a068c00a8145004a0014003800902c60e540088013099605740884011800a009427b8121097e00540b18009000e051403883950022004c263809500de0442009c01f226644fc34480e5225900460128005005e00540b18009000e05cc03b83bf15fe2d9454091ef049617fc3828d4f23ba1c7c39186f50212070c06587070e62044415f84fd0a5e53ba004c03f005a0762002c0050026004400a8025028a006422d84570012094c02d81650082064c04f811903fa0404263909c803f066c89f4019802a008c0098045004a05140bf817900ee008400c84bf003e02ec263810e803300640c28a630369008601081da804701140178047063606c2010c01503fa004c0228025003e131c2c08021002600540fe8025008a007c2638581097e02ec01781ef04325164011845304a603dc0728edc804712fc22e812701a6096a00fc02f012a044406a8175027e07cc0e440138022011400a802f004a13dc0b68a15012a0264107802d036201e401c81f308ba00cc0238013021607640bc81db01a605c40e981a7014d004e00a802509ee004450a8099041e00e4022802f012a06c4019804708ba01e40f9802d02fe07c4060802509ee051406980d9004e04b4a2c85a50366081c0e5819f0025004601284f7002a007c50a8099041e0044344803280230054022801f004a13dc50a80950042080408b845b002200b40f84011802a28541078099012a01c40b4802300220312011c1410255008601781b0803f00540228025028a00842ec85dd0bc2114422981bd086a083c219801f03fa131c014924d009e008ca16803b03b6062c0ce40298302094a011c015028a009402280210bb217742f0845108a606f41078433003e49340278e47285a456c0e7818b043202f46c6401f803e013ca16818b0046420c81080fb1f9900860178025028a01c401084bf097a116422b80310052007a018c10b03b6073c0bc80c7017a3e7a010c015004a0134028802103fa012c08b820102f2116c0ed801b00b605942638151002200c200dc05300360c62025c04d00a2008400a81fd008a00948f58043249a013c2b2832d0d12175c09381db02f201d40e940218a8a)) (q (ReplayFast.packedGroup 4 0x560388214801b00144f1400b800a311a004c0051891000e002800900060db401280e3001602ac067807b001a3f5a005c009000607940d18021003a0094066858b11aa007c48f4009800a000c01280ab00122464005824303462372004c00501c6231400180ab0012001407188c5000602ac1b681e5004a05dc21f8f990b82085c0244009800a0794000802502fa2f9c0bb8015000e0022001c005004e006c001893d0002251c00381e5004a02ac46280e303ce00dc7d180dd0045000e00280010036009c4a38007083e3bfc0d78ce10052010c4628002804f068c002801b015600940f2801d023a514c90a871f02ee38649f74013a6b6004a00dc01b004e048400280010156009446380e3040a00347d140278036001420f8001035e33841ca8043118e000e0718002803700140038027083e06bc6708eff0086038c00d8029a61a19a44674027800a02ac0f28007004a01ec013858503ee00144a093130045009e2c28025004e033c00280e303e23e8a013c005004a25040ea931301c63e8a00bd39f06090006000802b004a005c002816b0b1a007401389e8802f00040158025002303341218196800300140168c49004a00ac121801d005a0334018800118d200f40d7801727d607443be8010800300940e8802d000200740d180288063) (q (ReplayFast.packedGroup 3 0x35bc0cf94771506080a000c001000e06e400181af13ae107c6708eff008600a4007400583ca002c000800900f6007401281a3002a00342c681d3019a00140118018801b068c03d81af001a069c066801f252216142128afc801b068c03d80cd002e007c37b826f01cd002e004801d004a01ec0d1819928d100060088001001616340064011803a068c01281e50002004400d888d162603340f682290025006e01a8011004a0794000801b28f21eb436680ed0b0a1e0c20682230142015405a82f4803700940d381e5002200040128801133203340f68a750025004601280011936004458e400f80e2003a002c0050759) (ReplayFast.packedGroup 0 0x5e00b401281e5001200740028001019a4fbc0d2824505aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34019 : (runProg 6 (evenMask 217) (s34019,get4 s34019 0) p34019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h84 h86 h93 h100 h108 h116 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u85 := (R (R (R (R (R Z1073 u69 69) u86 86) u87 87) u93 93) u117 117)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s34019 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4233 u86 86),Z7207,(R u1 Z3 1)⟩,⟨Z1041,(R Z5292 u86 86),Z1041,Z1041⟩,⟨(R u7 Z1987 7),(R (R Z5689 u100 100) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),Z6576,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4635 u117 117),Z7458,(R (R Z295 u69 69) u72 72)⟩,⟨Z1358,Z5389,Z1358,Z1358⟩,⟨(R u108 Z2269 108),Z5831,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3339,Z6764,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z557 12),Z4990,(R Z7710 u116 116),(R u12 Z557 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5481,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6108,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3577,Z6890,Z3577,Z3577⟩⟩,⟨⟨Z778,(R Z5216 u86 86),Z778,Z778⟩,⟨Z1773,(R Z5575 u93 93),Z1773,Z1773⟩,⟨Z2735,Z6316,Z2735,Z2735⟩,⟨Z3762,(R Z7051 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4299 u117 117),(R Z7263 u116 116),(R u65 Z31 65)⟩,⟨(R u7 Z1137 7),Z5317,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5726,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6648 u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4924 u86 86),(R (R Z7502 u28 28) u85 85),(R u7 Z342 7)⟩,⟨Z1391,(R Z5413 u117 117),Z1391,Z1391⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5864 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3390,Z6787,Z3390,Z3390⟩⟩,⟨⟨Z652,Z5013,(R (R Z7757 u28 28) u116 116),Z652⟩,⟨Z1657,(R Z5505 u117 117),Z1657,Z1657⟩,⟨(R u121 Z2535 121),(R Z6164 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,(R Z6922 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z859 u85 85),(R (R Z5235 u86 86) u100 100),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1825,Z5598,Z1825,Z1825⟩,⟨(R Z2850 u56 56),(R Z6364 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3823,Z7079,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4391 u93 93),(R Z7322 u28 28),(R u65 Z63 65)⟩,⟨Z1235,Z5341,Z1235,Z1235⟩,⟨Z2131,(R Z5757 u117 117),Z2131,Z2131⟩,⟨Z3211,Z6715,Z3211,Z3211⟩⟩,⟨⟨Z440,Z4944,(R Z7588 u28 28),Z440⟩,⟨(R (R Z1470 u30 30) u61 61),Z5433,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z5996,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3458,(R Z6840 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z686,(R Z5038 u117 117),(R Z7796 u116 116),Z686⟩,⟨(R u65 Z1701 65),(R (R Z5524 u93 93) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2611 u118 118),Z6208,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3656,Z6965,Z3656,Z3656⟩⟩,⟨⟨Z932,(R (R Z5252 u86 86) u100 100),Z932,Z932⟩,⟨Z1885,Z5626,Z1885,Z1885⟩,⟨(R u57 Z2947 57),(R Z6442 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3866,(R Z7134 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4509 u100 100),(R Z7409 u116 116),(R u12 Z159 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5365,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2202,Z5801,Z2202,Z2202⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6739,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4962 u117 117),(R (R Z7644 u28 28) u85 85),(R Z488 u76 76)⟩,⟨Z1571,Z5458,Z1571,Z1571⟩,⟨Z2428,Z6044,Z2428,Z2428⟩,⟨Z3521,Z6863,Z3521,Z3521⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5198 u86 86),(R Z7840 u116 116),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1744,(R Z5554 u93 93),Z1744,Z1744⟩,⟨(R Z2661 u116 116),Z6260,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3719,Z7011,Z3719,Z3719⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5271 u86 86),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1937,(R Z5649 u117 117),Z1937,Z1937⟩,⟨(R u121 Z2963 121),Z6508,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4091,Z7158,Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4251 u86 86),(R (R Z7228 u28 28) u85 85),(R u1 Z7 1)⟩,⟨Z1049,(R Z5297 u86 86),Z1049,Z1049⟩,⟨(R u7 Z1995 7),(R (R Z5698 u100 100) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),(R Z6596 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4667,Z7463,(R u7 Z303 7)⟩,⟨(R Z1364 u28 28),Z5395,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5839 u117 117),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3357,Z6771,Z3357,Z3357⟩⟩,⟨⟨Z599,(R Z4994 u100 100),(R Z7725 u116 116),Z599⟩,⟨Z1638,Z5486,Z1638,Z1638⟩,⟨Z2489,Z6118,Z2489,Z2489⟩,⟨Z3593,Z6894,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z794 79),(R Z5221 u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1790,(R (R Z5582 u93 93) u117 117),Z1790,Z1790⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6328,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3784,Z7060,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z35,Z4319,Z7275,Z35⟩,⟨(R u7 Z1145 7),(R Z5323 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),(R Z5734 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6668 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4928 u86 86),(R Z7522 u28 28),(R u1 Z389 1)⟩,⟨(R u84 Z1422 84),(R Z5420 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2345,Z5960,Z2345,Z2345⟩,⟨Z3433,Z6795,Z3433,Z3433⟩⟩,⟨⟨Z663,Z5019,Z7769,Z663⟩,⟨(R u1 Z1666 1),(R Z5511 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6176,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3621,Z6926,Z3621,Z3621⟩⟩,⟨⟨Z884,(R Z5239 u86 86),Z884,Z884⟩,⟨Z1834,(R Z5604 u117 117),Z1834,Z1834⟩,⟨(R u120 Z2914 120),(R Z6394 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3833,Z7090,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4415 u93 93),(R Z7338 u85 85),(R u65 Z67 65)⟩,⟨(R u57 Z1245 57),Z5345,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5775 u117 117),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6720,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4948 u117 117),(R Z7592 u28 28),(R u12 Z453 12)⟩,⟨(R u126 Z1542 126),Z5437,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2403,Z6004,Z2403,Z2403⟩,⟨Z3472,(R Z6845 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z691,(R Z5043 u117 117),Z7803,Z691⟩,⟨Z1712,(R Z5532 u93 93),Z1712,Z1712⟩,⟨Z2620,Z6222,Z2620,Z2620⟩,⟨Z3670,(R (R Z6980 u85 85) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5257 u86 86) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1895,Z5632,Z1895,Z1895⟩,⟨(R u121 Z2951 121),(R Z6452 u85 85),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3881,Z7140,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4547,(R Z7427 u85 85),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1319,Z5373,Z1319,Z1319⟩,⟨(R Z2213 u44 44),Z5806,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3318,Z6745,Z3318,Z3318⟩⟩,⟨⟨Z493,(R Z4968 u93 93),(R (R Z7658 u85 85) u116 116),Z493⟩,⟨(R Z1579 u15 15),Z5463,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u79 Z2434 79),(R Z6054 u85 85),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3546,Z6869,Z3546,Z3546⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5202 u86 86),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1757,(R Z5560 u93 93),Z1757,Z1757⟩,⟨Z2665,Z6276,Z2665,Z2665⟩,⟨Z3737,(R Z7020 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u84 Z1010 84),(R Z5276 u86 86),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1954,(R (R Z5659 u100 100) u117 117),Z1954,Z1954⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6528 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4191 u86 86),Z7164,(R Z4191 u86 86),(R Z4191 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4267 u100 100),(R Z7249 u28 28),(R u1 Z14 1)⟩,⟨Z1082,(R Z5302 u86 86),Z1082,Z1082⟩,⟨Z2035,(R Z5707 u100 100),Z2035,Z2035⟩,⟨(R u121 Z3058 121),Z6608,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4691,Z7471,(R (R u7 Z317 7) u15 15)⟩,⟨Z1372,(R Z5399 u117 117),Z1372,Z1372⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5846,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3375,Z6776,Z3375,Z3375⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4998 u100 100) u117 117),(R (R Z7739 u28 28) u116 116),(R Z621 u15 15)⟩,⟨Z1646,Z5493,Z1646,Z1646⟩,⟨(R u108 Z2497 108),(R Z6130 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3606,(R Z6899 u116 116),Z3606,Z3606⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5225 u86 86) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5588 u100 100),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R (R u54 Z2795 54) u56 56),(R Z6344 u116 116),(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩,⟨Z3795,Z7069,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4347,(R Z7285 u116 116),(R u1 Z39 1)⟩,⟨Z1182,(R Z5330 u93 93),Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z5742,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3199 126),(R Z6684 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4933 u86 86) u117 117),Z7539,(R u65 Z415 65)⟩,⟨(R u84 Z1431 84),(R Z5424 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2380 126),Z5974,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,(R Z6808 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5027,Z7777,(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1678 1),(R Z5515 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u54 Z2572 54),Z6184,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3641,Z6938,Z3641,Z3641⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z5243 u86 86) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1842 u44 44),(R Z5613 u117 117),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z6410 u28 28),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,⟨Z3854,(R Z7109 u85 85),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4439,(R Z7357 u28 28),(R u65 Z71 65)⟩,⟨(R u121 Z1265 121),Z5351,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2164 108),(R Z5784 u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3261,(R Z6729 u116 116),Z3261,Z3261⟩⟩,⟨⟨Z472,Z4953,Z7598,Z472⟩,⟨Z1554,Z5442,Z1554,Z1554⟩,⟨Z2412,(R Z6022 u116 116),Z2412,Z2412⟩,⟨Z3498,Z6851,Z3498,Z3498⟩⟩,⟨⟨Z699,(R Z5052 u117 117),(R Z7815 u116 116),Z699⟩,⟨Z1726,(R (R Z5538 u93 93) u117 117),Z1726,Z1726⟩,⟨Z2634,Z6230,Z2634,Z2634⟩,⟨Z3696,(R Z6992 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u84 Z947 84),(R Z5261 u86 86),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5637,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2955 121),(R Z6468 u85 85),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3886,Z7146,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z262,(R Z4575 u117 117),Z7441,Z262⟩,⟨Z1331,Z5377,Z1331,Z1331⟩,⟨(R u108 Z2217 108),Z5817,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3322,Z6753,Z3322,Z3322⟩⟩,⟨⟨(R Z519 u15 15),(R Z4978 u93 93),(R Z7690 u28 28),(R Z519 u15 15)⟩,⟨(R u79 Z1598 79),(R Z5469 u117 117),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u79 Z2443 79),Z6068,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3563,(R Z6876 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z754 79),(R Z5207 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1761 u100 100),(R Z5565 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2680,Z6294,Z2680,Z2680⟩,⟨Z3750,Z7040,Z3750,Z3750⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5280 u86 86),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1963,(R Z5671 u100 100),Z1963,Z1963⟩,⟨(R u57 Z3020 57),(R Z6542 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4203 u86 86),(R Z7190 u85 85),(R Z4203 u86 86),(R Z4203 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4283,(R Z7254 u28 28),(R u1 Z18 1)⟩,⟨(R u54 Z1092 54),(R (R Z5309 u86 86) u117 117),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z2053 u56 56),Z5715,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3071,Z6632,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z338 7),Z4731,Z7480,(R u7 Z338 7)⟩,⟨Z1379,(R Z5404 u117 117),Z1379,Z1379⟩,⟨Z2310,(R Z5853 u117 117),Z2310,Z2310⟩,⟨Z3384,(R Z6783 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u79 Z629 79),Z5006,(R Z7749 u28 28),(R u79 Z629 79)⟩,⟨Z1653,Z5498,Z1653,Z1653⟩,⟨Z2507,Z6144,Z2507,Z2507⟩,⟨Z3611,(R Z6905 u85 85),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5230 u86 86) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R Z5592 u100 100),Z1819,Z1819⟩,⟨Z2840,(R Z6354 u85 85),Z2840,Z2840⟩,⟨Z3805,Z7074,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4371 u93 93),Z7299,(R u1 Z43 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5335 u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2123 121),(R Z5749 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),Z6708,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4938 u93 93),(R Z7550 u116 116),(R u65 Z427 65)⟩,⟨Z1458,(R Z5429 u93 93),Z1458,Z1458⟩,⟨(R u126 Z2388 126),(R Z5984 u85 85),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3449,(R Z6823 u85 85),Z3449,Z3449⟩⟩,⟨⟨Z681,Z5034,(R Z7785 u116 116),Z681⟩,⟨(R u65 Z1694 65),(R Z5520 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2584 u58 58),(R Z6196 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3647,(R Z6944 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5248 u86 86) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1874,Z5620,Z1874,Z1874⟩,⟨(R u57 Z2940 57),Z6424,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3861,(R Z7129 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4467,(R Z7375 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5358 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2175 108),Z5794,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3294 126),Z6735,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z484,Z4958,(R Z7621 u116 116),Z484⟩,⟨Z1562,(R (R Z5450 u100 100) u117 117),Z1562,Z1562⟩,⟨(R Z2423 u15 15),Z6030,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3505,Z6857,Z3505,Z3505⟩⟩,⟨⟨Z703,(R (R Z5194 u86 86) u93 93),Z7824,Z703⟩,⟨Z1736,(R (R Z5547 u93 93) u117 117),Z1736,Z1736⟩,⟨Z2656,Z6244,Z2656,Z2656⟩,⟨Z3713,(R (R Z6999 u28 28) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u84 Z997 84),(R Z5266 u86 86),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1924,Z5642,Z1924,Z1924⟩,⟨(R u121 Z2959 121),(R (R Z6488 u85 85) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4067 u93 93),Z7152,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨Z269,Z4595,(R Z7447 u28 28),Z269⟩,⟨Z1339,Z5382,Z1339,Z1339⟩,⟨(R u108 Z2224 108),Z5822,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3327,Z6758,Z3327,Z3327⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4985,Z7702,(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5475,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2463,Z6092,Z2463,Z2463⟩,⟨Z3570,Z6886,Z3570,Z3570⟩⟩,⟨⟨(R u12 Z771 12),(R Z5211 u86 86),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1767,(R Z5570 u93 93),Z1767,Z1767⟩,⟨(R u54 Z2722 54),(R Z6304 u85 85),(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3757,Z7046,Z3757,Z3757⟩⟩,⟨⟨Z1024,(R Z5286 u86 86),Z1024,Z1024⟩,⟨(R Z1976 u118 118),(R (R Z5683 u100 100) u117 117),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3030 57),(R (R Z6562 u28 28) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4217 u86 86),Z7197,(R Z4217 u86 86),(R Z4217 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4235 u86 86),(R Z7213 u116 116),(R u1 Z4 1)⟩,⟨Z1044,(R Z5293 u86 86),Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R Z5692 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3045 121),Z6580,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z4643,(R Z7459 u116 116),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨Z1361,Z5390,Z1361,Z1361⟩,⟨(R u108 Z2271 108),(R Z5833 u117 117),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3341,(R Z6767 u85 85),Z3341,Z3341⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z4991 u100 100),Z7713,(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1633,Z5482,Z1633,Z1633⟩,⟨(R u108 Z2481 108),Z6112,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3579,(R Z6891 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R Z782 u15 15),(R Z5217 u86 86),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1782,(R Z5576 u93 93),Z1782,Z1782⟩,⟨(R Z2745 u61 61),Z6318,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3763,Z7057,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4307,Z7265,(R u65 Z32 65)⟩,⟨(R u7 Z1139 7),Z5318,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z5728 u117 117),Z2083,Z2083⟩,⟨(R u108 Z3107 108),Z6652,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4925 u86 86) u100 100),(R (R Z7510 u85 85) u116 116),(R u7 Z343 7)⟩,⟨Z1392,(R Z5414 u117 117),Z1392,Z1392⟩,⟨Z2336,Z5868,Z2336,Z2336⟩,⟨Z3425,Z6788,Z3425,Z3425⟩⟩,⟨⟨Z653,Z5015,(R Z7760 u28 28),Z653⟩,⟨Z1658,Z5508,Z1658,Z1658⟩,⟨(R u121 Z2541 121),Z6168,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3618,Z6923,Z3618,Z3618⟩⟩,⟨⟨Z864,(R Z5236 u86 86),Z864,Z864⟩,⟨Z1828,Z5599,Z1828,Z1828⟩,⟨(R u120 Z2856 120),Z6368,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3824,(R Z7080 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4399 u93 93),(R (R Z7333 u28 28) u85 85),(R u65 Z64 65)⟩,⟨(R u57 Z1239 57),Z5342,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z5766,Z2136,Z2136⟩,⟨Z3231,Z6716,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z443 12),Z4945,(R Z7589 u28 28),(R u12 Z443 12)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5434,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2396,Z5998,Z2396,Z2396⟩,⟨Z3469,(R Z6841 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z687,Z5040,Z7797,Z687⟩,⟨(R u65 Z1703 65),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6212,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3661,(R (R Z6972 u28 28) u85 85),Z3661,Z3661⟩⟩,⟨⟨Z935,(R (R Z5253 u86 86) u100 100),Z935,Z935⟩,⟨Z1888,(R Z5628 u117 117),Z1888,Z1888⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6444 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z3868,(R (R Z7135 u28 28) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4511 u100 100),(R Z7413 u28 28),(R Z164 u20 20)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5369 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2207,Z5802,Z2207,Z2207⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6741,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z489 u76 76),Z4965,(R (R Z7645 u28 28) u85 85),(R Z489 u76 76)⟩,⟨(R Z1574 u15 15),Z5459,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2430,Z6046,Z2430,Z2430⟩,⟨Z3524,Z6864,Z3524,Z3524⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5199 u86 86),(R Z7842 u116 116),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1746,(R (R Z5555 u93 93) u117 117),Z1746,Z1746⟩,⟨(R Z2662 u116 116),Z6264,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3722,(R Z7014 u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u84 Z1004 84),(R Z5272 u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u54 Z1940 54),Z5652,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2964 121),Z6512,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4095,Z7160,Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4255,(R Z7231 u85 85),(R u1 Z10 1)⟩,⟨Z1077,(R Z5298 u86 86),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z5701 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3055 121),Z6600,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4671,(R Z7466 u116 116),(R u7 Z305 7)⟩,⟨(R Z1365 u28 28),Z5396,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5841,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3359,Z6772,Z3359,Z3359⟩⟩,⟨⟨Z605,(R Z4995 u100 100),(R Z7733 u28 28),Z605⟩,⟨Z1639,Z5487,Z1639,Z1639⟩,⟨(R u108 Z2491 108),(R Z6124 u85 85),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3594,Z6895,Z3594,Z3594⟩⟩,⟨⟨Z800,(R (R Z5222 u86 86) u93 93),Z800,Z800⟩,⟨Z1791,(R (R Z5583 u93 93) u117 117),Z1791,Z1791⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6332,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3789,Z7061,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4331,(R Z7276 u116 116),(R u1 Z36 1)⟩,⟨(R u7 Z1146 7),Z5326,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2097 57),Z5738,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6672,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4929 u86 86),(R Z7526 u28 28),(R u1 Z392 1)⟩,⟨(R u84 Z1425 84),(R Z5421 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2346,Z5964,Z2346,Z2346⟩,⟨Z3437,Z6798,Z3437,Z3437⟩⟩,⟨⟨(R Z673 u30 30),Z5020,Z7771,(R Z673 u30 30)⟩,⟨(R u1 Z1668 1),(R Z5512 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2556 u117 117),Z6178,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3632,(R Z6930 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R Z887 u20 20),(R Z5240 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1837,Z5606,Z1837,Z1837⟩,⟨(R u120 Z2924 120),Z6400,(R u120 Z2924 120),(R u120 Z2924 120)⟩,⟨Z3835,(R Z7097 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4419 u93 93),(R Z7340 u85 85),(R u65 Z68 65)⟩,⟨(R u57 Z1248 57),Z5346,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5777,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3258,Z6722,Z3258,Z3258⟩⟩,⟨⟨(R u12 Z454 12),Z4950,(R Z7594 u28 28),(R u12 Z454 12)⟩,⟨(R u126 Z1545 126),Z5438,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2404,Z6008,Z2404,Z2404⟩,⟨Z3488,(R (R Z6846 u28 28) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z692,Z5046,(R Z7806 u116 116),Z692⟩,⟨Z1714,(R Z5534 u93 93),Z1714,Z1714⟩,⟨Z2623,Z6224,Z2623,Z2623⟩,⟨Z3675,(R Z6982 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R Z942 u20 20),(R Z5258 u86 86),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1897,Z5633,Z1897,Z1897⟩,⟨(R u121 Z2952 121),(R (R Z6456 u28 28) u85 85),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3882,Z7142,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4555,(R Z7431 u85 85),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1322,Z5374,Z1322,Z1322⟩,⟨(R Z2214 u44 44),(R Z5807 u117 117),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3319,(R Z6746 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z496 12),(R Z4971 u93 93),(R (R Z7671 u85 85) u116 116),(R u12 Z496 12)⟩,⟨(R u79 Z1585 79),Z5465,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u79 Z2437 79),(R Z6056 u85 85),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3547,Z6871,Z3547,Z3547⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5203 u86 86),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1758,(R Z5561 u93 93),Z1758,Z1758⟩,⟨Z2668,Z6284,Z2668,Z2668⟩,⟨Z3738,Z7024,Z3738,Z3738⟩⟩,⟨⟨(R u84 Z1013 84),(R Z5277 u86 86),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1955,(R Z5661 u100 100),Z1955,Z1955⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6532,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R Z4195 u86 86),(R Z7165 u116 116),(R Z4195 u86 86),(R Z4195 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4271,(R Z7250 u28 28),(R u1 Z15 1)⟩,⟨(R u54 Z1083 54),(R (R Z5303 u86 86) u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2041,Z5711,Z2041,Z2041⟩,⟨(R u121 Z3059 121),Z6620,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4695 u117 117),(R Z7472 u116 116),(R u7 Z335 7)⟩,⟨Z1373,Z5401,Z1373,Z1373⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5848 u117 117),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3378,(R Z6777 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z623 u15 15),(R Z5000 u100 100),(R Z7741 u28 28),(R Z623 u15 15)⟩,⟨Z1649,Z5494,Z1649,Z1649⟩,⟨(R u108 Z2498 108),(R Z6132 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3608,Z6900,Z3608,Z3608⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5227 u86 86) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5589 u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2825,Z6346,Z2825,Z2825⟩,⟨Z3799,Z7071,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4353 u117 117),(R Z7295 u85 85),(R u1 Z40 1)⟩,⟨Z1184,(R Z5331 u93 93),Z1184,Z1184⟩,⟨(R u121 Z2117 121),(R Z5743 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3200 126),Z6688,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4935 u86 86),Z7541,(R u65 Z418 65)⟩,⟨(R u84 Z1435 84),(R Z5425 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2382 126),Z5976,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,Z6809,Z3445,Z3445⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5029,Z7779,(R (R Z678 u30 30) u46 46)⟩,⟨Z1680,(R Z5516 u93 93),Z1680,Z1680⟩,⟨(R u54 Z2573 54),(R Z6188 u85 85),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3642,Z6939,Z3642,Z3642⟩⟩,⟨⟨Z899,(R Z5245 u86 86),Z899,Z899⟩,⟨(R Z1844 u44 44),Z5616,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6412 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,⟨Z3858,(R Z7113 u85 85),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4443,Z7364,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1270 121),(R Z5352 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2166 108),(R Z5785 u117 117),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3291 126),Z6731,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z473,(R Z4954 u100 100),(R Z7603 u116 116),Z473⟩,⟨Z1555,(R Z5444 u100 100),Z1555,Z1555⟩,⟨Z2413,(R Z6024 u116 116),Z2413,Z2413⟩,⟨Z3500,Z6853,Z3500,Z3500⟩⟩,⟨⟨Z700,(R Z5053 u117 117),Z7818,Z700⟩,⟨Z1729,(R Z5540 u93 93),Z1729,Z1729⟩,⟨Z2637,Z6232,Z2637,Z2637⟩,⟨Z3707,(R Z6994 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u84 Z952 84),(R Z5262 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5638,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2956 121),(R Z6472 u85 85),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4053 u86 86),Z7147,(R Z4053 u86 86),(R Z4053 u86 86)⟩⟩⟩,⟨⟨⟨Z265,Z4583,(R Z7444 u28 28),Z265⟩,⟨Z1336,(R Z5378 u117 117),Z1336,Z1336⟩,⟨(R u108 Z2219 108),Z5818,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3324,(R Z6754 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z532 79),Z4981,(R Z7692 u28 28),(R u79 Z532 79)⟩,⟨(R (R Z1601 u87 87) u93 93),Z5472,(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R u79 Z2446 79),Z6072,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3564,(R Z6881 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z758,(R (R Z5208 u86 86) u93 93),Z758,Z758⟩,⟨(R Z1762 u100 100),(R Z5566 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2688 u20 20) u56 56),Z6296,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,⟨Z3753,Z7042,Z3753,Z3753⟩⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R Z5281 u86 86) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1971 u118 118),(R Z5675 u100 100),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3021 57),(R Z6544 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4205 u86 86) u100 100),Z7191,(R (R Z4205 u86 86) u100 100),(R (R Z4205 u86 86) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4289,(R (R Z7255 u28 28) u116 116),(R u65 Z21 65)⟩,⟨(R u54 Z1095 54),(R Z5312 u86 86),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z2054 u56 56),Z5720,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6636,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4921 u86 86),(R Z7481 u116 116),(R u7 Z339 7)⟩,⟨Z1388,Z5407,Z1388,Z1388⟩,⟨(R (R Z2316 u46 46) u61 61),Z5856,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3385,Z6784,Z3385,Z3385⟩⟩,⟨⟨Z632,(R Z5008 u117 117),(R (R Z7752 u28 28) u116 116),Z632⟩,⟨Z1654,(R Z5499 u117 117),Z1654,Z1654⟩,⟨(R u57 Z2509 57),Z6152,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,Z6906,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5231 u86 86) u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,(R Z5593 u100 100),Z1821,Z1821⟩,⟨Z2842,(R Z6356 u85 85),Z2842,Z2842⟩,⟨Z3806,Z7075,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4375 u93 93) u100 100),Z7300,(R u1 Z44 1)⟩,⟨(R Z1206 u56 56),(R (R Z5336 u93 93) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2125 121),Z5752,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3206 126),(R Z6710 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4939,(R Z7559 u116 116),(R u65 Z428 65)⟩,⟨Z1461,(R Z5430 u93 93),Z1461,Z1461⟩,⟨(R u126 Z2390 126),Z5988,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3452,(R Z6826 u85 85),Z3452,Z3452⟩⟩,⟨⟨Z682,Z5035,Z7788,Z682⟩,⟨(R u65 Z1695 65),(R (R Z5521 u93 93) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,Z6200,Z2596,Z2596⟩,⟨Z3649,(R Z6949 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z910,(R (R Z5249 u86 86) u100 100),Z910,Z910⟩,⟨Z1876,(R Z5621 u117 117),Z1876,Z1876⟩,⟨(R u57 Z2941 57),Z6428,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3862,(R Z7130 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z141,(R Z4483 u100 100),(R Z7381 u116 116),Z141⟩,⟨(R Z1282 u93 93),(R (R Z5359 u100 100) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2177 108),Z5795,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6736 u85 85),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z485,Z4959,Z7622,Z485⟩,⟨Z1564,(R Z5453 u100 100),Z1564,Z1564⟩,⟨(R Z2425 u15 15),Z6032,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3506,Z6858,Z3506,Z3506⟩⟩,⟨⟨Z704,(R Z5195 u86 86),(R Z7825 u116 116),Z704⟩,⟨Z1737,(R Z5550 u93 93),Z1737,Z1737⟩,⟨Z2657,(R Z6248 u85 85),Z2657,Z2657⟩,⟨Z3715,Z7003,Z3715,Z3715⟩⟩,⟨⟨(R u84 Z998 84),(R Z5267 u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1925,(R Z5643 u117 117),Z1925,Z1925⟩,⟨(R u121 Z2960 121),(R Z6492 u85 85),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4083,Z7153,Z4083,Z4083⟩⟩⟩,⟨⟨⟨Z270,Z4619,(R Z7448 u28 28),Z270⟩,⟨Z1340,Z5383,Z1340,Z1340⟩,⟨(R u108 Z2225 108),(R Z5824 u117 117),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3328,Z6759,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z547 12),Z4986,(R Z7703 u116 116),(R u12 Z547 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5476,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6094 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3572,Z6887,Z3572,Z3572⟩⟩,⟨⟨Z774,(R Z5212 u86 86),Z774,Z774⟩,⟨Z1768,(R Z5571 u93 93),Z1768,Z1768⟩,⟨(R u54 Z2723 54),Z6308,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3758,Z7047,Z3758,Z3758⟩⟩,⟨⟨Z1025,(R (R Z5288 u86 86) u117 117),Z1025,Z1025⟩,⟨(R u7 Z1981 7),(R Z5685 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),(R (R Z6564 u28 28) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4221 u86 86),(R Z7200 u116 116),(R Z4221 u86 86),(R Z4221 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4245 u86 86),(R Z7217 u28 28),(R u1 Z5 1)⟩,⟨Z1046,(R (R Z5294 u86 86) u117 117),Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R (R Z5694 u100 100) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),Z6584,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),Z4651,Z7461,(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨(R Z1362 u28 28),Z5391,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2274 108),(R Z5834 u117 117),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3351,(R Z6769 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R Z4992 u100 100),(R Z7716 u116 116),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨Z1635,Z5483,Z1635,Z1635⟩,⟨(R u108 Z2485 108),Z6114,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3589,Z6892,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5218 u86 86) u117 117),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1787,(R (R Z5577 u93 93) u117 117),Z1787,Z1787⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6320,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3764,(R Z7058 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4311,(R Z7270 u116 116),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),Z5319,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z5730,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u108 Z3116 108),Z6656,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4926 u86 86),(R Z7512 u28 28),(R u7 Z344 7)⟩,⟨Z1393,(R Z5418 u93 93),Z1393,Z1393⟩,⟨Z2342,(R Z5871 u117 117),Z2342,Z2342⟩,⟨Z3427,(R Z6791 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z654,Z5016,(R (R Z7761 u28 28) u116 116),Z654⟩,⟨Z1659,(R (R Z5509 u93 93) u100 100),Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z6172,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,Z6924,Z3619,Z3619⟩⟩,⟨⟨Z873,(R Z5237 u86 86),Z873,Z873⟩,⟨Z1830,Z5602,Z1830,Z1830⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6380,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,⟨Z3825,(R Z7083 u85 85),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4405 u93 93) u117 117),(R Z7334 u85 85),(R u65 Z65 65)⟩,⟨(R u57 Z1242 57),Z5343,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5770 u117 117),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6717,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z446,Z4946,(R Z7590 u28 28),Z446⟩,⟨(R (R Z1472 u30 30) u61 61),Z5435,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,Z6000,Z2401,Z2401⟩,⟨Z3470,(R Z6842 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z689,Z5041,Z7798,Z689⟩,⟨(R u65 Z1704 65),(R (R Z5530 u93 93) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6214,Z2613,Z2613⟩,⟨Z3663,(R Z6973 u85 85),Z3663,Z3663⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5254 u86 86) u100 100) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1893,Z5630,Z1893,Z1893⟩,⟨(R u121 Z2949 121),Z6448,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3875,Z7138,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),Z4523,Z7417,(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5371,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u44 44),(R Z5803 u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3306 126),Z6742,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4966 u93 93),(R (R (R Z7650 u28 28) u85 85) u116 116),(R Z490 u76 76)⟩,⟨(R Z1577 u15 15),(R Z5460 u117 117),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u79 Z2431 79),Z6048,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3525,Z6866,Z3525,Z3525⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5200 u86 86),(R Z7846 u116 116),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1755,(R Z5558 u93 93),Z1755,Z1755⟩,⟨(R Z2663 u116 116),Z6268,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3733,Z7016,Z3733,Z3733⟩⟩,⟨⟨(R u84 Z1007 84),(R (R Z5273 u86 86) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1946 u46 46),(R Z5654 u100 100),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6524,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4107 u117 117),(R Z7161 u116 116),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4259 u93 93),(R Z7238 u28 28),(R u1 Z12 1)⟩,⟨Z1079,(R (R Z5299 u86 86) u117 117),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R (R Z5703 u100 100) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3056 121),Z6602,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4673,Z7468,(R u7 Z306 7)⟩,⟨(R Z1366 u28 28),Z5397,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5842,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3372,Z6773,Z3372,Z3372⟩⟩,⟨⟨Z609,(R Z4996 u100 100),(R Z7734 u28 28),Z609⟩,⟨Z1642,Z5488,Z1642,Z1642⟩,⟨(R u108 Z2493 108),Z6126,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3595,Z6896,Z3595,Z3595⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R (R Z5223 u86 86) u93 93) u100 100),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1805,(R Z5586 u93 93),Z1805,Z1805⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6340,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3792,Z7063,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4335,Z7280,(R u1 Z37 1)⟩,⟨(R u7 Z1148 7),(R Z5327 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2100 57),(R Z5739 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3195 126),Z6680,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4930 u86 86),(R (R Z7529 u28 28) u116 116),(R u1 Z396 1)⟩,⟨Z1427,(R Z5422 u93 93),Z1427,Z1427⟩,⟨Z2347,Z5968,Z2347,Z2347⟩,⟨Z3439,Z6799,Z3439,Z3439⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5021,Z7773,(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z5513 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6180,Z2560,Z2560⟩,⟨Z3633,(R Z6936 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z888 u20 20),(R Z5241 u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1839 u44 44),Z5607,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z6404 u85 85),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,⟨Z3837,Z7102,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4431,Z7344,(R u65 Z69 65)⟩,⟨(R u57 Z1253 57),Z5347,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5778,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3259,Z6724,Z3259,Z3259⟩⟩,⟨⟨(R u12 Z456 12),Z4951,(R (R Z7595 u28 28) u116 116),(R u12 Z456 12)⟩,⟨(R (R Z1547 u86 86) u93 93),(R Z5439 u117 117),(R (R Z1547 u86 86) u93 93),(R (R Z1547 u86 86) u93 93)⟩,⟨Z2407,Z6012,Z2407,Z2407⟩,⟨Z3489,Z6848,Z3489,Z3489⟩⟩,⟨⟨Z693,(R Z5047 u117 117),Z7809,Z693⟩,⟨Z1723,(R Z5536 u93 93),Z1723,Z1723⟩,⟨Z2626,(R Z6226 u116 116),Z2626,Z2626⟩,⟨Z3689,Z6986,Z3689,Z3689⟩⟩,⟨⟨Z943,(R Z5259 u86 86),Z943,Z943⟩,⟨Z1902,(R Z5634 u117 117),Z1902,Z1902⟩,⟨(R u121 Z2953 121),(R Z6460 u85 85),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3883,(R Z7143 u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4559,(R (R Z7432 u85 85) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1325,Z5375,Z1325,Z1325⟩,⟨Z2215,Z5810,Z2215,Z2215⟩,⟨Z3320,Z6748,Z3320,Z3320⟩⟩,⟨⟨(R u12 Z497 12),(R Z4973 u93 93),(R (R Z7676 u85 85) u116 116),(R u12 Z497 12)⟩,⟨Z1586,Z5467,Z1586,Z1586⟩,⟨Z2439,Z6058,Z2439,Z2439⟩,⟨Z3548,(R Z6872 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5204 u86 86) u117 117),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R Z1759 u100 100),(R (R Z5562 u93 93) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2669,(R Z6288 u116 116),Z2669,Z2669⟩,⟨Z3739,(R Z7025 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u84 Z1017 84),(R Z5278 u86 86),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1957,(R (R Z5668 u100 100) u117 117),Z1957,Z1957⟩,⟨Z3018,(R Z6536 u28 28),Z3018,Z3018⟩,⟨(R (R Z4197 u86 86) u93 93),Z7166,(R (R Z4197 u86 86) u93 93),(R (R Z4197 u86 86) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4275,(R Z7251 u28 28),(R u1 Z16 1)⟩,⟨Z1088,(R Z5305 u86 86),Z1088,Z1088⟩,⟨Z2048,Z5712,Z2048,Z2048⟩,⟨(R u121 Z3060 121),(R Z6622 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4715 u117 117),Z7476,(R u7 Z336 7)⟩,⟨Z1375,Z5402,Z1375,Z1375⟩,⟨Z2295,(R Z5849 u117 117),Z2295,Z2295⟩,⟨Z3380,Z6780,Z3380,Z3380⟩⟩,⟨⟨(R Z625 u15 15),(R Z5001 u100 100),(R Z7743 u28 28),(R Z625 u15 15)⟩,⟨Z1650,(R Z5495 u117 117),Z1650,Z1650⟩,⟨(R u108 Z2499 108),Z6136,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3609,Z6902,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5228 u86 86) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z5590 u100 100),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2836,Z6348,Z2836,Z2836⟩,⟨Z3800,(R Z7072 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4355 u117 117),(R Z7297 u28 28),(R u1 Z41 1)⟩,⟨Z1196,(R Z5332 u93 93),Z1196,Z1196⟩,⟨(R u121 Z2119 121),Z5746,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),(R Z6702 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4936 u86 86),(R Z7544 u116 116),(R u65 Z421 65)⟩,⟨(R u84 Z1438 84),(R Z5426 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2384 126),Z5978,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3446,(R Z6818 u85 85),Z3446,Z3446⟩⟩,⟨⟨Z679,Z5030,(R Z7780 u116 116),Z679⟩,⟨(R u65 Z1689 65),(R (R Z5517 u93 93) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z6192,Z2576,Z2576⟩,⟨Z3644,Z6940,Z3644,Z3644⟩⟩,⟨⟨(R u84 Z904 84),(R Z5246 u86 86),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,Z5617,Z1871,Z1871⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6416,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,⟨Z3859,Z7123,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4453 u117 117),(R Z7368 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1271 121),(R Z5356 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,Z5791,Z2171,Z2171⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6732,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z476,Z4955,Z7604,Z476⟩,⟨Z1557,(R Z5447 u100 100),Z1557,Z1557⟩,⟨Z2415,Z6026,Z2415,Z2415⟩,⟨Z3501,(R Z6854 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z701,Z5056,(R Z7821 u116 116),Z701⟩,⟨Z1734,(R Z5541 u93 93),Z1734,Z1734⟩,⟨Z2651,Z6236,Z2651,Z2651⟩,⟨Z3708,(R Z6995 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z958,(R Z5263 u86 86),Z958,Z958⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5639 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2957 121),(R Z6476 u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4055 u86 86),Z7149,(R Z4055 u86 86),(R Z4055 u86 86)⟩⟩⟩,⟨⟨⟨Z267,Z4587,(R Z7445 u28 28),Z267⟩,⟨Z1337,Z5380,Z1337,Z1337⟩,⟨(R u108 Z2220 108),(R Z5819 u117 117),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3325,Z6755,Z3325,Z3325⟩⟩,⟨⟨Z535,Z4982,(R (R Z7695 u28 28) u116 116),Z535⟩,⟨Z1606,Z5473,Z1606,Z1606⟩,⟨(R Z2448 u103 103),Z6076,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3566,Z6884,Z3566,Z3566⟩⟩,⟨⟨(R u12 Z769 12),(R Z5209 u86 86),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R Z1764 u100 100),(R Z5567 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6298,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3754,(R Z7043 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5283 u86 86),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1974 u118 118),(R (R Z5676 u100 100) u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3022 57),(R Z6548 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4207 u86 86) u100 100),(R Z7192 u28 28),(R (R Z4207 u86 86) u100 100),(R (R Z4207 u86 86) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4291,Z7260,(R u65 Z22 65)⟩,⟨(R u7 Z1132 7),(R Z5313 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u56 56),(R Z5721 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6644,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4922 u86 86),(R Z7486 u116 116),(R u7 Z340 7)⟩,⟨Z1389,(R Z5408 u117 117),Z1389,Z1389⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5858 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3386,Z6785,Z3386,Z3386⟩⟩,⟨⟨(R u79 Z638 79),Z5010,(R Z7753 u28 28),(R u79 Z638 79)⟩,⟨Z1655,Z5502,Z1655,Z1655⟩,⟨(R u57 Z2518 57),Z6160,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,(R Z6907 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5233 u86 86) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R (R Z5594 u100 100) u117 117),Z1822,Z1822⟩,⟨Z2843,Z6358,Z2843,Z2843⟩,⟨Z3817,Z7076,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4383 u93 93),(R Z7305 u116 116),(R u1 Z45 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5339 u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2126 121),Z5753,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),(R Z6712 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4940 u100 100),(R (R Z7568 u28 28) u85 85),(R u65 Z430 65)⟩,⟨Z1464,(R Z5431 u100 100),Z1464,Z1464⟩,⟨(R u126 Z2391 126),(R Z5990 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3454,Z6833,Z3454,Z3454⟩⟩,⟨⟨Z683,Z5036,(R Z7789 u116 116),Z683⟩,⟨(R u65 Z1698 65),(R (R Z5522 u93 93) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6202,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3651,(R Z6957 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z5250 u86 86) u100 100),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1877,Z5623,Z1877,Z1877⟩,⟨(R u57 Z2945 57),Z6432,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3863,(R Z7131 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4497 u100 100) u117 117),(R Z7390 u116 116),(R u12 Z152 12)⟩,⟨Z1288,(R Z5361 u100 100),Z1288,Z1288⟩,⟨Z2187,Z5796,Z2187,Z2187⟩,⟨(R u126 Z3302 126),Z6737,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z486,Z4960,(R (R Z7633 u28 28) u85 85),Z486⟩,⟨Z1566,Z5454,Z1566,Z1566⟩,⟨(R Z2426 u15 15),Z6036,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3517,Z6860,Z3517,Z3517⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5196 u86 86) u100 100),(R Z7830 u116 116),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1738,(R Z5551 u93 93),Z1738,Z1738⟩,⟨Z2658,Z6252,Z2658,Z2658⟩,⟨Z3716,(R Z7007 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u84 Z999 84),(R Z5269 u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1928,Z5646,Z1928,Z1928⟩,⟨(R u121 Z2961 121),(R Z6496 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4087,Z7155,Z4087,Z4087⟩⟩⟩,⟨⟨⟨Z291,Z4623,(R (R Z7451 u28 28) u116 116),Z291⟩,⟨Z1341,Z5384,Z1341,Z1341⟩,⟨Z2233,Z5826,Z2233,Z2233⟩,⟨Z3333,Z6761,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z548 12),(R Z4987 u117 117),Z7705,(R u12 Z548 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5477 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6100,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3574,Z6888,Z3574,Z3574⟩⟩,⟨⟨(R u12 Z776 12),(R Z5213 u86 86),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1770,(R Z5572 u93 93),Z1770,Z1770⟩,⟨(R u54 Z2726 54),(R Z6310 u28 28),(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3759,Z7048,Z3759,Z3759⟩⟩,⟨⟨Z1032,(R Z5290 u86 86),Z1032,Z1032⟩,⟨(R u7 Z1984 7),(R Z5686 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),(R Z6568 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4227 u86 86),(R Z7203 u85 85),(R Z4227 u86 86),(R Z4227 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4247 u86 86),(R Z7227 u85 85),(R u1 Z6 1)⟩,⟨Z1047,(R Z5296 u86 86),Z1047,Z1047⟩,⟨(R u7 Z1993 7),(R Z5696 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3047 121),Z6592,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R Z4659 u117 117),Z7462,(R (R Z298 u69 69) u86 86)⟩,⟨(R Z1363 u28 28),(R Z5393 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2280 108),Z5838,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3353,Z6770,Z3353,Z3353⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z4993 u100 100),(R Z7721 u116 116),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1637,(R Z5484 u117 117),Z1637,Z1637⟩,⟨(R u108 Z2487 108),Z6116,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3591,Z6893,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z788 79),(R Z5220 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1788,(R Z5580 u93 93),Z1788,Z1788⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6324,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z3776,Z7059,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4315 u93 93),Z7272,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1143 7),Z5321,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z5731,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3119 u116 116),Z6664,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z387,(R Z4927 u86 86),(R Z7520 u116 116),Z387⟩,⟨Z1421,(R (R Z5419 u93 93) u100 100),Z1421,Z1421⟩,⟨Z2344,Z5956,Z2344,Z2344⟩,⟨Z3428,(R Z6794 u85 85),Z3428,Z3428⟩⟩,⟨⟨Z657,(R Z5017 u117 117),(R (R Z7768 u28 28) u116 116),Z657⟩,⟨(R u1 Z1663 1),(R Z5510 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6174,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z6925,Z3620,Z3620⟩⟩,⟨⟨Z882,(R Z5238 u86 86),Z882,Z882⟩,⟨Z1831,Z5603,Z1831,Z1831⟩,⟨(R u120 Z2913 120),Z6392,(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3830,Z7084,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4407 u93 93) u117 117),(R Z7337 u85 85),(R u65 Z66 65)⟩,⟨(R u57 Z1244 57),Z5344,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5774,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6719 u85 85),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),Z4947,(R Z7591 u28 28),(R u12 Z452 12)⟩,⟨(R u126 Z1539 126),Z5436,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2402,Z6002,Z2402,Z2402⟩,⟨Z3471,(R Z6843 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z690,Z5042,(R Z7801 u116 116),Z690⟩,⟨Z1706,(R (R Z5531 u93 93) u100 100),Z1706,Z1706⟩,⟨Z2619,Z6216,Z2619,Z2619⟩,⟨Z3666,(R Z6976 u85 85),Z3666,Z3666⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5256 u86 86) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1894,Z5631,Z1894,Z1894⟩,⟨(R u121 Z2950 121),(R Z6450 u85 85),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3880,Z7139,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4531,(R Z7421 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1317,Z5372,Z1317,Z1317⟩,⟨(R Z2212 u44 44),Z5805,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3317,Z6743,Z3317,Z3317⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4967 u93 93) u100 100),(R Z7654 u85 85),(R Z492 u76 76)⟩,⟨(R Z1578 u15 15),Z5462,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2433,Z6052,Z2433,Z2433⟩,⟨Z3545,(R Z6867 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5201 u86 86),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1756,(R Z5559 u93 93),Z1756,Z1756⟩,⟨(R Z2664 u116 116),Z6272,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3735,Z7017,Z3735,Z3735⟩⟩,⟨⟨(R u84 Z1008 84),(R Z5275 u86 86),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1951,(R Z5658 u100 100),Z1951,Z1951⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6526 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4115,Z7162,Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4263,(R Z7248 u28 28),(R u1 Z13 1)⟩,⟨(R u54 Z1080 54),(R Z5301 u86 86),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2030,(R (R Z5704 u100 100) u117 117),Z2030,Z2030⟩,⟨(R u121 Z3057 121),Z6604,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4687,Z7469,(R u7 Z309 7)⟩,⟨Z1370,Z5398,Z1370,Z1370⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5845,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3373,Z6774,Z3373,Z3373⟩⟩,⟨⟨(R Z620 u15 15),(R Z4997 u100 100),(R Z7736 u28 28),(R Z620 u15 15)⟩,⟨Z1643,Z5489,Z1643,Z1643⟩,⟨Z2495,Z6128,Z2495,Z2495⟩,⟨Z3596,Z6898,Z3596,Z3596⟩⟩,⟨⟨Z811,(R (R Z5224 u86 86) u93 93),Z811,Z811⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z5587 u100 100),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6342 u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z3793,(R Z7066 u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4343,(R Z7281 u116 116),(R u1 Z38 1)⟩,⟨(R u7 Z1149 7),(R (R Z5328 u93 93) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),Z5741,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3198 126),(R Z6682 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4931 u86 86),(R Z7537 u116 116),(R u1 Z398 1)⟩,⟨(R u84 Z1429 84),(R Z5423 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2377 126),Z5972,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,(R Z6804 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5025 u117 117),(R Z7774 u116 116),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1677 1),(R Z5514 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u54 Z2567 54),Z6182,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3635,Z6937,Z3635,Z3635⟩⟩,⟨⟨(R u84 Z892 84),(R Z5242 u86 86),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1840 u44 44),Z5611,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6408,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨Z3840,(R Z7107 u85 85),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4435,(R Z7356 u28 28),(R u65 Z70 65)⟩,⟨(R u57 Z1254 57),(R Z5348 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2163 108),Z5782,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3260,Z6725,Z3260,Z3260⟩⟩,⟨⟨Z459,(R Z4952 u93 93),(R Z7596 u28 28),Z459⟩,⟨Z1553,Z5441,Z1553,Z1553⟩,⟨Z2409,Z6020,Z2409,Z2409⟩,⟨Z3491,Z6849,Z3491,Z3491⟩⟩,⟨⟨Z695,Z5050,(R Z7810 u116 116),Z695⟩,⟨Z1724,(R Z5537 u93 93),Z1724,Z1724⟩,⟨Z2632,(R Z6228 u116 116),Z2632,Z2632⟩,⟨Z3691,(R Z6990 u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u84 Z945 84),(R Z5260 u86 86),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5636,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2954 121),(R Z6464 u85 85),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3885,Z7145,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z247,Z4565,Z7437,Z247⟩,⟨Z1328,Z5376,Z1328,Z1328⟩,⟨(R u108 Z2216 108),(R Z5812 u117 117),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3321,Z6751,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4975 u93 93) u117 117),(R Z7688 u28 28),(R u12 Z503 12)⟩,⟨(R u79 Z1589 79),Z5468,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u79 Z2440 79),Z6060,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3551,Z6875,Z3551,Z3551⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5206 u86 86),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R Z1760 u100 100),(R Z5564 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2674,Z6292,Z2674,Z2674⟩,⟨Z3741,(R Z7029 u116 116),Z3741,Z3741⟩⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5279 u86 86),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1961,(R Z5670 u100 100),Z1961,Z1961⟩,⟨(R u57 Z3019 57),(R Z6538 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4199 u86 86) u93 93),(R Z7170 u116 116),(R (R Z4199 u86 86) u93 93),(R (R Z4199 u86 86) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4279,(R Z7252 u28 28),(R u1 Z17 1)⟩,⟨(R u54 Z1089 54),(R (R Z5308 u86 86) u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2052,(R Z5713 u117 117),Z2052,Z2052⟩,⟨Z3069,Z6628,Z3069,Z3069⟩⟩,⟨⟨(R u7 Z337 7),(R Z4719 u117 117),(R Z7477 u116 116),(R u7 Z337 7)⟩,⟨Z1377,Z5403,Z1377,Z1377⟩,⟨Z2308,Z5852,Z2308,Z2308⟩,⟨Z3382,Z6782,Z3382,Z3382⟩⟩,⟨⟨(R u79 Z626 79),Z5002,(R (R Z7746 u28 28) u116 116),(R u79 Z626 79)⟩,⟨Z1652,Z5497,Z1652,Z1652⟩,⟨Z2504,Z6138,Z2504,Z2504⟩,⟨Z3610,Z6903,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5229 u86 86) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5591 u100 100),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2839,Z6352,Z2839,Z2839⟩,⟨Z3803,Z7073,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4367,Z7298,(R u1 Z42 1)⟩,⟨(R Z1203 u20 20),(R Z5334 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2121 121),(R Z5748 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3203 126),(R Z6704 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4937,Z7547,(R u65 Z422 65)⟩,⟨(R Z1443 u76 76),(R (R Z5427 u93 93) u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u126 Z2386 126),Z5980,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3447,(R Z6820 u85 85),Z3447,Z3447⟩⟩,⟨⟨Z680,Z5031,Z7781,Z680⟩,⟨(R u65 Z1692 65),(R Z5519 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2579 54),(R Z6194 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3645,Z6943,Z3645,Z3645⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z5247 u86 86) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1873,Z5619,Z1873,Z1873⟩,⟨(R u57 Z2939 57),Z6420,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3860,(R Z7128 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4455 u117 117),Z7372,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5357 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2173 108),(R Z5792 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3293 126),Z6733,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z483,Z4956,Z7612,Z483⟩,⟨Z1560,(R Z5449 u100 100),Z1560,Z1560⟩,⟨Z2418,Z6028,Z2418,Z2418⟩,⟨Z3503,Z6856,Z3503,Z3503⟩⟩,⟨⟨Z702,(R Z5193 u86 86),Z7822,Z702⟩,⟨Z1735,(R Z5545 u93 93),Z1735,Z1735⟩,⟨Z2652,Z6240,Z2652,Z2652⟩,⟨Z3710,(R Z6996 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5264 u86 86) u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5641,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2958 121),(R Z6484 u85 85),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4059,(R Z7150 u116 116),Z4059,Z4059⟩⟩⟩,⟨⟨⟨Z268,Z4591,(R Z7446 u28 28),Z268⟩,⟨Z1338,Z5381,Z1338,Z1338⟩,⟨(R u108 Z2222 108),Z5821,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3326,Z6757,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z538 79),Z4983,Z7699,(R u79 Z538 79)⟩,⟨Z1614,Z5474,Z1614,Z1614⟩,⟨Z2454,Z6080,Z2454,Z2454⟩,⟨Z3569,Z6885,Z3569,Z3569⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5210 u86 86) u100 100),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1765,(R (R Z5568 u93 93) u117 117),Z1765,Z1765⟩,⟨(R (R Z2692 u20 20) u56 56),Z6300,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3756,Z7044,Z3756,Z3756⟩⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5284 u86 86),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1975 u118 118),(R Z5679 u100 100),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3029 57),(R Z6560 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4213 u86 86),Z7195,(R Z4213 u86 86),(R Z4213 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4297 u117 117),Z7262,(R u65 Z23 65)⟩,⟨(R u7 Z1135 7),Z5314,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2070 120),Z5723,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6646 u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4923 u86 86) u93 93),(R Z7491 u28 28),(R u7 Z341 7)⟩,⟨Z1390,Z5411,Z1390,Z1390⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5859 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3388,Z6786,Z3388,Z3388⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5011,(R Z7754 u28 28),(R (R Z650 u69 69) u93 93)⟩,⟨Z1656,(R Z5504 u117 117),Z1656,Z1656⟩,⟨(R u57 Z2524 57),(R Z6162 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3615,(R Z6920 u85 85),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5234 u86 86) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,(R Z5597 u100 100),Z1824,Z1824⟩,⟨(R Z2848 u56 56),Z6360,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3820,Z7077,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4387 u93 93),Z7311,(R u65 Z62 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5340 u100 100),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2128 121),Z5755,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6713,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z436,Z4942,(R Z7578 u28 28),Z436⟩,⟨(R (R Z1469 u30 30) u61 61),Z5432,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),(R Z5992 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3456,(R Z6839 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z684,Z5037,(R Z7794 u116 116),Z684⟩,⟨(R u65 Z1700 65),(R (R Z5523 u93 93) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6204,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3654,(R Z6961 u28 28),Z3654,Z3654⟩⟩,⟨⟨Z917,(R (R Z5251 u86 86) u100 100),Z917,Z917⟩,⟨Z1879,Z5624,Z1879,Z1879⟩,⟨(R u57 Z2946 57),Z6440,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3864,(R Z7132 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4499 u100 100) u117 117),Z7403,(R u12 Z156 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5362 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2189,(R Z5798 u117 117),Z2189,Z2189⟩,⟨(R u126 Z3303 126),(R Z6738 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z487 u76 76),Z4961,(R (R Z7641 u85 85) u116 116),(R Z487 u76 76)⟩,⟨Z1568,Z5456,Z1568,Z1568⟩,⟨(R Z2427 u15 15),Z6040,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3519,(R Z6861 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5197 u86 86),(R Z7835 u116 116),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1743,(R Z5553 u93 93),Z1743,Z1743⟩,⟨(R Z2660 u116 116),(R Z6256 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3718,Z7009,Z3718,Z3718⟩⟩,⟨⟨(R u84 Z1001 84),(R Z5270 u86 86),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1931,(R Z5648 u117 117),Z1931,Z1931⟩,⟨(R u121 Z2962 121),Z6500,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4089,(R Z7156 u116 116),Z4089,Z4089⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),Z4627,Z7455,(R (R (R Z294 u69 69) u72 72) u86 86)⟩,⟨Z1355,(R Z5386 u117 117),Z1355,Z1355⟩,⟨Z2241,Z5827,Z2241,Z2241⟩,⟨Z3337,(R Z6762 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z551 12),Z4989,Z7707,(R u12 Z551 12)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5480,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6104,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3575,(R Z6889 u85 85),Z3575,Z3575⟩⟩,⟨⟨(R u12 Z777 12),(R Z5214 u86 86),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1771,(R (R Z5573 u93 93) u117 117),Z1771,Z1771⟩,⟨(R u54 Z2729 54),(R Z6312 u28 28),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3760,Z7050,Z3760,Z3760⟩⟩,⟨⟨Z1038,(R Z5291 u86 86),Z1038,Z1038⟩,⟨(R u7 Z1986 7),(R Z5688 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),Z6572,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4229 u86 86),Z7204,(R Z4229 u86 86),(R Z4229 u86 86)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34019 ok34019)
